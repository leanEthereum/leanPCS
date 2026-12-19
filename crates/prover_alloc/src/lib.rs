// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The provers' global allocator: leanVM's jemalloc (`allocator`, its freed pages kept), with the big buffers (at
//! least 2 MiB by default) served from one arena on Linux (night runs `rmem2`, `mmem2`: `docs/night/mmem2.md`).
//!
//! A proof allocates its big buffers phase after phase in other sizes. jemalloc keeps the freed extents it cannot
//! reuse for them (1–2 GB above the live bytes in the recursion's pipeline), and mapping each afresh faults its pages
//! again each proof. The arena is one reserved range of address space, allocated first fit from its lowest address
//! in 4 KiB granules (each allocation with a cache-line offset in its first page, as jemalloc's `cache_oblivious`:
//! buffers read in step at the same offsets would share cache sets), its freed ranges coalesced and kept with their
//! pages: a request reuses the lowest freed range that holds it, so the pages touched stay close to the live peak, and
//! no page is faulted twice. [`release`] returns the free ranges' pages (and jemalloc's) to the system.
//!
//! ```ignore
//! #[global_allocator]
//! static ALLOC: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;
//! ```
//!
//! The arena's threshold: `PROVER_ARENA=<MiB>` in the environment (read at the first big allocation; `0` for none),
//! or [`set_arena`] before. Elsewhere than on Linux there is no arena: jemalloc serves everything.

use std::alloc::{GlobalAlloc, Layout};

/// jemalloc for the small allocations, the arena (Linux) for the big ones.
pub struct ProverAlloc;

/// jemalloc's options read last (`malloc_conf_2_conf_harder`, a weak symbol jemalloc 5.3 reads after `allocator`'s
/// `malloc_conf` and the environment's): `retain:false` unmaps the virtual memory a freed extent leaves rather than
/// keeping it to grow into, and `narenas:1` gives every thread one arena, so that one thread's freed buffers serve
/// another's (π2 runs on its own thread from π1's stream on) and each proof's serve the next (`docs/night/rprov.md`:
/// the recursion's resident peak 15.8 → 10.8 GB on AVX2, the time the same). Referenced from the allocator's code
/// so that its object is linked. [Moved here from the recursion pipeline's test, night `mmem2`.]
#[cfg(target_os = "linux")]
#[used]
#[unsafe(export_name = "_rjem_malloc_conf_2_conf_harder")]
static MALLOC_CONF_LAST: &[u8; 23] = b"retain:false,narenas:1\0";

/// The arena's default threshold, in MiB.
pub const DEFAULT_ARENA_MIB: usize = 2;

#[cfg(target_os = "linux")]
mod arena {
    use std::collections::BTreeMap;
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// The address space reserved (not committed: a page is resident once written).
    const RESERVE: usize = 1 << 40;
    const HUGE: usize = 2 << 20;
    /// The granule; an allocation's offset in its first page is below it.
    const SLACK: usize = 4096;

    /// Allocations of at least this many bytes come from the arena; `UNSET` before the first big allocation (then
    /// the environment's `PROVER_ARENA` or the default), `OFF` for none.
    pub static FROM: AtomicUsize = AtomicUsize::new(UNSET);
    pub const UNSET: usize = 0;
    pub const OFF: usize = usize::MAX;
    /// The smallest request that may be the arena's: below it, no check of [`FROM`]'s state is needed.
    pub const SMALLEST: usize = 64 << 10;
    static BASE: AtomicUsize = AtomicUsize::new(0);
    static NEXT: AtomicUsize = AtomicUsize::new(0);

    struct State {
        /// Free ranges below `top`, by offset: their lengths.
        free: BTreeMap<usize, usize>,
        /// Offsets from `top` on are free.
        top: usize,
        /// Offsets from `clean` on were never written (or were returned): zero.
        clean: usize,
    }

    static STATE: Mutex<State> = Mutex::new(State {
        free: BTreeMap::new(),
        top: 0,
        clean: 0,
    });
    static INIT: Mutex<()> = Mutex::new(());

    /// Reserves the range (once); `false` if the system refuses it.
    fn reserve() -> bool {
        if BASE.load(Ordering::Acquire) != 0 {
            return true;
        }
        // SAFETY: an anonymous private reservation, its pages committed lazily.
        let p = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                RESERVE + HUGE,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
                -1,
                0,
            )
        };
        if p == libc::MAP_FAILED {
            return false;
        }
        // Aligned to a huge page, which the kernel may then back the ranges with.
        let base = (p as usize).next_multiple_of(HUGE);
        // SAFETY: inside the reservation.
        unsafe { libc::madvise(base as *mut libc::c_void, RESERVE, libc::MADV_HUGEPAGE) };
        BASE.store(base, Ordering::Release);
        true
    }

    /// Sets the threshold (`0`: no arena from now on).
    pub fn set(from: usize) {
        let _g = INIT.lock().unwrap_or_else(|e| e.into_inner());
        let from = if from == 0 || !reserve() { OFF } else { from.max(SMALLEST) };
        FROM.store(from, Ordering::Release);
    }

    /// The threshold, read from the environment at the first call (`PROVER_ARENA`, MiB).
    #[cold]
    fn configure() -> usize {
        let _g = INIT.lock().unwrap_or_else(|e| e.into_inner());
        let from = FROM.load(Ordering::Acquire);
        if from != UNSET {
            return from;
        }
        // SAFETY: a C string; `getenv` does not allocate.
        let v = unsafe { libc::getenv(c"PROVER_ARENA".as_ptr()) };
        let mib = if v.is_null() {
            super::DEFAULT_ARENA_MIB
        } else {
            // SAFETY: the environment's C string.
            let s = unsafe { std::ffi::CStr::from_ptr(v) };
            s.to_str().ok().and_then(|s| s.trim().parse::<usize>().ok()).unwrap_or(super::DEFAULT_ARENA_MIB)
        };
        let from = if mib == 0 || !reserve() { OFF } else { (mib << 20).max(SMALLEST) };
        FROM.store(from, Ordering::Release);
        from
    }

    #[inline]
    pub fn wants(size: usize, align: usize) -> bool {
        if size < SMALLEST || align > SLACK {
            return false;
        }
        let mut from = FROM.load(Ordering::Relaxed);
        if from == UNSET {
            from = configure();
        }
        size >= from
    }

    #[inline]
    pub fn owns(p: *mut u8) -> bool {
        let base = BASE.load(Ordering::Relaxed);
        base != 0 && (p as usize) >= base && (p as usize) < base + RESERVE
    }

    pub fn alloc(size: usize, align: usize, zeroed: bool) -> *mut u8 {
        let shift = if align <= 64 {
            (NEXT.fetch_add(1, Ordering::Relaxed).wrapping_mul(37) % (SLACK / 64)) * 64
        } else {
            0
        };
        let size = size + shift;
        let len = size.next_multiple_of(SLACK);
        let mut st = STATE.lock().unwrap_or_else(|e| e.into_inner());
        let at = match st.free.iter().find(|&(_, &l)| l >= len).map(|(&at, &l)| (at, l)) {
            Some((at, l)) => {
                st.free.remove(&at);
                if l > len {
                    st.free.insert(at + len, l - len);
                }
                at
            }
            None => {
                let at = st.top;
                if at + len > RESERVE {
                    return std::ptr::null_mut();
                }
                st.top += len;
                at
            }
        };
        let dirty = st.clean.min(at + len).saturating_sub(at);
        st.clean = st.clean.max(at + len);
        drop(st);
        let p = (BASE.load(Ordering::Relaxed) + at) as *mut u8;
        if zeroed && dirty > 0 {
            // SAFETY: the range is ours; past `dirty` its pages were never written.
            unsafe { std::ptr::write_bytes(p, 0, dirty.min(size)) };
        }
        // SAFETY: `shift < SLACK`, inside the range.
        unsafe { p.add(shift) }
    }

    pub fn free(p: *mut u8, size: usize) {
        let start = (p as usize) / SLACK * SLACK;
        let shift = p as usize - start;
        let mut at = start - BASE.load(Ordering::Relaxed);
        let mut len = (size + shift).next_multiple_of(SLACK);
        let mut st = STATE.lock().unwrap_or_else(|e| e.into_inner());
        // Coalesced with the free range before and the one after.
        if let Some((&b, &l)) = st.free.range(..at).next_back()
            && b + l == at
        {
            st.free.remove(&b);
            (at, len) = (b, l + len);
        }
        if let Some(&l) = st.free.get(&(at + len)) {
            st.free.remove(&(at + len));
            len += l;
        }
        if at + len == st.top {
            st.top = at;
        } else {
            st.free.insert(at, len);
        }
    }

    /// The bytes handed out now, and the written extent (the pages touched, at most).
    pub fn stats() -> (usize, usize) {
        let st = STATE.lock().unwrap_or_else(|e| e.into_inner());
        (st.top - st.free.values().sum::<usize>(), st.clean)
    }

    /// Returns the pages of the free ranges, and of the space past `top`, to the system.
    pub fn purge() {
        let base = BASE.load(Ordering::Relaxed);
        if base == 0 {
            return;
        }
        let mut st = STATE.lock().unwrap_or_else(|e| e.into_inner());
        let mut ranges: Vec<(usize, usize)> = Vec::with_capacity(st.free.len() + 1);
        ranges.extend(st.free.iter().map(|(&b, &l)| (b, l)));
        ranges.push((st.top, st.clean.saturating_sub(st.top)));
        for (b, l) in ranges {
            // Whole pages only (a free range starts and ends on granules).
            if l > 0 {
                // SAFETY: free ranges of the reservation.
                unsafe { libc::madvise((base + b) as *mut libc::c_void, l, libc::MADV_DONTNEED) };
            }
        }
        // The returned ranges read zero again, but `clean` tracks a prefix only: the space past `top`.
        st.clean = st.top;
    }
}

/// From now on, allocations of at least `mib` MiB come from the arena (Linux; `0`: none). Without a call, the
/// environment's `PROVER_ARENA` or [`DEFAULT_ARENA_MIB`] is read at the first big allocation.
pub fn set_arena(mib: usize) {
    #[cfg(target_os = "linux")]
    arena::set(mib << 20);
    #[cfg(not(target_os = "linux"))]
    let _ = mib;
}

/// The arena's bytes handed out and its written extent (the pages it touched, at most), in bytes.
pub fn arena_stats() -> (usize, usize) {
    #[cfg(target_os = "linux")]
    {
        arena::stats()
    }
    #[cfg(not(target_os = "linux"))]
    {
        (0, 0)
    }
}

/// Returns the freed memory the allocator keeps (jemalloc's, the arena's free ranges) to the system: the next
/// allocations fault their pages again.
pub fn release() {
    allocator::release();
    #[cfg(target_os = "linux")]
    arena::purge();
}

// SAFETY: every pointer goes back to the allocator that made it: the arena's are inside its reservation (`owns`).
unsafe impl GlobalAlloc for ProverAlloc {
    #[inline]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        #[cfg(target_os = "linux")]
        std::hint::black_box(&MALLOC_CONF_LAST);
        #[cfg(target_os = "linux")]
        if arena::wants(layout.size(), layout.align()) {
            return arena::alloc(layout.size(), layout.align(), false);
        }
        // SAFETY: forwarded.
        unsafe { allocator::Jemalloc.alloc(layout) }
    }

    #[inline]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        #[cfg(target_os = "linux")]
        if arena::wants(layout.size(), layout.align()) {
            return arena::alloc(layout.size(), layout.align(), true);
        }
        // SAFETY: forwarded.
        unsafe { allocator::Jemalloc.alloc_zeroed(layout) }
    }

    #[inline]
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        #[cfg(target_os = "linux")]
        if arena::owns(ptr) {
            return arena::free(ptr, layout.size());
        }
        // SAFETY: forwarded: jemalloc's.
        unsafe { allocator::Jemalloc.dealloc(ptr, layout) }
    }

    #[inline]
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        #[cfg(target_os = "linux")]
        if arena::owns(ptr) || arena::wants(new_size, layout.align()) {
            // SAFETY: a layout of `layout`'s alignment and a size the caller vouches for.
            let new_layout = unsafe { Layout::from_size_align_unchecked(new_size, layout.align()) };
            // SAFETY: as `alloc` and `dealloc`; the smaller of the two sizes copied.
            unsafe {
                let p = self.alloc(new_layout);
                if !p.is_null() {
                    std::ptr::copy_nonoverlapping(ptr, p, layout.size().min(new_size));
                    self.dealloc(ptr, layout);
                }
                return p;
            }
        }
        // SAFETY: forwarded: jemalloc's.
        unsafe { allocator::Jemalloc.realloc(ptr, layout, new_size) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[global_allocator]
    static ALLOC: ProverAlloc = ProverAlloc;

    /// Big buffers come and go in other sizes; their contents survive, freed ranges are reused (the extent stays at
    /// the live peak's for this pattern), zeroed ones read zero.
    #[test]
    fn big_buffers_round_trip() {
        set_arena(1);
        let mut kept = vec![];
        for round in 0..4usize {
            let mut bufs: Vec<Vec<u64>> = (0..6).map(|i| vec![(round * 10 + i) as u64; (1 << 18) + i * 4096]).collect();
            for (i, b) in bufs.iter().enumerate() {
                assert!(b.iter().all(|&x| x == (round * 10 + i) as u64));
            }
            bufs[2].resize(3 << 18, 7);
            assert_eq!(bufs[2][(3 << 18) - 1], 7);
            assert_eq!(bufs[2][0], (round * 10 + 2) as u64);
            kept.push(bufs.swap_remove(1));
            drop(bufs);
            let z = vec![0u64; 1 << 19];
            assert!(z.iter().all(|&x| x == 0));
        }
        for (r, b) in kept.iter().enumerate() {
            assert!(b.iter().all(|&x| x == (r * 10 + 1) as u64));
        }
        drop(kept);
        release();
        let z = vec![0u64; 1 << 20];
        assert!(z.iter().all(|&x| x == 0));
        #[cfg(target_os = "linux")]
        assert!(arena_stats().1 > 0);
    }
}
