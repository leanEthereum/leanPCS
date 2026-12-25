// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The provers' global allocator: leanVM's jemalloc (`allocator`, its freed pages kept), with the big buffers (at
//! least 2 MiB by default) served from one arena on Linux and Android (night runs `rmem2`, `mmem2`:
//! `docs/prover.md`).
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
//! The arena's threshold: [`DEFAULT_ARENA_MIB`], or [`set_arena`] (`0` for none; a binary may read it from its
//! environment, the library does not). Elsewhere than on Linux and Android there is no arena: jemalloc serves
//! everything (on iOS, the system's allocator for the small allocations and a mapping of its own for each big one,
//! [`direct`]: `mobile/ios`'s benchmark).

use std::alloc::{GlobalAlloc, Layout};

/// The allocator of everything the arena does not serve: jemalloc, or on iOS the system's.
#[cfg(not(target_os = "ios"))]
use allocator::Jemalloc as Small;
#[cfg(target_os = "ios")]
use std::alloc::System as Small;

/// jemalloc for the small allocations (the system's allocator on iOS), the arena (Linux, Android) or their own mappings
/// (iOS) for the big ones.
pub struct ProverAlloc;

/// The arena's default threshold, in MiB.
pub const DEFAULT_ARENA_MIB: usize = 2;

/// iOS: each allocation of at least [`direct::FROM`] bytes is a mapping of its own, unmapped when freed. The system's
/// allocator kept freed big buffers counted in the app's footprint (on an iPhone 13, iOS 17.6: 0.4 GiB after `W`'s
/// commitment), which iOS's per-app memory limit counts.
#[cfg(target_os = "ios")]
mod direct {
    /// The smallest allocation mapped on its own: 8 MiB.
    pub const FROM: usize = 8 << 20;
    /// The page, the largest alignment a mapping gives: 16 KiB on Apple silicon, 4 KiB on the Intel simulator.
    const PAGE: usize = if cfg!(target_arch = "aarch64") { 16384 } else { 4096 };

    #[inline]
    pub fn wants(size: usize, align: usize) -> bool {
        size >= FROM && align <= PAGE
    }

    /// A fresh mapping of `size` bytes (zero), or null.
    pub fn alloc(size: usize) -> *mut u8 {
        // SAFETY: an anonymous private mapping.
        let p = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                size,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANON,
                -1,
                0,
            )
        };
        if p == libc::MAP_FAILED {
            std::ptr::null_mut()
        } else {
            p.cast()
        }
    }

    pub fn free(p: *mut u8, size: usize) {
        // SAFETY: the mapping `alloc` made for this size.
        unsafe { libc::munmap(p.cast(), size) };
    }
}

#[cfg(any(target_os = "linux", target_os = "android"))]
mod arena {
    use std::collections::BTreeMap;
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// The address space reserved (not committed: a page is resident once written): 1 TiB, 64 GiB on Android (whose
    /// kernels give a process 39 bits of address space).
    const RESERVE: usize = if cfg!(target_os = "android") { 1 << 36 } else { 1 << 40 };
    const HUGE: usize = 2 << 20;
    /// The granule; an allocation's offset in its first page is below it.
    const SLACK: usize = 4096;

    /// Allocations of at least this many bytes come from the arena; `UNSET` before the first big allocation (then
    /// the default), `OFF` for none.
    static FROM: AtomicUsize = AtomicUsize::new(UNSET);
    const UNSET: usize = 0;
    const OFF: usize = usize::MAX;
    /// The smallest request that may be the arena's: below it, no check of [`FROM`]'s state is needed.
    const SMALLEST: usize = 64 << 10;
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
        let from = if from == 0 || !reserve() {
            OFF
        } else {
            from.max(SMALLEST)
        };
        FROM.store(from, Ordering::Release);
    }

    /// The threshold, the default's ([`super::DEFAULT_ARENA_MIB`]) at the first call unless set before.
    #[cold]
    fn configure() -> usize {
        let _g = INIT.lock().unwrap_or_else(|e| e.into_inner());
        let from = FROM.load(Ordering::Acquire);
        if from != UNSET {
            return from;
        }
        let mib = super::DEFAULT_ARENA_MIB;
        let from = if mib == 0 || !reserve() {
            OFF
        } else {
            (mib << 20).max(SMALLEST)
        };
        FROM.store(from, Ordering::Release);
        from
    }

    #[inline]
    pub fn wants(size: usize, align: usize) -> bool {
        if size < SMALLEST || align > SLACK {
            return false;
        }
        // Acquire, paired with the Release stores of `set`, `configure` and `reserve`: a threshold seen implies `BASE`.
        let mut from = FROM.load(Ordering::Acquire);
        if from == UNSET {
            from = configure();
        }
        size >= from
    }

    #[inline]
    pub fn owns(p: *mut u8) -> bool {
        let base = BASE.load(Ordering::Acquire);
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
        let p = (BASE.load(Ordering::Acquire) + at) as *mut u8;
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

/// From now on, allocations of at least `mib` MiB come from the arena (Linux, Android; `0`: none). Without a call,
/// [`DEFAULT_ARENA_MIB`]'s from the first big allocation.
pub fn set_arena(mib: usize) {
    #[cfg(any(target_os = "linux", target_os = "android"))]
    arena::set(mib << 20);
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    let _ = mib;
}

/// The arena's bytes handed out and its written extent (the pages it touched, at most), in bytes.
pub fn arena_stats() -> (usize, usize) {
    #[cfg(any(target_os = "linux", target_os = "android"))]
    {
        arena::stats()
    }
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    {
        (0, 0)
    }
}

/// Returns the freed memory the allocator keeps (jemalloc's, the arena's free ranges) to the system: the next
/// allocations fault their pages again.
pub fn release() {
    #[cfg(not(target_os = "ios"))]
    allocator::release();
    // The system's allocator asked to return its free pages (`<malloc/malloc.h>`); the big buffers are unmapped already.
    #[cfg(target_os = "ios")]
    {
        unsafe extern "C" {
            fn malloc_zone_pressure_relief(zone: *mut std::ffi::c_void, goal: usize) -> usize;
        }
        // SAFETY: every zone (null), no goal.
        unsafe { malloc_zone_pressure_relief(std::ptr::null_mut(), 0) };
    }
    #[cfg(any(target_os = "linux", target_os = "android"))]
    arena::purge();
}

/// Returns the pages wholly inside `words` to the system (Linux, Android: `MADV_DONTNEED`; Apple targets: fresh
/// anonymous pages mapped over them, whose footprint is nothing until written; elsewhere nothing): they read zero when
/// next touched. For the dead part of a live buffer, so that it is no longer resident.
pub fn discard<T: Copy>(words: &mut [T]) {
    #[cfg(any(target_os = "linux", target_os = "android", target_vendor = "apple"))]
    {
        // Apple silicon's pages are 16 KiB (a larger multiple of x86 macOS's 4 KiB serves both).
        const PAGE: usize = if cfg!(target_vendor = "apple") { 16384 } else { 4096 };
        let start = (words.as_mut_ptr() as usize).next_multiple_of(PAGE);
        let end = (words.as_mut_ptr() as usize + std::mem::size_of_val(words)) / PAGE * PAGE;
        if end > start {
            // SAFETY: whole pages inside `words`, which the caller holds mutably: plain data (`Copy`), zero after.
            #[cfg(any(target_os = "linux", target_os = "android"))]
            unsafe {
                libc::madvise(start as *mut libc::c_void, end - start, libc::MADV_DONTNEED)
            };
            // SAFETY: as above; the new private anonymous mapping replaces the pages in place (`MAP_FIXED`), and the
            // allocator later unmaps the whole allocation, whatever its mappings.
            #[cfg(target_vendor = "apple")]
            unsafe {
                libc::mmap(
                    start as *mut libc::c_void,
                    end - start,
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_FIXED,
                    -1,
                    0,
                )
            };
        }
    }
    #[cfg(not(any(target_os = "linux", target_os = "android", target_vendor = "apple")))]
    let _ = words;
}

/// The process's physical footprint and its peak, in bytes (`task_info(TASK_VM_INFO)`: what iOS's per-app memory limit
/// counts), on Apple targets; `None` elsewhere.
pub fn footprint() -> Option<(u64, u64)> {
    #[cfg(target_vendor = "apple")]
    {
        // `struct task_vm_info` (`<mach/task_info.h>`, `#pragma pack(4)`) to revision 3's first field, then room for
        // the later revisions' fields: the kernel fills a revision's fields only if the count asked for holds them
        // all, and warns past its `TASK_VM_INFO_COUNT` (93 words in the iOS 18.5 SDK; this struct is 92).
        #[repr(C, packed(4))]
        #[allow(dead_code)]
        struct TaskVmInfo {
            virtual_size: u64,
            region_count: i32,
            page_size: i32,
            sizes: [u64; 16],
            phys_footprint: u64,
            min_address: u64,
            max_address: u64,
            ledger_phys_footprint_peak: i64,
            later: [i64; 24],
        }
        const TASK_VM_INFO: i32 = 22;
        unsafe extern "C" {
            static mach_task_self_: u32;
            fn task_info(task: u32, flavor: i32, info: *mut i32, count: *mut u32) -> i32;
        }
        // SAFETY: plain integers, all zero.
        let mut info: TaskVmInfo = unsafe { std::mem::zeroed() };
        let mut count = (size_of::<TaskVmInfo>() / 4) as u32;
        // SAFETY: `info` holds `count` 32-bit words; the kernel writes at most that many and lowers `count` to what
        // it wrote.
        let rc = unsafe { task_info(mach_task_self_, TASK_VM_INFO, (&raw mut info).cast(), &raw mut count) };
        if rc != 0 {
            return None;
        }
        let peak = if count as usize * 4 >= std::mem::offset_of!(TaskVmInfo, later) {
            info.ledger_phys_footprint_peak
        } else {
            0
        };
        Some((info.phys_footprint, peak as u64))
    }
    #[cfg(not(target_vendor = "apple"))]
    None
}

// SAFETY: every pointer goes back to the allocator that made it: the arena's are inside its reservation (`owns`).
unsafe impl GlobalAlloc for ProverAlloc {
    #[inline]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        if arena::wants(layout.size(), layout.align()) {
            return arena::alloc(layout.size(), layout.align(), false);
        }
        #[cfg(target_os = "ios")]
        if direct::wants(layout.size(), layout.align()) {
            return direct::alloc(layout.size());
        }
        // SAFETY: forwarded.
        unsafe { Small.alloc(layout) }
    }

    #[inline]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        if arena::wants(layout.size(), layout.align()) {
            return arena::alloc(layout.size(), layout.align(), true);
        }
        // A fresh mapping reads zero.
        #[cfg(target_os = "ios")]
        if direct::wants(layout.size(), layout.align()) {
            return direct::alloc(layout.size());
        }
        // SAFETY: forwarded.
        unsafe { Small.alloc_zeroed(layout) }
    }

    #[inline]
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        if arena::owns(ptr) {
            return arena::free(ptr, layout.size());
        }
        // The layout the allocation was made with: mapped iff `direct` wanted it.
        #[cfg(target_os = "ios")]
        if direct::wants(layout.size(), layout.align()) {
            return direct::free(ptr, layout.size());
        }
        // SAFETY: forwarded: jemalloc's.
        unsafe { Small.dealloc(ptr, layout) }
    }

    #[inline]
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        let moved = arena::owns(ptr) || arena::wants(new_size, layout.align());
        #[cfg(target_os = "ios")]
        let moved = direct::wants(layout.size(), layout.align()) || direct::wants(new_size, layout.align());
        #[cfg(any(target_os = "linux", target_os = "android", target_os = "ios"))]
        if moved {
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
        unsafe { Small.realloc(ptr, layout, new_size) }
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
            let mut bufs: Vec<Vec<u64>> = (0..6)
                .map(|i| vec![(round * 10 + i) as u64; (1 << 18) + i * 4096])
                .collect();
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
        #[cfg(any(target_os = "linux", target_os = "android"))]
        assert!(arena_stats().1 > 0);
    }
}
