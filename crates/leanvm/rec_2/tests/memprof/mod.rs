// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The pipeline's memory, measured: the provers' allocator (`prover_alloc`) counting its live bytes and their peak (the
//! resident set is jemalloc's high-water mark, which keeps freed pages: the live peak says what holds it), and the
//! resident set's parts.

use std::alloc::{GlobalAlloc, Layout};
use std::sync::atomic::{AtomicUsize, Ordering};

pub struct Counting;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

fn on_alloc(size: usize) {
    let live = LIVE.fetch_add(size, Ordering::Relaxed) + size;
    PEAK.fetch_max(live, Ordering::Relaxed);
}

fn on_free(size: usize) {
    LIVE.fetch_sub(size, Ordering::Relaxed);
}

// The allocations themselves: the provers' allocator (`prover_alloc`: jemalloc, the big buffers from its arena).
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded.
        let p = unsafe { prover_alloc::ProverAlloc.alloc(layout) };
        on_alloc(layout.size());
        p
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded.
        let p = unsafe { prover_alloc::ProverAlloc.alloc_zeroed(layout) };
        on_alloc(layout.size());
        p
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        on_free(layout.size());
        // SAFETY: forwarded.
        unsafe { prover_alloc::ProverAlloc.dealloc(ptr, layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        on_free(layout.size());
        // SAFETY: forwarded.
        let p = unsafe { prover_alloc::ProverAlloc.realloc(ptr, layout, new_size) };
        on_alloc(new_size);
        p
    }
}

/// The arena's bytes handed out and written extent (GB), for the reports.
pub fn arena_stats() -> (f64, f64) {
    let (live, touched) = prover_alloc::arena_stats();
    (live as f64 / 1e9, touched as f64 / 1e9)
}

/// The live bytes now.
pub fn live() -> usize {
    LIVE.load(Ordering::Relaxed)
}

/// The resident set now (Linux), in bytes.
pub fn rss() -> usize {
    std::fs::read_to_string("/proc/self/statm")
        .ok()
        .and_then(|s| s.split_whitespace().nth(1).and_then(|x| x.parse::<usize>().ok()))
        .map_or(0, |pages| pages * 4096)
}

/// The resident high-water mark (Linux: `VmHWM`, which writing 5 to `/proc/self/clear_refs` resets), in bytes.
pub fn hwm() -> usize {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("VmHWM:"))
                .and_then(|l| l.split_whitespace().nth(1).and_then(|x| x.parse::<usize>().ok()))
        })
        .map_or(0, |kib| kib * 1024)
}

/// A field of `/proc/self/status` (in kB there), in bytes.
fn status(field: &str) -> usize {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with(field))
                .and_then(|l| l.split_whitespace().nth(1).and_then(|x| x.parse::<usize>().ok()))
        })
        .map_or(0, |kib| kib * 1024)
}

/// The anonymous resident memory now (Linux, Android: `RssAnon`): what neither Android can drop under pressure nor
/// iOS leaves out of an app's footprint, unlike the file pages (`RssFile`), in bytes.
pub fn rss_anon() -> usize {
    status("RssAnon:")
}

/// The file pages resident now (`RssFile`), in bytes.
pub fn rss_file() -> usize {
    status("RssFile:")
}

static ANON_PEAK: AtomicUsize = AtomicUsize::new(0);

/// Samples [`rss_anon`] every 5 ms from now on, for [`take_anon_peak`].
pub fn sample_anon() {
    std::thread::spawn(|| {
        loop {
            ANON_PEAK.fetch_max(rss_anon(), Ordering::Relaxed);
            std::thread::sleep(std::time::Duration::from_millis(5));
        }
    });
}

/// The sampled peak of [`rss_anon`] since the last call (with [`sample_anon`]), reset to now.
pub fn take_anon_peak() -> usize {
    ANON_PEAK.swap(rss_anon(), Ordering::Relaxed)
}

/// The live peak since the last reset, and resets it to the live bytes now.
pub fn take_peak() -> usize {
    PEAK.swap(LIVE.load(Ordering::Relaxed), Ordering::Relaxed)
}
