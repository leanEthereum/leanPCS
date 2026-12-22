// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The pipeline's memory, measured: the provers' allocator (`prover_alloc`) counting its live bytes and their peak, and with
//! `PIPELINE_MEMPROF` the live allocations of at least 32 MiB at the peak, each with its backtrace's frames in this
//! workspace (the resident set is jemalloc's high-water mark, which keeps freed pages: the live peak says what holds
//! it).

use std::alloc::{GlobalAlloc, Layout};
use std::cell::Cell;
use std::collections::HashMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

pub struct Counting;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);
/// The big allocations are tracked (`PIPELINE_MEMPROF`).
pub static TRACK: AtomicBool = AtomicBool::new(false);
const BIG: usize = 32 << 20;

struct Big {
    live: HashMap<usize, (usize, std::backtrace::Backtrace)>,
    /// The big allocations live at the highest peak seen, and that peak.
    at_peak: Vec<(usize, String)>,
    peak: usize,
}

static BIGS: Mutex<Option<Big>> = Mutex::new(None);

thread_local! {
    static INSIDE: Cell<bool> = const { Cell::new(false) };
}

fn frames(bt: &std::backtrace::Backtrace) -> String {
    let text = format!("{bt}");
    let mut out = vec![];
    let mut lines = text.lines().peekable();
    while let Some(line) = lines.next() {
        let line = line.trim();
        // "N: symbol" then "at path:line".
        if let Some((_, sym)) = line.split_once(": ")
            && let Some(next) = lines.peek()
        {
            let at = next.trim();
            if at.starts_with("at ") && at.contains("/crates/") && !at.contains("memprof") {
                let file = at.rsplit("/crates/").next().unwrap_or(at);
                let sym = sym.split("::{{closure}}").next().unwrap_or(sym);
                out.push(format!("{sym} ({file})"));
            }
        }
        if out.len() >= 4 {
            break;
        }
    }
    if out.is_empty() {
        // No frame in this workspace: the first symbols past the allocator's.
        return text
            .lines()
            .filter_map(|l| l.trim().split_once(": ").map(|(_, s)| s.to_string()))
            .filter(|s| !s.contains("memprof") && !s.contains("alloc::") && !s.contains("backtrace"))
            .take(4)
            .collect::<Vec<_>>()
            .join(" <- ");
    }
    out.join(" <- ")
}

fn on_alloc(ptr: *mut u8, size: usize) {
    let live = LIVE.fetch_add(size, Ordering::Relaxed) + size;
    let old = PEAK.fetch_max(live, Ordering::Relaxed);
    if size < BIG || !TRACK.load(Ordering::Relaxed) || INSIDE.with(Cell::get) {
        return;
    }
    INSIDE.with(|c| c.set(true));
    let bt = std::backtrace::Backtrace::force_capture();
    let mut g = BIGS.lock().unwrap();
    let b = g.get_or_insert_with(|| Big {
        live: HashMap::new(),
        at_peak: vec![],
        peak: 0,
    });
    b.live.insert(ptr as usize, (size, bt));
    if live > old && live > b.peak + (64 << 20) {
        b.peak = live;
        b.at_peak = b.live.values().map(|(s, bt)| (*s, frames(bt))).collect();
    }
    drop(g);
    INSIDE.with(|c| c.set(false));
}

fn on_free(ptr: *mut u8, size: usize) {
    LIVE.fetch_sub(size, Ordering::Relaxed);
    if size < BIG || !TRACK.load(Ordering::Relaxed) || INSIDE.with(Cell::get) {
        return;
    }
    INSIDE.with(|c| c.set(true));
    if let Some(b) = BIGS.lock().unwrap().as_mut() {
        b.live.remove(&(ptr as usize));
    }
    INSIDE.with(|c| c.set(false));
}

// The allocations themselves: the provers' allocator (`prover_alloc`: jemalloc, the big buffers from its arena).
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded.
        let p = unsafe { prover_alloc::ProverAlloc.alloc(layout) };
        on_alloc(p, layout.size());
        p
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded.
        let p = unsafe { prover_alloc::ProverAlloc.alloc_zeroed(layout) };
        on_alloc(p, layout.size());
        p
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        on_free(ptr, layout.size());
        // SAFETY: forwarded.
        unsafe { prover_alloc::ProverAlloc.dealloc(ptr, layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        on_free(ptr, layout.size());
        // SAFETY: forwarded.
        let p = unsafe { prover_alloc::ProverAlloc.realloc(ptr, layout, new_size) };
        on_alloc(p, new_size);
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

/// Prints the big allocations live at the highest peak tracked since the last report, and starts a new epoch.
pub fn report(name: &str) {
    let was = TRACK.swap(false, Ordering::Relaxed);
    let mut g = BIGS.lock().unwrap();
    let Some(b) = g.as_mut() else {
        TRACK.store(was, Ordering::Relaxed);
        return;
    };
    let mut at = b.at_peak.clone();
    at.sort_by_key(|x| std::cmp::Reverse(x.0));
    let total: usize = at.iter().map(|x| x.0).sum();
    println!(
        "memprof, {name}: at the live peak {:.2} GB, {} allocations of at least 32 MiB, {:.2} GB:",
        b.peak as f64 / 1e9,
        at.len(),
        total as f64 / 1e9
    );
    for (s, f) in at {
        println!("  {:8.1} MB  {f}", s as f64 / 1e6);
    }
    b.peak = 0;
    b.at_peak.clear();
    drop(g);
    TRACK.store(was, Ordering::Relaxed);
}
