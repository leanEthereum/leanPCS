// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The pipeline's memory, measured: jemalloc (leanVM's `allocator`) counting its live bytes and their peak, and with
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

/// Allocations of at least this many bytes are mapped and unmapped directly (`PIPELINE_MMAP_BIG`, read once): no
/// allocator keeps their pages once freed.
static MMAP_FROM: AtomicUsize = AtomicUsize::new(usize::MAX);

/// Reads `PIPELINE_MMAP_BIG` (MiB): from then on, allocations that large bypass jemalloc.
pub fn mmap_big_from_env() {
    if let Some(mib) = std::env::var("PIPELINE_MMAP_BIG").ok().and_then(|v| v.parse::<usize>().ok()).filter(|&m| m > 0) {
        MMAP_FROM.store(mib << 20, Ordering::Relaxed);
    }
    if let Some(gb) = std::env::var("PIPELINE_MMAP_CAP").ok().and_then(|v| v.parse::<f64>().ok()) {
        CAP.store((gb * 1e9) as usize, Ordering::Relaxed);
    }
}

fn mapped(layout: Layout) -> bool {
    layout.size() >= MMAP_FROM.load(Ordering::Relaxed) && layout.align() <= 4096
}

/// The live mappings of `map`, by address (few: the big allocations).
static MAPS: Mutex<Vec<usize>> = Mutex::new(Vec::new());

/// Freed mappings kept for an allocation of the same size (`PIPELINE_MMAP_CAP`, GB: the live mappings and these kept
/// ones together at most that much), oldest first: `(size, address)`.
static CACHE: Mutex<Vec<(usize, usize)>> = Mutex::new(Vec::new());
static CAP: AtomicUsize = AtomicUsize::new(0);
static MAPPED_LIVE: AtomicUsize = AtomicUsize::new(0);
static CACHED: AtomicUsize = AtomicUsize::new(0);

fn unmap(ptr: usize, size: usize) {
    // SAFETY: a mapping of `map`, of this size, no longer in use.
    unsafe { libc::munmap(ptr as *mut libc::c_void, size) };
}

/// A mapping of `size` bytes: a kept one of that size if there is one, else a new one, older kept ones unmapped first
/// while the cap would be passed.
fn take(size: usize, zeroed: bool) -> *mut u8 {
    let cap = CAP.load(Ordering::Relaxed);
    if cap > 0 {
        let mut cache = CACHE.lock().unwrap();
        if let Some(i) = cache.iter().position(|&(s, _)| s == size) {
            let (_, p) = cache.remove(i);
            CACHED.fetch_sub(size, Ordering::Relaxed);
            drop(cache);
            if zeroed {
                // SAFETY: the mapping, `size` bytes.
                unsafe { std::ptr::write_bytes(p as *mut u8, 0, size) };
            }
            MAPPED_LIVE.fetch_add(size, Ordering::Relaxed);
            MAPS.lock().unwrap().push(p);
            return p as *mut u8;
        }
        while !cache.is_empty() && MAPPED_LIVE.load(Ordering::Relaxed) + CACHED.load(Ordering::Relaxed) + size > cap {
            let (s, p) = cache.remove(0);
            CACHED.fetch_sub(s, Ordering::Relaxed);
            unmap(p, s);
        }
    }
    let p = unsafe { map(size, zeroed) };
    if !p.is_null() {
        MAPPED_LIVE.fetch_add(size, Ordering::Relaxed);
    }
    p
}

/// Gives a mapping back: kept for its size if the cap allows, else unmapped.
fn give(ptr: *mut u8, size: usize) {
    MAPPED_LIVE.fetch_sub(size, Ordering::Relaxed);
    let cap = CAP.load(Ordering::Relaxed);
    if cap > 0 && MAPPED_LIVE.load(Ordering::Relaxed) + CACHED.load(Ordering::Relaxed) + size <= cap {
        CACHE.lock().unwrap().push((size, ptr as usize));
        CACHED.fetch_add(size, Ordering::Relaxed);
    } else {
        unmap(ptr as usize, size);
    }
}

fn take_map(ptr: *mut u8) -> bool {
    let mut maps = MAPS.lock().unwrap();
    match maps.iter().position(|&p| p == ptr as usize) {
        Some(i) => {
            maps.swap_remove(i);
            true
        }
        None => false,
    }
}

unsafe fn map(size: usize, zeroed: bool) -> *mut u8 {
    let _ = zeroed; // fresh anonymous pages are zero
    // SAFETY: an anonymous private mapping of `size` bytes.
    let p = unsafe {
        libc::mmap(
            std::ptr::null_mut(),
            size,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
            -1,
            0,
        )
    };
    if p == libc::MAP_FAILED {
        return std::ptr::null_mut();
    }
    // SAFETY: the mapping above.
    unsafe { libc::madvise(p, size, libc::MADV_HUGEPAGE) };
    MAPS.lock().unwrap().push(p as usize);
    p.cast()
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let p = if mapped(layout) {
            take(layout.size(), false)
        } else {
            unsafe { allocator::Jemalloc.alloc(layout) }
        };
        on_alloc(p, layout.size());
        p
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let p = if mapped(layout) {
            take(layout.size(), true)
        } else {
            unsafe { allocator::Jemalloc.alloc_zeroed(layout) }
        };
        on_alloc(p, layout.size());
        p
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        on_free(ptr, layout.size());
        if layout.size() >= 1 << 20 && take_map(ptr) {
            give(ptr, layout.size());
        } else {
            unsafe { allocator::Jemalloc.dealloc(ptr, layout) }
        }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let new_layout = Layout::from_size_align(new_size, layout.align()).expect("a layout");
        let was_mapped = layout.size() >= 1 << 20 && MAPS.lock().unwrap().contains(&(ptr as usize));
        if was_mapped || mapped(new_layout) {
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
        on_free(ptr, layout.size());
        let p = unsafe { allocator::Jemalloc.realloc(ptr, layout, new_size) };
        on_alloc(p, new_size);
        p
    }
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
