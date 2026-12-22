// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The v5z membership prover's memory, span by span: for every span of the prover (to `DEPTH` levels, default 3) the
//! resident set and the live heap at its start and end, and their peaks while it ran. The live heap is what the
//! global allocator (jemalloc, as the benchmarks') has handed out and not taken back; the resident set adds what
//! jemalloc keeps of freed memory (its dirty pages never decay) and `T`'s own mapping (`pcs_claim::FreshWords`).
//!
//! `LEANVM_NUM_THREADS=8 taskset -c 0-7 cargo run --release -p quotient --example v5z_memory` (Linux: it reads
//! `/proc/self/statm`; on Apple targets it reads the physical footprint instead, `prover_alloc::footprint`).

use rand::{RngCore as _, SeedableRng as _, rngs::StdRng};
use std::alloc::{GlobalAlloc, Layout};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Instant;

use quotient::circuit::{membership, membership_inputs};
use quotient::statement::{DEPTH, Secret};
use quotient::v5z::circuit::HalfCircuit;
use quotient::v5z::index::Index;
use quotient::v5z::prover::prove_with_seed;
use quotient::v5z::verifier::{digest, open};
use tracing::span::Id;
use tracing_subscriber::layer::{Context, Layer, SubscriberExt};
use tracing_subscriber::registry::LookupSpan;

/// jemalloc, counting the live bytes and their peak.
struct Counting;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static LIVE_PEAK: AtomicUsize = AtomicUsize::new(0);
static RSS_PEAK: AtomicUsize = AtomicUsize::new(0);

/// Large allocations and frees, `(seconds since start in µs, signed size, address)`, when `LOG_ALLOC` is set.
const LOG_MIN: usize = 16 << 20;
static LOG_ON: AtomicBool = AtomicBool::new(false);
static LOG_LEN: AtomicUsize = AtomicUsize::new(0);
static LOG: [(AtomicUsize, AtomicUsize, AtomicUsize, AtomicBool); 4096] = [const {
    (
        AtomicUsize::new(0),
        AtomicUsize::new(0),
        AtomicUsize::new(0),
        AtomicBool::new(false),
    )
}; 4096];
static T0: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();

fn log(size: usize, ptr: *mut u8, alloc: bool) {
    if size >= LOG_MIN && LOG_ON.load(Ordering::Relaxed) {
        let i = LOG_LEN.fetch_add(1, Ordering::Relaxed);
        if let Some(e) = LOG.get(i) {
            let t = T0.get().map_or(0, |t| t.elapsed().as_micros() as usize);
            e.0.store(t, Ordering::Relaxed);
            e.1.store(size, Ordering::Relaxed);
            e.2.store(ptr as usize, Ordering::Relaxed);
            e.3.store(alloc, Ordering::Relaxed);
        }
    }
}

fn grew(by: usize) {
    let now = LIVE.fetch_add(by, Ordering::Relaxed) + by;
    LIVE_PEAK.fetch_max(now, Ordering::Relaxed);
}

// SAFETY: jemalloc's, with a counter beside it.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        grew(layout.size());
        // SAFETY: the caller's contract.
        let p = unsafe { prover_alloc::ProverAlloc.alloc(layout) };
        log(layout.size(), p, true);
        p
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        grew(layout.size());
        // SAFETY: the caller's contract.
        let p = unsafe { prover_alloc::ProverAlloc.alloc_zeroed(layout) };
        log(layout.size(), p, true);
        p
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size(), Ordering::Relaxed);
        log(layout.size(), ptr, false);
        // SAFETY: the caller's contract.
        unsafe { prover_alloc::ProverAlloc.dealloc(ptr, layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new: usize) -> *mut u8 {
        if new >= layout.size() {
            grew(new - layout.size());
        } else {
            LIVE.fetch_sub(layout.size() - new, Ordering::Relaxed);
        }
        log(layout.size(), ptr, false);
        // SAFETY: the caller's contract.
        let p = unsafe { prover_alloc::ProverAlloc.realloc(ptr, layout, new) };
        log(new, p, true);
        p
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// The resident set (Linux), or on Apple targets the physical footprint (what iOS's memory limit counts).
fn rss() -> usize {
    if let Some((now, _)) = prover_alloc::footprint() {
        return now as usize;
    }
    let statm = std::fs::read_to_string("/proc/self/statm").unwrap_or_default();
    let pages: usize = statm
        .split_whitespace()
        .nth(1)
        .and_then(|p| p.parse().ok())
        .unwrap_or(0);
    pages * 4096
}

fn gib(bytes: usize) -> f64 {
    bytes as f64 / f64::powi(1024.0, 3)
}

/// A span's record: its depth, name, start, and the readings at its start.
struct Open {
    depth: usize,
    name: String,
    t0: f64,
    rss0: usize,
    live0: usize,
    /// The peaks before the span, restored (maxed) when it closes.
    outer_live_peak: usize,
    outer_rss_peak: usize,
}

struct Memory {
    start: Instant,
    max_depth: usize,
    lines: Mutex<Vec<String>>,
    open: Mutex<Vec<(u64, Open)>>,
}

impl<S: tracing::Subscriber + for<'a> LookupSpan<'a>> Layer<S> for Memory {
    fn on_enter(&self, id: &Id, ctx: Context<'_, S>) {
        let depth = ctx.span_scope(id).map_or(1, |s| s.count());
        // The main thread's spans alone: the workers' would interleave with them.
        if depth > self.max_depth || std::thread::current().name() != Some("main") {
            return;
        }
        let name = ctx.span(id).map(|s| s.name().to_string()).unwrap_or_default();
        let (live, rss) = (LIVE.load(Ordering::Relaxed), rss());
        // The peaks restart at the span's start; the outer ones are kept to be restored.
        let outer_live_peak = LIVE_PEAK.swap(live, Ordering::Relaxed);
        let outer_rss_peak = RSS_PEAK.swap(rss, Ordering::Relaxed);
        self.open.lock().unwrap().push((
            id.into_u64(),
            Open {
                depth,
                name,
                t0: self.start.elapsed().as_secs_f64(),
                rss0: rss,
                live0: live,
                outer_live_peak,
                outer_rss_peak,
            },
        ));
    }

    fn on_exit(&self, id: &Id, _ctx: Context<'_, S>) {
        let mut open = self.open.lock().unwrap();
        let Some(at) = open.iter().position(|(i, _)| *i == id.into_u64()) else {
            return;
        };
        let (_, o) = open.remove(at);
        let (live, rss_now) = (LIVE.load(Ordering::Relaxed), rss());
        RSS_PEAK.fetch_max(rss_now, Ordering::Relaxed);
        let (live_peak, rss_peak) = (LIVE_PEAK.load(Ordering::Relaxed), RSS_PEAK.load(Ordering::Relaxed));
        LIVE_PEAK.fetch_max(o.outer_live_peak, Ordering::Relaxed);
        RSS_PEAK.fetch_max(o.outer_rss_peak, Ordering::Relaxed);
        let t1 = self.start.elapsed().as_secs_f64();
        self.lines.lock().unwrap().push(format!(
            "{:>7.3} {:>6.3}s {}{:<28} live {:>6.2} -> {:>6.2} (peak {:>6.2})  rss {:>6.2} -> {:>6.2} (peak {:>6.2}) GiB",
            o.t0,
            t1 - o.t0,
            "  ".repeat(o.depth - 1),
            o.name,
            gib(o.live0),
            gib(live),
            gib(live_peak),
            gib(o.rss0),
            gib(rss_now),
            gib(rss_peak)
        ));
    }
}

fn main() {
    quotient::v5z::prover::set_memory_defaults();
    pcs_claim::threads_from_env();
    T0.get_or_init(Instant::now);
    LOG_ON.store(std::env::var_os("LOG_ALLOC").is_some(), Ordering::Relaxed);
    let max_depth = std::env::var("DEPTH").ok().and_then(|d| d.parse().ok()).unwrap_or(3);
    let layer = Memory {
        start: Instant::now(),
        max_depth,
        lines: Mutex::new(Vec::new()),
        open: Mutex::new(Vec::new()),
    };
    // Spans hold one `Memory` behind the global subscriber; the lines are read back through a leaked reference.
    let layer: &'static Memory = Box::leak(Box::new(layer));
    struct Shared(&'static Memory);
    impl<S: tracing::Subscriber + for<'a> LookupSpan<'a>> Layer<S> for Shared {
        fn on_enter(&self, id: &Id, ctx: Context<'_, S>) {
            self.0.on_enter(id, ctx)
        }
        fn on_exit(&self, id: &Id, ctx: Context<'_, S>) {
            self.0.on_exit(id, ctx)
        }
    }
    tracing::subscriber::set_global_default(tracing_subscriber::registry().with(Shared(layer))).unwrap();
    // The resident set sampled every millisecond, for the peaks inside spans.
    static STOP: AtomicBool = AtomicBool::new(false);
    let sampler = std::thread::spawn(|| {
        while !STOP.load(Ordering::Relaxed) {
            RSS_PEAK.fetch_max(rss(), Ordering::Relaxed);
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
    });

    let mut rng = StdRng::seed_from_u64(0x5EC);
    let report = |label: &str| {
        println!(
            "{label:<24}: live {:.2} GiB (peak {:.2}), rss {:.2} GiB (peak {:.2})",
            gib(LIVE.load(Ordering::Relaxed)),
            gib(LIVE_PEAK.load(Ordering::Relaxed)),
            gib(rss()),
            gib(RSS_PEAK.load(Ordering::Relaxed))
        )
    };
    let circuit = membership();
    let half = HalfCircuit::of(&circuit);
    report("circuit");
    let mut index = tracing::info_span!("index").in_scope(|| Index::new(&half));
    let commitment = index.commitment();
    // `V5Z_IOS=1`: as the iOS benchmark (`ios_bench`), the circuit dropped once the cells are made, the index's tables
    // in file mappings, the cells dropped before the openings.
    let ios = std::env::var("V5Z_IOS").is_ok_and(|v| v == "1");
    if ios {
        index
            .map_tables(&std::env::temp_dir())
            .expect("the index's tables mapped");
    }
    report("index");
    let secret = Secret {
        x: std::array::from_fn(|_| rng.next_u64() as u8),
        siblings: std::array::from_fn::<_, DEPTH, _>(|_| std::array::from_fn(|_| rng.next_u64() as u8)),
        directions: rng.next_u64() as u32,
    };
    let statement = secret.statement();
    let seed: [u8; 32] = std::array::from_fn(|_| rng.next_u64() as u8);
    let cells = circuit.cells(&membership_inputs(&secret));
    if ios {
        drop(circuit);
    }
    report("cells");
    let start = Instant::now();
    let proved = tracing::info_span!("prove")
        .in_scope(|| prove_with_seed(&half, &index, &commitment, &statement, &cells, &seed));
    let reduction = start.elapsed().as_secs_f64();
    if ios {
        drop(cells);
    }
    report("reduction");
    let start = Instant::now();
    let openings = tracing::info_span!("open").in_scope(|| open(proved.tables, &proved.claims, &index));
    let opening = start.elapsed().as_secs_f64();
    report("openings");
    STOP.store(true, Ordering::Relaxed);
    sampler.join().unwrap();
    println!("reduction {reduction:.3} s, openings {opening:.3} s");
    let hex: String = digest(&proved.proof, &openings)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    println!("proof digest (with openings): {hex}");
    println!(
        "peak rss (getrusage): {:.2} GiB",
        bench_harness::peak_rss_bytes() as f64 / f64::powi(1024.0, 3)
    );
    if let Some((_, peak)) = prover_alloc::footprint() {
        println!("peak footprint (task_info): {:.2} GiB", gib(peak as usize));
    }
    if LOG_ON.swap(false, Ordering::Relaxed) {
        for e in LOG.iter().take(LOG_LEN.load(Ordering::Relaxed).min(LOG.len())) {
            let (t, size, at, alloc) = (
                e.0.load(Ordering::Relaxed),
                e.1.load(Ordering::Relaxed),
                e.2.load(Ordering::Relaxed),
                e.3.load(Ordering::Relaxed),
            );
            println!(
                "alloc {:>9.6} {} {:>8.1} MiB at {:#x}",
                t as f64 * 1e-6,
                if alloc { "+" } else { "-" },
                size as f64 / (1 << 20) as f64,
                at
            );
        }
    }
    let mut lines = layer.lines.lock().unwrap().clone();
    lines.sort();
    for line in &lines {
        println!("{line}");
    }
}
