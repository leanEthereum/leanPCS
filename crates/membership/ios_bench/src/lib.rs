// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The membership prover's benchmark (`quotient`'s `examples/v5z_bench.rs`: one v5z proof at the real size, timed)
//! as a library function and a C entry point, for the iOS benchmark app (`mobile/ios`), where no binary can be run.
//!
//! [`run`] does what the example does, with the same seeds, so the digests are the example's: it builds the circuit
//! and its index, then proves, opens and verifies `repeat` times, and reports each line through a callback. The pool
//! takes every core (`parallel`'s default topology). Peak memory is `ru_maxrss` and, on Apple targets, the
//! kernel's peak physical footprint (`task_vm_info`'s `ledger_phys_footprint_peak`, what iOS's memory limit counts),
//! with each phase's footprint and peak (`phases`).
//!
//! [`recursion::run`] does the same for the recursion's pipeline (`leanvm_rec::pipeline`), from a trace in a directory,
//! and [`lpq_aggregate_bench`] for the aggregation of the benchmarks' openings (`aggregate::run`).

use rand::{RngCore as _, SeedableRng as _, rngs::StdRng};
use std::ffi::{CString, c_char};
use std::time::Instant;

use quotient::circuit::{membership, membership_inputs};
use quotient::statement::{DEPTH, Secret};
use quotient::v5z::circuit::HalfCircuit;
use quotient::v5z::index::Index;
use quotient::v5z::prover::prove_with_seed;
use quotient::v5z::verifier::{open, verify, verify_openings};

/// The provers' allocator (`prover_alloc`): on iOS, each big buffer a mapping of its own, returned when freed.
#[global_allocator]
static ALLOC: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;

pub mod recursion;

const GIB: f64 = (1u64 << 30) as f64;

pub(crate) fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

pub(crate) fn hex8(bytes: &[u8]) -> String {
    bytes[..8].iter().map(|b| format!("{b:02x}")).collect()
}

/// `ru_maxrss` in bytes (bytes on Apple targets, KiB elsewhere).
fn max_rss() -> u64 {
    // SAFETY: `getrusage` only writes into the zeroed `rusage` it is given.
    let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
    unsafe { libc::getrusage(libc::RUSAGE_SELF, &raw mut usage) };
    let max = usage.ru_maxrss as u64;
    if cfg!(target_vendor = "apple") { max } else { max * 1024 }
}

pub(crate) fn memory() -> String {
    let mut s = format!("max RSS {:.2} GiB", max_rss() as f64 / GIB);
    if let Some((now, peak)) = prover_alloc::footprint() {
        s += &format!(
            ", footprint {:.2} GiB (peak {:.2} GiB)",
            now as f64 / GIB,
            peak as f64 / GIB
        );
        // iOS's limit on the footprint: what is left of it (`<os/proc.h>`), added to the footprint.
        #[cfg(target_os = "ios")]
        {
            unsafe extern "C" {
                fn os_proc_available_memory() -> usize;
            }
            // SAFETY: a libSystem query without arguments.
            let left = unsafe { os_proc_available_memory() } as u64;
            s += &format!(", limit {:.2} GiB", (now + left) as f64 / GIB);
        }
    }
    s
}

/// The prover's phases' footprint, on Apple targets: at the close of each span of [`PHASES`], the footprint then and its
/// peak while the span ran, sampled every millisecond.
pub(crate) mod phases {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
    use tracing::span::Id;
    use tracing_subscriber::layer::{Context, Layer, SubscriberExt as _};
    use tracing_subscriber::registry::LookupSpan;

    const PHASES: [&str; 10] = [
        "W",
        "W commit",
        "h",
        "q",
        "b",
        "T",
        "T commit",
        "open T",
        "open index",
        "open W",
    ];
    static PEAK: AtomicU64 = AtomicU64::new(0);
    static ON: AtomicBool = AtomicBool::new(false);
    /// The open phases, each with the peak before it; the lines of the closed ones.
    static OPEN: Mutex<Vec<(u64, u64)>> = Mutex::new(Vec::new());
    static LINES: Mutex<Vec<String>> = Mutex::new(Vec::new());

    fn now() -> u64 {
        prover_alloc::footprint().map_or(0, |(now, _)| now)
    }

    struct Phases;

    impl<S: tracing::Subscriber + for<'a> LookupSpan<'a>> Layer<S> for Phases {
        fn on_enter(&self, id: &Id, ctx: Context<'_, S>) {
            if ctx.span(id).is_some_and(|s| PHASES.contains(&s.name())) {
                let outer = PEAK.swap(now(), Ordering::Relaxed);
                OPEN.lock().unwrap().push((id.into_u64(), outer));
            }
        }

        fn on_exit(&self, id: &Id, ctx: Context<'_, S>) {
            let mut open = OPEN.lock().unwrap();
            let Some(at) = open.iter().position(|&(i, _)| i == id.into_u64()) else {
                return;
            };
            let (_, outer) = open.remove(at);
            let at_end = now();
            let peak = PEAK.fetch_max(at_end, Ordering::Relaxed).max(at_end);
            PEAK.fetch_max(outer, Ordering::Relaxed);
            let name = ctx.span(id).map_or("?", |s| s.name());
            let gib = |b: u64| b as f64 / (1u64 << 30) as f64;
            LINES.lock().unwrap().push(format!(
                "{name}: footprint {:.2} GiB, peak {:.2} GiB",
                gib(at_end),
                gib(peak)
            ));
        }
    }

    /// Starts the sampler and the spans' layer (once), on Apple targets.
    pub fn start() {
        if prover_alloc::footprint().is_none() || ON.swap(true, Ordering::Relaxed) {
            return;
        }
        let _ = tracing::subscriber::set_global_default(tracing_subscriber::registry().with(Phases));
        std::thread::spawn(|| {
            loop {
                PEAK.fetch_max(now(), Ordering::Relaxed);
                std::thread::sleep(std::time::Duration::from_millis(1));
            }
        });
    }

    /// The footprint now and its peak since the last mark (or the last phase's start), as a line `name: …`.
    pub fn mark(name: &str) -> String {
        let at = now();
        let peak = PEAK.swap(at, Ordering::Relaxed).max(at);
        let gib = |b: u64| b as f64 / (1u64 << 30) as f64;
        format!("{name}: footprint {:.2} GiB, peak {:.2} GiB", gib(at), gib(peak))
    }

    /// The lines of the phases closed since the last call.
    pub fn take() -> Vec<String> {
        std::mem::take(&mut *LINES.lock().unwrap())
    }
}

/// The machine's name (`hw.machine`, e.g. `iPhone14,5`), on Apple targets.
pub(crate) fn machine() -> String {
    #[cfg(target_vendor = "apple")]
    {
        let mut buf = [0u8; 64];
        let mut len = buf.len();
        // SAFETY: a read-only sysctl into `buf`, `len` its size.
        let rc = unsafe {
            libc::sysctlbyname(
                c"hw.machine".as_ptr(),
                buf.as_mut_ptr().cast(),
                &raw mut len,
                std::ptr::null_mut(),
                0,
            )
        };
        if rc == 0 {
            return String::from_utf8_lossy(&buf[..len.saturating_sub(1)]).into_owned();
        }
    }
    std::env::consts::ARCH.to_owned()
}

/// Runs the benchmark: the index once, then `repeat` proofs; each line of its report goes to `log`, and the summary
/// line (medians) is returned.
pub fn run(repeat: usize, log: &mut dyn FnMut(&str)) -> String {
    quotient::v5z::prover::set_memory_defaults();
    phases::start();
    let threads = pcs_claim::threads_from_env();
    #[cfg(target_arch = "aarch64")]
    let features = format!(
        "aes {}, sha3 {}",
        std::arch::is_aarch64_feature_detected!("aes"),
        std::arch::is_aarch64_feature_detected!("sha3")
    );
    #[cfg(not(target_arch = "aarch64"))]
    let features = String::new();
    let cores = std::thread::available_parallelism().map_or(0, |n| n.get());
    log(&format!(
        "machine {}, {cores} cores, threads {threads}; {features}",
        machine()
    ));
    let mut rng = StdRng::seed_from_u64(0x5EC);
    let start = Instant::now();
    let half = HalfCircuit::of(&membership());
    let mut index = Index::new(&half);
    let commitment = index.commitment();
    // What the proofs do not read is not kept: the circuit (a proof's cells are computed by one made for them, dropped
    // before the proof), and the index's tables are moved to file mappings, which iOS does not count.
    let mapped = index.map_tables(&std::env::temp_dir());
    log(&format!(
        "v5z, 2^{} rows ({} padding), threads {threads}: index {:.2} s (tables {}); {}",
        half.log_rows,
        half.padding_rows().len(),
        start.elapsed().as_secs_f64(),
        mapped.map_or_else(|e| format!("not mapped: {e}"), |()| "mapped".into()),
        memory()
    ));

    let (mut cells_t, mut reduce_t, mut open_t, mut verify_t, mut check_t) = (vec![], vec![], vec![], vec![], vec![]);
    for i in 0..repeat {
        let secret = Secret {
            x: std::array::from_fn(|_| rng.next_u64() as u8),
            siblings: std::array::from_fn::<_, DEPTH, _>(|_| std::array::from_fn(|_| rng.next_u64() as u8)),
            directions: rng.next_u64() as u32,
        };
        let statement = secret.statement();
        let seed: [u8; 32] = std::array::from_fn(|_| rng.next_u64() as u8);
        let start = Instant::now();
        let cells = membership().cells(&membership_inputs(&secret));
        cells_t.push(start.elapsed().as_secs_f64());
        let start = Instant::now();
        let proved = prove_with_seed(&half, &index, &commitment, &statement, &cells, &seed);
        reduce_t.push(start.elapsed().as_secs_f64());
        drop(cells);
        for line in phases::take() {
            log(&format!("proof {}/{repeat}: {line}", i + 1));
        }
        log(&format!(
            "proof {}/{repeat}: reduction {:.3} s; {}",
            i + 1,
            reduce_t[i],
            memory()
        ));
        let start = Instant::now();
        let openings = open(proved.tables, &proved.claims, &index);
        open_t.push(start.elapsed().as_secs_f64());
        for line in phases::take() {
            log(&format!("proof {}/{repeat}: {line}", i + 1));
        }
        let start = Instant::now();
        let (commitments, claims) = verify(&commitment, &statement, &proved.proof, half.log_rows).expect("a proof");
        verify_t.push(start.elapsed().as_secs_f64());
        let start = Instant::now();
        verify_openings(half.log_rows, &commitment, &commitments, &claims, &openings).expect("the openings verify");
        check_t.push(start.elapsed().as_secs_f64());
        let digest = primitives::hash::hash(
            &proved
                .proof
                .stream
                .iter()
                .flat_map(|e| [e.c0, e.c1, e.c2])
                .flat_map(u64::to_le_bytes)
                .collect::<Vec<u8>>(),
        );
        let full = quotient::v5z::verifier::digest(&proved.proof, &openings);
        log(&format!(
            "proof {}/{repeat}: prover {:.3} s (reduction {:.3} s, openings {:.3} s; circuit and cells {:.3} s apart), verifier \
             {:.2} ms + openings {:.1} ms; proof digest {}, openings digest {}; {}",
            i + 1,
            reduce_t[i] + open_t[i],
            reduce_t[i],
            open_t[i],
            cells_t[i],
            1e3 * verify_t[i],
            1e3 * check_t[i],
            hex8(&digest),
            hex8(&full),
            memory()
        ));
    }
    let (r, o) = (median(reduce_t), median(open_t));
    let summary = format!(
        "median of {repeat}: prover {:.3} s (reduction {r:.3} s, openings {o:.3} s; the circuit and cells {:.3} s apart), verifier \
         {:.2} ms + openings {:.1} ms; threads {threads}; {}",
        r + o,
        median(cells_t),
        1e3 * median(verify_t),
        1e3 * median(check_t),
        memory()
    );
    log(&summary);
    summary
}

/// The C entry point: [`run`] with `repeat` proofs, each line passed to `log` (if not null) as a NUL-terminated
/// string valid during the call. Returns the summary line, or `panic: <message>` if the benchmark panicked; free it
/// with [`lpq_free_string`].
#[unsafe(no_mangle)]
pub extern "C" fn lpq_membership_bench(repeat: u32, log: Option<extern "C" fn(*const c_char)>) -> *mut c_char {
    c_run(log, |emit| run(repeat.max(1) as usize, emit))
}

/// The C entry point of the recursion's pipeline: [`recursion::run`] on the trace in the directory `trace` (a
/// NUL-terminated path), π2 in rows of `rows` (32: S32; 8: D8t), as [`lpq_membership_bench`].
///
/// # Safety
/// `trace` is a valid NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lpq_recursion_bench(
    trace: *const c_char,
    rows: u32,
    repeat: u32,
    log: Option<extern "C" fn(*const c_char)>,
) -> *mut c_char {
    // SAFETY: the caller's contract.
    unsafe { lpq_recursion_fold_bench(trace, rows, 0, repeat, log) }
}

/// [`lpq_recursion_bench`] with π2's fold: `sumcheck` 0 for its values (π2v10), 1 for the sumcheck
/// (`docs/night/s32diet.md`; rows of 32 only).
///
/// # Safety
/// `trace` is a valid NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lpq_recursion_fold_bench(
    trace: *const c_char,
    rows: u32,
    sumcheck: u32,
    repeat: u32,
    log: Option<extern "C" fn(*const c_char)>,
) -> *mut c_char {
    // SAFETY: the caller's contract.
    let dir = unsafe { std::ffi::CStr::from_ptr(trace) }
        .to_string_lossy()
        .into_owned();
    c_run(log, |emit| {
        let log_width = match rows {
            8 => leanvm_rec::circuit::compile::LOG_WIDTH,
            32 => leanvm_rec::circuit::compile::S32_LOG_WIDTH,
            _ => panic!("rows of {rows}: 8 or 32"),
        };
        let fold = match sumcheck {
            0 => leanvm_rec::pi2::verifier::Fold::Values,
            _ => leanvm_rec::pi2::verifier::Fold::Sumcheck,
        };
        recursion::run(
            std::path::Path::new(&dir),
            log_width,
            fold,
            repeat.max(1) as usize,
            emit,
        )
    })
}

/// The C entry point of the aggregation of the benchmarks' openings: `aggregate::run` in leanVM's low-memory mode,
/// `repeat` warm proofs after a cold one, on each of `membership.pcs`, `a.pcs` and `b.pcs` (`mobile/aggregate`'s
/// statement files) in the directory `dir` (a NUL-terminated path) that it holds, each line passed to `log` as
/// [`lpq_membership_bench`] does, with the footprint after each file. Returns the last summary line.
///
/// # Safety
/// `dir` is a valid NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lpq_aggregate_bench(
    dir: *const c_char,
    repeat: u32,
    log: Option<extern "C" fn(*const c_char)>,
) -> *mut c_char {
    // SAFETY: the caller's contract.
    let dir = unsafe { std::ffi::CStr::from_ptr(dir) }.to_string_lossy().into_owned();
    c_run(log, |emit| {
        let mut summary = String::from("no statement file");
        for name in ["membership", "a", "b"] {
            let file = format!("{dir}/{name}.pcs");
            if !std::path::Path::new(&file).exists() {
                continue;
            }
            summary = aggregate::run(
                &[file],
                0,
                repeat.max(1) as usize,
                aggregate::Memory::Low,
                aggregate::MIN_LOG_INV_RATE,
                None,
                emit,
            );
            emit(&format!("{name}: {}", memory()));
        }
        summary
    })
}

/// The C entry point of the aggregation of one statement file's openings (a NUL-terminated path), as
/// [`lpq_aggregate_bench`] does for each of its files.
///
/// # Safety
/// `file` is a valid NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lpq_aggregate_file_bench(
    file: *const c_char,
    repeat: u32,
    log: Option<extern "C" fn(*const c_char)>,
) -> *mut c_char {
    // SAFETY: the caller's contract.
    let file = unsafe { std::ffi::CStr::from_ptr(file) }.to_string_lossy().into_owned();
    c_run(log, |emit| {
        let summary = aggregate::run(
            &[file],
            0,
            repeat.max(1) as usize,
            aggregate::Memory::Low,
            aggregate::MIN_LOG_INV_RATE,
            None,
            emit,
        );
        emit(&format!("after: {}", memory()));
        summary
    })
}

/// Runs `f` with a logger calling `log`, and returns its summary line (or `panic: <message>`) as a C string.
fn c_run(log: Option<extern "C" fn(*const c_char)>, f: impl FnOnce(&mut dyn FnMut(&str)) -> String) -> *mut c_char {
    let mut emit = |line: &str| {
        if let (Some(f), Ok(c)) = (log, CString::new(line)) {
            f(c.as_ptr());
        }
    };
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(&mut emit)));
    let line = match result {
        Ok(summary) => summary,
        Err(e) => {
            let msg = e
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| e.downcast_ref::<&str>().map(|s| (*s).to_owned()))
                .unwrap_or_default();
            format!("panic: {msg}")
        }
    };
    CString::new(line).unwrap_or_default().into_raw()
}

/// Frees a string [`lpq_membership_bench`], [`lpq_recursion_bench`] or [`lpq_aggregate_bench`] returned.
///
/// # Safety
/// `s` is null or a pointer one of them returned, not freed before.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lpq_free_string(s: *mut c_char) {
    if !s.is_null() {
        // SAFETY: the caller's contract: a `CString::into_raw` of ours.
        drop(unsafe { CString::from_raw(s) });
    }
}
