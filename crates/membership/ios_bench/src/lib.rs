// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The membership prover's benchmark (`quotient`'s `examples/v5z_bench.rs`: one v5z proof at the real size, timed)
//! as a library function and a C entry point, for the iOS benchmark app (`mobile/ios`), where no binary can be run.
//!
//! [`run`] does what the example does, with the same seeds, so the digests are the example's: it builds the circuit
//! and its index, then proves, opens and verifies `repeat` times, and reports each line through a callback. The pool
//! takes every core (`parallel`'s default topology). Peak memory is `ru_maxrss` and, on Apple targets, the
//! kernel's peak physical footprint (`task_vm_info`'s `ledger_phys_footprint_peak`, what iOS's memory limit counts).

use rand::{RngCore as _, SeedableRng as _, rngs::StdRng};
use std::ffi::{CString, c_char};
use std::time::Instant;

use quotient::circuit::{membership, membership_inputs};
use quotient::opening::Commitment;
use quotient::statement::{DEPTH, Secret};
use quotient::v5z::circuit::HalfCircuit;
use quotient::v5z::index::Index;
use quotient::v5z::prover::prove_with_seed;
use quotient::v5z::verifier::{open, verify, verify_openings};

const GIB: f64 = (1u64 << 30) as f64;

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

fn hex8(bytes: &[u8]) -> String {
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

/// The process's physical footprint and its peak, in bytes (`task_info(TASK_VM_INFO)`), on Apple targets.
#[cfg(target_vendor = "apple")]
fn footprint() -> Option<(u64, u64)> {
    // `struct task_vm_info` (`<mach/task_info.h>`, `#pragma pack(4)`) to revision 3's first field, then room for the
    // later revisions' fields: the kernel fills a revision's fields only if the count asked for holds them all, and
    // warns past its `TASK_VM_INFO_COUNT` (93 words in the iOS 18.5 SDK; this struct is 92).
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
    let mut count = (std::mem::size_of::<TaskVmInfo>() / 4) as u32;
    // SAFETY: `info` holds `count` 32-bit words; the kernel writes at most that many and lowers `count` to what it
    // wrote.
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
fn footprint() -> Option<(u64, u64)> {
    None
}

fn memory() -> String {
    let mut s = format!("max RSS {:.2} GiB", max_rss() as f64 / GIB);
    if let Some((now, peak)) = footprint() {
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

/// The machine's name (`hw.machine`, e.g. `iPhone14,5`), on Apple targets.
fn machine() -> String {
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
    let circuit = membership();
    let half = HalfCircuit::of(&circuit);
    let index = Index::new(&half);
    let commitment = Commitment::of(index.commit());
    log(&format!(
        "v5z, 2^{} rows ({} padding), threads {threads}: index {:.2} s; {}",
        half.log_rows,
        half.padding_rows().len(),
        start.elapsed().as_secs_f64(),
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
        let cells = circuit.cells(&membership_inputs(&secret));
        cells_t.push(start.elapsed().as_secs_f64());
        let start = Instant::now();
        let proved = prove_with_seed(&half, &index, &commitment, &statement, &cells, &seed);
        reduce_t.push(start.elapsed().as_secs_f64());
        log(&format!(
            "proof {}/{repeat}: reduction {:.3} s; {}",
            i + 1,
            reduce_t[i],
            memory()
        ));
        let start = Instant::now();
        let openings = open(proved.tables, &proved.claims, &index);
        open_t.push(start.elapsed().as_secs_f64());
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
            "proof {}/{repeat}: prover {:.3} s (reduction {:.3} s, openings {:.3} s; cells {:.3} s apart), verifier \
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
        "median of {repeat}: prover {:.3} s (reduction {r:.3} s, openings {o:.3} s; the cells {:.3} s apart), verifier \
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
    let mut emit = |line: &str| {
        if let (Some(f), Ok(c)) = (log, CString::new(line)) {
            f(c.as_ptr());
        }
    };
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(repeat.max(1) as usize, &mut emit)));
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

/// Frees a string [`lpq_membership_bench`] returned.
///
/// # Safety
/// `s` is null or a pointer `lpq_membership_bench` returned, not freed before.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lpq_free_string(s: *mut c_char) {
    if !s.is_null() {
        // SAFETY: the caller's contract: a `CString::into_raw` of ours.
        drop(unsafe { CString::from_raw(s) });
    }
}
