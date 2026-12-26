//! The benchmarks' and tests' harness: the process's peak resident memory, and the trace tree `--tracing` prints.
//! Nothing the prover or verifier links.

mod trace;
pub use trace::{TraceSuppressed, init_tracing, init_tracing_from_env, suppress_tracing};

/// Peak resident set size of this process, in bytes.
///
/// Worth reporting next to any timing here: an allocator that keeps freed pages trades resident
/// memory for the page faults it removes, so a throughput number is only half the
/// picture. Read after a warmup pass, this is the steady-state footprint.
#[must_use]
pub fn peak_rss_bytes() -> u64 {
    // SAFETY: `getrusage` only writes into the `rusage` we hand it, which is
    // zeroed and correctly sized.
    let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
    unsafe { libc::getrusage(libc::RUSAGE_SELF, &raw mut usage) };
    let max = usage.ru_maxrss as u64;
    // `ru_maxrss` is bytes on macOS and iOS and KiB on Linux.
    if cfg!(target_vendor = "apple") { max } else { max * 1024 }
}
