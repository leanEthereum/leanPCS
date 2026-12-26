// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The provers' thread count from the environment, for the benches, examples and timing tests.

/// If `LEANVM_NUM_THREADS` is set (a count, `0` the default), fix leanVM's pool (`parallel`) at that many workers, the
/// dispatcher included; returns the pool's count. leanVM's pool sizes itself from the allowed physical cores and does
/// not read the variable: call this before anything runs on the pool (`parallel::set_num_threads` panics once it
/// runs with another count).
pub fn threads_from_env() -> usize {
    if let Some(n) = std::env::var("LEANVM_NUM_THREADS").ok().filter(|v| !v.is_empty()) {
        let n: usize = n.parse().expect("LEANVM_NUM_THREADS: a count of threads");
        parallel::set_num_threads(n);
    }
    parallel::num_threads()
}
