//! The in-place encode at the prover's row width (64 lanes), timed: a quick check of the NTT kernels.
//!
//! `NTT_LOG_ROWS` (default 18) message rows of 64 words, `NTT_LOG_INV_RATE` (default 1), `NTT_REPEAT` (default 5);
//! threads from `LEANVM_NUM_THREADS`. Prints the best time and a digest of the codeword.

use std::time::Instant;

use pcs::ntt::AdditiveNttF64;
use primitives::field::F64;

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

fn env(name: &str, default: usize) -> usize {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn main() {
    let (log_rows, log_inv_rate, repeat) = (
        env("NTT_LOG_ROWS", 18),
        env("NTT_LOG_INV_RATE", 1),
        env("NTT_REPEAT", 5),
    );
    let lanes = env("NTT_LANES", 64);
    let ntt = AdditiveNttF64::standard(log_rows + log_inv_rate);
    let msg_len = lanes << log_rows;
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    let msg: Vec<F64> = (0..msg_len)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            F64(x)
        })
        .collect();
    let mut data = vec![F64::ZERO; msg_len << log_inv_rate];
    let mut best = f64::MAX;
    for _ in 0..repeat {
        data[..msg_len].copy_from_slice(&msg);
        let t = Instant::now();
        ntt.encode_interleaved_in_place(&mut data, lanes, log_inv_rate);
        best = best.min(t.elapsed().as_secs_f64());
    }
    let digest = data.iter().enumerate().fold(0u64, |h, (i, w)| {
        (h ^ w.0.rotate_left(i as u32 % 64)).wrapping_mul(0x100_0000_01b3)
    });
    println!(
        "encode 2^{log_rows} x {lanes} rate 1/{}: best {:.2} ms, {:.0} Mword/s, digest {digest:016x}",
        1 << log_inv_rate,
        best * 1e3,
        data.len() as f64 / best / 1e6
    );
}
