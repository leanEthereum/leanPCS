// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! One ML-DSA-87 verification proof (`docs/mldsa.md`): the circuit for OpenSSL's key (`2^23` rows), the plain variant
//! of membership's prover on it (v5p, no zero knowledge), its three openings, and the verifier; timed stage by stage,
//! with the sizes and the peak memory. `bench.sh` reads its lines `prover total` and `peak memory`.
//!
//! `cargo bench -p mldsa_circuit --bench mldsa` (`REPEAT`, default 3: the proof's passes, alternating OpenSSL's two
//! signatures, the median reported; `LEANVM_NUM_THREADS` the threads; `TRACING=1` the span tree).

use std::time::Instant;

use evm::v5z::TRANSCRIPT_LEN;
use mldsa_circuit::circuit::{build, setup, statement, witness_cells};
use mldsa_circuit::vectors::openssl;
use quotient::statement::{RESOLVED_CLAIM_BYTES, TEST_PIOP, key_of};
use quotient::v5z::Variant;
use quotient::v5z::prover::prove_plain;
use quotient::v5z::verifier::{open_plain, verify_openings_with, verify_with};

#[global_allocator]
static ALLOCATOR: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;

fn main() {
    let threads = pcs_claim::threads_from_env();
    bench_harness::init_tracing_from_env();
    println!("{:<34}: {threads}", "threads");
    quotient::v5z::prover::set_memory_defaults();
    let repeat: usize = std::env::var("REPEAT").ok().and_then(|r| r.parse().ok()).unwrap_or(3);
    let peak = || bench_harness::peak_rss_bytes() as f64 / f64::powi(1024.0, 3);
    let time = |label: &str, start: Instant| println!("{label:<34}: {:>8.3} s", start.elapsed().as_secs_f64());

    let (key, witnesses) = openssl();
    let start = Instant::now();
    let built = build(&key, &witnesses[0]);
    time("setup: circuit for the key", start);
    let mut circuit = built.circuit;
    println!(
        "{:<34}: {} of {} ({:.1}%)",
        "rows used",
        circuit.used_rows,
        1usize << circuit.log_rows,
        100.0 * circuit.used_rows as f64 / (1usize << circuit.log_rows) as f64
    );
    for (name, rows) in &built.sections {
        println!("  {name:<32}: {rows:>9}");
    }
    drop(built.cells);
    let start = Instant::now();
    let (half, index, commitment) = setup(&mut circuit);
    time("setup: index (wiring, committed)", start);
    println!("{:<34}: {:.2} GiB", "peak memory (setup)", peak());
    let st = statement(&witnesses[0].mu, key_of(TEST_PIOP));

    let mut totals = Vec::new();
    let mut last = None;
    for pass in 0..repeat {
        let t0 = Instant::now();
        let cells = witness_cells(&circuit, &key, &witnesses[pass % 2]);
        let t1 = Instant::now();
        let proved = prove_plain(&half, &index, &commitment, &st, cells);
        let t2 = Instant::now();
        let openings = open_plain(proved.tables, &proved.claims, &index);
        let t3 = Instant::now();
        let (a, b, c) = (
            (t1 - t0).as_secs_f64(),
            (t2 - t1).as_secs_f64(),
            (t3 - t2).as_secs_f64(),
        );
        println!(
            "pass {pass}: witness {a:.3} s, reduction (commit W, T) {b:.3} s, openings {c:.3} s: total {:.3} s",
            a + b + c
        );
        totals.push(a + b + c);
        last = Some((proved.proof, proved.commitments, openings));
    }
    totals.sort_by(f64::total_cmp);
    println!("{:<34}: {:>8.3} s", "prover total (median)", totals[totals.len() / 2]);

    let (proof, proved_commitments, openings) = last.expect("a pass");
    let start = Instant::now();
    let (plain, rows) = (Variant::Plain, half.log_rows);
    let (commitments, claims) = verify_with(plain, &commitment, &st, &proof, rows).expect("accepts");
    assert_eq!(commitments, proved_commitments);
    verify_openings_with(plain, rows, &commitment, &commitments, &claims, &openings).expect("openings hold");
    time("verify (reduction and openings)", start);
    println!(
        "{:<34}: {} bytes (claim {RESOLVED_CLAIM_BYTES}, statement 40, transcript {TRANSCRIPT_LEN})",
        "proof frame",
        RESOLVED_CLAIM_BYTES + 40 + TRANSCRIPT_LEN
    );
    for (name, p) in ["witness (on W)", "wiring (index)", "copy (on T)"]
        .iter()
        .zip(&openings.0)
    {
        println!("{:<34}: {:.1} KiB", format!("opening: {name}"), p.len() as f64 / 1024.0);
    }
    println!("{:<34}: {:.2} GiB", "peak memory", peak());
}
