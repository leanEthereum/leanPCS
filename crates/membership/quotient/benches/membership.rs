// Part of this repository. The harness (`bench`, the allocator, tracing) is leanVM's
// (https://github.com/leanEthereum/leanVM, commit c445e3d5), MIT OR Apache-2.0; see AGENTS.md.
//! One v5z membership proof (`docs/membership/V5Z.md`) at the real size, timed stage by stage, with its sizes and
//! the prover's peak memory.
//!
//! `cargo bench -p quotient --bench membership`; `TRACING=1` for the span tree. `bench.sh` reads its line
//! `prover total`. (`examples/v5z_bench.rs` repeats proofs for medians.)

use rand::{RngCore as _, SeedableRng as _, rngs::StdRng};
use std::time::Instant;

use quotient::circuit::{membership, membership_inputs};
use quotient::opening::Commitment;
use quotient::statement::{DEPTH, Secret};
use quotient::v5z::circuit::HalfCircuit;
use quotient::v5z::index::Index;
use quotient::v5z::prover::prove_with_seed;
use quotient::v5z::verifier::{digest, open, verify, verify_openings};

#[global_allocator]
static ALLOCATOR: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;

fn opening_bytes(proof: &[u8]) -> usize {
    proof.len()
}

fn main() {
    let threads = pcs_claim::threads_from_env();
    bench_harness::init_tracing_from_env();
    println!("{:<34}: {threads}", "threads");
    quotient::v5z::prover::set_memory_defaults();
    // Experiment knobs (night `mmem2`): the trees' levels below `MEMB_TRIM` (default 4) not stored, the openings'
    // codewords from `MEMB_LIGERO_MB` MiB on encoded again, the allocator's arena from `PROVER_ARENA` MiB on (default
    // off).
    if let Some(mib) = std::env::var("PROVER_ARENA").ok().map(|v| v.parse::<usize>().expect("PROVER_ARENA: MiB")) {
        prover_alloc::set_arena(mib);
    }
    if let Some(k) = std::env::var("MEMB_TRIM").ok().and_then(|v| v.parse::<usize>().ok()) {
        whir::merkle::set_trim_levels(k);
    }
    if let Some(mb) = std::env::var("MEMB_LIGERO_MB").ok().and_then(|v| v.parse::<usize>().ok()) {
        whir::whir::set_lean_ligero_bytes(mb << 20);
    }
    let mut rng = StdRng::seed_from_u64(0x5EC);
    let time = |label: &str, start: Instant| {
        let secs = start.elapsed().as_secs_f64();
        println!("{label:<34}: {secs:>8.3} s");
        secs
    };

    let start = Instant::now();
    let circuit = membership();
    let half = HalfCircuit::of(&circuit);
    time("circuit (on the half domain)", start);
    println!(
        "{:<34}: {} of {} ({:.1}%), {} padding rows",
        "rows used",
        circuit.used_rows,
        1usize << circuit.log_rows,
        100.0 * circuit.used_rows as f64 / (1usize << circuit.log_rows) as f64,
        half.padding_rows().len()
    );
    // The peak resident set so far: it only grows, so read after each stage it says which one reached it.
    let peak = || bench_harness::peak_rss_bytes() as f64 / f64::powi(1024.0, 3);
    let start = Instant::now();
    let index = Index::new(&half);
    let commitment = Commitment::of(index.commit());
    time("index (wiring table, committed)", start);
    let peak_index = peak();

    let secret = Secret {
        x: std::array::from_fn(|_| rng.next_u64() as u8),
        siblings: std::array::from_fn::<_, DEPTH, _>(|_| std::array::from_fn(|_| rng.next_u64() as u8)),
        directions: rng.next_u64() as u32,
    };
    let statement = secret.statement();
    // The proof's seed, from the test generator so that the proof digest repeats: `prove` draws a fresh one from
    // the operating system. The randomness is derived from it as `prove` derives it, in the timed stage.
    let seed: [u8; 32] = std::array::from_fn(|_| rng.next_u64() as u8);

    let start = Instant::now();
    let cells = circuit.cells(&membership_inputs(&secret));
    let witness_secs = time("witness (cells)", start);
    let start = Instant::now();
    let proved = prove_with_seed(&half, &index, &commitment, &statement, &cells, &seed);
    let reduction_secs = time("reduction (commit W and T)", start);
    let peak_reduction = peak();
    let proof = proved.proof.clone();
    let start = Instant::now();
    // `W` and `T` are opened once each: `open` takes the tables.
    let openings = open(proved.tables, &proved.claims, &index);
    let opening_secs = time("openings (three WHIR)", start);
    let peak_openings = peak();
    println!(
        "{:<34}: {:>8.3} s",
        "prover total (witness .. openings)",
        witness_secs + reduction_secs + opening_secs
    );

    let start = Instant::now();
    let (commitments, claims) = verify(&commitment, &statement, &proof, half.log_rows).expect("accepts");
    time("verify: reduction", start);
    assert_eq!(commitments, proved.commitments);
    let start = Instant::now();
    verify_openings(half.log_rows, &commitment, &commitments, &claims, &openings).expect("openings hold");
    time("verify: openings", start);

    println!(
        "{:<34}: {} bytes (statement 64, two 40-byte roots, {} field elements, the frame's index)",
        "calldata",
        64 + 2 * 40 + 24 * (proof.stream.len() - 4) + 1,
        proof.stream.len() - 4
    );
    let vars = [&claims.witness, &claims.wiring, &claims.copy].map(|claim| claim.point.len());
    for ((name, proof), vars) in ["witness (on W)", "wiring", "copy (on T)"]
        .into_iter()
        .zip(&openings.0)
        .zip(vars)
    {
        println!(
            "{:<34}: {:.1} KiB (2^{vars} words)",
            format!("opening: {name}"),
            opening_bytes(proof) as f64 / 1024.0
        );
    }
    // `examples/v5z_bench.rs`'s digest (the proof's stream alone), then the whole proof's with its openings.
    let stream_digest = primitives::hash::hash(
        &proof
            .stream
            .iter()
            .flat_map(|e| [e.c0, e.c1, e.c2])
            .flat_map(u64::to_le_bytes)
            .collect::<Vec<u8>>(),
    );
    let hex = |bytes: &[u8]| bytes.iter().map(|b| format!("{b:02x}")).collect::<String>();
    println!("{:<34}: {}", "proof digest (stream)", hex(&stream_digest[..8]));
    println!(
        "{:<34}: {}",
        "proof digest (with openings)",
        hex(&digest(&proof, &openings))
    );
    // Pinned: no prover change (nor any knob above) may change a byte of the reference proof.
    assert_eq!(hex(&stream_digest[..8]), "714f0ecc8581b47d", "the reference proof's stream");
    assert_eq!(
        hex(&digest(&proof, &openings)),
        "f3b7ec87d4b54611257957ea8a21450e8039fc13a22d7002d3d4ca1816e79444",
        "the reference proof with its openings"
    );
    println!(
        "{:<34}: {peak_index:.2} / {peak_reduction:.2} / {peak_openings:.2} GiB",
        "peak after index / reduction / open"
    );
    println!("{:<34}: {:.2} GiB", "peak memory", peak());
}
