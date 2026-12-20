// Part of this repository. The harness (`bench`, the allocator, tracing) is leanVM's
// (https://github.com/leanEthereum/leanVM, commit c445e3d5), MIT OR Apache-2.0; see AGENTS.md.
//! One v5z membership proof (`docs/membership/V5Z.md`) at the real size, timed: the prover (reduction and openings)
//! and the verifier (reduction and openings), with the tables' sizes and the prover's peak memory.
//!
//! `LEANVM_NUM_THREADS=4 taskset -c 4-7 cargo run --release -p quotient --example v5z_bench`; `REPEAT=5` for the
//! medians of five proofs; `BENCH_TRACING=1` for the span tree.

use rand::{RngCore as _, SeedableRng as _, rngs::StdRng};
use std::time::Instant;

use quotient::circuit::{membership, membership_inputs};
use quotient::opening::Commitment;
use quotient::statement::{DEPTH, Secret};
use quotient::v5z::circuit::HalfCircuit;
use quotient::v5z::index::Index;
use quotient::v5z::prover::prove_with_seed;
use quotient::v5z::verifier::{open, verify, verify_openings};

#[global_allocator]
static ALLOCATOR: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

fn main() {
    quotient::v5z::prover::set_memory_defaults();
    let threads = pcs_claim::threads_from_env();
    bench_harness::init_tracing_from_env();
    let repeat: usize = std::env::var("REPEAT").ok().and_then(|r| r.parse().ok()).unwrap_or(1);
    let mut rng = StdRng::seed_from_u64(0x5EC);
    let start = Instant::now();
    let circuit = membership();
    let half = HalfCircuit::of(&circuit);
    let index = Index::new(&half);
    let commitment = Commitment::of(index.commit());
    println!(
        "v5z, 2^{} rows ({} padding), threads {threads}: index {:.2} s",
        half.log_rows,
        half.padding_rows().len(),
        start.elapsed().as_secs_f64()
    );
    let peak = || bench_harness::peak_rss_bytes() as f64 / f64::powi(1024.0, 3);
    let peak_index = peak();

    let (mut cells_t, mut reduce_t, mut open_t, mut verify_t, mut check_t) = (vec![], vec![], vec![], vec![], vec![]);
    for _ in 0..repeat {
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
        let start = Instant::now();
        let openings = open(proved.tables, &proved.claims, &index);
        open_t.push(start.elapsed().as_secs_f64());
        let start = Instant::now();
        let (commitments, claims) = verify(&commitment, &statement, &proved.proof, half.log_rows).expect("a proof");
        verify_t.push(start.elapsed().as_secs_f64());
        let start = Instant::now();
        verify_openings(half.log_rows, &commitment, &commitments, &claims, &openings).expect("the openings verify");
        check_t.push(start.elapsed().as_secs_f64());
        let sizes: Vec<usize> = [&proved.claims.witness, &proved.claims.wiring, &proved.claims.copy]
            .iter()
            .map(|c| c.point.len())
            .collect();
        // The proof's digest: the same seed gives the same proof, whatever the prover's speedups.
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
        println!("  openings digest {}", full[..8].iter().map(|b| format!("{b:02x}")).collect::<String>());
        println!(
            "  proof digest {}",
            digest[..8].iter().map(|b| format!("{b:02x}")).collect::<String>()
        );
        println!(
            "  proof: cells {:.3} s, reduction {:.3} s, openings {:.3} s; verifier {:.2} ms + openings {:.1} ms; \
             tables 2^{:?}",
            cells_t.last().unwrap(),
            reduce_t.last().unwrap(),
            open_t.last().unwrap(),
            1e3 * verify_t.last().unwrap(),
            1e3 * check_t.last().unwrap(),
            sizes
        );
    }
    let (r, o) = (median(reduce_t), median(open_t));
    println!(
        "median of {repeat}: prover {:.3} s (reduction {r:.3} s, openings {o:.3} s; the cells {:.3} s apart), verifier \
         {:.2} ms + openings {:.1} ms; peak memory {:.1} GiB (index {:.1} GiB)",
        r + o,
        median(cells_t),
        1e3 * median(verify_t),
        1e3 * median(check_t),
        peak(),
        peak_index
    );
}
