// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The inner verifier's graph on real proofs, and its counts (SPEC-REC.md §1).
//!
//! - `the_graph_is_the_verifier_on_real_proofs`: the recorded graph, evaluated on each committed real proof
//!   (`crates/leanvm/univariate/tests/vectors/`), writes exactly the claims the contract wrote, and its
//!   checks hold: the evaluator is the witness generator's core.
//! - `count_report` (ignored): the graph's counts at the reference shape, for the Keccak VM's two variants.
//!
//! `cargo test --release -p leanvm_rec --test counts -- --include-ignored --nocapture`

#[path = "counts/count.rs"]
mod count;
#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use count::{Counts, count, shared};
use leanvm_rec::eval::{call_inputs, checks, evaluate};
use leanvm_rec::{REFERENCE, permutations};
use leanvm_statement::evm::record::Node;
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_statement::transcript::keccak_seed;
use leanvm_univariate::contract::{NAME, Recorded, record_verifier};
use leanvm_univariate::{KECCAK_MAIN, KECCAK_REC3, KECCAK_REC4, KECCAK_REC5, Shape, Variant};

#[test]
fn the_graph_is_the_verifier_on_real_proofs() {
    vectors::deep(|| {
        for name in [
            "keccak",
            "keccak128_rec3",
            "keccak_rec3",
            "keccak128_rec4",
            "keccak_rec4",
        ] {
            let v = vectors::committed(name);
            let variant = vectors::variant_of(&v.config);
            let roots = vectors::setup_roots(&v);
            let recorded = leanvm_univariate::contract::record_verifier_with(&v.shape, variant, &roots);
            let stream = &v.calldata[vectors::PI1_STREAM_AT..];
            assert_eq!(stream.len(), recorded.stream_len);
            let seed = keccak_seed(&NAME, &recorded.iv(&PROGRAM_IV), &v.public);
            let values = evaluate(&recorded.graph, seed, &v.public, stream);
            let inputs = call_inputs(&recorded, &values, stream);
            assert_eq!(
                inputs, v.claims,
                "{name}: the evaluated graph writes the recorded claims"
            );
            let (zero, nonzero) = checks(&recorded.graph, &values);
            assert!(
                zero.iter().all(|x| *x == Default::default()),
                "{name}: every zero check holds"
            );
            assert!(
                nonzero.iter().all(|x| *x != Default::default()),
                "{name}: every nonzero check holds"
            );
            // A flipped byte of the stream changes some call's input or breaks a check.
            let mut mutated = stream.to_vec();
            mutated[stream.len() / 2] ^= 1;
            let values = evaluate(&recorded.graph, seed, &v.public, &mutated);
            let (zero, _) = checks(&recorded.graph, &values);
            let broken =
                call_inputs(&recorded, &values, &mutated) != v.claims || zero.iter().any(|x| *x != Default::default());
            assert!(broken, "{name}: a mutated stream is caught");
            println!(
                "{name}: {} nodes evaluated, {} calls equal to the vector's, {} zero and {} nonzero checks hold",
                values.len(),
                inputs.len(),
                recorded.graph.zero.len(),
                recorded.graph.nonzero.len()
            );
        }
    });
}

struct Config {
    name: String,
    variant: Variant,
}

fn configs() -> Vec<Config> {
    vec![
        Config {
            name: "Keccak VM main line (KECCAK_MAIN)".into(),
            variant: KECCAK_MAIN,
        },
        Config {
            name: "Keccak VM π1-rec3 (KECCAK_REC3)".into(),
            variant: KECCAK_REC3,
        },
        Config {
            name: "Keccak VM π1-rec4 (KECCAK_REC4)".into(),
            variant: KECCAK_REC4,
        },
        Config {
            name: "Keccak VM π1-rec5 (KECCAK_REC5)".into(),
            variant: KECCAK_REC5,
        },
    ]
}

/// The shape of leanVM's trace of 8 leanXMSS signatures (13,314 cycles; `docs/night/shape8.md`).
const SHAPE8: Shape = Shape {
    log_memory: 16,
    log_bytecode: 18,
    table_rows: [2630, 3289, 2066, 3112, 1095, 1122],
};

/// π1-rec5 (`docs/night/pi1fs.md`) against π1-rec4 at 128 and 8 signatures: the same stream bytes, every one hashed
/// but the batch's three end values, the same challenges, fewer Keccak-f; the values at `t` carried in Flock's calls.
#[test]
fn rec5_carries_the_values_at_t() {
    vectors::deep(|| {
        // (shape, π1-rec4's Keccak-f, π1-rec5's).
        for (name, shape, perms) in [
            ("128 signatures", REFERENCE, (107, 92)),
            ("8 signatures", SHAPE8, (99, 85)),
        ] {
            let rec4 = count(&record_verifier(&shape, KECCAK_REC4));
            let rec5 = count(&record_verifier(&shape, KECCAK_REC5));
            println!(
                "{name}: stream {} B; Keccak-256 calls {} → {}; Keccak-f {} → {}; values at t {}",
                rec4.stream_bytes,
                rec4.hash_lengths.len(),
                rec5.hash_lengths.len(),
                rec4.permutations,
                rec5.permutations,
                leanvm_univariate::verifier::values_at_t()
            );
            assert_eq!(rec5.stream_bytes, rec4.stream_bytes, "{name}: the same stream");
            assert_eq!(
                rec5.hashed_stream_bytes, rec4.hashed_stream_bytes,
                "{name}: every byte hashed as before"
            );
            assert_eq!(rec5.challenges, rec4.challenges, "{name}: the same challenges");
            assert_eq!(rec5.claims.len(), rec4.claims.len(), "{name}: the same claims");
            assert_eq!((rec4.permutations, rec5.permutations), perms, "{name}: Keccak-f");
        }
    });
}

fn print_counts(name: &str, recorded: &Recorded, c: &Counts) {
    let graph = &recorded.graph;
    println!("\n### {name}");
    println!(
        "nodes {} (live {}), constants {}, statement words {}",
        c.nodes, c.live, c.consts, c.statement
    );
    println!(
        "stream {} B (hashed {} B); live reads: {} scalars, {} root halves, {} integers; {} live reads never hashed",
        c.stream_bytes, c.hashed_stream_bytes, c.scalars, c.halves, c.integers, c.unhashed_live_reads
    );
    let by: Vec<String> = c
        .hashes_by_permutations()
        .iter()
        .map(|(p, n)| format!("{n} of {p} perm"))
        .collect();
    let bytes: usize = c.hash_lengths.iter().sum();
    println!(
        "Keccak-256 calls {} ({} B hashed, longest {} B): {} Keccak-f permutations [{}]; challenges {}",
        c.hash_lengths.len(),
        bytes,
        c.hash_lengths.iter().max().unwrap_or(&0),
        c.permutations,
        by.join(", "),
        c.challenges
    );
    let o = &c.ops;
    println!(
        "graph ops: products {} (x*y {}, squares {}), linear {} (adds {}, +const {}, *const {})",
        o.products(),
        o.muls,
        o.squares,
        o.linear(),
        o.adds,
        o.add_const,
        o.mul_const
    );
    let k = &c.kernel_ops;
    println!(
        "ring kernels {}: products {} (x*y {}, squares {}), linear {} (adds {}, +const {}, *const {})",
        c.kernels,
        k.products(),
        k.muls,
        k.squares,
        k.linear(),
        k.adds,
        k.add_const,
        k.mul_const
    );
    let t = &c.total_ops;
    println!(
        "TOTAL E ops (kernels expanded): products {} (x*y {}, squares {}), linear {} (adds {}, +const {}, *const {})",
        t.products(),
        t.muls,
        t.squares,
        t.linear(),
        t.adds,
        t.add_const,
        t.mul_const
    );
    println!(
        "bit fields {}, zero checks {}, nonzero checks {}",
        c.bits, c.zero_checks, c.nonzero_checks
    );
    println!(
        "claims {}: distinct points {}, coordinates {} in all, {} distinct non-constant",
        c.claims.len(),
        c.distinct_points(),
        c.coordinates(),
        c.distinct_coordinates(graph)
    );
    for claim in &c.claims {
        let consts = claim
            .point
            .iter()
            .filter(|&&id| matches!(graph.nodes[id as usize], Node::Const(_)))
            .count();
        let (prefix, anywhere) = shared(&c.claims[0].point, &claim.point);
        println!(
            "  {}: {} coordinates ({} constant), shares a prefix of {} with {}'s point ({} of its coordinates anywhere in it)",
            claim.name,
            claim.point.len(),
            consts,
            prefix,
            c.claims[0].name,
            anywhere
        );
    }
    if c.claims.len() > 3 {
        let (prefix, anywhere) = shared(&c.claims[3].point, &c.claims[0].point);
        println!(
            "  {}'s point in {}'s: prefix {}, anywhere {}",
            c.claims[0].name, c.claims[3].name, prefix, anywhere
        );
    }
    // The packings pi2 needs: every live read and every challenge between bytes and E.
    let pack_bits = 192 * c.scalars + 128 * c.halves + 32 * c.integers + 192 * c.challenges;
    println!(
        "packings: {} reads + {} challenges = {} E cells from {} bits; {} stream bits + {} state bits absorbed",
        c.scalars + c.halves + c.integers,
        c.challenges,
        c.scalars + c.halves + c.integers + c.challenges,
        pack_bits,
        8 * c.hashed_stream_bytes,
        256 * (c.hash_lengths.len() - 1)
    );
}

#[test]
#[ignore]
fn count_report() {
    vectors::deep(|| {
        println!("## pi1's verifier graph at the reference shape (128 signatures), point claims");
        println!("Keccak-256 of the seed: {} perm (80 B)", permutations(80));
        for config in configs() {
            let recorded = record_verifier(&REFERENCE, config.variant);
            let counts = count(&recorded);
            print_counts(&config.name, &recorded, &counts);
        }
    });
}

/// The transcript's shape: the challenges' hashes in order, run-length encoded by the stream bytes each absorbs
/// (besides the 32-byte state), and the stream's bytes by the phase that reads them.
#[test]
#[ignore]
fn transcript_shape() {
    vectors::deep(|| {
        for config in configs() {
            let recorded = record_verifier(&REFERENCE, config.variant);
            let graph = &recorded.graph;
            println!("\n### {}: the challenges in order", config.name);
            let mut runs: Vec<(u32, usize)> = Vec::new();
            for node in &graph.nodes {
                if let Node::Hash(_, from, to) = *node {
                    match runs.last_mut() {
                        Some((bytes, n)) if *bytes == to - from => *n += 1,
                        _ => runs.push((to - from, 1)),
                    }
                }
            }
            let line: Vec<String> = runs.iter().map(|(b, n)| format!("{n}x{b}B")).collect();
            println!("  {}", line.join(" "));
            for (phase, bytes) in &recorded.reads {
                println!("  read {bytes:>5} B  [{phase}]");
            }
        }
    });
}
