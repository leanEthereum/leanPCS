// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! π1's recorded verifier on the real proofs (docs/recursion.md): the graph, evaluated on each committed real π1-rec4
//! proof (`crates/leanvm/univariate/tests/vectors/`), writes exactly the vector's claims, and its checks hold (the
//! evaluator is the witness generator's core); a flipped stream byte changes a claim or breaks a check.
//!
//! `cargo test --release -p leanvm_rec --test graph -- --nocapture`

#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use leanvm_rec::eval::{call_inputs, checks, evaluate};
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_statement::transcript::keccak_seed;
use leanvm_univariate::contract::NAME;

#[test]
fn the_graph_is_the_verifier_on_real_proofs() {
    vectors::deep(|| {
        for name in ["keccak8_rec4", "keccak128_rec4", "keccak_rec4"] {
            let v = vectors::committed(name);
            let variant = vectors::variant_of(&v.config);
            let roots = vectors::setup_roots(&v);
            let recorded = leanvm_univariate::contract::record_verifier_with(&v.shape, variant, &roots);
            let stream = &v.calldata[vectors::PI1_STREAM_AT..];
            assert_eq!(stream.len(), recorded.stream_len);
            let seed = keccak_seed(
                &NAME,
                &recorded.iv(&PROGRAM_IV),
                &v.public,
            );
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
