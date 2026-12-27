// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Review of the prototype p3 (`pi2::one_setup`): what the line reduction's soundness rests on, checked on the real
//! setup at 8 signatures (`LEANVM_TRACE=/data/par-trace/xmss8`, `PI2_ROWS=32` or D8t):
//!
//! - `G`'s first block, committed alone at `F`'s variables, has `F`'s root and out-of-domain answer (π1's third claim's,
//!   the root π1's IV binds); its second block, alone, π2's setup's; every other word of `G` is zero;
//! - `F`'s call (the circuit's one encoded call) names `F`'s root and out-of-domain answer as constants (the words
//!   `one_setup::f_claim` skips);
//! - `G`'s claim: its padding coordinates are zero only where both ends are, its block coordinate is not a constant,
//!   and its point is the line through `F`'s and the setup's claims' points at one `s` (recovered from the block
//!   coordinate).
//!
//! `LEANVM_TRACE=/data/par-trace/xmss8 PI2_ROWS=32 cargo test --release -p leanvm_rec --test one_setup_review --
//! --ignored --nocapture`

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use leanvm_rec::circuit::compile::log_width_from_env;
use leanvm_rec::circuit::spec::{CallWord, root_tail};
use leanvm_rec::pipeline::{Options, Pipeline};
use leanvm_statement::evm::machine::element_word;
use pcs_claim::lean_pcs::PcsClaim;
use primitives::field::{F64, F192};

#[test]
#[ignore]
fn one_setup_g_is_f_and_sigma() {
    let Some(dir) = std::env::var_os("LEANVM_TRACE") else {
        println!("LEANVM_TRACE is not set: nothing to check");
        return;
    };
    vectors::deep(move || {
        pcs_claim::threads_from_env();
        parallel::init();
        let options = Options {
            log_width: log_width_from_env(),
            fast: false,
            files: false,
            cut: None,
            one_setup: true,
        };
        let pipeline = Pipeline::new(std::path::Path::new(&dir), options).expect("a trace");
        let g = pipeline.g.as_ref().expect("G");
        let vector = vectors::committed("keccak8_rec4");
        assert!(
            vector.shape == pipeline.shape && vector.public == pipeline.public,
            "the trace of keccak8_rec4"
        );
        let vf = PcsClaim::decode(&vector.claims[2]).expect("F's claim");
        let f_vars = vf.n as usize;
        let n = g.vars();
        let words = g.words(pipeline.quotient_setup());
        assert_eq!(words.len(), 1 << n, "G's words, whole");
        let block = 1usize << (n - 1);
        let sv = pipeline.quotient_setup().words().len();
        assert!(f_vars < n && sv <= block, "both fit a block");

        // The first block alone: F's commitment.
        let f_alone = pcs_claim::lean_pcs::commit_leading(words[..1 << f_vars].to_vec(), f_vars, false);
        assert_eq!(f_alone.root, vf.root, "G's first block is what F's root commits");
        assert_eq!(f_alone.ood, vf.ood, "and its out-of-domain answer");
        assert!(
            words[1 << f_vars..block].iter().all(|&w| w == F64::ZERO),
            "F's block zero past F's stack"
        );
        // The second: the setup's.
        assert_eq!(
            &words[block..block + sv],
            pipeline.quotient_setup().words(),
            "G's second block is σ's"
        );
        assert!(words[block + sv..].iter().all(|&w| w == F64::ZERO), "zero past σ's");
        let s_alone =
            pcs_claim::lean_pcs::commit_leading(words[block..block + sv].to_vec(), sv.trailing_zeros() as usize, false);
        // π2's setup made alone (as 2.a and 2.b commit it): its words are G's second block, its root that block's.
        let sigma_alone = leanvm_rec::pi2::prover::Setup::with_memory(&pipeline.circuit, pipeline.quotient_setup().memory);
        assert_eq!(sigma_alone.words(), pipeline.quotient_setup().words(), "σ's words");
        assert_eq!(
            s_alone.root,
            sigma_alone.root(),
            "G's second block is what the setup's root commits"
        );
        println!("G (2^{n}): F's block commits to F's root, σ's to the setup's, zeros elsewhere");

        // F's call: F's root and out-of-domain answer as constants.
        let inst = pipeline.one_setup_instance().expect("one setup");
        let call = inst.f_call;
        assert_eq!(call.len(), 4 + f_vars, "F's call: root (2), ood, F's point, value");
        assert_eq!(call[0], CallWord::Const(vf.root[..32].try_into().unwrap()), "F's root");
        assert_eq!(call[1], CallWord::Const(root_tail(&vf.root)), "F's root's tail");
        assert_eq!(
            call[2],
            CallWord::Const(element_word(vf.ood.into())),
            "F's out-of-domain answer"
        );
        let pairs = call[3..call.len() - 1]
            .iter()
            .filter(|w| matches!(w, CallWord::Pair { .. }))
            .count();
        let elements = call[3..].iter().filter(|w| matches!(w, CallWord::Element(_))).count();
        println!("F's call: {pairs} pair coordinates, {elements} elements (the value and the plain challenges)");
        assert!(
            matches!(call[call.len() - 1], CallWord::Element(_)),
            "F's value is a port"
        );

        // G's claim on the honest proof: the line through F's and the setup's points.
        let pass = pipeline.prove(false, &|_| {});
        let one = pass.one.as_ref().expect("the line");
        let f = leanvm_rec::pi2::one_setup::f_claim(inst.spec, inst.f_call, &one.reduced);
        let (gp, _) = &one.g;
        let s = F192::from(gp[n - 1]);
        let pf: Vec<F192> = f.0.iter().map(|&x| x.into()).collect();
        let ps: Vec<F192> = one.reduced.setup.0.iter().map(|&x| x.into()).collect();
        for j in 0..n - 1 {
            let a = pf.get(j).copied().unwrap_or(F192::ZERO);
            let b = ps.get(j).copied().unwrap_or(F192::ZERO);
            assert_eq!(F192::from(gp[j]), a + s * (a + b), "coordinate {j} on the line at s");
        }
        assert_ne!(s, F192::ZERO);
        assert_ne!(s, F192::ONE);
        println!("G's claim is the line's point at s, its block coordinate s");
    });
}
