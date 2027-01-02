// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
// The witness of leanVM's aggregation guest on a leaf of signatures.
use aggregation::{FIXTURE, OutputClaims, aggregate, signers_cache::get_signers, unified_guest};
use dispatch::TieredProver;
use isa::Program;
use leanvm_verifier::E;

pub type Witness = Vec<(String, Vec<Vec<E>>)>;

pub fn leaf(signers: std::ops::Range<usize>) -> (&'static Program, Witness, [E; 2]) {
    TieredProver::init();
    let signatures = get_signers(signers.end).drain(signers).collect();
    aggregate(&[], signatures, vec![], vec![], None, OutputClaims::All, 1).expect("the leaf proves");
    let (witness, input) = FIXTURE.lock().unwrap().take().expect("the leaf's witness");
    (unified_guest(), witness, input)
}
