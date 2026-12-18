// From leanVM (https://github.com/leanEthereum/leanVM), commit acec140949f5091c351501073caaa62d213a7ba6, file
// crates/stable_prover/primitives/src/transcript.rs, on this crate's field and pool (leanVM c445e3d5's): leanPCS's
// prover transcript, leanVM `acec1409`'s `fiat_shamir_prover` (a git dependency), which replaces the vendored
// c445e3d5 `fiat_shamir`. [Added here.]
// MIT OR Apache-2.0 (see LICENSE-MIT, LICENSE-APACHE and AGENTS.md at the repository root).
//! The shared prover transcript ([`fiat_shamir_prover`]) on this crate's field, its long grinds on the pool.

use crate::field::F192;

impl fiat_shamir_prover::Scalar for F192 {
    fn to_limbs(self) -> [u64; 3] {
        [self.c0, self.c1, self.c2]
    }

    fn from_limbs([c0, c1, c2]: [u64; 3]) -> Self {
        F192::new(c0, c1, c2)
    }
}

/// A grind's search on the pool ([`parallel::find_first`]).
pub struct Pool;

impl fiat_shamir_prover::Search for Pool {
    fn find_first(n: usize, f: &(dyn Fn(usize) -> bool + Sync)) -> Option<usize> {
        parallel::find_first(n, f)
    }
}

/// leanPCS's prover transcript: the duplex sponge, its grinds and the proof's bytes (scalars from the front, Merkle
/// openings from the back), as `lean_pcs_verifier` reads them.
pub type ProverState = fiat_shamir_prover::ProverState<F192, Pool>;
