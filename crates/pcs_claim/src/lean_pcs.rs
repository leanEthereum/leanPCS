// Part of this repository. MIT OR Apache-2.0; see AGENTS.md. leanPCS is leanVM's (https://github.com/leanEthereum/leanVM,
// branch `lean-pcs-zk-for-free`, commit 5544ac75244c0acf9db3e0727788c25a4fc5817f, crates/lean_pcs): its claim's bytes,
// its out-of-domain point, its seed and its tables are `lean_pcs_verifier`'s, taken as a dependency, whose `verify` is
// the reference this module's openings are checked by; the commitment and the opening are this repository's prover
// (`whir`, leanVM `c445e3d5`'s WHIR with its lane tensors and low-memory paths) emitting leanPCS's bytes.
//! leanPCS: the PCS claim of leanVM's 160-bit plain PCS, its commitment and its opening.
//!
//! ```text
//! PCS_claim  = 0x01 || n (1 byte) || commitment || point (24 n bytes) || value (24 bytes)     # 90 + 24 n bytes
//! commitment = root (40 bytes) || ood (24 bytes)
//! ```
//!
//! `root` is the SHAKE256-320 Merkle root of WHIR's commitment to the `2^n` words at rate `1/2` (`64` lanes, a leaf
//! the `64` words of a codeword position); `ood = f(z)`, `z` = [`ood_point`]`(n, root)` (each coordinate the low 24
//! bytes of `keccak256("leanPCS-ood" || 0x01 || n || root || j)`). An opening proves `f(point) = value` and
//! `f(z) = ood` at one random combination: its transcript is seeded by `SHAKE256-320(PCS_claim)`
//! (`lean_pcs_verifier::claim_seed`), whose first challenge `ε` makes the target `value + ε ood` and the weight
//! `eq(point, ·) + ε eq(z, ·)`; then leanVM `5544ac75`'s WHIR with leanPCS's query counts and fold grinds
//! (`lean_pcs_verifier::config`: `287 / 288 / 289` first-level queries at `n = 24 / 26 / 28`), every verifier message
//! at `2^-160`. Elements of `E` are [`crate::element_bytes`]; the variables' order is the crate's.
//!
//! - [`PcsClaim`]: the claim; [`PcsClaim::encode`], [`PcsClaim::decode`]; a frame of PCS claims' payload,
//!   [`list_payload`] (`K320` of a list of claims concatenated, [`encode_list`]; since 2026-12-19 one payload a frame,
//!   `docs/night/listhash.md`), [`PcsClaim::payload`] that of a list of one.
//! - [`commit`], [`commit_in`], [`commit_fresh`], [`commit_words`]: the commitments, SHAKE256-320 trees and
//!   leanPCS's out-of-domain point; the trees' leaf digests released ([`crate::release_leaves`]: half a tree's memory,
//!   the openings hashing the rows they send again).
//! - [`open`], [`open_batch`], [`open_owned`]: the opening's bytes, which `lean_pcs_verifier::verify` reads;
//!   [`verify`], [`verify_claim`]: that verifier.
//!
//! What leanPCS leaves to the caller: its openings are not zero knowledge ([`crate::mask`] makes what is committed hide
//! the witness; `lean_pcs_verifier::zk`'s layout is not used here).

use std::sync::PoisonError;

use whir::merkle::Hash40;
use fiat_shamir_prover::ProverState;
use whir::whir::{
    LaneJob, ProverConfig, recursive_prover_with_lane_tensors_batch, recursive_prover_with_lane_tensors_owned,
};
use primitives::field::{F64, F192};

use crate::{Codeword, FreshWords, LANE_FOLD, eq_tensor, zero_lanes};
pub use lean_pcs_verifier::{DIGEST_BYTES, SECURITY_BITS, VERSION};
use leanvm_verifier::E;

/// A commitment's root: a SHAKE256-320 digest.
pub type Root = Hash40;

/// The variables leanPCS commits and opens: `2^16` to `2^32` words (its tables'). The prover panics outside them,
/// [`verify`] rejects.
pub const MIN_VARIABLES: usize = lean_pcs_verifier::MIN_VARIABLES;
pub const MAX_VARIABLES: usize = lean_pcs_verifier::MAX_VARIABLES;

/// WHIR's rate, `2^-LOG_INV_RATE`: [`VERSION`]'s.
pub const LOG_INV_RATE: usize = 1;

/// The bytes of a claim on `n` variables: `90 + 24 n` (`evm_link::wire::lean_claim_len`).
pub const fn claim_len(n: usize) -> usize {
    evm_link::wire::lean_claim_len(n)
}

/// The bytes of a frame payload ([`k320`]).
pub const PAYLOAD_BYTES: usize = 40;

/// A list of claims as a frame of PCS claims declares it: their encodings concatenated, in order (self-delimiting:
/// each claim's length is `90 + 24 n`).
pub fn encode_list(claims: &[PcsClaim]) -> Vec<u8> {
    claims.iter().flat_map(PcsClaim::encode).collect()
}

/// A list of claims read back ([`encode_list`]'s inverse), or `None` if a claim is not well-formed.
pub fn decode_list(bytes: &[u8]) -> Option<Vec<PcsClaim>> {
    evm_link::wire::split_claims(bytes)?.into_iter().map(PcsClaim::decode).collect()
}

/// A frame of PCS claims' payload: [`k320`] of the list ([`encode_list`]).
pub fn list_payload(claims: &[PcsClaim]) -> [u8; PAYLOAD_BYTES] {
    k320(&encode_list(claims))
}

/// The EIP draft's `pcs_statement` of these claims, in order (`evm_link::wire::pcs_statement`): what a PIOP contract
/// returns and the block proves.
pub fn pcs_statement(claims: &[PcsClaim]) -> [u8; PAYLOAD_BYTES] {
    let encoded: Vec<Vec<u8>> = claims.iter().map(PcsClaim::encode).collect();
    evm_link::wire::pcs_statement(&encoded)
}

/// What the block's recursive STARK checks of a leanPCS proof frame's statement (`evm_link::frame::block_proves`):
/// `statement` is [`pcs_statement`] of these claims, each of whose openings [`verify`] accepts.
pub fn block_proves(statement: &[u8; PAYLOAD_BYTES], opened: &[(PcsClaim, Proof)]) -> bool {
    let encoded: Vec<Vec<u8>> = opened.iter().map(|(claim, _)| claim.encode()).collect();
    evm_link::frame::block_proves(statement, &encoded, |i, bytes| verify(bytes, &opened[i].1))
}

/// A commitment of leanPCS, its trees of SHAKE256-320.
pub type Commitment = crate::Commitment;
/// A commitment of leanPCS with its words.
pub type Committed = crate::Committed;
/// An opening's bytes, as `lean_pcs_verifier::verify` reads them.
pub type Proof = Vec<u8>;

/// `K320(m) = keccak256(m || 0x00) || keccak256(m || 0x01)[0..8]`: a frame payload of the list of claims `m`, 320 bits
/// from the EVM's one hash (`docs/membership/V5Z160.md` §4.3).
pub fn k320(m: &[u8]) -> [u8; PAYLOAD_BYTES] {
    let mut buf = Vec::with_capacity(m.len() + 1);
    buf.extend_from_slice(m);
    buf.push(0);
    let h0 = primitives::hash::hash(&buf);
    *buf.last_mut().expect("the suffix") = 1;
    let h1 = primitives::hash::hash(&buf);
    let mut out = [0u8; PAYLOAD_BYTES];
    out[..32].copy_from_slice(&h0);
    out[32..].copy_from_slice(&h1[..8]);
    out
}

/// A leanPCS claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PcsClaim {
    pub n: u8,
    pub root: Root,
    /// The out-of-domain answer, `f(ood_point(n, root))`.
    pub ood: F192,
    pub point: Vec<F192>,
    pub value: F192,
}

impl PcsClaim {
    /// Its `n` and its point agree: a point of `n` coordinates. [`verify_claim`] and [`first_level_rows`] reject a
    /// claim that is not; the functions that encode it ([`Self::reference`], [`Self::encode`], [`Self::payload`],
    /// [`seed`]) panic on it.
    pub fn is_consistent(&self) -> bool {
        self.point.len() == self.n as usize
    }

    /// The claim as `lean_pcs_verifier` has it. Panics unless [`Self::is_consistent`].
    pub fn reference(&self) -> lean_pcs_verifier::PcsClaim {
        assert!(
            self.is_consistent(),
            "a PcsClaim of n = {} with a point of {} coordinates",
            self.n,
            self.point.len()
        );
        lean_pcs_verifier::PcsClaim {
            commitment: lean_pcs_verifier::Commitment {
                root: lean_pcs_verifier::Digest(self.root),
                ood: E::from(self.ood),
            },
            point: self.point.iter().map(|&x| E::from(x)).collect(),
            value: E::from(self.value),
        }
    }

    /// The claim `lean_pcs_verifier` has.
    pub fn of_reference(claim: &lean_pcs_verifier::PcsClaim) -> Self {
        Self {
            n: claim.n() as u8,
            root: claim.commitment.root.0,
            ood: claim.commitment.ood.into(),
            point: claim.point.iter().map(|&x| x.into()).collect(),
            value: claim.value.into(),
        }
    }

    /// `PCS_claim`: `VERSION || n || root || ood || point_0 || ... || point_{n-1} || value`
    /// (`lean_pcs_verifier::PcsClaim::encode`).
    pub fn encode(&self) -> Vec<u8> {
        self.reference().encode()
    }

    /// The claim `bytes` encode, if they are well-formed: [`VERSION`], `n` in leanPCS's tables, [`claim_len`]`(n)`
    /// bytes (`lean_pcs_verifier::PcsClaim::decode`).
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        lean_pcs_verifier::PcsClaim::decode(bytes).map(|claim| Self::of_reference(&claim))
    }

    /// The claim whose fields a contract holds as these words (`evm_link::LeanClaim`): the root's first 32 bytes, a
    /// word whose top 8 bytes are its last 8, each element's word (its top 64 bits zero, its low 24 bytes
    /// [`crate::element_bytes`]; the answer's top 64 bits may be the root's last 8 bytes instead). Panics on words no
    /// claim has: a point of more than 255 coordinates (`n` is one byte), an element's top 64 bits not zero.
    pub fn of_words(words: &evm_link::LeanClaim<[u8; 32]>) -> Self {
        let n = u8::try_from(words.point.len())
            .unwrap_or_else(|_| panic!("a claim's point of {} coordinates: n is one byte", words.point.len()));
        let element = |w: &[u8; 32]| {
            assert!(w[..8].iter().all(|&b| b == 0), "an element's top 64 bits are zero");
            crate::element_of(w[8..].try_into().expect("24 bytes"))
        };
        let mut root = [0u8; DIGEST_BYTES];
        root[..32].copy_from_slice(&words.root[0]);
        root[32..].copy_from_slice(&words.root[1][..8]);
        let mut ood = words.ood;
        if ood[..8] == root[32..] {
            ood[..8].fill(0);
        }
        Self {
            n,
            root,
            ood: element(&ood),
            point: words.point.iter().map(element).collect(),
            value: element(&words.value),
        }
    }

    /// Its fields as a contract's words ([`Self::of_words`]'s inverse, the root's tail word zero but its top 8 bytes).
    pub fn words(&self, frame: usize) -> evm_link::LeanClaim<[u8; 32]> {
        let element = |x: &F192| evm_link::op::word([x.c0, x.c1, x.c2]);
        let mut tail = [0u8; 32];
        tail[..8].copy_from_slice(&self.root[32..]);
        evm_link::LeanClaim {
            root: [self.root[..32].try_into().expect("32 bytes"), tail],
            ood: element(&self.ood),
            point: self.point.iter().map(element).collect(),
            value: element(&self.value),
            frame,
        }
    }

    /// Its hash, `h40("leanPCS-claim", claim)` (`evm_link::wire::claim_hash`).
    pub fn hash(&self) -> [u8; PAYLOAD_BYTES] {
        evm_link::wire::claim_hash(&self.encode())
    }

    /// The frame payload of a list of it alone, [`k320`] of its bytes.
    pub fn payload(&self) -> [u8; PAYLOAD_BYTES] {
        k320(&self.encode())
    }
}

/// The out-of-domain point of a commitment on `n` variables with root `root` (`lean_pcs_verifier::ood_point`).
pub fn ood_point(n: usize, root: &Root) -> Vec<F192> {
    assert!((1..=crate::MAX_PCS_VARIABLES).contains(&n));
    lean_pcs_verifier::ood_point(n as u8, &lean_pcs_verifier::Digest(*root))
        .into_iter()
        .map(F192::from)
        .collect()
}

/// The opening's seed, its IV then its public input: `SHAKE256-320(PCS_claim)`'s five words, then three zero words
/// (`lean_pcs_verifier::claim_seed`).
pub fn seed(claim: &PcsClaim) -> [[u64; 4]; 2] {
    lean_pcs_verifier::claim_seed(&claim.reference()).map(|digest| digest.words())
}

/// The prover's shape of the opening of `2^n` words: leanPCS's ladder, query counts and fold grinds
/// (`lean_pcs_verifier::config`), a 17-bit grind before each level's queries, one out-of-domain sample at each level
/// after the first.
pub fn config(n: usize) -> ProverConfig {
    let shape = lean_pcs_verifier::config(n, LOG_INV_RATE).unwrap_or_else(|| panic!("leanPCS has no table at n = {n}"));
    let levels = shape.folds.len();
    ProverConfig {
        log_inv_rates: shape.log_inv_rates.clone(),
        level_steps: levels - 1,
        initial_k: shape.folds[0],
        level_ks: shape.folds[1..].to_vec(),
        queries: shape.queries.to_vec(),
        grinding_bits: vec![leanvm_verifier::QUERY_GRINDING_BITS as usize; levels],
        ood_samples: (0..levels).map(|level| usize::from(level > 0)).collect(),
        fold_grinding_bits: shape.fold_grinding_bits.clone(),
    }
}

/// The first-level query count of an opening of `2^n` words: how many rows of the commitment it opens, at most
/// (leanPCS's table: `287 / 288 / 289` at `n = 24 / 26 / 28`).
pub fn first_level_queries(n: usize) -> usize {
    config(n).queries[0]
}

fn check_vars(n: usize) {
    assert!(
        (MIN_VARIABLES..=MAX_VARIABLES).contains(&n),
        "n from {MIN_VARIABLES} to {MAX_VARIABLES}"
    );
}

/// Commit to the `2^n` words whose leading whole lanes (of `2^(n-6)` words) are `words` and the rest zero
/// (`MIN_VARIABLES <= n <= MAX_VARIABLES`), without encoding the zero lanes: the commitment of the leading lanes is the
/// whole stack's (its root and its proofs are those of the `2^n` words; [`open`] sends its rows as the whole stack's).
/// With `keep_codeword`, the codeword (`2^LOG_INV_RATE` words a word of the lanes not all zero) is kept for the
/// openings; the root and the proofs are the same.
pub fn commit_words(words: &[F64], n: usize, keep_codeword: bool) -> Commitment {
    check_vars(n);
    let lane = 1usize << (n - LANE_FOLD);
    assert!(
        !words.is_empty() && words.len().is_multiple_of(lane) && words.len() <= 1 << n,
        "whole leading lanes of the 2^n words"
    );
    // The tree built without its leaf digests, which `release_leaves` drops anyway (`whir::merkle::without_leaves`).
    let zero = zero_lanes(words, lane);
    let mut commitment =
        whir::merkle::without_leaves(|| crate::commit_flagged(words, n, keep_codeword, zero, &mut Vec::new(), 1));
    crate::release_leaves(&mut commitment);
    commitment
}

/// [`commit_words`] without the codeword, each replica encoded in `parts` parts of its tiles (a `parts`-th of a
/// replica's buffer, `parts` first sweeps a replica; `whir::whir::commit_tree_skipping_into_parts`): the same
/// commitment.
pub fn commit_words_in_parts(words: &[F64], n: usize, parts: usize) -> Commitment {
    check_vars(n);
    let lane = 1usize << (n - LANE_FOLD);
    assert!(
        !words.is_empty() && words.len().is_multiple_of(lane) && words.len() <= 1 << n,
        "whole leading lanes of the 2^n words"
    );
    let zero = zero_lanes(words, lane);
    let mut commitment =
        whir::merkle::without_leaves(|| crate::commit_flagged(words, n, false, zero, &mut Vec::new(), parts));
    crate::release_leaves(&mut commitment);
    commitment
}

/// Commit to `f`, given by its `2^n` words (`MIN_VARIABLES <= n <= MAX_VARIABLES`): WHIR's commitment of the `64`
/// lanes of `2^(n-6)` words, and the out-of-domain answer, its trailing all-zero lanes left out of the words kept (the
/// commitment and every opening are the whole table's). The words are moved in: an opening reads them.
/// `keep_codeword` as [`commit_words`]'s.
pub fn commit(words: Vec<F64>, keep_codeword: bool) -> Committed {
    commit_in(words, keep_codeword, &mut Vec::new())
}

/// [`commit`], its encoding buffer in `scratch`'s allocation when that holds it (a buffer the caller is done with,
/// its pages mapped), else in fresh memory; the buffer is left in `scratch` for the caller's next use.
pub fn commit_in(words: Vec<F64>, keep_codeword: bool, scratch: &mut Vec<F64>) -> Committed {
    commit_in_parts(words, keep_codeword, scratch, 1)
}

/// [`commit_in`], without the codeword each replica encoded in `parts` parts of its tiles (as
/// [`commit_fresh_in_parts`]): the same commitment. [Added here.]
pub fn commit_in_parts(words: Vec<F64>, keep_codeword: bool, scratch: &mut Vec<F64>, parts: usize) -> Committed {
    assert!(words.len().is_power_of_two(), "2^n words");
    check_vars(words.len().trailing_zeros() as usize);
    // The tree built without its leaf digests, which `release_leaves` drops anyway (`whir::merkle::without_leaves`).
    let mut committed = whir::merkle::without_leaves(|| crate::commit_trimmed(words, keep_codeword, scratch, parts));
    crate::release_leaves(&mut committed.commitment);
    committed
}

/// [`commit`] of fresh words ([`FreshWords`], `2^n` of them), every lane kept (the zero lanes are not encoded); the
/// encoding buffer as [`commit_in`]'s.
pub fn commit_fresh(words: FreshWords, keep_codeword: bool, scratch: &mut Vec<F64>) -> Committed {
    commit_fresh_in_parts(words, keep_codeword, scratch, 1)
}

/// [`commit_fresh`], without the codeword each replica encoded in `parts` parts of its tiles (its compact lanes
/// whole, the others' a `parts`-th of the buffer: `whir::whir::commit_tree_skipping_into_parts`): the same
/// commitment. [Added here.]
pub fn commit_fresh_in_parts(words: FreshWords, keep_codeword: bool, scratch: &mut Vec<F64>, parts: usize) -> Committed {
    assert!(words.len().is_power_of_two(), "2^n words");
    check_vars(words.len().trailing_zeros() as usize);
    let mut committed =
        whir::merkle::without_leaves(|| crate::commit_fresh_with(words, keep_codeword, scratch, parts));
    crate::release_leaves(&mut committed.commitment);
    committed
}

impl Commitment {
    /// The claim that `f(point) = value` on this commitment.
    pub fn claim(&self, point: Vec<F192>, value: F192) -> PcsClaim {
        assert_eq!(point.len(), self.n);
        PcsClaim {
            n: self.n as u8,
            root: self.root,
            ood: self.ood,
            point,
            value,
        }
    }
}

impl Committed {
    /// The claim at `point` with `f`'s value there.
    pub fn claim_at(&self, point: Vec<F192>) -> PcsClaim {
        let value = crate::evaluate_lanes(self.words(), &point);
        self.commitment.claim(point, value)
    }

    /// [`open_owned`] of `claim`, the commitment's one opening.
    pub fn open_once(self, claim: &PcsClaim) -> Proof {
        let (commitment, words) = self.into_parts();
        open_owned(words, commitment, claim)
    }
}

/// The value of `f` (`2^n` words, the rest of the stack zero past `words`) at `point`, kept for a claim.
pub fn evaluate(words: &[F64], point: &[F192]) -> F192 {
    crate::evaluate_lanes(words, point)
}

/// Prove `claim` on `commitment` of `words` (the leading whole lanes it committed): leanPCS's opening, its bytes.
pub fn open(words: &[F64], commitment: &Commitment, claim: &PcsClaim, codeword: Codeword) -> Proof {
    open_batch(words, commitment, std::slice::from_ref(claim), codeword)
        .pop()
        .expect("one proof")
}

/// A claim's transcript after its first challenge `ε`, its target `value + ε ood` and `ε`.
fn start(claim: &PcsClaim) -> (ProverState, F192, F192) {
    let [iv, public_input] = seed(claim);
    let mut ps = ProverState::new(iv, public_input);
    let epsilon = ps.sample();
    (ps, claim.value + epsilon * claim.ood, epsilon)
}

fn check_claim(commitment: &Commitment, claim: &PcsClaim) {
    assert!(
        claim.n as usize == commitment.n && claim.root == commitment.root && claim.ood == commitment.ood,
        "a claim on this commitment"
    );
    assert!(claim.is_consistent(), "a claim's point of n = {} coordinates", claim.n);
}

/// [`open`] of each of `claims`, all on `commitment` of `words`: each proof is the one [`open`] gives it alone, but
/// the lane rounds of all of them read the words twice in all (`whir::whir::recursive_prover_with_lane_tensors_batch`),
/// and the out-of-domain point's products with the lanes are the commitment's.
pub fn open_batch(words: &[F64], commitment: &Commitment, claims: &[PcsClaim], codeword: Codeword) -> Vec<Proof> {
    let n = commitment.n;
    claims.iter().for_each(|claim| check_claim(commitment, claim));
    let config = config(n);
    let z = ood_point(n, &commitment.root);
    // Each claim's weight `eq(point, ·) + ε eq(z, ·)`: its tensors `2c` (the point) and `2c + 1` (the out-of-domain
    // point at its `ε`, whose products with the lanes are known).
    let mut states = Vec::with_capacity(claims.len());
    let mut weight = Vec::with_capacity(2 * claims.len());
    let mut targets = Vec::with_capacity(claims.len());
    for claim in claims {
        let (ps, target, epsilon) = start(claim);
        weight.push(eq_tensor(&claim.point, F192::ONE));
        weight.push(eq_tensor(&z, epsilon));
        targets.push(target);
        states.push(ps);
    }
    let known: Vec<Option<&[F192]>> = (0..weight.len())
        .map(|c| (c % 2 == 1).then_some(&commitment.ood_lanes[..]))
        .collect();
    let mut jobs: Vec<LaneJob<'_, ProverState>> = states
        .iter_mut()
        .zip(&targets)
        .enumerate()
        .map(|(c, (ps, &target))| LaneJob {
            tensors: vec![2 * c, 2 * c + 1],
            target,
            ps,
        })
        .collect();
    // The codeword is only read under the lock, or taken whole: an opening that panicked leaves it kept or gone, and
    // either serves the next (without it, an opening encodes its rows again), so a poisoned lock is recovered.
    let mut kept = commitment.codeword.lock().unwrap_or_else(PoisonError::into_inner);
    let taken = if codeword == Codeword::Free { kept.take() } else { None };
    let l0_codeword = if codeword == Codeword::Free {
        taken.as_ref()
    } else {
        kept.as_ref()
    };
    recursive_prover_with_lane_tensors_batch(
        &config,
        n,
        words,
        &weight,
        &known,
        &mut jobs,
        l0_codeword,
        Some(&commitment.zero_lanes),
        &commitment.tree[..],
        commitment.leaves,
    );
    drop(jobs);
    drop((taken, kept));
    states.into_iter().map(ProverState::into_proof).collect()
}

/// [`open`] of `claim` on `commitment` of `words`, both given to own: the words and the level-0 tree are freed once
/// the level-0 queries are answered (`whir::whir::recursive_prover_with_lane_tensors_owned`). The same proof.
pub fn open_owned(words: impl AsRef<[F64]>, commitment: Commitment, claim: &PcsClaim) -> Proof {
    check_claim(&commitment, claim);
    let crate::Commitment {
        n,
        root,
        tree,
        codeword,
        ood_lanes,
        zero_lanes,
        leaves,
        ..
    } = commitment;
    let config = config(n);
    let (mut ps, target, epsilon) = start(claim);
    let weight = [
        eq_tensor(&claim.point, F192::ONE),
        eq_tensor(&ood_point(n, &root), epsilon),
    ];
    let known = [None, Some(&ood_lanes[..])];
    let job = LaneJob {
        tensors: vec![0, 1],
        target,
        ps: &mut ps,
    };
    let codeword = codeword.into_inner().unwrap_or_else(PoisonError::into_inner);
    recursive_prover_with_lane_tensors_owned(
        &config,
        n,
        words,
        &weight,
        &known,
        job,
        codeword.as_ref(),
        Some(&zero_lanes),
        tree,
        leaves,
    );
    ps.into_proof()
}

/// leanPCS's `pcs_verify(PCS_claim, opening_proof)`: `lean_pcs_verifier::verify` of the claim `claim_bytes` encode,
/// false unless they are well-formed.
pub fn verify(claim_bytes: &[u8], proof: &[u8]) -> bool {
    lean_pcs_verifier::PcsClaim::decode(claim_bytes).is_some_and(|claim| lean_pcs_verifier::verify(&claim, proof))
}

/// [`verify`] of a claim, with the reference verifier's error.
pub fn verify_claim(claim: &PcsClaim, proof: &[u8]) -> Result<(), leanvm_verifier::VerifierError> {
    if !(MIN_VARIABLES..=MAX_VARIABLES).contains(&(claim.n as usize)) || !claim.is_consistent() {
        return Err(leanvm_verifier::VerifierError::WhirShape);
    }
    lean_pcs_verifier::verify_at_rate(&claim.reference(), LOG_INV_RATE, proof)
}

/// What an opening of `claim` shows of the committed words at its first level: its query positions (in the order
/// drawn, repeats kept) and the row of `64` words it opens at each (the codeword's lanes, the last first), read off
/// `proof` by replaying its transcript to them (nothing checked). For tests of what the openings reveal. `None` if
/// the proof is too short, or the claim is not one leanPCS opens (`n` outside its tables, or a point of other than `n`
/// coordinates).
pub fn first_level_rows(claim: &PcsClaim, proof: &[u8]) -> Option<(Vec<usize>, Vec<Vec<F64>>)> {
    let n = claim.n as usize;
    if !(MIN_VARIABLES..=MAX_VARIABLES).contains(&n) || !claim.is_consistent() {
        return None;
    }
    let shape = config(n);
    let [iv, public_input] = seed(claim).map(|words| {
        let mut digest = [0u8; 32];
        for (k, word) in words.iter().enumerate() {
            digest[8 * k..8 * k + 8].copy_from_slice(&word.to_le_bytes());
        }
        leanvm_verifier::Digest(digest)
    });
    let mut tr = leanvm_verifier::Transcript::new(proof, iv, public_input, false);
    tr.sample();
    for _ in 0..shape.initial_k {
        tr.next_scalars(2).ok()?;
        tr.grind_check(shape.fold_grinding_bits[0]).ok()?;
        tr.sample();
    }
    let mu = n - shape.initial_k;
    tr.next_scalars(2).ok()?;
    tr.samples(mu);
    tr.next_scalar().ok()?;
    tr.grind_check(shape.grinding_bits[0] as u32).ok()?;
    let depth = mu + shape.log_inv_rates[0];
    let count = shape.queries[0];
    let mut queries = Vec::with_capacity(count);
    while queries.len() < count {
        let sample = tr.sample();
        let limbs = [sample.c0, sample.c1, sample.c2, 0];
        for chunk in 0..(192 / depth).min(count - queries.len()) {
            let (limb, shift) = (chunk * depth / 64, chunk * depth % 64);
            let window = (limbs[limb] as u128 | (limbs[limb + 1] as u128) << 64) >> shift;
            queries.push(window as usize & ((1 << depth) - 1));
        }
    }
    let mut sorted = queries.clone();
    sorted.sort_unstable();
    sorted.dedup();
    let width = 8 << shape.initial_k;
    let row = |q: &usize| -> Option<Vec<F64>> {
        let i = sorted.binary_search(q).ok()?;
        let bytes = proof.get(proof.len().checked_sub(width * (i + 1))?..proof.len() - width * i)?;
        Some(
            bytes
                .chunks(8)
                .map(|w| F64(u64::from_le_bytes(w.try_into().unwrap())))
                .collect(),
        )
    };
    let rows = queries.iter().map(row).collect::<Option<Vec<_>>>()?;
    Some((queries, rows))
}

#[cfg(test)]
mod tests;
