// Part of this repository. MIT OR Apache-2.0; see AGENTS.md. leanPCS is leanVM's (https://github.com/leanEthereum/leanVM,
// branch `lean-pcs-zk-for-free`, commit 10a632c8554e5152299b1c6fa61f9b54863a2fc4, crates/lean_pcs): its claim's bytes,
// its out-of-domain point, its seed and its tables are `lean_pcs_verifier`'s, taken as a dependency, whose `verify` is
// the reference this module's openings are checked by; the commitment and the opening are `lean_pcs_prover`'s.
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
//! `eq(point, ·) + ε eq(z, ·)`; then leanVM `10a632c8`'s WHIR with leanPCS's query counts and fold grinds
//! (`lean_pcs_verifier::config`: `287 / 288 / 289` first-level queries at `n = 24 / 26 / 28`), every verifier message
//! at `2^-160`. Elements of `E` are [`crate::element_bytes`]; the variables' order is the crate's.
//!
//! - [`PcsClaim`]: the claim; [`PcsClaim::encode`], [`PcsClaim::decode`], [`PcsClaim::hash`] (`h40("leanPCS-claim",
//!   claim)`); [`pcs_statement`] of a list of claims and [`block_proves`] (a leanPCS proof frame's statement); [`k320`];
//!   [`statement_file`], a statement with its openings, for leanVM's aggregation.
//! - [`commit`], [`commit_leading`], [`commit_fresh`]: the commitments (`lean_pcs_prover::commit_leading_with`, its
//!   zero lanes told as such and not encoded, its codeword kept or not).
//! - [`open`], [`open_owned`]: the opening's bytes (`lean_pcs_prover`'s `open_claim` and `open`), which
//!   `lean_pcs_verifier::verify` reads; [`verify`], [`verify_claim`]: that verifier.
//!
//! What leanPCS leaves to the caller: its openings are not zero knowledge ([`crate::mask`] makes what is committed hide
//! the witness; `lean_pcs_verifier::zk`'s layout is not used here).

use lean_pcs_prover::CommitOptions;
pub use lean_pcs_prover::{LaneShape, hold_one_coset};
use primitives::field::{F64, F192};

use crate::{FreshWords, LANE_FOLD, zero_lanes};
pub use lean_pcs_verifier::{DIGEST_BYTES, VERSION};
use leanvm_verifier::{E, WhirConfig};

/// A commitment's root: a SHAKE256-320 digest.
pub type Root = [u8; DIGEST_BYTES];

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

/// The bytes of a statement ([`pcs_statement`]) and of [`k320`].
pub const PAYLOAD_BYTES: usize = 40;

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

/// A statement with its claims' openings as one file, for leanVM's aggregation of the openings (`mobile/aggregate`):
/// the 40-byte statement, the number of claims, then each claim's bytes ([`PcsClaim::encode`]) and its opening's, in
/// the statement's order, each after its length. Numbers are `u32`, little-endian. Panics unless [`block_proves`].
pub fn statement_file(statement: &[u8; PAYLOAD_BYTES], opened: &[(PcsClaim, Proof)]) -> Vec<u8> {
    assert!(block_proves(statement, opened), "the openings prove the statement");
    let len = |n: usize| u32::try_from(n).expect("under 4 GiB").to_le_bytes();
    let mut file = statement.to_vec();
    file.extend(len(opened.len()));
    for (claim, proof) in opened {
        for part in [&claim.encode(), proof] {
            file.extend(len(part.len()));
            file.extend(part);
        }
    }
    file
}

/// A commitment of leanPCS with its words.
pub type Committed = crate::Committed;
/// An opening's bytes, as `lean_pcs_verifier::verify` reads them.
pub type Proof = Vec<u8>;

/// `K320(m) = keccak256(m || 0x00) || keccak256(m || 0x01)[0..8]`: 320 bits from the EVM's one hash (`h40(tag, x)` is
/// `K320(tag32 || x)`, the tag then zeros to 32 bytes; π2's circuit computes it, `Sponge::k320`).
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
    /// claim that is not; the functions that encode it ([`Self::reference`], [`Self::encode`], [`seed`]) panic
    /// on it.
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
    pub fn words(&self) -> evm_link::LeanClaim<[u8; 32]> {
        let element = |x: &F192| evm_link::op::word([x.c0, x.c1, x.c2]);
        let mut tail = [0u8; 32];
        tail[..8].copy_from_slice(&self.root[32..]);
        evm_link::LeanClaim {
            root: [self.root[..32].try_into().expect("32 bytes"), tail],
            ood: element(&self.ood),
            point: self.point.iter().map(element).collect(),
            value: element(&self.value),
        }
    }

    /// Its hash, `h40("leanPCS-claim", claim)` (`evm_link::wire::claim_hash`).
    pub fn hash(&self) -> [u8; PAYLOAD_BYTES] {
        evm_link::wire::claim_hash(&self.encode())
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

/// The shape of the opening of `2^n` words: leanPCS's ladder, query counts and fold grinds
/// (`lean_pcs_verifier::config`), a [`leanvm_verifier::QUERY_GRINDING_BITS`]-bit grind before each level's queries.
pub fn config(n: usize) -> WhirConfig {
    lean_pcs_verifier::config(n, LOG_INV_RATE).unwrap_or_else(|| panic!("leanPCS has no table at n = {n}"))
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

/// How a commitment is made (`lean_pcs_prover::CommitOptions`): the shape of each lane of its words, whether it keeps
/// its codeword for the openings, and the parts each coset of a codeword not kept is encoded in. The root and every
/// opening are the same whatever the options (the shapes must be the words').
#[derive(Clone, Copy, Debug)]
pub struct Options<'a> {
    /// One a lane of the words (`LaneShape::Zero`, `Dense`, or `Sparse`: a run of rows in each period, zero
    /// elsewhere), which the encode trusts to skip transforms of zeros (checked with debug assertions); or empty, the
    /// all-zero lanes then found by reading the words ([`crate::zero_lanes`]).
    pub shapes: &'a [LaneShape],
    /// The codeword kept for the openings (`2^LOG_INV_RATE` words a word of the lanes not zero), which otherwise
    /// encode the rows they open again; the deeper levels' codewords past 64 MiB are never kept (`lean_pcs_prover`).
    pub keep_codeword: bool,
    /// Without a kept codeword, each coset encoded in that many pieces (a power of two), one at a time in a buffer
    /// of that fraction of the coset: less memory, the encode's gathered pass run again for each.
    pub parts: usize,
}

impl Options<'_> {
    /// No shapes told, the codeword kept or not, in one part.
    pub fn keeping(keep_codeword: bool) -> Self {
        Options {
            shapes: &[],
            keep_codeword,
            parts: 1,
        }
    }
}

/// `lean_pcs_prover::commit_leading_with` of `words` (whole lanes, the leading ones of the `2^n`), their shapes the
/// options' or, if those are empty, their all-zero lanes `zero` (found by the caller) told as such.
fn commit_shaped(words: Vec<F64>, n: usize, zero: Option<&[bool]>, options: &Options<'_>) -> Committed {
    let mut found = Vec::new();
    let options = commit_options(words.len(), n, zero, options, &mut found);
    crate::Committed::new(lean_pcs_prover::commit_leading_with(words, n, &options), n)
}

/// `lean_pcs_prover`'s options for `len` words: the shapes the options' or, if those are empty, the all-zero lanes
/// `zero` told as such (held in `found`).
fn commit_options<'a>(
    len: usize,
    n: usize,
    zero: Option<&[bool]>,
    options: &Options<'a>,
    found: &'a mut Vec<LaneShape>,
) -> CommitOptions<'a> {
    *found = match zero {
        Some(zero) if options.shapes.is_empty() && zero.iter().any(|&z| z) => zero
            .iter()
            .map(|&z| if z { LaneShape::Zero } else { LaneShape::Dense })
            .collect(),
        _ => Vec::new(),
    };
    let shapes = if options.shapes.is_empty() {
        &found[..]
    } else {
        options.shapes
    };
    assert!(
        shapes.is_empty() || shapes.len() == len >> (n - LANE_FOLD),
        "a shape a lane of the words"
    );
    CommitOptions {
        shapes,
        keep_codeword: options.keep_codeword,
        parts: options.parts,
    }
}

fn check_leading(words: &[F64], n: usize) {
    check_vars(n);
    let lane = 1usize << (n - LANE_FOLD);
    assert!(
        !words.is_empty() && words.len().is_multiple_of(lane) && words.len() <= 1 << n,
        "whole leading lanes of the 2^n words"
    );
}

/// Commit to the `2^n` words whose leading whole lanes (of `2^(n-6)` words) are `words` and the rest zero
/// (`MIN_VARIABLES <= n <= MAX_VARIABLES`): `lean_pcs_prover::commit_leading_with` of them, their all-zero lanes told
/// (not encoded; the commitment and every opening are the whole table's). The words are moved in, all of them
/// ([`Committed::words`] is `words`): an opening reads them. With `keep_codeword`, the codeword is kept for the
/// openings (which otherwise encode the rows they open again); the root and the proofs are the same.
pub fn commit_leading(words: Vec<F64>, n: usize, keep_codeword: bool) -> Committed {
    commit_leading_with(words, n, &Options::keeping(keep_codeword))
}

/// [`commit_leading`] keeping no codeword, each coset encoded in `parts` parts (a power of two).
pub fn commit_leading_in_parts(words: Vec<F64>, n: usize, parts: usize) -> Committed {
    commit_leading_with(
        words,
        n,
        &Options {
            shapes: &[],
            keep_codeword: false,
            parts,
        },
    )
}

/// [`commit_leading`] with `options`: the lanes' shapes told (else the all-zero lanes found), the parts.
pub fn commit_leading_with(words: Vec<F64>, n: usize, options: &Options<'_>) -> Committed {
    check_leading(&words, n);
    let zero = options
        .shapes
        .is_empty()
        .then(|| zero_lanes(&words, 1usize << (n - LANE_FOLD)));
    commit_shaped(words, n, zero.as_deref(), options)
}

/// [`commit_leading_with`] of words lent, which stay where they are (a file mapping, say), no codeword kept: the
/// commitment's [`crate::Oracle`], which [`crate::Oracle::open`] opens with the same words lent back. The same
/// commitment.
pub fn commit_leading_lent(words: &[F64], n: usize, options: &Options<'_>) -> crate::Oracle {
    check_leading(words, n);
    assert!(!options.keep_codeword, "no codeword kept");
    let zero = options
        .shapes
        .is_empty()
        .then(|| zero_lanes(words, 1usize << (n - LANE_FOLD)));
    let mut found = Vec::new();
    let options = commit_options(words.len(), n, zero.as_deref(), options, &mut found);
    crate::Oracle::new(lean_pcs_prover::commit_leading_lent(words, n, &options), n)
}

/// Commit to `f`, given by its `2^n` words (`MIN_VARIABLES <= n <= MAX_VARIABLES`): [`commit_leading`] of them but
/// their trailing all-zero lanes, which are left out of the words kept (the allocation shrunk).
pub fn commit(mut words: Vec<F64>, keep_codeword: bool) -> Committed {
    assert!(words.len().is_power_of_two(), "2^n words");
    let n = words.len().trailing_zeros() as usize;
    check_vars(n);
    let lane = 1usize << (n - LANE_FOLD);
    let mut zero = zero_lanes(&words, lane);
    let lanes = zero.iter().rposition(|&z| !z).map_or(1, |last| last + 1);
    if lanes * lane < words.len() {
        words.truncate(lanes * lane);
        // The allocation past them returned (the allocator shrinks a large one in place), for the memory to come.
        words.shrink_to_fit();
    }
    zero.truncate(lanes);
    commit_shaped(words, n, Some(&zero), &Options::keeping(keep_codeword))
}

/// [`commit_leading_with`] of fresh words ([`FreshWords`], `2^n` of them), every lane kept.
pub fn commit_fresh(words: FreshWords, options: &Options<'_>) -> Committed {
    assert!(words.len().is_power_of_two(), "2^n words");
    let n = words.len().trailing_zeros() as usize;
    commit_leading_with(words.into_vec(), n, options)
}

impl Committed {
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

    /// The claim at `point` with `f`'s value there.
    pub fn claim_at(&self, point: Vec<F192>) -> PcsClaim {
        let value = crate::evaluate_lanes(self.words(), &point);
        self.claim(point, value)
    }

    /// [`open_owned`] of `claim`, the commitment's one opening.
    pub fn open_once(self, claim: &PcsClaim) -> Proof {
        open_owned(self, claim)
    }
}

/// The value of `f` (`2^n` words, the rest of the stack zero past `words`) at `point`, kept for a claim.
pub fn evaluate(words: &[F64], point: &[F192]) -> F192 {
    crate::evaluate_lanes(words, point)
}

fn check_claim(committed: &Committed, claim: &PcsClaim) {
    assert!(
        claim.n as usize == committed.n && claim.root == committed.root && claim.ood == committed.ood,
        "a claim on this commitment"
    );
    assert!(claim.is_consistent(), "a claim's point of n = {} coordinates", claim.n);
}

/// Prove `claim` on `committed`, which stays for other openings: leanPCS's opening, its bytes
/// (`lean_pcs_prover::open_claim`, which reads the words in place and keeps a kept codeword).
pub fn open(committed: &Committed, claim: &PcsClaim) -> Proof {
    check_claim(committed, claim);
    lean_pcs_prover::open_claim(&committed.inner, &claim.reference())
}

/// [`open`] of `claim` on `committed`, taken: its words, codeword and tree are freed as the opening is done with them
/// (`lean_pcs_prover::open` of an owned commitment, which evaluates `f` at the point itself). The same proof. A false
/// claim (its value not `f`'s at its point: a dishonest prover's, in the attack tests) gets the opening of `f`'s value,
/// which does not verify for it, as no opening does.
pub fn open_owned(committed: Committed, claim: &PcsClaim) -> Proof {
    check_claim(&committed, claim);
    let point: Vec<E> = claim.point.iter().map(|&x| E::from(x)).collect();
    lean_pcs_prover::open(committed.inner, &point).1
}

/// [`open_owned`] of `claim` on the commitment whose prover's state is `oracle` ([`Committed::into_parts`]), its words
/// given back: `words` must be the committed words (`lean_pcs_prover::Committed::from_parts`). The same proof.
pub fn open_parts(oracle: crate::Oracle, words: Vec<F64>, claim: &PcsClaim) -> Proof {
    open_owned(oracle.with_words(words), claim)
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
    let initial_k = shape.folds[0];
    let [iv, public_input] = seed(claim).map(|words| {
        let mut digest = [0u8; 32];
        for (k, word) in words.iter().enumerate() {
            digest[8 * k..8 * k + 8].copy_from_slice(&word.to_le_bytes());
        }
        leanvm_verifier::Digest(digest)
    });
    let mut tr = leanvm_verifier::Transcript::new(proof, iv, public_input, false);
    tr.sample();
    for _ in 0..initial_k {
        tr.next_scalars(2).ok()?;
        tr.grind_check(shape.fold_grinding_bits[0]).ok()?;
        tr.sample();
    }
    let mu = n - initial_k;
    tr.next_scalars(2).ok()?;
    tr.samples(mu);
    tr.next_scalar().ok()?;
    tr.grind_check(leanvm_verifier::QUERY_GRINDING_BITS).ok()?;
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
    let width = 8 << initial_k;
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
