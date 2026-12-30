use lean_pcs_verifier::{
    Commitment, DIGEST_BYTES, Digest, EXT_BYTES, LOG_INV_RATE, MAX_VARIABLES, MIN_VARIABLES, PcsClaim, VERSION, config,
    verify, verify_at_rate, verify_with,
};
use primitives::field::{F64, F192};
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::{E, VerifierError};

use crate::{
    CommitOptions, Committed, LaneShape, commit, commit_at_rate, commit_leading_with, open, open_claim, open_many, zk,
};

/// The shapes `(n, log_inv_rate)` of three and of four levels, at each rate exponent.
#[rustfmt::skip]
const SHAPES: [(usize, usize); 12] = [
    (16, 1), (16, 2), (16, 3), (16, 4), (17, 1), (17, 2), (17, 3), (17, 4), (20, 1), (20, 2), (20, 3), (20, 4),
];

fn point(n: usize, rng: &mut StdRng) -> Vec<E> {
    (0..n).map(|_| E::from(rng.random::<F192>())).collect()
}

fn words(n: usize, rng: &mut StdRng) -> Vec<F64> {
    (0..1 << n).map(|_| rng.random()).collect()
}

/// The claim at a random point on a commitment to random words, and its proof.
fn prove((n, log_inv_rate): (usize, usize), seed: u64) -> (PcsClaim, Vec<u8>) {
    let mut rng = StdRng::seed_from_u64(seed);
    let committed = commit_at_rate(words(n, &mut rng), log_inv_rate);
    let commitment = committed.commitment();
    let (claim, proof) = open(committed, &point(n, &mut rng));
    assert_eq!(claim.commitment, commitment);
    (claim, proof)
}

#[test]
fn an_honest_opening_verifies() {
    for shape in SHAPES {
        let (claim, proof) = prove(shape, shape.0 as u64);
        assert!(verify_at_rate(&claim, shape.1, &proof).is_ok(), "shape {shape:?}");
        assert_eq!(verify(&claim, &proof), shape.1 == LOG_INV_RATE, "shape {shape:?}");
    }
}

/// Every `n` of leanPCS's table at its rate, `REVIEW_LO..=REVIEW_HI` (by default `16..=30`): an opening verifies, and
/// the same proof of a wrong value is rejected.
#[test]
#[ignore = "every n of leanPCS: REVIEW_LO/REVIEW_HI bound n (default 16..=30; n = 32 needs about 104 GB)"]
fn every_n_proves_and_rejects() {
    let bound = |name: &str, default: usize| std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default);
    let (lo, hi) = (bound("REVIEW_LO", MIN_VARIABLES), bound("REVIEW_HI", 30));
    assert!(
        MIN_VARIABLES <= lo && hi <= MAX_VARIABLES,
        "n in {MIN_VARIABLES}..={MAX_VARIABLES}"
    );
    for n in lo..=hi {
        let (claim, proof) = prove((n, LOG_INV_RATE), 1000 + n as u64);
        assert!(verify(&claim, &proof), "n = {n}");
        let mut wrong = claim.clone();
        wrong.value += E::ONE;
        assert!(!verify(&wrong, &proof), "n = {n}: a wrong value");
    }
}

/// A truncated proof and a changed byte are rejected, and so is a byte that no step reads, between the scalars and
/// the Merkle openings.
#[test]
fn a_changed_proof_is_rejected() {
    let config = config(17, LOG_INV_RATE).unwrap();
    let (claim, proof) = prove((17, LOG_INV_RATE), 7);
    let proof_len = proof.len();
    assert!(!verify(&claim, &proof[..proof_len - 1]), "a truncated proof");
    // A round, another, bytes in the middle and at the end.
    for position in [0, 2 * EXT_BYTES, proof_len / 2, proof_len - 300, proof_len - 1] {
        let mut changed = proof.clone();
        changed[position] ^= 1;
        assert!(!verify(&claim, &changed), "byte {position}");
    }
    // Each level sends two scalars a fold and a nonce for its queries, each level before the last a root of two
    // scalars and an out-of-domain value, and the last one its polynomial and two scalars a variable of it. A level
    // with a fold grind sends a nonce a fold too.
    let levels = config.folds.iter().zip(&config.fold_grinding_bits);
    let rounds: usize = levels.map(|(fold, &bits)| 1 + (2 + usize::from(bits > 0)) * fold).sum();
    let last_vars = 17 - config.folds.iter().sum::<usize>();
    let scalars = rounds + 3 * (config.folds.len() - 1) + (1 << last_vars) + 2 * last_vars;
    let at = EXT_BYTES * scalars;
    assert_eq!(
        verify_at_rate(&claim, LOG_INV_RATE, &[&proof[..at], &[0], &proof[at..]].concat()),
        Err(VerifierError::ProofNotConsumed)
    );
}

/// Levels that grind other bits than their shape's open and verify with those bits, and not with the shape's. At
/// `2^18` only level 1 grinds (9 bits; level 0 is in the unique-decoding regime): grinding 2 bits there instead, the
/// nonce fails the shape's 9-bit check; grinding at every level (`1, 2, 3` bits), the opening verifies with them.
#[test]
fn an_opening_grinds_the_bits_of_its_levels() {
    let shape = config(18, LOG_INV_RATE).unwrap();
    assert_eq!(shape.fold_grinding_bits, [0, 9, 0], "the shape's grinds at 2^18");
    for bits in [vec![0, 2, 0], vec![1, 2, 3]] {
        let mut rng = StdRng::seed_from_u64(11);
        let mut committed = commit(words(18, &mut rng));
        committed.oracle.head.config.fold_grinding_bits = bits.clone();
        let mut config = config(18, LOG_INV_RATE).unwrap();
        config.fold_grinding_bits = bits.clone();
        let (claim, proof) = open(committed, &point(18, &mut rng));
        assert_eq!(verify_with(&claim, &config, &proof), Ok(()), "{bits:?}");
        assert!(verify_at_rate(&claim, LOG_INV_RATE, &proof).is_err(), "{bits:?}");
        if bits[0] == 0 {
            assert_eq!(
                verify_at_rate(&claim, LOG_INV_RATE, &proof),
                Err(VerifierError::GrindingNonce)
            );
        }
    }
}

/// A changed stored word leaves the oracle as it was. The final sumcheck rejects the opening.
#[test]
fn a_false_opening_fails_the_final_check() {
    let mut rng = StdRng::seed_from_u64(7);
    let mut committed = commit(words(17, &mut rng));
    committed.words[5] += F64::ONE;
    let (claim, proof) = open(committed, &point(17, &mut rng));
    assert_eq!(
        verify_at_rate(&claim, LOG_INV_RATE, &proof),
        Err(VerifierError::WhirTerminal)
    );
}

/// Limb `b` of the test claim's value.
fn value_limb(b: usize) -> u64 {
    0x0102_0304_0506_0708 + 0x1010_1010_1010_1010 * b as u64
}

fn claim() -> PcsClaim {
    PcsClaim {
        commitment: Commitment {
            root: Digest([7; DIGEST_BYTES]),
        },
        point: (0..16).map(|i| E::new(i, 0, i)).collect(),
        value: E::new(value_limb(0), value_limb(1), value_limb(2)),
    }
}

/// `version || n || root || point || value`, an element `sum_b c_b y^b` the big-endian bytes of
/// `sum_b c_b 2^(64 b)`.
#[test]
fn the_claim_bytes_follow_the_layout() {
    let claim = claim();
    let bytes = claim.encode();
    let value = [value_limb(0), value_limb(1), value_limb(2)];
    let limbs = (0..16).map(|i| [i, 0, i]).chain([value]);
    let mut expected = [&[VERSION, 16][..], &[7; DIGEST_BYTES]].concat();
    expected.extend(
        limbs
            .flat_map(|[c_0, c_1, c_2]| [c_2, c_1, c_0].map(u64::to_be_bytes))
            .flatten(),
    );
    assert_eq!(bytes, expected);
    assert_eq!(PcsClaim::decode(&bytes), Some(claim));
}

#[test]
fn a_malformed_claim_does_not_decode() {
    let bytes = claim().encode();
    let head = 2 + DIGEST_BYTES;
    let with = |n: usize| {
        let mut bytes = [&[VERSION, n as u8][..], &bytes[2..head]].concat();
        bytes.resize(head + EXT_BYTES * (n + 1), 0);
        bytes
    };
    let mut version = bytes.clone();
    version[0] = VERSION + 1;
    assert!(PcsClaim::decode(&with(MAX_VARIABLES)).is_some());
    for (name, bad) in [
        ("a wrong version", version),
        ("one byte more", [&bytes[..], &[0]].concat()),
        ("one byte less", bytes[..bytes.len() - 1].to_vec()),
        ("a missing value", bytes[..bytes.len() - EXT_BYTES].to_vec()),
        ("n below the range", with(15)),
        ("n above the range", with(MAX_VARIABLES + 1)),
        ("one byte", vec![VERSION]),
    ] {
        assert_eq!(PcsClaim::decode(&bad), None, "{name}");
    }
}

/// Pins the Keccak-256 digests of the claims and proofs for fixed inputs.
#[test]
fn the_bytes_are_pinned() {
    let hex = |bytes: &[u8]| -> String {
        primitives::hash::hash(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    };
    for (shape, claim_hash, proof_hash) in [
        (
            (16, 1),
            "adc248ba6d28797c0010976dba5818d51213a24e9f5ebdd0d45739c76e95d8d9",
            "09dbaa9556a18ce6a7b586e2e8f655414b9f4e8b8e679ec6e0e954293f7f4a8a",
        ),
        (
            (19, 3),
            "dbb528b802f51ff4ecef9ab44d224d4cf7ae37f25e9be576f5be56de4d577b57",
            "ae12d333efe02bdba9d85492272411d3aa17b40abfcbf8f530c01f524ef8c530",
        ),
    ] {
        let (claim, proof) = prove(shape, 0x5EED);
        assert_eq!(hex(&claim.encode()), claim_hash, "claim, shape {shape:?}");
        assert_eq!(hex(&proof), proof_hash, "proof, shape {shape:?}");
    }
}

/// An opening in the zero-knowledge layout is an ordinary opening of the table, whose claim is the value of the data
/// at the point, and a point in `K` gets none.
#[test]
fn a_zero_knowledge_opening_claims_the_data() {
    let mut rng = StdRng::seed_from_u64(23);
    let data = words(16, &mut rng);
    let p = point(16, &mut rng);
    let committed = zk::commit(&data, &mut rng);
    let commitment = committed.commitment();
    let (claim, proof) = zk::open(committed, &p).expect("good challenges");
    assert!(verify(&claim, &proof));
    assert_eq!(
        (claim.commitment, &claim.point),
        (commitment, &lean_pcs_verifier::zk::point(&p))
    );
    let field_point: Vec<F192> = p.iter().map(|&x| F192::from(x)).collect();
    let value = primitives::multilinear::mle_eval_par(&data, &field_point);
    assert_eq!(claim.value, E::from(value));
    let in_k: Vec<E> = (0..16).map(|i| E::new(i, 0, 0)).collect();
    assert!(zk::open(zk::commit(&data, &mut rng), &in_k).is_none());
    assert!(zk::prove(&data, &in_k, &mut rng).is_none());
    assert!(zk::prove(&data, &p, &mut rng).is_some_and(|(claim, proof)| verify(&claim, &proof)));
}

fn hex(bytes: &[u8]) -> String {
    primitives::hash::hash(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// The digests of the commitment, of the claim and of the proof of random words of `2^n` at a random point, plain
/// (`zk` false) or in the zero-knowledge layout, whose table has `2^n` words.
fn digests(n: usize, zk: bool) -> [String; 3] {
    let mut rng = StdRng::seed_from_u64(0xB17E5 + n as u64);
    let (claim, proof) = if zk {
        let data = words(n - 2, &mut rng);
        let p = point(n - 2, &mut rng);
        zk::prove(&data, &p, &mut rng).expect("a point that hides")
    } else {
        let committed = commit(words(n, &mut rng));
        open(committed, &point(n, &mut rng))
    };
    assert!(verify(&claim, &proof));
    [hex(&claim.commitment.root.0), hex(&claim.encode()), hex(&proof)]
}

/// `(n, [commitment, claim, proof])`, plain.
type Reference = (usize, [&'static str; 3]);

#[rustfmt::skip]
const PLAIN: [Reference; 5] = [
    (16, [
        "87e0ab78609ea564990cacaa989fa6a47e5ed1e2033bfc7fb348010617e3b14a",
        "19428bd3e892eab665fbd345ad9e5e7932a98f0603abb8a43506cd44cce40ab1",
        "614b59f2f03ba84b3e1f8060d6075c95b6deceb74fe173c271cb63654c3505f4",
    ]),
    (17, [
        "464dc3aad2e8ba75b1369d0b8be450c0da65e9c4ffaac09269556149d564637a",
        "ccff0f9095bd7428301214dad6297bc242f07f23253385a53085a5fee1bd6abc",
        "fc64360167152c7bd21262e34c9fb5ec60e5497a3a237a7febf651f12617251f",
    ]),
    (18, [
        "0b3e03bdd839d1457d30b2e65c2ba75a0f9eb31bb51af68ebe29bec9b8d2aba2",
        "de9a497dca1196320a40d25383371c2decba03207e738d3a229eb3b43b493bf3",
        "fa16d4eaaf7658437ff489e0259f3b8bf3dc33e59464849c13b3a5c8f2eb0202",
    ]),
    (19, [
        "cb7fc511235a58e69dbeac81064f1e38863faf9a559ecf0e84750d1c2454794a",
        "dca70add1886d25f458e52d74fe27ea138d5d31b2d3d91f30e6192deea6bdb29",
        "1553b1d3b2b81f94658e33501633b245490356430be06560e7e6b3ab328b65b5",
    ]),
    (20, [
        "4b684432e6fffa500101d8a39023ffa23b5ffdb31c13e54d9dc6f5cb3408c199",
        "32adb610ae508dca9255ffefe31e5c72ec854e96bf026c05385c938c84d142fc",
        "5e4fd39235588f5ee7b79f5eb932dde01336c9a9b8306b0e161cbf47f07133a6",
    ]),
];

#[rustfmt::skip]
const PLAIN_LARGE: [Reference; 3] = [
    (24, [
        "f8105ebd6aeab29b2e3f5a7842dda1c9f1c466542cb0a692826ae2c922941359",
        "d54db49a00bcb24515b04f8184046e4a866c99d925e501771c4705afde7e10cb",
        "776a060a0c58c9c930c4417698060397d1fe51eec6026006c9fa15dd85c63f1f",
    ]),
    (26, [
        "e00d377d3b304e93eda27e0b0aecd37991ae9fef8fa684ad19c5ab6d6b47dfe0",
        "1860255a7e0a673aa7797c95cdea9e1933af47a9b5a879a1c577df675db3032d",
        "69d5d6d1767569f2fab8673bf80fdcc524d3effa3df761384ef91cc06f14c01e",
    ]),
    (28, [
        "2c2664e02eae53650bf7445cd75f82decd3efa4804d00f68db151d14bb22d9dd",
        "d05f65188fa63a053917cd7de55eb5e0d84e98021f5d42a88f979847ba11ed2f",
        "a84db335db9c25278bab7271930c6af00718dc80364af6c37e44ea81fd087cc7",
    ]),
];

#[rustfmt::skip]
const ZK: [Reference; 3] = [
    (18, [
        "d95fa230d4d74d15202301082e7003184c126d16952b3b2e16a73c222dc330ed",
        "57fb652d0d6bd9c123e5c9288f053df342577b4d3a74f4f9ceb329399111b748",
        "416d013e7a74b584aca1e4a90366a53074c930c325f6f03a7fdb9b80e8a7640a",
    ]),
    (19, [
        "1c710b35e2ff2a4406028623d12fb60db145278183683d4489125b4b4ca7cbdf",
        "e51d9c2b686fd9f59810993980110b0e039febfaab91e73edca5ec59a6d03dd6",
        "4534c2e3ffdbe48f2854ef5654074d0711ca17a44982b3d847d98f38ee66021c",
    ]),
    (20, [
        "adbe743e0d5654f20360e60c8bf24f913ca7ae2d672c5dbc090e7edb63fcb20f",
        "1545c6197fa0fc6635de18db30944d7adfeb29ae509f03e5c28f900618799e73",
        "b74beff527505269a7b7a3c92733d59da4171f7186613996f2c1302ce5ebc884",
    ]),
];

#[rustfmt::skip]
const ZK_LARGE: [Reference; 3] = [
    (24, [
        "72c19ca57b40459e0bde76a7f2b16b6b117d508a6e4b85ce9e76fe83d6a6d594",
        "86506b6916d85c3f1bee1220d1bc98f79f88d75a7857dc2aee6cec735588a5fd",
        "74e40f4f97137f829ce4234857322ceb820620a5db298aeceef46e37d615edb6",
    ]),
    (26, [
        "aeb8c83530c294266e6e36a2bf393a5a547717ffe6feae4ea14ae10e366deef6",
        "2a57e7c56830652f7709805081f441ad7c96a0125c5b47c975c75e9ff46b6bf3",
        "74ef4d7e3a71b0cd76c2efa288852f3d1860c2cfc6886ba3a98667c98017a914",
    ]),
    (28, [
        "2d57dee4a68a32cc76ee83184f65d87df57088f92c7c989deb9ee7afaf8ff1d2",
        "4ee5e99c58dce25ac55ac28731e8772cb345f4546a6c2b64a7915d4189624ceb",
        "5f15a7a99037be6cbc174e582a46375b4e914641e32908ae5fb27d28070fc71a",
    ]),
];

fn check(zk: bool, references: &[Reference]) {
    for &(n, expected) in references {
        assert_eq!(digests(n, zk), expected, "n = {n}, zero-knowledge {zk}");
    }
}

/// Pins the commitment, the claim and the proof of fixed inputs at `n = 16..20`, plain and in the zero-knowledge
/// layout.
#[test]
fn the_bytes_are_pinned_at_each_size() {
    check(false, &PLAIN);
    check(true, &ZK);
}

#[test]
#[ignore]
fn the_bytes_are_pinned_at_large_sizes() {
    check(false, &PLAIN_LARGE);
    check(true, &ZK_LARGE);
}

/// A commitment to the leading lanes of a table is the commitment to the table with its zeros written out, and so are
/// its openings, which verify.
#[test]
fn leading_lanes_give_the_bytes_of_the_zero_extended_table() {
    let n = 17;
    let lane = 1usize << (n - 6);
    for lanes in [1usize, 5, 40, 63] {
        let mut rng = StdRng::seed_from_u64(31 + lanes as u64);
        let leading = words(n, &mut rng)[..lanes * lane].to_vec();
        let mut table = leading.clone();
        table.resize(1 << n, F64::ZERO);
        let point = point(n, &mut rng);
        let (short, full) = (
            commit_leading_with(leading.clone(), n, &CommitOptions::default()),
            commit(table.clone()),
        );
        assert!(short.words() == leading && full.words() == table, "{lanes} lanes");
        assert_eq!(short.commitment(), full.commitment(), "{lanes} lanes");
        let (claim, proof) = open(short, &point);
        assert!(verify(&claim, &proof), "{lanes} lanes");
        assert_eq!((claim, proof), open(&full, &point), "{lanes} lanes");
        assert_eq!(full.into_words(), table, "{lanes} lanes");
    }
}

/// A commitment to the lanes of a table from a first lane on, the lanes before it zero and left out, is the commitment
/// to the table with its zeros written out, and so are its openings, which verify: with and without the lanes' shapes
/// (a zero lane among them, as π2's `Q` has), a codeword kept or not, in one piece a coset or several. [Added here.]
#[test]
fn lanes_from_a_first_lane_give_the_bytes_of_the_zero_extended_table() {
    let n = 17;
    let lane = 1usize << (n - 6);
    for (first, lanes) in [(1usize, 5usize), (16, 8), (17, 20), (20, 44), (34, 30), (51, 13), (63, 1)] {
        let mut rng = StdRng::seed_from_u64(131 + (64 * first + lanes) as u64);
        // Every fourth lane zero, from the commitment's first.
        let shapes: Vec<LaneShape> = (0..lanes)
            .map(|l| if l % 4 == 0 { LaneShape::Zero } else { LaneShape::Dense })
            .collect();
        let mut held = words(n, &mut rng)[..lanes * lane].to_vec();
        for (l, shape) in shapes.iter().enumerate() {
            if *shape == LaneShape::Zero {
                held[l * lane..(l + 1) * lane].fill(F64::ZERO);
            }
        }
        let mut table = vec![F64::ZERO; first * lane];
        table.extend_from_slice(&held);
        table.resize(1 << n, F64::ZERO);
        let points = [point(n, &mut rng), point(n, &mut rng)];
        let full = commit(table);
        let want = open_many(&full, &points);
        assert!(want.iter().all(|(claim, proof)| verify(claim, proof)), "lanes {first}..");
        for (shapes, keep_codeword, parts) in [
            (&[][..], true, 1),
            (&shapes[..], true, 1),
            (&shapes[..], false, 1),
            (&[][..], false, 1),
            (&shapes[..], false, 4),
        ] {
            let options = CommitOptions {
                shapes,
                keep_codeword,
                parts,
                first_lane: first,
                ..CommitOptions::default()
            };
            let context = format!(
                "lanes {first}.., {lanes} of them, {} shapes, keep {keep_codeword}, {parts} parts",
                shapes.len()
            );
            let committed = commit_leading_with(held.clone(), n, &options);
            assert!(committed.words() == held, "{context}");
            assert_eq!(committed.commitment(), full.commitment(), "{context}");
            assert_eq!(open_many(&committed, &points), want, "{context}");
            assert_eq!(open_claim(&committed, &want[0].0), want[0].1, "{context}");
            assert_eq!(open(committed, &points[1]), want[1], "{context}");
        }
    }
}

/// A commitment told its lanes' shapes, or asked to keep no codeword, in one piece a coset or several, is the plain one,
/// and so are its openings, which verify: zero lanes, sparse lanes of several periods, offsets and runs, some wrapping past their period, in runs of
/// eight lanes that share a shape and alone.
#[test]
fn lane_shapes_leave_the_bytes_unchanged() {
    let n = 20;
    let lane = 1usize << (n - 6);
    fn sparse(log_period: u32, offset: usize) -> LaneShape {
        run(log_period, offset, 1)
    }
    fn run(log_period: u32, offset: usize, len: usize) -> LaneShape {
        LaneShape::Sparse {
            log_period,
            offset,
            len,
        }
    }
    type Layout = (usize, fn(usize) -> LaneShape);
    let layouts: [Layout; 5] = [
        (64, |l| match l {
            ..24 => LaneShape::Dense,
            24..60 => sparse(8, l % 256),
            _ => LaneShape::Zero,
        }),
        (40, |l| {
            [
                LaneShape::Zero,
                sparse(3, 5),
                sparse(12, 4095),
                sparse(1, 0),
                LaneShape::Dense,
            ][l / 8]
        }),
        (37, |l| {
            [
                LaneShape::Zero,
                sparse(0, 0),
                sparse(4, l % 16),
                sparse(15, 3),
                sparse(14, l),
            ][l % 5]
        }),
        (50, |l| {
            [
                run(4, 14, 3),
                run(8, l, 2 + l % 7),
                run(10, 1000, 64),
                run(12, 7, 100),
                run(3, 2, 5),
            ][l % 5]
        }),
        (64, |l| match l {
            ..13 => run(16, 3000 * l, 4096),
            13..49 => sparse(10, l),
            49..53 => LaneShape::Zero,
            _ => LaneShape::Dense,
        }),
    ];
    for (k, (lanes, shape)) in layouts.into_iter().enumerate() {
        let shapes: Vec<LaneShape> = (0..lanes).map(shape).collect();
        let mut rng = StdRng::seed_from_u64(61 + k as u64);
        let words: Vec<F64> = (0..shapes.len() * lane)
            .map(|i| {
                if shapes[i / lane].allows(i % lane) {
                    rng.random()
                } else {
                    F64::ZERO
                }
            })
            .collect();
        let points = [point(n, &mut rng), point(n, &mut rng)];
        let plain = commit_leading_with(words.clone(), n, &CommitOptions::default());
        let want = open_many(&plain, &points);
        assert!(want.iter().all(|(claim, proof)| verify(claim, proof)), "layout {k}");
        for (shapes, keep_codeword, parts) in [
            (&shapes[..], true, 1),
            (&shapes[..], false, 1),
            (&[][..], false, 1),
            (&shapes[..], false, 4),
            (&[][..], false, 1 << 10),
        ] {
            let options = CommitOptions {
                shapes,
                keep_codeword,
                parts,
                ..CommitOptions::default()
            };
            let context = format!(
                "layout {k}, {} shapes, keep {keep_codeword}, {parts} parts",
                shapes.len()
            );
            let committed = commit_leading_with(words.clone(), n, &options);
            assert_eq!(committed.commitment(), plain.commitment(), "{context}");
            assert_eq!(open_many(&committed, &points), want, "{context}");
            assert_eq!(open(committed, &points[1]), want[1], "{context}");
        }
    }
}

/// A commitment opened by reference stays whole for the next opening, and an opening by reference is the one by value.
#[test]
fn a_commitment_opens_again_by_reference() {
    let mut rng = StdRng::seed_from_u64(41);
    let committed = commit(words(17, &mut rng));
    let points = [point(17, &mut rng), point(17, &mut rng)];
    let openings: Vec<_> = points.iter().map(|p| open(&committed, p)).collect();
    for (claim, proof) in &openings {
        assert!(verify(claim, proof));
        assert_eq!(claim.commitment, committed.commitment());
    }
    assert_ne!(openings[0].1, openings[1].1);
    assert_eq!(open(&committed, &points[0]), openings[0]);
    assert_eq!(open(committed, &points[0]), openings[0]);
}

/// A commitment to leading lanes opens by reference and by `open_many` as the zero-extended table does, with each
/// opening's rows padded by the zeros the proof carries.
#[test]
fn leading_lanes_open_by_reference_as_the_table() {
    let n = 17;
    let lane = 1usize << (n - 6);
    let mut rng = StdRng::seed_from_u64(71);
    let leading = words(n, &mut rng)[..5 * lane].to_vec();
    let mut table = leading.clone();
    table.resize(1 << n, F64::ZERO);
    let points: Vec<Vec<E>> = (0..3).map(|_| point(n, &mut rng)).collect();
    // Each opening alone, by value, of the table's own commitment.
    let alone: Vec<_> = points.iter().map(|p| open(commit(table.clone()), p)).collect();
    let short = commit_leading_with(leading, n, &CommitOptions::default());
    assert_eq!(open(&short, &points[0]), alone[0]);
    assert_eq!(open_many(&short, &points), alone);
}

/// An opening by reference at a rate above `1/2` is the opening by value, and verifies.
#[test]
fn a_commitment_at_a_lower_rate_opens_by_reference() {
    let n = 17;
    for log_inv_rate in 2..=4 {
        let mut rng = StdRng::seed_from_u64(81 + log_inv_rate as u64);
        let committed = commit_at_rate(words(n, &mut rng), log_inv_rate);
        let point = point(n, &mut rng);
        let (claim, proof) = open(&committed, &point);
        assert!(
            verify_at_rate(&claim, log_inv_rate, &proof).is_ok(),
            "rate 1/2^{log_inv_rate}"
        );
        assert_eq!(open(committed, &point), (claim, proof), "rate 1/2^{log_inv_rate}");
    }
}

/// Openings by reference of one commitment from several threads at once are the openings made one after another.
#[test]
fn threads_open_one_commitment_at_once() {
    let n = 17;
    let mut rng = StdRng::seed_from_u64(91);
    let committed = commit(words(n, &mut rng));
    let points: Vec<Vec<E>> = (0..4).map(|_| point(n, &mut rng)).collect();
    let together: Vec<_> = std::thread::scope(|scope| {
        let threads: Vec<_> = points.iter().map(|p| scope.spawn(|| open(&committed, p))).collect();
        threads.into_iter().map(|t| t.join().expect("an opening")).collect()
    });
    let one_by_one: Vec<_> = points.iter().map(|p| open(&committed, p)).collect();
    assert_eq!(together, one_by_one);
}

/// An opening of a claim is the opening at its point, and verifies. Without debug assertions, a claim of a wrong value
/// gets a proof that does not verify.
#[test]
fn a_claim_opens_as_its_point() {
    let n = 17;
    let mut rng = StdRng::seed_from_u64(101);
    let committed = commit(words(n, &mut rng));
    let (claim, proof) = open(&committed, &point(n, &mut rng));
    assert_eq!(open_claim(&committed, &claim), proof);
    if !cfg!(debug_assertions) {
        let wrong = PcsClaim {
            value: claim.value + E::ONE,
            ..claim.clone()
        };
        assert!(!verify(&wrong, &open_claim(&committed, &wrong)));
    }
}

/// A commitment split into its prover's state and its words opens, the words given back, as the whole commitment
/// does.
#[test]
fn a_commitment_opens_from_its_parts() {
    let n = 17;
    let mut rng = StdRng::seed_from_u64(111);
    let table = words(n, &mut rng);
    let points: Vec<Vec<E>> = (0..2).map(|_| point(n, &mut rng)).collect();
    let want: Vec<_> = points.iter().map(|p| open(commit(table.clone()), p)).collect();
    let (oracle, words) = commit(table).into_parts();
    let committed = Committed::from_parts(oracle, words);
    assert_eq!(open_many(&committed, &points), want);
    assert_eq!(open(committed, &points[1]), want[1]);
}

/// Words of another length are refused, and with debug assertions so are other words of the same length.
#[test]
#[should_panic(expected = "the committed words")]
fn a_commitment_refuses_other_words() {
    let mut rng = StdRng::seed_from_u64(113);
    let (oracle, mut words) = commit(words(17, &mut rng)).into_parts();
    if cfg!(debug_assertions) {
        words[3] += F64::ONE;
    } else {
        words.pop();
    }
    let _ = Committed::from_parts(oracle, words);
}

/// Each proof of `open_many` is the proof `open` gives alone, from a commitment that shares nothing with the others, and
/// it verifies.
#[test]
fn open_many_gives_the_proofs_of_each_opening_alone() {
    for count in [1, 2, 3] {
        let mut rng = StdRng::seed_from_u64(51);
        let table = words(17, &mut rng);
        let points: Vec<Vec<E>> = (0..count).map(|_| point(17, &mut rng)).collect();
        let many = open_many(&commit(table.clone()), &points);
        assert_eq!(many.len(), count);
        for ((claim, proof), point) in many.iter().zip(&points) {
            assert!(verify(claim, proof));
            let alone = open(commit(table.clone()), point);
            assert_eq!((claim, proof), (&alone.0, &alone.1), "{count} points");
        }
    }
}

/// [Review, 2026-12-30.] A commitment from a first lane, over first lanes and lane counts that are not multiples of 8
/// or 17, one lane, lanes ending at lane 64, with zero, sparse and dense lanes mixed (a zero lane heading the
/// commitment or not, no dense lane at all, every lane zero), a codeword kept or not, in parts, words owned or lent:
/// the commitment and every opening are the dense ones of the zero-extended table, and they verify. `REVIEW_NS`
/// lists the `n` (by default 16, 17, 19, 21).
#[test]
fn review_first_lanes_of_every_shape_give_the_dense_bytes() {
    let ns: Vec<usize> = std::env::var("REVIEW_NS")
        .ok()
        .map(|v| v.split(',').map(|n| n.trim().parse().expect("an n")).collect())
        .unwrap_or_else(|| vec![16, 17, 19, 21]);
    fn run(log_period: u32, offset: usize, len: usize) -> LaneShape {
        LaneShape::Sparse {
            log_period,
            offset,
            len,
        }
    }
    let mut checked = 0;
    for n in ns {
        let log_rows = n - 6;
        let lane = 1usize << log_rows;
        #[rustfmt::skip]
        let all: &[(usize, usize)] = &[
            (1, 1), (2, 3), (5, 11), (7, 9), (8, 8), (9, 7), (10, 22), (15, 17), (16, 48), (17, 47), (18, 1), (20, 44),
            (33, 31), (34, 1), (50, 14), (51, 13), (52, 12), (62, 2), (63, 1), (3, 61), (1, 63), (17, 17), (34, 17),
        ];
        let few: &[(usize, usize)] = &[(5, 11), (20, 44), (17, 47), (51, 13), (63, 1), (3, 30), (33, 9)];
        let lanes_of = if n <= 17 { all } else { few };
        for &(first, lanes) in lanes_of {
            for layout in 0..6 {
                let p = (log_rows as u32).min(9);
                let shape = |l: usize| -> LaneShape {
                    match layout {
                        // Every lane dense.
                        0 => LaneShape::Dense,
                        // Mixed, a dense lane first.
                        1 => [
                            LaneShape::Dense,
                            LaneShape::Zero,
                            run(3, l % 8, 1),
                            run(p, (37 * l) % (1 << p), 2 + l % 7),
                            LaneShape::Dense,
                            run(p, (1 << p) - 2, 5),
                        ][l % 6],
                        // The first half zero, then sparse and dense, the last lane zero.
                        2 if l < lanes / 2 || l + 1 == lanes => LaneShape::Zero,
                        2 => [run(1, 0, 1), LaneShape::Dense, run(p, l, 3)][l % 3],
                        // No dense lane: sparse and zero.
                        3 => [run(4, l % 16, 2), LaneShape::Zero, run(p, 5, 1)][l % 3],
                        // One sparse lane, the last; the others zero.
                        4 if l + 1 == lanes => run(2, 1, 1),
                        4 => LaneShape::Zero,
                        // Every lane zero.
                        _ => LaneShape::Zero,
                    }
                };
                let shapes: Vec<LaneShape> = (0..lanes).map(shape).collect();
                let mut rng = StdRng::seed_from_u64(977 + (4096 * n + 64 * first + lanes) as u64 * 8 + layout);
                let held: Vec<F64> = (0..lanes * lane)
                    .map(|i| {
                        if shapes[i / lane].allows(i % lane) {
                            F64(rng.random::<u64>() | 1)
                        } else {
                            F64::ZERO
                        }
                    })
                    .collect();
                let mut table = vec![F64::ZERO; first * lane];
                table.extend_from_slice(&held);
                table.resize(1 << n, F64::ZERO);
                let points = [point(n, &mut rng), point(n, &mut rng)];
                let full = commit(table);
                let want = open_many(&full, &points);
                let context = format!("n {n}, lanes {first}.., {lanes} of them, layout {layout}");
                assert!(want.iter().all(|(claim, proof)| verify(claim, proof)), "{context}");
                let mut wrong = want[0].0.clone();
                wrong.value += E::ONE;
                assert!(!verify(&wrong, &want[0].1), "{context}: a wrong value");
                for (told, keep_codeword, parts) in [
                    (false, true, 1),
                    (true, true, 1),
                    (true, false, 1),
                    (false, false, 1),
                    (true, false, 4),
                    (false, false, 2),
                    (true, false, 1 << 10),
                ] {
                    let options = CommitOptions {
                        shapes: if told { &shapes } else { &[] },
                        keep_codeword,
                        parts,
                        first_lane: first,
                        ..CommitOptions::default()
                    };
                    let context = format!("{context}, told {told}, keep {keep_codeword}, {parts} parts");
                    let committed = commit_leading_with(held.clone(), n, &options);
                    assert_eq!(committed.first_lane(), first, "{context}");
                    assert_eq!(committed.commitment(), full.commitment(), "{context}: the commitment");
                    assert_eq!(open_many(&committed, &points), want, "{context}: open_many");
                    assert_eq!(open_claim(&committed, &want[0].0), want[0].1, "{context}: open_claim");
                    assert_eq!(open(&committed, &points[1]), want[1], "{context}: open by reference");
                    assert_eq!(open(committed, &points[0]), want[0], "{context}: open owned");
                    if !keep_codeword {
                        let oracle = crate::commit_leading_lent(&held, n, &options);
                        assert_eq!(oracle.commitment(), full.commitment(), "{context}: lent");
                        assert_eq!(oracle.first_lane(), first, "{context}: lent");
                        let proof = crate::open_claim_parts(&oracle, &held, &want[1].0);
                        assert_eq!(proof, want[1].1, "{context}: lent, open_claim_parts");
                    }
                    checked += 1;
                }
            }
        }
    }
    assert!(checked > 0);
}
