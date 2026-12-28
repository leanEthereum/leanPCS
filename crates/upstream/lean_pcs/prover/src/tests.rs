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
            "12c20eb609a434c60967740094b927006e06e820a7f37de41470b0080418578e",
            "75494b32e6f775b4b970531620d8567e7506ff85618c98e085f2f54e3088d48d",
        ),
        (
            (19, 3),
            "588dbfc38fb5cd12f9859a44f3fba0745a9e4d8b719bd6392c0ab4fe84ee4136",
            "999333d67240de88ede86febb8cf4c1caa8e8879875de8c77dbc297865487a82",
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
        "6167d852b42e31a0c186d1a3621808cdeaed097c69cdbe15c0b2bc27ac2d181c",
        "2f62b374026ee81fb976b1c0485a922bcf9e6b7bda29bf015d98d70f3ba43040",
        "f64968cc66a9636fea2c2c83d11086e32cd6b4352a03391bb8db7fb876e0ec0a",
    ]),
    (17, [
        "632ea696131d0d8ec996e29c829097a60f3cb65e79f016c883a27854ddfb243d",
        "4d67f6b1e377c1ade9f9fbf0de4c4d1207353ee878dc3cde2f2cfd301f85b97a",
        "59033b26480491a837b35aa055820d8cb95b77eabfdb42bcddb4b4533969cda2",
    ]),
    (18, [
        "4e3f9d1dccc2c37976025cca5c1523c2fbed1463ffb90ae9ad72e13e48fddd26",
        "e2d181b949f3139fe95966d0fe6cd8890a6ed32e437951771a700ae7d6193c88",
        "c4f51037c8ade6f53542713b7a08157839353b43fa037c3116404bd53887cebf",
    ]),
    (19, [
        "b68d7261d3fe276aaa3a2edb6976df6061b58dea51ec3e4a70e577f7bd2cc5cf",
        "8170491ce32a59693ff747396afa6c838842d5223215e61b877325307b01e651",
        "7c984d314fdd610aae3163428e67b51ffb1cfa013f3eab4f7b33f68da7d73947",
    ]),
    (20, [
        "e3e5dc9f7c2a39a994987d60967e802230a48c4db703e3602971fcf85350f24f",
        "d1855e9e139dd33240f83b4f1fa968ea7da612232551fe3ccfdcc1c26b1a479b",
        "57d05af6474694b0f8e726df1c1a1c69ab1dfe8fb2b2976783b3e438a38ecfa3",
    ]),
];

#[rustfmt::skip]
const PLAIN_LARGE: [Reference; 3] = [
    (24, [
        "4cea374379e407278e1e35818904b7c616d97eb88786013183e36854fb06d6f6",
        "9688e3b4218ed660d92f58dc4479904374ece743805aeda91431519e39218d04",
        "197fda251cd0bfe7315e047a979900795c8e3dca5aff39edb0be7dab188dc1ff",
    ]),
    (26, [
        "7902779b0c4ac45f66536f6f3b3fabe12edf92a005195c195eb73ddc9d76af8e",
        "cce936d842b3ebbe21b2d5737d5220b8b1986de70b935464dd526c44cbdfc4e8",
        "ed34d59cacd9a8a907f17ae8c256833b9d351c8187c80f39d353a11593c2ecf0",
    ]),
    (28, [
        "248869cf247ef1aa4f95c83f3d39832cf312e65bb4d462dd9f752c4d2727e51c",
        "a969f81d87ec919cad0d62afb69317eddba0324bec4552b0dfef8d941629af6f",
        "31a5e1fcfade22e702aa154c05240c497c6f20032182416546275136b5a04285",
    ]),
];

#[rustfmt::skip]
const ZK: [Reference; 3] = [
    (18, [
        "2be33e8fe97cdb66ca031619a7dd9f40a7fa0b739958d40aa2a2de79ea05e2d7",
        "9d8dd6ae5501f344483074c0355bcc915bd573c034e8f390d04523eac0fbe894",
        "1b87149d8317468b94e2b43013b1f6bc555ca851c3079050954089ffd179f504",
    ]),
    (19, [
        "00b0d633537a346b324790499de625339cfa8bbf53e119830e31769253a58e90",
        "c37f9431882aa889ea10dc81b72eff69368599b69bc5e7726cc417728de36820",
        "d31880b0177eb86d25af4f45cab99b38c49a4f1296fc2ef77dc5cb3629a58b2e",
    ]),
    (20, [
        "2a1612711c0aab1cc374387669dfe63e8df5b8f52239138eb88bc30995e10648",
        "2541e68a8d4df48372e5dc7d1550cfa6a8dc87dd1f6ef62a12ff527bbe1738b1",
        "9ea1bd75b43de6cc3647f7c992bc061123f0c1c561219bbf31411f5c11c950ba",
    ]),
];

#[rustfmt::skip]
const ZK_LARGE: [Reference; 3] = [
    (24, [
        "751579415c7e2f7e4281d58e1d36c55898803a7e9599a8a84bc820d6e9ec68b2",
        "d1512b337cd1fa5ab1dafd568b6728df25c8a9617680985180e34a7fe91d3ba1",
        "a886090fa132957d2b4d581c389b3dba4c6a5e775de88ca2df89edf22ba78d06",
    ]),
    (26, [
        "7b8375675c5bc3707c821d8af9630a9d072290cf1faf0ac4c212cca41da2061f",
        "8a29c08ce079562b711bc2cc11e42bfd6eeb5d2850af9a2b5bdce7bcba038e6f",
        "6be9c39c69f3bc5ab3a3b352700414034fa233f7fd3dbd52cf4455c93cd483c1",
    ]),
    (28, [
        "827bcda6665634d2855bf9515e1e896c3981d58be2ea173d5e118b1a318d3425",
        "900b724d36d7fe3700439dba90793dca659582d106fcf64da9f1fa731dc425c1",
        "6133d14219900a59041427d647cbb29a91ee54ff950b590133e93d883edcfe18",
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
