use ::lean_pcs::verify;
use primitives::field::{F64, F192};
use rand::{Rng, SeedableRng, rngs::StdRng};

use super::*;

fn point(n: usize, rng: &mut StdRng) -> Vec<E> {
    (0..n).map(|_| E::from(rng.random::<F192>())).collect()
}

fn words(n: usize, rng: &mut StdRng) -> Vec<F64> {
    (0..1 << n).map(|_| rng.random()).collect()
}

/// An opening in the zero-knowledge layout is an ordinary opening of the table, whose claim is the value of the data
/// at the point, and a point in `K` gets none.
#[test]
fn a_zero_knowledge_opening_claims_the_data() {
    let mut rng = StdRng::seed_from_u64(23);
    let data = words(16, &mut rng);
    let p = point(16, &mut rng);
    let committed = commit(&data, &mut rng);
    let commitment = committed.commitment();
    let (claim, proof) = open(committed, &p).expect("good challenges");
    assert!(verify(&claim, &proof));
    assert_eq!((claim.commitment, &claim.point), (commitment, &super::point(&p)));
    let field_point: Vec<F192> = p.iter().map(|&x| F192::from(x)).collect();
    let value = primitives::multilinear::mle_eval_par(&data, &field_point);
    assert_eq!(claim.value, E::from(value));
    let in_k: Vec<E> = (0..16).map(|i| E::new(i, 0, 0)).collect();
    assert!(open(commit(&data, &mut rng), &in_k).is_none());
    assert!(prove(&data, &in_k, &mut rng).is_none());
    assert!(prove(&data, &p, &mut rng).is_some_and(|(claim, proof)| verify(&claim, &proof)));
}

fn keccak_hex(bytes: &[u8]) -> String {
    primitives::hash::hash(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// The digests of the commitment, of the claim and of the proof of random words of `2^n` at a random point, in the
/// zero-knowledge layout, whose table has `2^n` words.
fn digests(n: usize) -> [String; 3] {
    let mut rng = StdRng::seed_from_u64(0xB17E5 + n as u64);
    let data = words(n - 2, &mut rng);
    let p = point(n - 2, &mut rng);
    let (claim, proof) = prove(&data, &p, &mut rng).expect("a point that hides");
    assert!(verify(&claim, &proof));
    [
        keccak_hex(&claim.commitment.root.0),
        keccak_hex(&claim.encode()),
        keccak_hex(&proof),
    ]
}

/// `(n, [commitment, claim, proof])`.
type Reference = (usize, [&'static str; 3]);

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

fn check(references: &[Reference]) {
    for &(n, expected) in references {
        assert_eq!(digests(n), expected, "n = {n}");
    }
}

/// Pins the commitment, the claim and the proof of fixed inputs at `n = 18..20` in the zero-knowledge layout.
#[test]
fn the_bytes_are_pinned_at_each_size() {
    check(&ZK);
}

#[test]
#[ignore = "commits to up to 2^28 words"]
fn the_bytes_are_pinned_at_large_sizes() {
    check(&ZK_LARGE);
}
