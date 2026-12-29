// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! `evm_link`'s statement of a PIOP contract ([`evm_link::Item::Statement`]: the EIP draft's `pcs_statement`, the
//! claims packed from output words and hashed, after claim hashes given in calldata) on revm, against the Rust
//! [`pcs_claim::lean_pcs::pcs_statement`]; and the mock `LEANPCS_VERIFIER` on proof frames (`evm_link::frame`,
//! `Chain::leanpcs_verifier`): the statement returned accepted, any other byte rejected, the frame's gas exact, the
//! pure context's halts, and the block's check of a statement by its claims' openings.

use evm_link::frame::{self, COLD_ACCOUNT_ACCESS, proof_frame, proof_frame_gas};
use evm_link::machine::{self, Chain};
use evm_link::op;
use evm_link::wire::{claim_hash, statement_of_hashes};
use evm_link::{Ending, Item, LeanClaimWords, Options, Program, StatementSpec, assemble};
use pcs_claim::lean_pcs::{PcsClaim, pcs_statement};
use primitives::field::F192;
use rand::{Rng as _, SeedableRng as _, rngs::StdRng};
use revm::primitives::Address;

const TAG: &str = "test";

fn claim(rng: &mut StdRng, n: usize, seed: u8) -> PcsClaim {
    PcsClaim {
        n: n as u8,
        root: std::array::from_fn(|i| (i as u8).wrapping_mul(37) ^ seed),
        ood: rng.random::<F192>(),
        point: (0..n).map(|_| rng.random()).collect::<Vec<F192>>(),
        value: rng.random::<F192>(),
    }
}

/// A contract whose outputs are these claims' words (copied from its code; the even claims' answer as a word
/// `root[32..40] || ood`), returning the statement of `given` hashes at calldata offset `at`, then of the claims.
fn contract(claims: &[PcsClaim], given: Option<(usize, usize)>) -> Vec<u8> {
    contract_with(claims, given, 0).code
}

/// [`contract`] with `scratch` bytes of scratch memory, filled with `0xff` bytes first (dead by the statement, which
/// then lays its buffers over them: `assemble`'s `pack = 0`).
fn contract_with(claims: &[PcsClaim], given: Option<(usize, usize)>, scratch: usize) -> evm_link::Assembled {
    let mut data = Vec::new();
    let mut words = Vec::new();
    for (index, c) in claims.iter().enumerate() {
        let first = data.len() / 32;
        data.extend(&c.root[..32]);
        let mut tail = [0xa5u8; 32];
        tail[..8].copy_from_slice(&c.root[32..]);
        data.extend(tail);
        let mut ood = op::word([c.ood.c0, c.ood.c1, c.ood.c2]);
        if index % 2 == 0 {
            ood[..8].copy_from_slice(&c.root[32..]);
        }
        data.extend(ood);
        for &x in c.point.iter().chain([&c.value]) {
            data.extend(op::word([x.c0, x.c1, x.c2]));
        }
        let n = c.point.len();
        words.push(LeanClaimWords {
            root: [first, first + 1],
            ood: first + 2,
            point: (first + 3..first + 3 + n).collect(),
            value: first + 3 + n,
        });
    }
    let outputs = data.len() / 32;
    let mut items = Vec::new();
    for at in (0..scratch).step_by(32) {
        let junk = [&op::push(&[0xff; 32])[..], &op::push_usize(at), &[op::MSTORE]].concat();
        items.push((Item::Code(junk), TAG));
    }
    if outputs > 0 {
        items.push((
            Item::CopyConst {
                first: 0,
                words: outputs,
                data: 0,
            },
            TAG,
        ));
    }
    items.push((Item::Statement(StatementSpec { given, claims: words }), TAG));
    let program = Program {
        items,
        data,
        scratch,
        outputs,
        ending: Ending::Statement,
    };
    assemble(&program, &Options::default())
}

#[test]
fn the_contracts_statement_is_pcs_statement() {
    let mut rng = StdRng::seed_from_u64(31);
    for ns in [&[1usize][..], &[16], &[24, 26, 28], &[32, 7, 24, 1], &[28; 6]] {
        let claims: Vec<PcsClaim> = ns
            .iter()
            .enumerate()
            .map(|(k, &n)| claim(&mut rng, n, k as u8))
            .collect();
        for c in &claims {
            assert_eq!(evm_link::wire::lean_claim_len(c.point.len()), c.encode().len());
        }
        let code = contract(&claims, None);
        let output = machine::call(&code, &[], &[]).output;
        assert_eq!(output, Some(pcs_statement(&claims).to_vec()), "{ns:?}");
        // Given hashes first, from calldata.
        let given: Vec<[u8; 40]> = (0..3).map(|k| [k as u8 + 7; 40]).collect();
        let calldata = [&[0xee; 5][..], given.as_flattened()].concat();
        let code = contract(&claims, Some((5, 3)));
        let output = machine::call(&code, &[], &calldata).output;
        let hashes: Vec<[u8; 40]> = given.iter().copied().chain(claims.iter().map(PcsClaim::hash)).collect();
        assert_eq!(output, Some(statement_of_hashes(&hashes).to_vec()), "{ns:?}");
    }
    // The statement's buffers over dead scratch memory full of `0xff` (`pack = 0`): the memory is the scratch and the
    // outputs alone, and the statement the same.
    for ns in [&[16usize][..], &[24, 26, 28], &[28; 6]] {
        let claims: Vec<PcsClaim> = ns
            .iter()
            .enumerate()
            .map(|(k, &n)| claim(&mut rng, n, k as u8))
            .collect();
        let given: Vec<[u8; 40]> = (0..3).map(|k| [k as u8 + 7; 40]).collect();
        let calldata = [&[0xee; 5][..], given.as_flattened()].concat();
        let scratch = 8192;
        let assembled = contract_with(&claims, Some((5, 3)), scratch);
        let outputs = claims.iter().map(|c| 4 + c.point.len()).sum::<usize>();
        assert_eq!(
            assembled.memory_words,
            (scratch + 32 * outputs).div_ceil(32),
            "{ns:?}: no memory past the outputs"
        );
        let output = machine::call(&assembled.code, &[], &calldata).output;
        let hashes: Vec<[u8; 40]> = given.iter().copied().chain(claims.iter().map(PcsClaim::hash)).collect();
        assert_eq!(output, Some(statement_of_hashes(&hashes).to_vec()), "{ns:?} over dead scratch");
    }
    // Given hashes alone.
    let calldata = [9u8; 80];
    let code = contract(&[], Some((0, 2)));
    let output = machine::call(&code, &[], &calldata).output;
    assert_eq!(output, Some(statement_of_hashes(&[[9; 40], [9; 40]]).to_vec()));
    let c = claim(&mut rng, 3, 1);
    assert_eq!(c.hash(), claim_hash(&c.encode()));
}

/// Every count of claims, 1 to 64 (6 is the recursion's: `33 + 40 k = 273` bytes, two blocks and the count), each
/// statement SHAKE256-320 of `tag32 || hashes || k` computed directly, the contract's with every claim computed and
/// with the first half given in calldata.
#[test]
fn every_count_of_claims() {
    let mut rng = StdRng::seed_from_u64(32);
    let tag = evm_link::wire::tag32(evm_link::wire::STATEMENT_TAG);
    let direct = |hashes: &[[u8; 40]]| {
        lean_pcs_verifier::shake256_320(&[&tag[..], hashes.as_flattened(), &[hashes.len() as u8]].concat()).0
    };
    for k in 1..=evm_link::wire::MAX_PCS_CLAIMS_PER_STATEMENT {
        let claims: Vec<PcsClaim> = (0..k).map(|j| claim(&mut rng, [1, 16, 7, 32][j % 4], j as u8)).collect();
        let hashes: Vec<[u8; 40]> = claims.iter().map(PcsClaim::hash).collect();
        let expected = direct(&hashes);
        assert_eq!(statement_of_hashes(&hashes), expected, "{k} claims");
        assert_eq!(pcs_statement(&claims), expected, "{k} claims");
        let output = machine::call(&contract(&claims, None), &[], &[]).output;
        assert_eq!(output, Some(expected.to_vec()), "{k} claims");
        let g = k / 2;
        let calldata = [&[0xee; 5][..], hashes[..g].as_flattened()].concat();
        let output = machine::call(&contract(&claims[g..], (g > 0).then_some((5, g))), &[], &calldata).output;
        assert_eq!(output, Some(expected.to_vec()), "{k} claims, {g} given");
    }
}

/// A contract that returns a constant 40 bytes, or reads storage first.
fn returning(bytes: &[u8; 40], sload: bool) -> Vec<u8> {
    let mut code = Vec::new();
    if sload {
        code.extend([op::PUSH0, op::SLOAD, op::POP]);
    }
    code.extend(op::push(&bytes[..32]));
    code.extend([op::PUSH0, op::MSTORE]);
    code.extend(op::push(&[&bytes[32..], &[0u8; 24][..]].concat()));
    code.extend(op::push_usize(32));
    code.extend([op::MSTORE]);
    code.extend(op::push_usize(40));
    code.extend([op::PUSH0, op::RETURN]);
    code
}

#[test]
fn leanpcs_verifier_accepts_the_statement_returned() {
    let piop = Address::with_last_byte(0x77);
    let statement = [0x3c; 40];
    let mut chain = Chain::default();
    chain.install(piop, &returning(&statement, false));
    let key = frame::empty_key(&piop.0.0);
    let data = proof_frame(&key, &[0x42; 64], &statement, &[1, 2, 3]);
    let gas = chain.proof_frame_execution(&data).expect("a frame");
    let verified = chain.leanpcs_verifier(&data, gas);
    assert!(verified.accepted);
    assert!(!chain.leanpcs_verifier(&data, gas - 1).accepted, "exactly the gas");
    assert!(!chain.leanpcs_verifier(&data, COLD_ACCOUNT_ACCESS - 1).accepted);
    assert_eq!(frame::statement(&data), Some(statement));
    // Any other statement byte; the frame cut; a key naming no code, a precompile, a delegation.
    for byte in 0..40 {
        let mut other = data.clone();
        other[98 + byte] ^= 1;
        assert!(!chain.leanpcs_verifier(&other, gas).accepted, "{byte}");
    }
    assert!(!chain.leanpcs_verifier(&data[..98 + 39], gas).accepted);
    for (at, code) in [
        (0x78u8, vec![]),
        (0x01, vec![0x00]),
        (0x79, [&[0xef, 0x01, 0x00][..], &piop.0.0].concat()),
    ] {
        let address = Address::with_last_byte(at);
        if !code.is_empty() {
            chain.install(address, &code);
        }
        let other = proof_frame(&frame::empty_key(&address.0.0), &[0x42; 64], &statement, &[]);
        assert!(!chain.leanpcs_verifier(&other, 100_000).accepted, "{at}");
    }
    // The pure context: storage read halts.
    let reader = Address::with_last_byte(0x7a);
    chain.install(reader, &returning(&statement, true));
    let other = proof_frame(&frame::empty_key(&reader.0.0), &[0x42; 64], &statement, &[]);
    assert!(!chain.leanpcs_verifier(&other, 100_000).accepted);
    // The gas: 98 bytes of claim at 16/4, 43 of proof at 16, the execution, PCS_GAS; the floor 64 a byte.
    let g = proof_frame_gas(&data, gas);
    let claim_tokens: u64 = data[..98].iter().map(|&b| if b == 0 { 1 } else { 4 }).sum();
    assert_eq!(g.standard, 4 * claim_tokens + 16 * 43 + gas + frame::PCS_GAS);
    assert_eq!(g.floor, 64 * data.len() as u64 + frame::PCS_GAS);
}

/// The block's check: the statement is `pcs_statement` of claims whose openings verify.
#[test]
fn the_block_proves_a_statement_by_its_openings() {
    let mut rng = StdRng::seed_from_u64(5);
    let words: Vec<primitives::field::F64> = (0..1 << 16).map(|_| rng.random()).collect();
    let committed = pcs_claim::lean_pcs::commit(words, false);
    let claims: Vec<PcsClaim> = (0..2)
        .map(|_| committed.claim_at((0..16).map(|_| rng.random()).collect()))
        .collect();
    let opened: Vec<(PcsClaim, Vec<u8>)> = claims
        .iter()
        .map(|c| (c.clone(), pcs_claim::lean_pcs::open(&committed, c)))
        .collect();
    let statement = pcs_statement(&claims);
    assert!(pcs_claim::lean_pcs::block_proves(&statement, &opened));
    let swapped = [opened[1].clone(), opened[0].clone()];
    assert!(
        !pcs_claim::lean_pcs::block_proves(&statement, &swapped),
        "another order"
    );
    let mut wrong = opened.clone();
    wrong[1].0.value += F192::ONE;
    let wrong_statement = pcs_statement(&[wrong[0].0.clone(), wrong[1].0.clone()]);
    assert!(
        !pcs_claim::lean_pcs::block_proves(&wrong_statement, &wrong),
        "a false claim"
    );
    assert!(!pcs_claim::lean_pcs::block_proves(&statement, &opened[..1]));
    assert!(!pcs_claim::lean_pcs::block_proves(&statement, &[]));
}
