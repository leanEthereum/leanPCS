// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The v5z contract's tests: the PIOP contract of a leanPCS proof frame (`docs/frame.md`), on
//! `evm_link::machine`'s `LEANPCS_VERIFIER` (pure context, exact gas) and the block's check of its statement by the
//! claims' openings.

use std::sync::LazyLock;

use super::*;
use evm_link::frame::{COLD_ACCOUNT_ACCESS, STATEMENT_BYTES, proof_frame_gas, proof_start};
use evm_link::machine::{DEPLOYER, transaction_gas};
use quotient::circuit::{LOG_ROWS, membership, membership_inputs};
use quotient::statement::{Secret, TEST_PIOP, key_of};
use quotient::v5z::circuit::HalfCircuit;
use quotient::v5z::index::Index;
use quotient::v5z::prover::prove_with_seed_insecure;
use quotient::v5z::verifier::{Openings, label, open, seed, verify, verify_openings};
use quotient::v5z::{IV_TAG, NAME};
use rand::{RngCore as _, SeedableRng as _, rngs::StdRng};
use revm::primitives::{TxKind, U256};

/// Where the tests' chain has the contract, the key of its proof frames.
const PIOP: Address = Address::new(TEST_PIOP);
/// Where a proof frame holds its statement: after the resolved claim.
const FRAME_STATEMENT: std::ops::Range<usize> = CLAIM_BYTES..CLAIM_BYTES + STATEMENT_BYTES;
/// Where it has the claims contract.
const CLAIMS_AT: Address = Address::with_last_byte(0x5d);
/// Gas enough for any run of either contract.
const AMPLE: u64 = 1_000_000;

/// The deployed circuit on the half domain, its index and its commitment, made once for all the proofs.
static CIRCUIT: LazyLock<(HalfCircuit, Index, Commitment)> = LazyLock::new(|| {
    let circuit = HalfCircuit::of(&membership());
    let index = Index::new(&circuit);
    let commitment = index.commitment();
    (circuit, index, commitment)
});

/// A chain with the contract at [`PIOP`] and the claims contract at [`CLAIMS_AT`], for the circuit's commitment.
static CHAIN: LazyLock<Chain> = LazyLock::new(|| {
    let index = CIRCUIT.2;
    let mut chain = Chain::default();
    chain.install(PIOP, &contract(LOG_ROWS, &index).code);
    chain.install(CLAIMS_AT, &claims_contract(LOG_ROWS, &index).code);
    chain
});

/// The tests' secrets' directions.
const DIRECTIONS: Option<u32> = Some(0x5A3C_96F0);

/// A full-size v5z membership proof for the contract at [`PIOP`], and its openings if `open_too` (checked).
fn proof(rng: &mut StdRng, open_too: bool) -> (Commitment, Statement, Proof, Option<Openings>) {
    let secret = Secret::random(rng, DIRECTIONS);
    let statement = secret.statement_for(key_of(PIOP.0.0));
    let (circuit, index, commitment) = &*CIRCUIT;
    let cells = membership().cells(&membership_inputs(&secret));
    let seed = std::array::from_fn(|_| rng.next_u64() as u8);
    let proved = prove_with_seed_insecure(circuit, index, commitment, &statement, &cells, &seed);
    let openings = open_too.then(|| {
        let openings = open(proved.tables, &proved.claims, index);
        assert_eq!(
            verify_openings(LOG_ROWS, commitment, &proved.commitments, &proved.claims, &openings),
            Ok(())
        );
        openings
    });
    (*commitment, statement, proved.proof, openings)
}

/// The seed of the tests' proof ([`HONEST`]); its secret is its first draws.
const HONEST_SEED: u64 = 0xE8;

/// The tests' proof and its openings, made once for all of them.
static HONEST: LazyLock<(Commitment, Statement, Proof, Openings)> = LazyLock::new(|| {
    let (index, statement, proof, openings) = proof(&mut StdRng::seed_from_u64(HONEST_SEED), true);
    (index, statement, proof, openings.expect("openings"))
});

fn honest() -> (Commitment, Statement, Proof) {
    let (index, statement, proof, _) = &*HONEST;
    (*index, *statement, proof.clone())
}

/// The statement of the claims the Rust verifier leaves, if it leaves any.
fn rust_statement(index: &Commitment, statement: &Statement, proof: &Proof) -> Option<[u8; 40]> {
    let (commitments, claims) = verify(index, statement, proof, LOG_ROWS).ok()?;
    Some(super::statement(index, &commitments, &claims))
}

/// The proof frame of a statement and proof with the statement the Rust verifier's claims give (zeros if it rejects).
fn frame_for(index: &Commitment, statement: &Statement, proof: &Proof) -> Vec<u8> {
    let pcs = rust_statement(index, statement, proof).unwrap_or([0; 40]);
    frame(statement, proof, &pcs).unwrap()
}

/// `LEANPCS_VERIFIER` on the tests' chain with ample gas.
fn accepts(data: &[u8]) -> bool {
    CHAIN.leanpcs_verifier(data, AMPLE).accepted
}

/// What the claims contract returns on `input`, in the pure context.
fn returned(input: &[u8]) -> Option<(Commitments, Claims)> {
    let output = CHAIN.execute_pure(CLAIMS_AT, input, AMPLE).output;
    output.as_deref().and_then(|output| decode(output, LOG_ROWS))
}

/// The seed's layout is the deployed protocol's label: the name (14 bytes), the circuit's IV (the chain's seed of its
/// tag and the circuit's commitment), the resolved claim `32 || 40 || piop || msg`; the seed is the chain's seed of it.
#[test]
fn label_is_the_seeds_layout() {
    let some = Commitment {
        root: [0xa5; 40],
        ood: F192::new(1, 2, 3),
    };
    let statement = Statement {
        msg: [0x11; 40],
        piop: [0x33; 32],
    };
    let claim = [&[32u8, 40][..], &statement.piop, &statement.msg].concat();
    let iv = evm_link::chain::chain_seed(&[&[IV_TAG, &some.root[..], &element_bytes(some.ood)].concat()]);
    let expected = [NAME, &iv, &claim].concat();
    assert_eq!(label(&some, &statement), expected);
    assert_eq!(seed(&some, &statement), evm_link::chain::chain_seed(&[&expected]));
    assert_eq!(statement.resolved_claim()[..], claim[..]);
    assert_eq!((NAME, IV_TAG), (&b"membership-v5g"[..], &b"membership-iv-v5g"[..]));
}

/// `input` and `parse` are inverse, the frame is `claim || statement || transcript`, and the transcript is the stream
/// as sent: `W`'s root and answer, `T`'s, then the five revealed values.
#[test]
fn input_round_trips() {
    let (index, statement, proof) = honest();
    assert_eq!(proof.stream.len(), stream::LEN);
    let data = input(&statement, &proof).unwrap();
    assert_eq!((data.len(), INPUT_LEN, TRANSCRIPT_LEN), (322, 322, 248));
    let s = &proof.stream;
    let mut expected = halves_root(&[s[stream::WITNESS_ROOT], s[stream::WITNESS_ROOT + 1]])
        .unwrap()
        .to_vec();
    expected.extend(element_bytes(s[stream::WITNESS_OOD]));
    expected.extend(halves_root(&[s[stream::TABLE_ROOT], s[stream::TABLE_ROOT + 1]]).unwrap());
    expected.extend(s[stream::TABLE_OOD..].iter().flat_map(|&x| element_bytes(x)));
    assert_eq!(data[CLAIM_BYTES..], expected[..]);
    assert_eq!(parse(&data), (statement, proof.clone()));
    let pcs = rust_statement(&index, &statement, &proof).unwrap();
    let framed = frame(&statement, &proof, &pcs).unwrap();
    assert_eq!(framed.len(), FRAME_STATEMENT.end + TRANSCRIPT_LEN);
    assert_eq!(proof_start(&framed), Some(CLAIM_BYTES));
    assert_eq!(evm_link::frame::statement(&framed), Some(pcs));
    assert_eq!([&framed[..CLAIM_BYTES], &framed[FRAME_STATEMENT.end..]].concat(), data);
}

/// The honest proof's frame: `LEANPCS_VERIFIER` accepts it with exactly the gas its PIOP takes (and not one less),
/// its dependency is the statement, which the block proves by the three claims' openings (`lean_pcs_verifier`); the
/// statement of the claims in another order, or of a claim changed, is not it.
#[test]
fn the_frame_proves_the_statement() {
    let (index, statement, proof, openings) = &*HONEST;
    let (commitments, claims) = verify(index, statement, proof, LOG_ROWS).expect("a reduction");
    let pcs = pcs_claims(index, &commitments, &claims);
    let data = frame_for(index, statement, proof);
    let gas = CHAIN.proof_frame_execution(&data).expect("a frame");
    // The figures `AGENTS.md` quotes: 362 bytes of frame, `limits.execution` 15,898, 6,205 bytes of code.
    assert_eq!(
        (data.len(), gas, contract(LOG_ROWS, index).code.len()),
        (362, 15_898, 6_205)
    );
    let verified = CHAIN.leanpcs_verifier(&data, gas);
    assert!(verified.accepted);
    assert_eq!(verified.outcome.unwrap().execution + COLD_ACCOUNT_ACCESS, gas);
    assert!(!CHAIN.leanpcs_verifier(&data, gas - 1).accepted, "exactly the gas");
    let dependency = evm_link::frame::statement(&data).unwrap();
    let opened: Vec<(PcsClaim, Vec<u8>)> = pcs.iter().cloned().zip(openings.0.iter().cloned()).collect();
    assert!(pcs_claim::lean_pcs::block_proves(&dependency, &opened));
    let mut swapped = opened.clone();
    swapped.swap(0, 2);
    assert!(!pcs_claim::lean_pcs::block_proves(&dependency, &swapped));
    let mut changed = opened.clone();
    changed[1].0.value += F192::ONE;
    let other = pcs_claim::lean_pcs::pcs_statement(&changed.iter().map(|(c, _)| c.clone()).collect::<Vec<_>>());
    assert!(
        !pcs_claim::lean_pcs::block_proves(&other, &changed),
        "a claim that does not hold"
    );
}

/// The claims contract and the Rust verifier leave the same commitments and claims: on the honest input, on every
/// byte from the key on flipped at bit 0 and at bit 7 (key, statement, roots, every scalar: none leaves the honest
/// claims); the claim's two length bytes changed, or input of another length, revert.
#[test]
fn contract_is_the_verifier() {
    let (index, statement, proof) = honest();
    let data = input(&statement, &proof).unwrap();
    let expected = verify(&index, &statement, &proof, LOG_ROWS).expect("a reduction");
    assert_eq!(returned(&data), Some(expected.clone()));
    for byte in 2..INPUT_LEN {
        for bit in [0x01, 0x80] {
            let mut other = data.clone();
            other[byte] ^= bit;
            let (statement, proof) = parse(&other);
            let rust = verify(&index, &statement, &proof, LOG_ROWS).ok();
            assert!(rust.as_ref() != Some(&expected), "{byte} {bit}");
            assert_eq!(returned(&other), rust, "{byte} {bit}");
        }
    }
    for (k, m) in [(40, 32), (20, 40), (60, 40), (32, 64), (0x34, 0x14), (32, 0x41)] {
        let mut other = data.clone();
        other[..2].copy_from_slice(&[k, m]);
        assert_eq!(returned(&other), None, "{k} {m}");
    }
    for len in [0, 1, CLAIM_BYTES, INPUT_LEN - 1, INPUT_LEN + 1, INPUT_LEN + 32] {
        let mut other = data.clone();
        other.resize(len, 0);
        assert!(CHAIN.execute_pure(CLAIMS_AT, &other, AMPLE).output.is_none(), "{len}");
        assert!(CHAIN.execute_pure(PIOP, &other, AMPLE).output.is_none(), "{len}");
    }
}

/// A proof driven to `ζ + D_u D_v(s) = 0` by its `next_u`: the Rust verifier returns `Degenerate`, both contracts
/// revert, its frame is rejected whatever its statement (the honest one too); one value off it, they agree with the
/// Rust verifier again.
#[test]
fn a_degenerate_proof_reverts() {
    let (index, statement, proof) = honest();
    let mut stream = proof.stream.clone();
    stream[stream::NEXT] = crate::adversarial::degenerate_next_u(&index, &statement, &proof, LOG_ROWS);
    let degenerate = Proof { stream };
    assert_eq!(
        verify(&index, &statement, &degenerate, LOG_ROWS).err(),
        Some(quotient::scalar::VerifyError::Degenerate)
    );
    let data = input(&statement, &degenerate).unwrap();
    assert_eq!(returned(&data), None);
    assert!(CHAIN.execute_pure(PIOP, &data, AMPLE).output.is_none());
    let honest_pcs = rust_statement(&index, &statement, &proof).unwrap();
    for pcs in [honest_pcs, [0; 40]] {
        assert!(!accepts(&frame(&statement, &degenerate, &pcs).unwrap()));
    }
    let mut off = degenerate.clone();
    off.stream[stream::NEXT] += F192::ONE;
    let expected = verify(&index, &statement, &off, LOG_ROWS).expect("a reduction");
    assert_eq!(returned(&input(&statement, &off).unwrap()), Some(expected));
    assert!(accepts(&frame_for(&index, &statement, &off)));
}

/// The frame's attacks, against the honest proof: every byte of the statement changed; the claim's lengths, key
/// (the contract's address: another, or none) or message (the membership statement) changed; every transcript byte
/// flipped at bits 0 and 7. Each is rejected with the honest statement. With the statement the Rust verifier's claims
/// give for the changed frame, it is accepted exactly when the Rust verifier accepts, and those claims are not the
/// honest ones: the honest openings do not prove them (the block rejects).
#[test]
fn the_frames_attacks_are_rejected() {
    let (index, statement, proof, openings) = &*HONEST;
    let data = frame_for(index, statement, proof);
    assert!(accepts(&data));
    for byte in FRAME_STATEMENT {
        for bit in [0x01, 0x80] {
            let mut other = data.clone();
            other[byte] ^= bit;
            assert!(!accepts(&other), "statement byte {byte}");
        }
    }
    // The claim's lengths: `proof_start` rejects some (`52, 20`, `20, 40`); the others it takes give the contract a
    // 322-byte input (the frame less its statement, wherever the header puts it), which it rejects by its header.
    for (k, m) in [(52, 20), (20, 40), (60, 40), (32, 32), (32, 39), (32, 64)] {
        let mut other = data.clone();
        other[..2].copy_from_slice(&[k, m]);
        assert!(!accepts(&other), "{k} {m}");
    }
    // Another key: no code there, or the claims contract (which returns no statement).
    for key in [[0x77; 20], CLAIMS_AT.0.0] {
        let mut other = data.clone();
        other[2..22].copy_from_slice(&key);
        assert!(!accepts(&other));
    }
    let honest_opened: Vec<Vec<u8>> = openings.0.to_vec();
    let block_of_own = |other: &[u8]| {
        let input = [&other[..CLAIM_BYTES], &other[FRAME_STATEMENT.end..]].concat();
        let (statement, proof) = parse(&input);
        let (commitments, claims) = verify(index, &statement, &proof, LOG_ROWS).ok()?;
        let pcs = pcs_claims(index, &commitments, &claims);
        let opened: Vec<(PcsClaim, Vec<u8>)> = pcs.into_iter().zip(honest_opened.iter().cloned()).collect();
        Some((super::statement(index, &commitments, &claims), opened))
    };
    let mut proven_by_honest_openings = 0;
    for byte in (22..CLAIM_BYTES).chain(FRAME_STATEMENT.end..data.len()) {
        for bit in [0x01, 0x80] {
            let mut other = data.clone();
            other[byte] ^= bit;
            assert!(!accepts(&other), "byte {byte} bit {bit} with the honest statement");
            let own = block_of_own(&other);
            let mut with_own = other.clone();
            if let Some((pcs, _)) = &own {
                with_own[FRAME_STATEMENT].copy_from_slice(pcs);
            }
            assert_eq!(
                accepts(&with_own),
                own.is_some(),
                "byte {byte} bit {bit} with its own statement"
            );
            // A few of them all the way to the block: the honest openings prove none of the changed claims.
            if byte % 37 == 0
                && let Some((pcs, opened)) = own
            {
                assert!(!pcs_claim::lean_pcs::block_proves(&pcs, &opened), "byte {byte}");
                proven_by_honest_openings += 1;
            }
        }
    }
    assert!(proven_by_honest_openings > 8);
}

/// Every bit of every input byte from the key on: the claims contract leaves what the Rust verifier leaves, never the
/// honest proof's claims (no bit is outside the transcript or the claims), and the frame changed so is rejected with
/// the honest statement.
#[test]
fn every_input_bit_is_the_verifiers() {
    let (index, statement, proof) = honest();
    let data = input(&statement, &proof).unwrap();
    let pcs = rust_statement(&index, &statement, &proof).unwrap();
    let expected = verify(&index, &statement, &proof, LOG_ROWS).expect("a reduction");
    for byte in 2..INPUT_LEN {
        for bit in 0..8 {
            let mut other = data.clone();
            other[byte] ^= 1 << bit;
            let (statement, proof) = parse(&other);
            let rust = verify(&index, &statement, &proof, LOG_ROWS).ok();
            assert!(
                rust.as_ref() != Some(&expected),
                "{byte} {bit}: a bit the claims do not see"
            );
            assert_eq!(returned(&other), rust, "{byte} {bit}");
            let framed = [&other[..CLAIM_BYTES], &pcs, &other[CLAIM_BYTES..]].concat();
            assert!(!accepts(&framed), "{byte} {bit}: accepted");
        }
    }
}

/// A nonempty `piop_key` (any of the key's 12 bytes after the address nonzero): the frame is rejected, the PIOP and the
/// claims contract revert, and the Rust verifier rejects it (`VerifyError::Key`).
#[test]
fn a_nonempty_piop_key_is_rejected() {
    let (index, statement, proof) = honest();
    let data = frame_for(&index, &statement, &proof);
    let input = input(&statement, &proof).unwrap();
    for at in 22..34 {
        let mut other = data.clone();
        other[at] = 1;
        assert!(!accepts(&other), "frame byte {at}");
        let mut other = input.clone();
        other[at] = 0x80;
        assert!(
            CHAIN.execute_pure(PIOP, &other, AMPLE).output.is_none(),
            "input byte {at}"
        );
        assert_eq!(returned(&other), None, "input byte {at}");
        let mut keyed = statement;
        keyed.piop[at - 2] = 1;
        assert_eq!(
            verify(&index, &keyed, &proof, LOG_ROWS).err(),
            Some(quotient::scalar::VerifyError::Key),
            "{at}"
        );
    }
}

/// The init code deploys the contract with no argument and no value; the code deployed is the contract's, it fits
/// EIP-170, and it runs as deployed.
#[test]
fn deployment_and_size() {
    let (index, statement, proof) = honest();
    let contract = contract(LOG_ROWS, &index);
    let init = init_code(&contract);
    let mut chain = Chain::default();
    let long = [&init[..], &[0]].concat();
    for init in [&init[..init.len() - 1], &long[..]] {
        assert_eq!(chain.deploy(init).0, None, "{}", init.len());
    }
    let (_, created) = chain.run(DEPLOYER, TxKind::Create, &init, U256::from(1));
    assert_eq!(created, None);
    let (address, _) = deploy(&mut chain, &contract);
    let address = address.expect("a deployment");
    assert_eq!(chain.code(address), contract.code);
    assert!(contract.code.len() <= 24_576, "EIP-170: {}", contract.code.len());
    assert!(claims_contract(LOG_ROWS, &index).code.len() <= 24_576, "EIP-170");
    // A proof for the deployed address.
    let mut statement = statement;
    statement.piop = key_of(address.0.0);
    let data = input(&statement, &proof).unwrap();
    let output = chain.execute_pure(address, &data, AMPLE).output;
    assert_eq!(output.map(|o| o.len()), Some(40));
}

/// The v5z contracts' bytecode at the tests' circuit, pinned: the Keccak-256 of the contract's code and of the claims
/// contract's (re-pinned 2026-12-19: the PIOP contract of a leanPCS proof frame, `docs/frame.md`; again
/// for the key of 32 bytes, `k = 32`, and its empty `piop_key` checked; again for `h40` as SHAKE256-320; again
/// 2026-12-26 for the transcript's chain on the streaming sponge, its scalars absorbed from calldata).
#[test]
fn v5z_bytecode_is_pinned() {
    let hex = |code: &[u8]| -> String {
        primitives::hash::hash(code)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    };
    let index = CIRCUIT.2;
    let codes = [
        hex(&contract(LOG_ROWS, &index).code),
        hex(&claims_contract(LOG_ROWS, &index).code),
    ];
    assert_eq!(
        codes,
        [
            "319d27aef89343285ff7d37ad227e20f7f74ea3007284d15f38790c0b79527d5",
            "3770e96ff1549ffb63aeb4f1c8e52742a32d1f2fe3a65df9947f1da2478baaa1",
        ]
    );
}

/// `n` with a comma every three digits.
fn grouped(n: u64) -> String {
    let digits = n.to_string();
    let mut out = String::new();
    for (i, digit) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(digit);
    }
    out
}

/// What a proof frame costs (`bench.sh` reads its line `BENCH membership`):
/// `cargo test --release -p evm -- --ignored --nocapture --exact v5z::tests::gas_report`.
#[test]
#[ignore]
fn gas_report() {
    let (index, statement, proof, _) = self::proof(&mut StdRng::seed_from_u64(0x6A6), false);
    let data = frame_for(&index, &statement, &proof);
    let contract = contract(LOG_ROWS, &index);
    let execution = CHAIN.proof_frame_execution(&data).expect("a frame");
    assert!(CHAIN.leanpcs_verifier(&data, execution).accepted);
    let piop = execution - COLD_ACCOUNT_ACCESS;
    let zeros = data.iter().filter(|&&byte| byte == 0).count();
    println!(
        "frame data : {} bytes, {zeros} of them zero: claim 74 (lengths 2, key 32: the address and 12 zero bytes, msg 40), statement 40, transcript {} (roots 80, scalars {})",
        data.len(),
        TRANSCRIPT_LEN,
        TRANSCRIPT_LEN - 2 * ROOT_BYTES
    );
    println!("FIELD_MUL  : {}", contract.field_muls);
    println!(
        "chain      : {} hashes (the seed and the three steps), {} KECCAKF1600",
        contract.hashes, contract.permutations
    );
    let blocks = |len: usize| primitives::hash::permutations(evm_link::wire::TAG_BYTES + len);
    let vars = quotient::v5z::table_vars(LOG_ROWS);
    let claim_blocks: usize = (0..3).map(|k| blocks(evm_link::wire::lean_claim_len(vars[k]))).sum();
    println!(
        "KECCAKF1600: {claim_blocks} for the claims' h40, {} for the statement's",
        blocks(3 * evm_link::wire::H40_BYTES + 1)
    );
    println!("claims     : 3 (witness on W, wiring, copy on T)");
    println!(
        "code       : {} bytes (EIP-170 limit 24,576)",
        grouped(contract.code.len() as u64)
    );
    println!("memory     : {} words", contract.memory_words);
    let gas = proof_frame_gas(&data, execution);
    println!();
    println!("One leanPCS proof frame under EIP-8141 (EIP-7976's floor) with PCS_GAS, without FRAME_TX_INTRINSIC_COST");
    println!("and the per-frame costs:");
    println!("PIOP      {}  (its execution in the pure context)", grouped(piop));
    println!(
        "execution {}  (the frame's limits.execution: COLD_ACCOUNT_ACCESS 2,600 and the PIOP)",
        grouped(execution)
    );
    println!(
        "standard  {}  (the claim at 16/4 a byte, the proof at 16, execution, PCS_GAS)",
        grouped(gas.standard)
    );
    println!(
        "floor     {}  (64 a byte of the frame's data, PCS_GAS)",
        grouped(gas.floor)
    );
    println!("gas       {}", grouped(gas.total));
    println!(
        "BENCH membership calldata={} piop={piop} claims=3 total={}",
        TRANSCRIPT_LEN, gas.total
    );
    let (_, (init, deployment)) = deploy(&mut Chain::default(), &contract);
    println!(
        "Deployment: init code {} bytes; {} gas ({} without the 21,000)",
        init.len(),
        grouped(transaction_gas(&init, deployment)),
        grouped(transaction_gas(&init, deployment) - 21_000)
    );
}

/// A consumer of membership frames (`docs/frame.md`), for the membership contract at `piop`: it holds the tree's root
/// (storage slots 0 and 1, the root's first 32 bytes and its last 8, left-aligned), takes `y` as its whole calldata
/// (40 bytes, else it reverts), recomputes the frame's message `h40("membership-msg", y || root)` with `KECCAKF1600`
/// (one block: the tag's word, `y`, `root`) and builds the claim `32 || 40 || piop || 0^12 || msg`, which it would
/// test with `HASCLAIM(LEANPCS_VERIFIER, …)` (not modelled: it returns the claim).
fn consumer_code(piop: Address) -> Vec<u8> {
    use evm_link::op::{
        CALLDATASIZE, EQ, JUMPDEST, JUMPI, MLOAD, MSTORE, PUSH0, RETURN, REVERT, SLOAD, push, push_fixed, push_usize,
    };
    use evm_link::sponge::Sponge;
    const ROOT_AT: usize = 0x100;
    const CLAIM_AT: usize = 0x200;
    // `y` is the calldata, 40 bytes: else revert (jump past `PUSH1 dest, JUMPI` and the revert's three bytes).
    let mut code = [&[CALLDATASIZE][..], &push_usize(40), &[EQ]].concat();
    code.extend(
        [
            &push_fixed(code.len() + 6, 1)[..],
            &[JUMPI, PUSH0, PUSH0, REVERT, JUMPDEST],
        ]
        .concat(),
    );
    code.extend([&[PUSH0, SLOAD][..], &push_usize(ROOT_AT), &[MSTORE]].concat());
    code.extend([&push_usize(1)[..], &[SLOAD], &push_usize(ROOT_AT + 32), &[MSTORE]].concat());
    let mut sponge = Sponge::fresh(0);
    sponge.absorb_const(&quotient::statement::tag32(quotient::statement::MSG_TAG));
    sponge.absorb_calldata(0, 40);
    sponge.absorb_memory(ROOT_AT, 40);
    code.extend(sponge.finish());
    // The claim: `32, 40`, the address and 10 of the 12 zero bytes in one word; the message (the state's first 40
    // bytes) after the last two.
    let mut head = [0u8; 32];
    head[..2].copy_from_slice(&[32, 40]);
    head[2..22].copy_from_slice(&piop.0.0);
    code.extend([&push(&head)[..], &push_usize(CLAIM_AT), &[MSTORE]].concat());
    for at in [0, 32] {
        code.extend(
            [
                &push_usize(at)[..],
                &[MLOAD],
                &push_usize(CLAIM_AT + MSG_AT + at),
                &[MSTORE],
            ]
            .concat(),
        );
    }
    code.extend([&push_usize(MSG_AT + 40)[..], &push_usize(CLAIM_AT), &[RETURN]].concat());
    code
}

/// The consumer, given the honest proof's root in its storage and `y` in its calldata, rebuilds exactly the claim of
/// the frame `LEANPCS_VERIFIER` accepts; another `y` or another root gives another message, a `y` of another length
/// reverts.
#[test]
fn a_consumer_recomputes_the_message() {
    let (index, statement, proof, _) = &*HONEST;
    let secret = Secret::random(&mut StdRng::seed_from_u64(HONEST_SEED), DIRECTIONS);
    let (y, root) = (secret.y(), secret.root());
    assert_eq!(Statement::of(&y, &root, key_of(PIOP.0.0)), *statement);
    let data = frame_for(index, statement, proof);
    assert!(accepts(&data));
    let storage = |root: &[u8; 40]| {
        let mut last = [0; 32];
        last[..8].copy_from_slice(&root[32..]);
        [(0, root[..32].try_into().unwrap()), (1, last)]
    };
    let consumer = consumer_code(PIOP);
    let outcome = evm_link::machine::call(&consumer, &storage(&root), &y);
    assert_eq!(outcome.output.as_deref(), Some(&data[..MSG_AT + 40]));
    println!("the consumer's claim: {} gas of execution", outcome.execution);
    for at in [0, 39] {
        let (mut other_y, mut other_root) = (y, root);
        other_y[at] ^= 1;
        other_root[at] ^= 1;
        for (y, root) in [(other_y, root), (y, other_root)] {
            let output = evm_link::machine::call(&consumer, &storage(&root), &y)
                .output
                .expect("a claim");
            assert_eq!(output[MSG_AT..], quotient::statement::msg_of(&y, &root));
            assert_ne!(output[..], data[..MSG_AT + 40]);
        }
    }
    for len in [0, 32, 39, 41, 64] {
        let calldata: Vec<u8> = y.iter().copied().cycle().take(len).collect();
        assert_eq!(
            evm_link::machine::call(&consumer, &storage(&root), &calldata).output,
            None,
            "{len}"
        );
    }
}

/// The plain variant's contract (`contract_with(Variant::Plain, …)`) is its Rust verifier: on a small circuit of the
/// membership statement's shape (the message `h40("membership-node", x ‖ x)`, `2^17` rows), the honest plain proof's
/// frame is accepted and its statement proven by the three openings; every input bit flipped leaves what
/// `verify_with(Variant::Plain, …)` leaves, never the honest statement, and v5z's contract rejects the frame. The
/// code fits EIP-170 at every supported size.
#[test]
fn the_plain_contract_is_its_verifier() {
    use quotient::circuit::{Builder, Gates as _, Src, input_bits, public_words};
    use quotient::statement::{NODE_TAG, pair};
    use quotient::v5z::prover::prove_plain;
    use quotient::v5z::verifier::{open_plain, verify_with};
    use quotient::v5z::{MIN_LOG_ROWS, Variant};
    let plain = Variant::Plain;
    const ROWS: usize = 17;
    let mut b = Builder::new();
    let x: Vec<Src> = (0..320).map(|_| b.input()).collect();
    let digest = b.h40(NODE_TAG, &[&x[..], &x[..]].concat());
    let circuit = b.finish(ROWS, &public_words(&digest));
    let half = HalfCircuit::of(&circuit);
    let index = Index::new(&half);
    let commitment = index.commitment();
    let secret = [0x5c; 40];
    let statement = Statement {
        msg: pair(&secret, &secret),
        piop: key_of(PIOP.0.0),
    };
    let proved = prove_plain(
        &half,
        &index,
        &commitment,
        &statement,
        circuit.cells(&input_bits(&secret)),
    );
    let openings = open_plain(proved.tables, &proved.claims, &index);
    let rust = |statement: &Statement, proof: &Proof| {
        let (commitments, claims) = verify_with(plain, &commitment, statement, proof, ROWS).ok()?;
        Some(super::statement(&commitment, &commitments, &claims))
    };
    let pcs = rust(&statement, &proved.proof).expect("a reduction");
    let mut chain = Chain::default();
    chain.install(PIOP, &contract_with(plain, ROWS, &commitment).code);
    let data = frame(&statement, &proved.proof, &pcs).unwrap();
    assert!(chain.leanpcs_verifier(&data, AMPLE).accepted);
    let claims = pcs_claims(&commitment, &proved.commitments, &proved.claims);
    let opened: Vec<(PcsClaim, Vec<u8>)> = claims.into_iter().zip(openings.0).collect();
    assert!(pcs_claim::lean_pcs::block_proves(&pcs, &opened));

    let input = input(&statement, &proved.proof).unwrap();
    for byte in 2..INPUT_LEN {
        for bit in 0..8 {
            let mut other = input.clone();
            other[byte] ^= 1 << bit;
            let (statement, proof) = parse(&other);
            let expected = rust(&statement, &proof);
            assert_ne!(expected, Some(pcs), "{byte} {bit}");
            let output = chain.execute_pure(PIOP, &other, AMPLE).output;
            assert_eq!(
                output.map(|o| <[u8; 40]>::try_from(&o[..]).unwrap()),
                expected,
                "{byte} {bit}"
            );
        }
    }
    let mut zk = Chain::default();
    zk.install(PIOP, &contract(ROWS, &commitment).code);
    assert!(!zk.leanpcs_verifier(&data, AMPLE).accepted, "v5z's contract");
    for log_rows in MIN_LOG_ROWS..=plain.max_log_rows() {
        let size = contract_with(plain, log_rows, &commitment).code.len();
        assert!(size <= 24_576, "EIP-170 at 2^{log_rows}: {size}");
    }
}
