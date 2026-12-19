// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The v5z contract's tests: the PIOP contract of a leanPCS proof frame (`docs/night/eipfaithful.md`), on
//! `evm_link::machine`'s `LEANPCS_VERIFIER` (pure context, exact gas) and the block's check of its statement by the
//! claims' openings.

use std::sync::LazyLock;

use super::*;
use evm_link::frame::{COLD_ACCOUNT_ACCESS, proof_frame_gas, proof_start};
use evm_link::machine::{DEPLOYER, PcsFrame, transaction_gas};
use quotient::circuit::{LOG_ROWS, membership, membership_inputs};
use quotient::statement::{DEPTH, Secret, key_of};
use quotient::v5z::circuit::HalfCircuit;
use quotient::v5z::index::Index;
use quotient::v5z::prover::prove_with_seed;
use quotient::v5z::verifier::{Openings, label, open, verify, verify_openings};
use rand::{RngCore as _, SeedableRng as _, rngs::StdRng};
use revm::primitives::{TxKind, U256};

/// Where the tests' chain has the contract, the key of its proof frames.
const PIOP: Address = Address::with_last_byte(0x5c);
/// Where it has the claims contract.
const CLAIMS_AT: Address = Address::with_last_byte(0x5d);
/// Gas enough for any run of either contract.
const AMPLE: u64 = 1_000_000;

/// The deployed circuit on the half domain, its index and its commitment, made once for all the proofs.
static CIRCUIT: LazyLock<(HalfCircuit, Index, Commitment)> = LazyLock::new(|| {
    let circuit = HalfCircuit::of(&membership());
    let index = Index::new(&circuit);
    let commitment = Commitment::of(index.commit());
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

/// A full-size v5z membership proof for the contract at [`PIOP`], and its openings if `open_too` (checked).
fn proof(rng: &mut StdRng, open_too: bool) -> (Commitment, Statement, Proof, Option<Openings>) {
    let mut bytes = || std::array::from_fn(|_| rng.next_u64() as u8);
    let secret = Secret {
        x: bytes(),
        siblings: std::array::from_fn::<_, DEPTH, _>(|_| bytes()),
        directions: 0x5A3C_96F0,
    };
    let statement = secret.statement_for(key_of(PIOP.0.0));
    let (circuit, index, commitment) = &*CIRCUIT;
    let cells = membership().cells(&membership_inputs(&secret));
    let seed = std::array::from_fn(|_| rng.next_u64() as u8);
    let proved = prove_with_seed(circuit, index, commitment, &statement, &cells, &seed);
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

/// The tests' proof and its openings, made once for all of them.
static HONEST: LazyLock<(Commitment, Statement, Proof, Openings)> = LazyLock::new(|| {
    let (index, statement, proof, openings) = proof(&mut StdRng::seed_from_u64(0xE8), true);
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

/// The seed's layout is v5d's label: the name (14 bytes), the circuit's commitment, the resolved claim `32 || 64 ||
/// piop || y || root`.
#[test]
fn label_is_the_seeds_layout() {
    let some = Commitment {
        root: [0xa5; 40],
        ood: F192::new(1, 2, 3),
    };
    let statement = Statement {
        y: [0x11; 32],
        root: [0x22; 32],
        piop: [0x33; 32],
    };
    let claim = [&[32u8, 64][..], &statement.piop, &statement.y, &statement.root].concat();
    let expected = [NAME, &some.root, &element_bytes(some.ood), &claim].concat();
    assert_eq!(label(&some, &statement), expected);
    assert_eq!(statement.resolved_claim()[..], claim[..]);
    assert_eq!(NAME, b"membership-v5d");
}

/// `input` and `parse` are inverse, the frame is `claim || statement || transcript`, and the stream's layout is what
/// [`ROOT_SCALARS`] and [`INPUTS`] say.
#[test]
fn input_round_trips() {
    let (index, statement, proof) = honest();
    assert_eq!(proof.stream.len(), stream::LEN);
    let data = input(&statement, &proof).unwrap();
    assert_eq!((data.len(), INPUT_LEN, TRANSCRIPT_LEN), (346, 346, 248));
    assert_eq!(parse(&data), (statement, proof.clone()));
    let pcs = rust_statement(&index, &statement, &proof).unwrap();
    let framed = frame(&statement, &proof, &pcs).unwrap();
    assert_eq!(framed.len(), 98 + 40 + 248);
    assert_eq!(proof_start(&framed), Some(98));
    assert_eq!(evm_link::frame::statement(&framed), Some(pcs));
    assert_eq!([&framed[..98], &framed[138..]].concat(), data);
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
    assert!(!pcs_claim::lean_pcs::block_proves(&other, &changed), "a claim that does not hold");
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
    for (k, m) in [(64, 32), (20, 64), (60, 64), (0x34, 0x40), (32, 0x41)] {
        let mut other = data.clone();
        other[..2].copy_from_slice(&[k, m]);
        assert_eq!(returned(&other), None, "{k} {m}");
    }
    for len in [0, 1, 98, INPUT_LEN - 1, INPUT_LEN + 1, INPUT_LEN + 32] {
        let mut other = data.clone();
        other.resize(len, 0);
        assert!(CHAIN.execute_pure(CLAIMS_AT, &other, AMPLE).output.is_none(), "{len}");
        assert!(CHAIN.execute_pure(PIOP, &other, AMPLE).output.is_none(), "{len}");
    }
}

/// The `next_u` that makes the copy claim's denominator `ζ + D_u D_v(s)` vanish: `D_u D_v` is affine in it (`α`,
/// `s` drawn before it), read off the copy claim's last two coordinates (`ζ/(1 + ζ)`, `D_u D_v/(ζ + D_u D_v)`) at
/// two choices of it.
fn degenerate_next_u(index: &Commitment, statement: &Statement, proof: &Proof) -> F192 {
    let at = |next_u: F192| {
        let mut stream = proof.stream.clone();
        stream[stream::NEXT] = next_u;
        let (_, claims) = verify(index, statement, &Proof { stream }, LOG_ROWS).expect("a reduction");
        let point = &claims.copy.point;
        let (t, kappa) = (point[point.len() - 2], point[point.len() - 1]);
        let zeta = t * (F192::ONE + t).inv();
        (kappa * zeta * (F192::ONE + kappa).inv(), zeta)
    };
    let n1 = proof.stream[stream::NEXT];
    let n2 = n1 + F192::ONE;
    let ((d1, zeta), (d2, _)) = (at(n1), at(n2));
    n1 + (zeta + d1) * ((n1 + n2) * (d1 + d2).inv())
}

/// A proof driven to `ζ + D_u D_v(s) = 0` by its `next_u`: the Rust verifier returns `Degenerate`, both contracts
/// revert, its frame is rejected whatever its statement (the honest one too); one value off it, they agree with the
/// Rust verifier again.
#[test]
fn a_degenerate_proof_reverts() {
    let (index, statement, proof) = honest();
    let mut stream = proof.stream.clone();
    stream[stream::NEXT] = degenerate_next_u(&index, &statement, &proof);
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
    for byte in 98..138 {
        for bit in [0x01, 0x80] {
            let mut other = data.clone();
            other[byte] ^= bit;
            assert!(!accepts(&other), "statement byte {byte}");
        }
    }
    // The claim's lengths: `proof_start` rejects most; `k = 52, m = 44` keeps the length (the key `piop || 0 || y`'s
    // first 20 bytes, the message the rest), which the contract rejects.
    for (k, m) in [(52, 44), (20, 64), (60, 64), (32, 32), (32, 63)] {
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
        let end = 98;
        let input = [&other[..end], &other[end + 40..]].concat();
        let (statement, proof) = parse(&input);
        let (commitments, claims) = verify(index, &statement, &proof, LOG_ROWS).ok()?;
        let pcs = pcs_claims(index, &commitments, &claims);
        let opened: Vec<(PcsClaim, Vec<u8>)> = pcs.into_iter().zip(honest_opened.iter().cloned()).collect();
        Some((super::statement(index, &commitments, &claims), opened))
    };
    let mut proven_by_honest_openings = 0;
    for byte in (22..98).chain(138..data.len()) {
        for bit in [0x01, 0x80] {
            let mut other = data.clone();
            other[byte] ^= bit;
            assert!(!accepts(&other), "byte {byte} bit {bit} with the honest statement");
            let own = block_of_own(&other);
            let mut with_own = other.clone();
            if let Some((pcs, _)) = &own {
                with_own[98..138].copy_from_slice(pcs);
            }
            assert_eq!(accepts(&with_own), own.is_some(), "byte {byte} bit {bit} with its own statement");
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
            assert!(rust.as_ref() != Some(&expected), "{byte} {bit}: a bit the claims do not see");
            assert_eq!(returned(&other), rust, "{byte} {bit}");
            let framed = [&other[..98], &pcs, &other[98..]].concat();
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
        assert!(CHAIN.execute_pure(PIOP, &other, AMPLE).output.is_none(), "input byte {at}");
        assert_eq!(returned(&other), None, "input byte {at}");
        let mut keyed = statement;
        keyed.piop[at - 2] = 1;
        assert_eq!(verify(&index, &keyed, &proof, LOG_ROWS).err(), Some(quotient::scalar::VerifyError::Key), "{at}");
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
    let (_, created) = chain.run(DEPLOYER, TxKind::Create, &init, U256::from(1), &PcsFrame::default());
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
/// contract's (re-pinned 2026-12-19: the PIOP contract of a leanPCS proof frame, `docs/night/eipfaithful.md`; again
/// for the key of 32 bytes, `k = 32`, and its empty `piop_key` checked).
#[test]
fn v5z_bytecode_is_pinned() {
    let hex = |code: &[u8]| -> String { primitives::hash::hash(code).iter().map(|b| format!("{b:02x}")).collect() };
    let index = CIRCUIT.2;
    let codes = [hex(&contract(LOG_ROWS, &index).code), hex(&claims_contract(LOG_ROWS, &index).code)];
    assert_eq!(
        codes,
        [
            "7e7065ca87ee4eac5460fd52c7e57d30f1ba864066e416fb9a0b4f5058abe43e",
            "8729c2e873c8e14c158c8d977adf58c9343aea4b0bed586deb61574c2a3cd24f",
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
        "frame data : {} bytes, {zeros} of them zero: claim 98 (lengths 2, key 32: the address and 12 zero bytes, msg 64), statement 40, transcript {} (roots 80, scalars {})",
        data.len(),
        TRANSCRIPT_LEN,
        SCALAR_BYTES * INPUTS
    );
    println!("FIELD_MUL  : {}", contract.field_muls);
    println!("KECCAK256  : {} (transcript), 6 for the claims' hashes, 2 for the statement", contract.hashes);
    println!("claims     : 3 (witness on W, wiring, copy on T)");
    println!("code       : {} bytes (EIP-170 limit 24,576)", grouped(contract.code.len() as u64));
    println!("memory     : {} words", contract.memory_words);
    let gas = proof_frame_gas(&data, execution);
    println!();
    println!("One leanPCS proof frame under EIP-8141 (EIP-7976's floor) with PCS_GAS, without FRAME_TX_INTRINSIC_COST");
    println!("and the per-frame costs:");
    println!("PIOP      {}  (its execution in the pure context)", grouped(piop));
    println!("execution {}  (the frame's limits.execution: COLD_ACCOUNT_ACCESS 2,600 and the PIOP)", grouped(execution));
    println!("standard  {}  (the claim at 16/4 a byte, the proof at 16, execution, PCS_GAS)", grouped(gas.standard));
    println!("floor     {}  (64 a byte of the frame's data, PCS_GAS)", grouped(gas.floor));
    println!("gas       {}", grouped(gas.total));
    println!(
        "BENCH membership calldata={} piop={} claims=3 total={}",
        TRANSCRIPT_LEN,
        gas.total - evm_link::frame::PCS_GAS,
        gas.total
    );
    let (_, (init, deployment)) = deploy(&mut Chain::default(), &contract);
    println!(
        "Deployment: init code {} bytes; {} gas ({} without the 21,000)",
        init.len(),
        grouped(transaction_gas(&init, deployment)),
        grouped(transaction_gas(&init, deployment) - 21_000)
    );
}
