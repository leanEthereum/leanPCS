// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The recursion with one setup commitment (`pi2::one_setup`, the prototype p3 of `docs/pareto.md`) end to end, from
//! a Keccak VM trace (`LEANVM_TRACE`; at 8 signatures `/data/par-trace/xmss8`, whose π1-rec4 proof is the committed
//! `keccak8_rec4.txt`), in S32's rows (`PI2_ROWS=32`) or D8t's:
//!
//! - π1's proof (its `C1` and `C2` opened), π2's with the line, `G`'s, `W`'s and `Q`'s openings verified by
//!   `lean_pcs_verifier`; `F`'s claim as π2's public data gives it is π1's own (its point and value), and `G`'s first
//!   block is `F`'s stack;
//! - the contract returns `pcs_statement` of exactly `C1`, `C2`, `G`, `W`, `Q` (the claims the openings prove), equal
//!   to the Rust verifier's word for word (parity); `LEANPCS_VERIFIER` accepts the frame with exactly its
//!   `limits.execution`; claims swapped, changed, missing or appended give another statement; every calldata byte
//!   flipped at bits 0 and 7 gives none of the honest statement; the frame's attacks are rejected;
//! - every stream byte flipped (bit 0) leaves a false claim (on `G`, `W` or `Q`, evaluated on the stacks, or a claim
//!   on another root) or is rejected;
//! - the gas (`BENCH` line), pinned at 8 signatures.
//!
//! `LEANVM_TRACE=/data/par-trace/xmss8 PI2_ROWS=32 cargo test --release -p leanvm_rec --test one_setup -- --ignored
//! --nocapture`

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use leanvm_rec::circuit::compile::{S32_LOG_WIDTH, log_width_from_env};
use leanvm_rec::pi2::contract::{self, calldata};
use leanvm_rec::pi2::one_setup::{self, Instance, RecordedOne};
use leanvm_rec::pipeline::{Options, Pipeline};
use leanvm_statement::field::E;
use leanvm_statement::transcript::Checks;
use pcs_claim::lean_pcs::PcsClaim;
use primitives::field::{F64, F192};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// The statement of `block` returned on `data`, and claims swapped, changed, missing or appended giving another;
/// calldata one byte longer or shorter reverts; every calldata byte flipped at bits 0 and 7 gives no statement of
/// `block`.
fn statement_and_calldata_attacks(code: &[u8], data: &[u8], block: &[PcsClaim]) {
    let statement_of = |b: &[PcsClaim]| pcs_claim::lean_pcs::pcs_statement(b);
    let returned = one_setup::run(code, data).expect("the honest proof returns");
    let ok = |b: &[PcsClaim]| statement_of(b) == returned;
    assert!(ok(block), "the honest statement");
    for (i, j) in [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (2, 4)] {
        let mut b = block.to_vec();
        b.swap(i, j);
        assert!(!ok(&b), "claims {i} and {j} swapped");
    }
    for k in 0..block.len() {
        let mut b = block.to_vec();
        b[k].value += F192::ONE;
        assert!(!ok(&b), "claim {k}'s value changed");
        let mut b = block.to_vec();
        b[k].point[3] += F192::ONE;
        assert!(!ok(&b), "claim {k}'s point changed");
        let mut b = block.to_vec();
        b[k].ood += F192::ONE;
        assert!(!ok(&b), "claim {k}'s out-of-domain answer changed");
        for at in [0usize, 31, 32, 39] {
            let mut b = block.to_vec();
            b[k].root[at] ^= 1;
            assert!(!ok(&b), "claim {k}'s root byte {at} changed");
        }
    }
    assert!(!ok(&block[..block.len() - 1]), "a claim missing");
    let mut b = block.to_vec();
    b.push(block[0].clone());
    assert!(!ok(&b), "a claim appended");
    assert_eq!(one_setup::run(code, &[data, &[0]].concat()), None, "one byte more");
    assert_eq!(one_setup::run(code, &data[..data.len() - 1]), None, "one byte less");
    let mut reverted = 0;
    for at in 0..data.len() {
        for bit in [0, 7] {
            let mut bad = data.to_vec();
            bad[at] ^= 1 << bit;
            match one_setup::run(code, &bad) {
                None => reverted += 1,
                Some(other) => assert_ne!(other, returned, "calldata byte {at} flipped at bit {bit}"),
            }
        }
    }
    println!(
        "statement and calldata attacks rejected; every one of {} calldata bytes flipped at 2 bits rejected ({reverted} reverted)",
        data.len()
    );
}

/// `LEANPCS_VERIFIER` against the honest frame `data`: its statement changed, cut, extended, the claim's lengths
/// changed, a zero key, a nonempty `piop_key`, another address: rejected.
fn frame_attacks(inst: &Instance, code: &[u8], data: &[u8]) {
    let ok = |d: &[u8]| one_setup::chain(code).leanpcs_verifier(d, contract::AMPLE).accepted;
    assert!(ok(data));
    let at = contract::STREAM_AT;
    for k in 0..40 {
        let mut bad = data.to_vec();
        bad[at + k] ^= 0x80;
        assert!(!ok(&bad), "statement byte {k} changed");
    }
    assert!(!ok(&data[..at + 39]), "cut inside the statement");
    assert!(!ok(&data[..data.len() - 1]), "the transcript cut");
    assert!(!ok(&[data, &[0]].concat()), "a byte appended");
    for (k, m) in [(52u8, 32u8), (20, 44), (32, 33), (60, 32), (20, 32)] {
        let mut bad = data.to_vec();
        bad[..2].copy_from_slice(&[k, m]);
        assert!(!ok(&bad), "claim lengths {k}, {m}");
    }
    let mut bad = data.to_vec();
    bad[2..22].fill(0);
    assert!(!ok(&bad), "a zero key");
    let input = [&data[..at], &data[at + 40..]].concat();
    for k in 22..at - 32 {
        let mut bad = data.to_vec();
        bad[k] = 1;
        assert!(!ok(&bad), "piop_key byte {k}");
        let mut bad = input.clone();
        bad[k] = 0x80;
        assert_eq!(one_setup::run(code, &bad), None, "piop_key byte {k}");
        assert_eq!(
            one_setup::verify(inst, &bad[..at], &bad[at..], Checks::Enforce).err(),
            Some(leanvm_statement::VerifierError::RecClaim),
            "piop_key byte {k}"
        );
    }
    let mut bad = data.to_vec();
    bad[21] ^= 1;
    assert!(!ok(&bad), "another PIOP address");
    println!("proof frame attacks rejected (40 statement bytes, cuts, lengths, key, a nonempty piop_key)");
}

#[test]
#[ignore]
fn one_setup_end_to_end() {
    let Some(dir) = std::env::var_os("LEANVM_TRACE") else {
        println!("LEANVM_TRACE is not set: nothing to prove");
        return;
    };
    vectors::deep(move || {
        pcs_claim::threads_from_env();
        parallel::init();
        let log_width = log_width_from_env();
        let rows = if log_width == S32_LOG_WIDTH { "S32" } else { "D8t" };
        let options = Options {
            log_width,
            fast: false,
            files: false,
            cut: None,
            one_setup: true,
        };
        let pipeline = Pipeline::new(std::path::Path::new(&dir), options).expect("a trace");
        println!("{}", pipeline.described);
        let g = pipeline.g.as_ref().expect("G");
        let pass = pipeline.prove(true, &|_| {});
        pipeline.check_replay(&pass);
        assert_eq!(pipeline.verify_openings(&pass), Ok(()), "G's, W's and Q's openings");
        // π1: `C1`'s and `C2`'s openings, verified.
        assert_eq!(pass.pi1.openings.len(), 2, "π1 opens C1 and C2");
        for o in &pass.pi1.openings {
            pcs_claim::lean_pcs::verify_claim(&o.claim(), &o.proof).expect("π1's opening");
        }
        // At 8 signatures π1's stream is the committed vector's: the gas below is on the committed proof.
        let vector = vectors::committed("keccak8_rec4");
        let at_vector = vector.shape == pipeline.shape && vector.public == pipeline.public;
        if at_vector {
            assert_eq!(vector.stream(), &pass.pi1.stream[..], "π1's stream is keccak8_rec4's");
            println!("π1's stream is the committed vector keccak8_rec4's");
        }

        let inst = pipeline.one_setup_instance().expect("one setup");
        let one = pass.one.as_ref().expect("the line");
        // `F`'s claim as π2's public data gives it is π1's (the vector's third claim, at the trace's shape).
        let f = one_setup::f_claim(inst.spec, inst.f_call, &one.reduced);
        if at_vector {
            let vf = PcsClaim::decode(&vector.claims[2]).expect("F's claim");
            assert_eq!(
                (f.0.iter().map(|&x| F192::from(x)).collect::<Vec<_>>(), F192::from(f.1)),
                (vf.point.clone(), vf.value),
                "F's claim is π1's"
            );
            // `G`'s first block is `F`'s stack: `F`'s claim holds on it.
            let mut point = vf.point.clone();
            point.resize(g.vars(), F192::ZERO);
            assert_eq!(
                primitives::multilinear::mle_eval(g.words(pipeline.quotient_setup()), &point),
                vf.value
            );
        }

        // The contract.
        let recorded: RecordedOne = one_setup::record_verifier(&inst);
        let code = one_setup::compile_verifier(&inst, &recorded, false).code;
        let (public_input, _) = leanvm_rec::pi2::adapt::public_values(&pass.public2);
        let claim = contract::claim_of(&public_input);
        let stream = pass.stream2.clone();
        let data = calldata(&claim, &stream);
        let opened = pipeline.opened(&pass);
        let block: Vec<PcsClaim> = opened.iter().map(|(c, _)| c.clone()).collect();
        assert_eq!(block.len(), 5, "C1, C2, G, W, Q");
        let expected = one_setup::expected_claims(&inst, &recorded, one, &stream);
        assert_eq!(&block[2..], &expected[..], "the contract's claims are the openings'");
        let hashes = leanvm_rec::pi2::verifier::claim_hashes(inst.spec, &stream);
        assert_eq!(
            hashes,
            block[..2]
                .iter()
                .map(|c| leanvm_rec::statement::claim_hash(&c.encode()))
                .collect::<Vec<_>>(),
            "the transcript's claim hashes are C1's and C2's"
        );
        let statement = one_setup::run(&code, &data).expect("the contract returns a statement");
        assert_eq!(
            statement,
            pcs_claim::lean_pcs::pcs_statement(&block),
            "the five claims' statement"
        );
        assert_eq!(Some(statement), pipeline.contract_statement(&pass));
        let words = one_setup::parity(&inst, &recorded, &claim, &stream);
        println!("parity: {words} words, the contract = the Rust verifier");
        assert!(
            pcs_claim::lean_pcs::block_proves(&statement, &opened),
            "the block proves the statement by the five openings"
        );
        let mut wrong = opened.clone();
        wrong[2].0.value += F192::ONE;
        assert!(
            !pcs_claim::lean_pcs::block_proves(&statement, &wrong),
            "G's claim changed: no proof"
        );
        statement_and_calldata_attacks(&code, &data, &block);

        // The frame and its gas.
        let framed = contract::frame(&data, &statement);
        let chain = one_setup::chain(&code);
        let execution = chain.proof_frame_execution(&framed).expect("a proof frame");
        assert!(
            chain.leanpcs_verifier(&framed, execution).accepted,
            "accepted with its exact gas"
        );
        assert!(
            !chain.leanpcs_verifier(&framed, execution - 1).accepted,
            "not with one less"
        );
        frame_attacks(&inst, &code, &framed);
        let with = contract::transaction_of(&framed, execution);
        let piop = execution - evm_link::frame::COLD_ACCOUNT_ACCESS;
        println!(
            "the proof frame: {} B (claim {}, statement 40, transcript {} B: the line {} B); PIOP {piop} (limits.execution \
             {execution}); with PCS_GAS: standard {}, floor {}: {}",
            framed.len(),
            contract::STREAM_AT,
            stream.len(),
            24 * (g.vars() - 1),
            with.standard,
            with.floor,
            with.total
        );
        println!(
            "pi2 stream keccak {}; G root {}; openings keccak {}; bytecode keccak {} ({} B; EIP-170: at most 24,576)",
            hex(&primitives::hash::hash(&stream)),
            hex(&g.root()),
            hex(&primitives::hash::hash(&pass.openings.proofs.concat())),
            hex(&primitives::hash::hash(&code)),
            code.len()
        );
        assert!(code.len() <= 24_576, "the contract fits EIP-170");
        println!(
            "BENCH one-setup rows={rows} frame={} calldata={} piop={piop} claims={} standard={} total={} code={}",
            framed.len(),
            stream.len(),
            block.len(),
            with.standard,
            with.total,
            code.len()
        );
        if at_vector && let Some((_, prints, gas)) = PINS.iter().find(|p| p.0 == rows) {
            assert_eq!(
                [
                    hex(&primitives::hash::hash(&stream)),
                    hex(&g.root()),
                    hex(&primitives::hash::hash(&pass.openings.proofs.concat())),
                    hex(&primitives::hash::hash(&code)),
                ],
                *prints,
                "{rows}: the proof and contract"
            );
            assert_eq!((execution, with.standard, with.total), *gas, "{rows}: the frame's gas");
            println!("{rows}: pinned");
        }
        drop(pass);

        // False statements: every stream byte flipped (bit 0) leaves a false claim or is rejected.
        let (proved, honest) = pipeline.prove_pi2(&vector_or(&pipeline, at_vector, &vector));
        let honest = honest.expect("the line");
        assert_eq!(proved.stream, stream, "the same proof");
        let [w_ood, q_ood] = honest.reduced.oods;
        let holds = |words: &[F64], (point, value): &(Vec<E>, E)| {
            let point: Vec<F192> = point.iter().map(|&x| x.into()).collect();
            pcs_claim::evaluate_lanes(words, &point) == F192::from(*value)
        };
        let (mut rejected, mut false_g, mut false_w, mut false_q, mut other_root) = (0, 0, 0, 0, 0);
        for at in 0..stream.len() {
            let mut bad = stream.clone();
            bad[at] ^= 1;
            let Ok((r, _)) = one_setup::verify(&inst, &claim, &bad, Checks::Enforce) else {
                rejected += 1;
                continue;
            };
            // Each claim on its own: on another root (W's, Q's), or false on its stack.
            let w_root = r.reduced.roots[0] != honest.reduced.roots[0] || r.reduced.oods[0] != w_ood;
            let q_root = r.reduced.roots[1] != honest.reduced.roots[1] || r.reduced.oods[1] != q_ood;
            let g_false = !holds(g.words(pipeline.quotient_setup()), &r.g);
            let w_false = !w_root && !holds(proved.witness.words(), &r.reduced.witness);
            let q_false = !q_root && !holds(proved.quotient.words(), &r.reduced.quotient);
            assert!(
                w_root || q_root || g_false || w_false || q_false,
                "stream byte {at} flipped: every claim holds"
            );
            other_root += usize::from(w_root || q_root);
            false_g += usize::from(g_false);
            false_w += usize::from(w_false);
            false_q += usize::from(q_false);
        }
        println!(
            "every one of {} stream bytes flipped: {rejected} rejected, {other_root} with a claim on another root; false \
             claims (each counted): G {false_g}, W {false_w}, Q {false_q}",
            stream.len()
        );
    });
}

/// π1's stream of the pipeline's trace (the committed vector's at 8 signatures).
fn vector_or(pipeline: &Pipeline, at_vector: bool, vector: &vectors::Vector) -> Vec<u8> {
    if at_vector {
        vector.stream().to_vec()
    } else {
        pipeline.prove(false, &|_| {}).pi1.stream
    }
}

/// The proof and contract at `keccak8_rec4` by rows: the Keccak-256 of π2's stream, `G`'s root, the Keccak-256 of the
/// openings (`G`, `W`, `Q`) and of the bytecode; the gas (`limits.execution`, standard, paid). Pinned 2026-12-27.
#[rustfmt::skip]
const PINS: &[(&str, [&str; 4], (u64, u64, u64))] = &[
    ("S32", [
        "c430513f8b7528f266985d0e01e37479c8265985e8128b741679ff104ed61ef8",
        "8919f1649da2fc7195f2baca5be9d92c53c42d357f6f0fe565664ae3d0dc41716695a4b1fa15e2c0",
        "75805cdc0e870246fd2314ca457e696f6728fdaa8ac00874128cc9eb347f53ad",
        "94ddc48bd0aa44a53e7060104e51ff7a837cc6b562d77279a9f4ad54bce560eb",
    ], (46_906, 78_290, 111_112)),
    ("D8t", [
        "08166a5cb737d130997cbaeb3a053604ea180eee4b9948eaf310835c3377aade",
        "70b53b236d655d84cf12fd8d99ffc1c84f74cfb4b833e8aeb3ab31b44240109d9685e57f10f8e884",
        "f7e3e0ebdc4546125ae21ca1a0acb43c9477a16478b1a3549af12d1a7d40dc42",
        "4cb13b6313483c1d292b305d98eef635b0396fb91f26abc36f47d7e3afda6a91",
    ], (29_200, 56_744, 95_752)),
];
