// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The Keccak VM (docs/leanvm/univariate/KECCAK.md): leanVM 9d50c92a3's tables, proved by Flock on the Keccak-f
//! block with its structured terminal. Its contract against its Rust verifier, its stacks against leanPCS's `2^16` to
//! `2^32` words, and its gas.
//!
//! `cargo test --release -p leanvm_univariate --test keccak_vm`
//! `cargo test --release -p leanvm_univariate --test keccak_vm -- --ignored --nocapture keccak_gas_report`

use leanvm_statement::shapes::{PROGRAM_IV, WORKLOADS, by_xmss};
use leanvm_univariate::claims::Commitment;
use leanvm_univariate::contract::{GasReport, measure, parity, record_verifier, sample_stream};
use leanvm_univariate::verifier::layouts;
use leanvm_univariate::{KECCAK_MAIN, Shape};

/// The largest proof stack (`C1`, `C2`) of `shape`, in variables: leanPCS takes at most 32.
fn largest_stack(shape: &Shape) -> usize {
    layouts(shape)
        .iter()
        .filter(|(c, _)| *c != Commitment::Setup)
        .map(|(_, l)| l.vars)
        .max()
        .expect("stacks")
}

/// Run `f` on a thread with a deep stack: the code generator recurses along the graph.
fn deep<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(f)
        .expect("a thread")
        .join()
        .expect("no panic")
}

/// The contract computes what the Rust verifier computes, word for word, on sample streams: the claims it checks
/// declared and every value it checks (point claims, the PCS claims a contract checks; the smallest Keccak shape).
#[test]
fn keccak_contract_is_the_rust_verifier() {
    deep(|| {
        let shape = Shape::of(&by_xmss(32).shape);
        let recorded = record_verifier(&shape, KECCAK_MAIN);
        for seed in [1u64, 2] {
            let stream = sample_stream(recorded.stream_len, seed);
            parity(&shape, &PROGRAM_IV, &[0x5a; 32], &stream, KECCAK_MAIN);
        }
    });
}

/// The Keccak VM's stacks against leanPCS's: `q_flock` is `2^11` words a permutation (one Keccak-f block a `SHA3`
/// row), so the largest, `C1`, is `2^25` words at 32 signatures, `2^27` at 128, `2^28` at 400 and `2^30` at 1,000
/// (138,266 permutations, `2^29` words of `q_flock` alone): every stack of every workload is within leanPCS's `2^16`
/// to `2^32` words, and at least `2^23` (the setup's), above π1's floor (leanPCS's least, `2^16`), which then makes no
/// real stack larger.
#[test]
fn keccak_stacks_against_whir() {
    use pcs_claim::lean_pcs::{MAX_VARIABLES, MIN_VARIABLES};
    for workload in &WORKLOADS {
        let shape = Shape::of(&workload.shape);
        let vars: Vec<usize> = layouts(&shape).iter().map(|(_, l)| l.vars).collect();
        let largest = largest_stack(&shape);
        println!("xmss {}: stacks 2^{vars:?}, the largest proof stack 2^{largest}", workload.xmss);
        assert!(
            vars.iter().all(|&v| (MIN_VARIABLES..=MAX_VARIABLES).contains(&v) && v >= 23),
            "xmss {}: {vars:?}",
            workload.xmss
        );
        let want = match workload.xmss {
            32 => 25,
            128 => 27,
            400 => 28,
            1000 => 30,
            other => panic!("a workload of {other} signatures"),
        };
        assert_eq!(largest, want, "xmss {}", workload.xmss);
    }
}

fn row(label: &str, xmss: usize, report: &GasReport, stack: usize) -> String {
    let alone = report.transaction(false);
    let with = report.transaction(true);
    format!(
        "| {label} | {xmss} | 2^{stack} | {} | {} | {} | {} | {} / {} | {} / {} |",
        report.calldata_bytes,
        report.execution,
        report.field_muls,
        report.claims,
        alone.standard,
        alone.floor,
        with.standard,
        with.floor,
    )
}

fn phases(report: &GasReport) {
    for phase in &report.phases {
        println!("  {:>8}  {}", phase.gas, phase.phase);
    }
    for &(phase, bytes) in &report.stream_by_phase {
        println!("  stream {:>6} B  {}", bytes, phase);
    }
}

/// `cargo test --release -p leanvm_univariate --test keccak_vm -- --ignored --nocapture keccak_gas_report`
#[test]
#[ignore]
fn keccak_gas_report() {
    deep(|| {
        println!(
            "| configuration | signatures | largest stack | calldata B | execution | FIELD_MUL | claims | \
             standard / floor | with the frame of PCS claims and pcs_gas | (EIP-8141 frame transaction, EIP-7976 floor, \
             without FRAME_TX_INTRINSIC_COST and per-frame costs)"
        );
        println!("|---|---:|---:|---:|---:|---:|---:|---:|---:|");
        let mut details = Vec::new();
        // leanPCS commits up to 2^32 words (the previous PCS's 2^28 stopped C1 near 470 signatures).
        for workload in &WORKLOADS {
            let shape = Shape::of(&workload.shape);
            let report = measure(&shape, &PROGRAM_IV, KECCAK_MAIN);
            let stack = largest_stack(&shape);
            let label = if stack <= pcs_claim::lean_pcs::MAX_VARIABLES {
                "Keccak VM, Flock Keccak-f"
            } else {
                "Keccak VM, Flock Keccak-f [C1 over leanPCS's 2^32: infeasible]"
            };
            println!("{}", row(label, workload.xmss, &report, stack));
            if [128, 400].contains(&workload.xmss) {
                details.push((workload.xmss, report));
            }
        }
        for (name, report) in &details {
            println!(
                "\n### Keccak VM, {name} signatures: execution {} (code {} B)",
                report.execution, report.code_bytes
            );
            phases(report);
        }
    });
}
