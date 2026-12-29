// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The benchmarks' statement files (`mobile/aggregate`'s `.pcs`: the statement, then each claim and its opening),
//! checked by leanVM's own Rust binding `lean-pq` at `80f9566a`, not by this repository's vendored copy: each claim
//! decodes, each opening verifies, the claims' statement is the file's; then leanVM's aggregation proves the
//! statement, one node a file, and the aggregate, read back from its bytes, verifies as a proof of it.
//!
//! ```text
//! cargo run --release --manifest-path crates/leanvm_compat/Cargo.toml -- [--threads N] FILE.pcs...
//! ```

use lean_pq::{Aggregate, aggregate, leanpcs};
use std::time::Instant;

fn take<'a>(rest: &mut &'a [u8], len: usize, path: &str) -> &'a [u8] {
    assert!(rest.len() >= len, "{path}: cut short");
    let (head, tail) = rest.split_at(len);
    *rest = tail;
    head
}

fn number(rest: &mut &[u8], path: &str) -> usize {
    u32::from_le_bytes(take(rest, 4, path).try_into().unwrap()) as usize
}

/// A statement file: its statement, and its claims with their openings.
fn read(path: &str) -> (leanpcs::Statement, Vec<(leanpcs::Claim, Vec<u8>)>) {
    let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let mut rest = &bytes[..];
    let statement: leanpcs::Statement = take(&mut rest, leanpcs::STATEMENT_LEN, path).try_into().unwrap();
    let count = number(&mut rest, path);
    let mut opened = Vec::with_capacity(count);
    for i in 0..count {
        let len = number(&mut rest, path);
        let claim = leanpcs::Claim::from_bytes(take(&mut rest, len, path))
            .unwrap_or_else(|e| panic!("{path}: leanVM does not decode claim {i}: {e}"));
        let len = number(&mut rest, path);
        let opening = take(&mut rest, len, path).to_vec();
        claim.verify(&opening).unwrap_or_else(|e| panic!("{path}: leanVM rejects opening {i}: {e}"));
        opened.push((claim, opening));
    }
    assert!(rest.is_empty(), "{path}: bytes after the last opening");
    let claims: Vec<leanpcs::Claim> = opened.iter().map(|(c, _)| c.clone()).collect();
    assert_eq!(leanpcs::statement(&claims).expect("1 to 64 claims"), statement, "{path}: the statement");
    (statement, opened)
}

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let threads = match args.iter().position(|a| a == "--threads") {
        Some(i) => {
            let n = args[i + 1].parse().expect("a thread count");
            args.drain(i..i + 2);
            n
        }
        None => std::thread::available_parallelism().map_or(1, usize::from),
    };
    assert!(!args.is_empty(), "the statement files");
    lean_pq::setup(threads).expect("leanVM's setup");
    for path in &args {
        let (statement, opened) = read(path);
        println!("{path}: {} claims decoded, their openings and the statement verified by leanVM", opened.len());
        let start = Instant::now();
        let proof = aggregate(&[], &[], &[], &opened).unwrap_or_else(|e| panic!("{path}: leanVM's aggregation: {e}"));
        let time = start.elapsed();
        assert_eq!(proof.leanpcs_statements(), vec![statement], "{path}: the aggregate's statement");
        let bytes = proof.to_bytes();
        Aggregate::from_bytes(&bytes, &[], &[], &[statement]).unwrap_or_else(|e| panic!("{path}: the aggregate: {e}"));
        println!("{path}: aggregated by leanVM in {time:.2?}, {} bytes, verified as a proof of its statement", bytes.len());
    }
}
