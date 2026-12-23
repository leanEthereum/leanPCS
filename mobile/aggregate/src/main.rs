// Part of this repository. MIT OR Apache-2.0; see AGENTS.md. leanVM's aggregation (https://github.com/leanEthereum/leanVM,
// branch `lean-pcs-zk-for-free`, vendored in `crates/upstream`), called as its API `lean_vm` calls it.
//! Aggregates leanPCS statements, each with the openings of its claims, into one leanVM proof: what the block's
//! recursive proof does for the proof frames of this repository's benchmarks.
//!
//! A statement file (`pcs_claim::lean_pcs::statement_file`) holds the 40-byte statement a PIOP contract returned, the
//! number of claims, then each claim's bytes and its opening's, each after its length (`u32`, little-endian). Each
//! opening is checked with leanVM's `lean_pcs_verifier::verify`, and each statement with leanVM's
//! `lean_pcs_verifier::statement` against the file's 40 bytes: the statement the contract returns is the one leanVM's
//! proof attests. Then one node of leanVM's `aggregation::aggregate` proves every statement (no signatures, no
//! children), timed apart from the setup, and its proof is verified against the statements.
//!
//! `aggregate [--threads N] [--repeat N] [--low-memory] [--log-inv-rate R] FILE...`: `--repeat` proofs after a first,
//! cold one (default 5; their median is reported), `--threads 0` (the default) leanVM's own count. `--low-memory` is
//! leanVM's low-memory mode (`dispatch::TieredProver::set_low_memory`): the same proof, a lower peak, slower.

use std::time::Instant;

use aggregation::{AggregateClaims, AggregateProof, OutputClaims, aggregate, unified_guest};
use dispatch::TieredProver;
use lean_pcs_verifier::{PcsClaim, STATEMENT_BYTES, statement as statement_of, verify};
use verifier::MIN_LOG_INV_RATE;

#[global_allocator]
static ALLOCATOR: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;

/// leanVM's `lean_vm::setup`: the thread pool with `threads` threads (0: leanVM's count), the tier, the guest compiled.
fn setup(threads: usize) {
    TieredProver::set_num_threads(threads);
    TieredProver::init();
    unified_guest();
}

/// A statement file's contents: the statement, and its claims with their openings, in its order.
struct Statement {
    statement: [u8; STATEMENT_BYTES],
    opened: Vec<(PcsClaim, Vec<u8>)>,
}

/// Reads and checks a statement file: each claim well-formed and its opening accepted by leanVM's verifier, the
/// statement leanVM's of the claims. Panics, saying why, otherwise.
fn read(path: &str) -> Statement {
    let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let mut rest = &bytes[..];
    let statement: [u8; STATEMENT_BYTES] = take(&mut rest, STATEMENT_BYTES, path).try_into().expect("40 bytes");
    let count = number(&mut rest, path);
    let mut opened = Vec::with_capacity(count);
    for i in 0..count {
        let len = number(&mut rest, path);
        let claim = PcsClaim::decode(take(&mut rest, len, path))
            .unwrap_or_else(|| panic!("{path}: claim {i} is not well-formed"));
        let len = number(&mut rest, path);
        let opening = take(&mut rest, len, path).to_vec();
        assert!(
            verify(&claim, &opening),
            "{path}: leanVM's verifier rejects opening {i}"
        );
        opened.push((claim, opening));
    }
    assert!(rest.is_empty(), "{path}: bytes after the last opening");
    let claims: Vec<PcsClaim> = opened.iter().map(|(c, _)| c.clone()).collect();
    assert_eq!(
        statement_of(&claims),
        Some(statement),
        "{path}: leanVM's statement of the claims is not the file's"
    );
    Statement { statement, opened }
}

/// The next `n` bytes of `rest`.
fn take<'a>(rest: &mut &'a [u8], n: usize, path: &str) -> &'a [u8] {
    assert!(rest.len() >= n, "{path}: cut short");
    let (head, tail) = rest.split_at(n);
    *rest = tail;
    head
}

/// The next number of `rest`: a `u32`, little-endian.
fn number(rest: &mut &[u8], path: &str) -> usize {
    u32::from_le_bytes(take(rest, 4, path).try_into().expect("4 bytes")) as usize
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The process's peak resident memory, in bytes.
fn peak_rss() -> u64 {
    // SAFETY: `getrusage` writes only into the zeroed `rusage` it is given.
    let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
    unsafe { libc::getrusage(libc::RUSAGE_SELF, &raw mut usage) };
    // Bytes on Apple's systems, KiB elsewhere.
    let max = usage.ru_maxrss as u64;
    if cfg!(target_vendor = "apple") { max } else { max << 10 }
}

fn median(mut x: Vec<f64>) -> f64 {
    x.sort_by(f64::total_cmp);
    x[x.len() / 2]
}

fn main() {
    let (mut threads, mut repeat, mut low_memory, mut rate) = (0, 5, false, MIN_LOG_INV_RATE);
    let mut files = Vec::new();
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        let mut value = |name: &str| -> usize {
            let v = args.next().unwrap_or_else(|| panic!("{name}: a value"));
            v.parse().unwrap_or_else(|_| panic!("{name}: a number, not {v}"))
        };
        match arg.as_str() {
            "--threads" => threads = value("--threads"),
            "--repeat" => repeat = value("--repeat"),
            "--log-inv-rate" => rate = value("--log-inv-rate"),
            "--low-memory" => low_memory = true,
            _ => files.push(arg),
        }
    }
    assert!(
        !files.is_empty(),
        "usage: aggregate [--threads N] [--repeat N] [--low-memory] [--log-inv-rate R] FILE..."
    );

    let statements: Vec<Statement> = files.iter().map(|f| read(f)).collect();
    for (file, s) in files.iter().zip(&statements) {
        println!(
            "{file}: {} openings ({} B), statement {} = leanVM's, every opening accepted by leanVM's verifier",
            s.opened.len(),
            s.opened.iter().map(|(_, o)| o.len()).sum::<usize>(),
            hex(&s.statement)
        );
    }
    let raw: Vec<Vec<(PcsClaim, Vec<u8>)>> = statements.iter().map(|s| s.opened.clone()).collect();
    let mut wanted: Vec<[u8; STATEMENT_BYTES]> = statements.iter().map(|s| s.statement).collect();
    wanted.sort_unstable();
    wanted.dedup();

    let clock = Instant::now();
    setup(threads);
    TieredProver::set_low_memory(low_memory);
    println!(
        "setup ({threads} threads asked, 0 for leanVM's count; low memory {low_memory}; log inverse rate {rate}): {:.2} s, \
         peak RSS {:.2} GB",
        clock.elapsed().as_secs_f64(),
        peak_rss() as f64 / 1e9
    );

    let mut times = Vec::new();
    let mut last: Option<(AggregateClaims, AggregateProof)> = None;
    for pass in 0..=repeat {
        let clock = Instant::now();
        let (claims, proof, _) = aggregate(&[], vec![], vec![], raw.clone(), None, OutputClaims::All, rate)
            .unwrap_or_else(|e| panic!("leanVM refuses to aggregate: {e}"));
        let secs = clock.elapsed().as_secs_f64();
        println!("  proof {pass}{}: {secs:.3} s", if pass == 0 { " (cold)" } else { "" });
        if pass > 0 {
            times.push(secs);
        }
        last = Some((claims, proof));
    }
    let (claims, proof) = last.expect("a proof");
    assert_eq!(claims.lean_pcs, wanted, "the proof's statements are the files'");
    let clock = Instant::now();
    assert!(proof.verify(&claims), "the proof verifies");
    let verified = clock.elapsed().as_secs_f64();
    let openings: usize = statements.iter().map(|s| s.opened.len()).sum();
    let bytes = proof.to_bytes();
    println!(
        "aggregated {} statements, {openings} openings: proof {} B (Keccak-256 {}), median of {repeat} {:.3} s, \
         verified in {:.1} ms; peak RSS {:.2} GB",
        statements.len(),
        bytes.len(),
        hex(&keccak256::hash(&bytes)),
        if times.is_empty() { f64::NAN } else { median(times) },
        1e3 * verified,
        peak_rss() as f64 / 1e9
    );
}
