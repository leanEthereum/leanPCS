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
//! [`run`] does it; the binary `aggregate` (`src/main.rs`) is its command line, and the iOS benchmark calls it
//! (`ios_bench`'s `lpq_aggregate_bench`).

use std::time::Instant;

use aggregation::{AggregateClaims, AggregateProof, OutputClaims, aggregate, unified_guest};
pub use dispatch::Memory;
use dispatch::TieredProver;
pub use lean_pcs_verifier::PcsClaim;
use lean_pcs_verifier::{STATEMENT_BYTES, statement as statement_of, verify};
/// The least rate exponent, the default.
pub use verifier::MIN_LOG_INV_RATE;

/// leanVM's `lean_vm::setup`: the thread pool with `threads` threads (0: leanVM's count), the tier, the guest compiled.
fn setup(threads: usize) {
    TieredProver::set_num_threads(threads);
    TieredProver::init();
    unified_guest();
}

/// leanVM's thread pool (`threads` threads, 0: leanVM's count) and tier, without the guest ([`compile_guest`]).
pub fn init(threads: usize) {
    TieredProver::set_num_threads(threads);
    TieredProver::init();
}

/// The guest compiled, once a process: one thread's work, on any thread, which a process that proves once can run
/// while it makes the openings (`mobile/e2e`).
pub fn compile_guest() {
    unified_guest();
}

/// One node's proof of statements.
pub struct Proved {
    pub claims: AggregateClaims,
    pub proof: AggregateProof,
}

/// One node of leanVM's `aggregation::aggregate` on `statements`, each its claims with their openings in its order
/// (no signatures, no children), at the rate exponent `rate`, in leanVM's low-memory mode if `low_memory`. The
/// openings are not checked first (the guest's execution fails on a false one). Panics if leanVM refuses.
pub fn prove(statements: &[Vec<(PcsClaim, Vec<u8>)>], low_memory: bool, rate: usize) -> Proved {
    TieredProver::set_low_memory(low_memory);
    let (claims, proof, _) = aggregate(&[], vec![], vec![], statements.to_vec(), None, OutputClaims::All, rate)
        .unwrap_or_else(|e| panic!("leanVM refuses to aggregate: {e}"));
    Proved { claims, proof }
}

impl Proved {
    pub fn bytes(&self) -> Vec<u8> {
        self.proof.to_bytes()
    }

    /// The Keccak-256 of the proof, in hex.
    pub fn print(&self) -> String {
        hex(&keccak256::hash(&self.bytes()))
    }

    /// Whether the proof verifies and attests exactly `statements`.
    pub fn proves(&self, statements: &[[u8; STATEMENT_BYTES]]) -> bool {
        let mut wanted = statements.to_vec();
        wanted.sort_unstable();
        wanted.dedup();
        self.claims.lean_pcs == wanted && self.proof.verify(&self.claims)
    }
}

/// A statement file's contents: the statement, and its claims with their openings, in its order.
struct Statement {
    statement: [u8; STATEMENT_BYTES],
    opened: Vec<(PcsClaim, Vec<u8>)>,
}

/// Reads and checks a statement file: each claim well-formed and its opening accepted by leanVM's verifier, the
/// statement leanVM's of the claims. Panics, saying why, otherwise. With `keep`, only those openings, in that order,
/// under their own statement (a measurement: what a statement of fewer claims costs to aggregate).
fn read(path: &str, keep: Option<&[usize]>) -> Statement {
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
    match keep {
        None => Statement { statement, opened },
        Some(keep) => {
            let opened: Vec<_> = keep.iter().map(|&i| opened[i].clone()).collect();
            let claims: Vec<PcsClaim> = opened.iter().map(|(c, _)| c.clone()).collect();
            let statement = statement_of(&claims).unwrap_or_else(|| panic!("{path}: 1 to 16 openings kept"));
            Statement { statement, opened }
        }
    }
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
pub fn peak_rss() -> u64 {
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

/// Aggregates the statement `files` in one node: `repeat` proofs after a first, cold one, on `threads` threads
/// (0: leanVM's count; the first call fixes it), at the rate exponent `rate`, in the memory mode `memory` (the same
/// proof in each). With `keep`, only those openings of each file, under their own statement. Each line of the report
/// goes to `emit`; returns the last, the summary. Panics, saying why, if a file is not well-formed, an opening is
/// rejected, or the proof does not verify. `BENCH_TRACING` set prints the last proof's trace tree.
pub fn run(
    files: &[String],
    threads: usize,
    repeat: usize,
    memory: Memory,
    rate: usize,
    keep: Option<&[usize]>,
    emit: &mut dyn FnMut(&str),
) -> String {
    let statements: Vec<Statement> = files.iter().map(|f| read(f, keep)).collect();
    for (file, s) in files.iter().zip(&statements) {
        let sizes: Vec<usize> = s.opened.iter().map(|(c, _)| c.n()).collect();
        emit(&format!(
            "{file}: {} openings ({} B; {sizes:?} variables), statement {} = leanVM's, every opening accepted by \
             leanVM's verifier",
            s.opened.len(),
            s.opened.iter().map(|(_, o)| o.len()).sum::<usize>(),
            hex(&s.statement)
        ));
    }
    let raw: Vec<Vec<(PcsClaim, Vec<u8>)>> = statements.iter().map(|s| s.opened.clone()).collect();
    let mut wanted: Vec<[u8; STATEMENT_BYTES]> = statements.iter().map(|s| s.statement).collect();
    wanted.sort_unstable();
    wanted.dedup();

    let clock = Instant::now();
    setup(threads);
    TieredProver::set_memory(memory);
    emit(&format!(
        "setup ({threads} threads asked, 0 for leanVM's count; memory {memory:?}; log inverse rate {rate}): {:.2} s, \
         peak RSS {:.2} GB",
        clock.elapsed().as_secs_f64(),
        peak_rss() as f64 / 1e9
    ));

    let mut times = Vec::new();
    let mut last: Option<(AggregateClaims, AggregateProof)> = None;
    bench_harness::init_tracing_from_env();
    for pass in 0..=repeat {
        // The trace tree of the last proof only.
        let _quiet = (pass < repeat).then(bench_harness::suppress_tracing);
        let clock = Instant::now();
        let (claims, proof, stats) = aggregate(&[], vec![], vec![], raw.clone(), None, OutputClaims::All, rate)
            .unwrap_or_else(|e| panic!("leanVM refuses to aggregate: {e}"));
        let secs = clock.elapsed().as_secs_f64();
        emit(&format!(
            "  proof {pass}{}: {secs:.3} s",
            if pass == 0 { " (cold)" } else { "" }
        ));
        if pass == 0 {
            emit(&format!(
                "  the guest: {} cycles, rows {:?} ({:?}), {} words committed",
                stats.cycles,
                stats.table_heights,
                isa::Stats::TABLES,
                stats.total_committed,
            ));
        }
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
    let summary = format!(
        "aggregated {} statements, {openings} openings: proof {} B (Keccak-256 {}), median of {repeat} {:.3} s, \
         verified in {:.1} ms; peak RSS {:.2} GB",
        statements.len(),
        bytes.len(),
        hex(&keccak256::hash(&bytes)),
        if times.is_empty() { f64::NAN } else { median(times) },
        1e3 * verified,
        peak_rss() as f64 / 1e9
    );
    emit(&summary);
    summary
}
