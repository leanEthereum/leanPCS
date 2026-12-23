// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The iOS app's recursion benchmark on the host, to check its prints against `leanvm_rec`'s `tests/pipeline.rs` (and,
//! on a macOS host, to read its footprint step by step), π2's rows `PI2_ROWS` (8 by default, or 32) and its fold
//! `PI2_FOLD` (`values` by default, or `sumcheck`) as there:
//! `PI2_ROWS=32 REPEAT=3 cargo run --release -p ios_bench --example recursion -- <trace dir>`.

fn main() {
    let dir = std::env::args_os().nth(1).expect("a trace directory");
    let repeat = std::env::var("REPEAT").ok().and_then(|r| r.parse().ok()).unwrap_or(1);
    let summary = ios_bench::recursion::run(
        std::path::Path::new(&dir),
        leanvm_rec::circuit::compile::log_width_from_env(),
        leanvm_rec::pi2::verifier::Fold::from_env(),
        repeat,
        &mut |line| println!("{line}"),
    );
    println!("{summary}");
}
