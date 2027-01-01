// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The iOS app's recursion benchmark on the host, to check its prints against `leanvm_rec_2`'s `tests/pipeline.rs` (and,
//! on a macOS host, to read its footprint step by step), π2's rows `PI2_ROWS` (8 by default, or 32) as there:
//! `PI2_ROWS=32 REPEAT=3 cargo run --release -p ios_bench --example recursion -- <prepared guest>`.

fn main() {
    let file = std::env::args_os().nth(1).expect("a prepared guest file");
    let repeat = std::env::var("REPEAT").ok().and_then(|r| r.parse().ok()).unwrap_or(1);
    let summary = ios_bench::recursion::run(
        std::path::Path::new(&file),
        leanvm_rec_2::circuit::compile::log_width_from_env(),
        repeat,
        &mut |line| println!("{line}"),
    );
    println!("{summary}");
}
