// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The iOS app's benchmark on the host, to check it against `quotient`'s `v5z_bench` (same digests):
//! `REPEAT=3 cargo run --release -p ios_bench --example run`.

fn main() {
    let repeat = std::env::var("REPEAT").ok().and_then(|r| r.parse().ok()).unwrap_or(1);
    ios_bench::run(repeat, &mut |line| println!("{line}"));
}
