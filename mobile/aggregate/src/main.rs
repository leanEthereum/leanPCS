// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! `aggregate [--threads N] [--repeat N] [--low-memory] [--log-inv-rate R] FILE...`: [`aggregate::run`] on the
//! statement files. `--repeat` proofs after a first, cold one (default 5; their median is reported), `--threads 0`
//! (the default) leanVM's own count. `--low-memory` is leanVM's low-memory mode
//! (`dispatch::TieredProver::set_low_memory`): the same proof, a lower peak, slower.

use aggregate::MIN_LOG_INV_RATE;

#[global_allocator]
static ALLOCATOR: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;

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
    aggregate::run(&files, threads, repeat, low_memory, rate, &mut |line| {
        println!("{line}")
    });
}
