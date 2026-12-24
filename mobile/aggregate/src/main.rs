// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! `aggregate [--threads N] [--repeat N] [--memory full|medium|low|auto] [--low-memory] [--log-inv-rate R]
//! [--keep I,J,...] FILE...`: [`aggregate::run`] on the statement files. `--repeat` proofs after a first, cold one
//! (default 5; their median is reported), `--threads 0` (the default) leanVM's own count. `--memory` is the memory mode
//! (`dispatch::TieredProver::set_memory`; `full` by default, `--low-memory` is `--memory low`): the same proof, a lower
//! peak, slower; `auto` picks the fastest whose peak the system's available memory holds ([`auto`]). `--keep`
//! aggregates only those openings of each file, under their own statement (a measurement).

use aggregate::{MIN_LOG_INV_RATE, Memory};

#[global_allocator]
static ALLOCATOR: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;

fn main() {
    let (mut threads, mut repeat, mut memory, mut rate) = (0, 5, Memory::Full, MIN_LOG_INV_RATE);
    let mut keep: Option<Vec<usize>> = None;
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
            "--low-memory" => memory = Memory::Low,
            "--memory" => {
                memory = match args.next().as_deref() {
                    Some("full") => Memory::Full,
                    Some("medium") => Memory::Medium,
                    Some("low") => Memory::Low,
                    Some("auto") => auto(),
                    other => panic!("--memory: full, medium, low or auto, not {other:?}"),
                }
            }
            "--keep" => {
                let list = args.next().expect("--keep: a list");
                keep = Some(list.split(',').map(|i| i.parse().expect("--keep: indices")).collect());
            }
            _ => files.push(arg),
        }
    }
    assert!(
        !files.is_empty(),
        "usage: aggregate [--threads N] [--repeat N] [--memory full|medium|low|auto] [--low-memory] [--log-inv-rate R] \
         [--keep I,J,...] FILE..."
    );
    aggregate::run(&files, threads, repeat, memory, rate, keep.as_deref(), &mut |line| {
        println!("{line}")
    });
}

/// The fastest memory mode whose peak, at a node of 6 openings of `2^23` to `2^28` words, the system's available memory
/// (`MemAvailable`) holds with a margin: full (a 4.5 GB peak) from 6 GiB available, medium (3.2 GB) from 3.5 GiB (a
/// phone of 8 GB has about 3.7), low (1.6 GB) below, or where the system does not say (`docs/night/e2e.md`).
fn auto() -> Memory {
    let available = std::fs::read_to_string("/proc/meminfo").ok().and_then(|info| {
        let kb = info.lines().find_map(|line| line.strip_prefix("MemAvailable:"))?;
        kb.trim().trim_end_matches("kB").trim().parse::<u64>().ok()
    });
    match available.map(|kb| kb << 10) {
        Some(bytes) if bytes >= 6 << 30 => Memory::Full,
        Some(bytes) if bytes >= 7 << 29 => Memory::Medium,
        _ => Memory::Low,
    }
}
