// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! A prepared guest from a zkDSL program, with the public input and the witness streams of its annotations
//! (`# public_input:`, `# witness <name>:`) and its class at the stock rate 2^-LOG_INV_RATE (`leanvm_rec_2::guest`).
//!
//! `cargo run --release -p leanvm_rec_2 --example zkdsl_guest -- SOURCE LOG_INV_RATE FILE`

use isa::Program;
use lean_vm_core::cpu::{from_scalar, to_scalar};
use leanvm_rec_2::guest::{self, Witness};
use primitives::field::F192;
use zkdsl_compiler::parse_const;

// `public_input` and `witness` are copied from crates/upstream/zkdsl_compiler/tests/suite/py_source.rs.

/// The `# public_input: <elt>, <elt>` annotation, if any.
pub(crate) fn public_input(src: &str) -> Option<[F192; 2]> {
    for line in src.lines() {
        if let Some(rest) = line.trim().strip_prefix("# public_input:") {
            let parts: Vec<&str> = rest.split(',').collect();
            assert_eq!(
                parts.len(),
                2,
                "`# public_input:` needs two field elements, got `{rest}`"
            );
            let elt = |s: &str| from_scalar(parse_const(s).unwrap_or_else(|e| panic!("bad public_input: {e}")));
            return Some([elt(parts[0]), elt(parts[1])]);
        }
    }
    None
}

/// The `# witness <name>: <elt>, …` annotations: one line per *entry*
/// (repeated lines with the same name are the stream's successive entries,
/// popped by successive `hint_witness` calls).
pub(crate) fn witness(src: &str) -> Vec<(String, Vec<Vec<F192>>)> {
    let mut streams: Vec<(String, Vec<Vec<F192>>)> = Vec::new();
    for rest in src.lines().filter_map(|l| l.trim().strip_prefix("# witness ")) {
        let (name, vals) = rest.split_once(':').expect("`# witness` needs `name: values`");
        let entry = vals
            .split(',')
            .map(|s| from_scalar(parse_const(s).unwrap_or_else(|e| panic!("bad witness value: {e}"))))
            .collect();
        match streams.iter_mut().find(|(stream, _)| stream == name.trim()) {
            Some((_, entries)) => entries.push(entry),
            None => streams.push((name.trim().to_string(), vec![entry])),
        }
    }
    streams
}

/// The prepared guest text of the zkDSL program `source` at the stock rate 2^-`log_inv_rate`.
pub fn prepare(source: &str, log_inv_rate: u64) -> Result<String, String> {
    let input = public_input(source)
        .unwrap_or([F192::ZERO; 2])
        .map(|word| to_scalar(&word));
    if input.iter().any(|word| word.c2 != 0) {
        return Err("each public input word has two limbs".into());
    }
    let witness: Witness = witness(source)
        .into_iter()
        .map(|(name, entries)| {
            let entries = entries
                .iter()
                .map(|entry| entry.iter().map(to_scalar).collect())
                .collect();
            (name, entries)
        })
        .collect();
    let program = zkdsl_compiler::compile(&zkdsl_compiler::parse(source)?);
    let class = guest::class(log_inv_rate, &Program::from(program.clone()), &witness, input)?;
    Ok(guest::write(&program, &witness, input, class))
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [source, log_inv_rate, file] = args.as_slice() else {
        return Err("usage: zkdsl_guest SOURCE LOG_INV_RATE FILE".into());
    };
    let log_inv_rate = log_inv_rate.parse().map_err(|e| format!("a rate's log inverse: {e}"))?;
    let source = std::fs::read_to_string(source).map_err(|e| format!("{source}: {e}"))?;
    std::fs::write(file, prepare(&source, log_inv_rate)?).map_err(|e| format!("{file}: {e}"))
}
