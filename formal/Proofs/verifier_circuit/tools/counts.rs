use leanvm_middle::circuit::Circuit;
use leanvm_verifier::Bytecode;
use leanvm_verifier_circuit::{
    Range, Shape,
    builder::{Val, record},
    circuit,
    class::OneHot,
    public_words, row_count,
    transcript::Transcript,
};
use std::{fs, path::Path};

fn words(path: &Path) -> Vec<u64> {
    let bytes = fs::read(path).expect("a vector");
    bytes
        .as_chunks::<8>()
        .0
        .iter()
        .map(|w| u64::from_le_bytes(*w))
        .collect()
}

/// The class in `dir` as `replay.rs` writes it, else the XOR bytecode at a small class.
fn class(dir: Option<&Path>) -> (Bytecode, Shape) {
    let Some(dir) = dir else {
        let mut code = [0u64; 16];
        code[3] = 1 << leanvm_verifier::layout::OP_XOR;
        let shape = Shape {
            log_memory: 7,
            table_log_heights: leanvm_verifier::layout::table_log_heights(&[3, 1, 0, 0, 0, 1]),
            log_inv_rate: 2,
        };
        return (Bytecode::new(&code).expect("XOR bytecode"), shape);
    };
    let code = words(&dir.join("code"));
    (Bytecode::new(&code).expect("a bytecode"), shape(dir))
}

fn shape(dir: &Path) -> Shape {
    let [log_memory, log_inv_rate, heights @ ..] = &words(&dir.join("shape"))[..] else {
        panic!("a shape")
    };
    Shape {
        log_memory: *log_memory,
        table_log_heights: heights.iter().map(|&h| h as usize).collect(),
        log_inv_rate: *log_inv_rate,
    }
}

fn public_input() -> [u8; 32] {
    std::array::from_fn(|i| i as u8)
}

/// The announced sizes of `shape` up to the row counts, then the circuit of the range of `shape` alone.
fn one_class(code: &Bytecode, shape: Shape) -> [Circuit; 2] {
    let (_, prefix, _) = record(|| {
        let input = public_words(&public_input());
        let mut t = Transcript::new(&[], code.fiat_shamir_iv(), input);
        let announcements = t.next_scalars(2 + leanvm_verifier::layout::N_TABLES);
        let pin = |x: Val, n| x.assert_eq(Val::constant(leanvm_verifier::E::new(n, 0, 0)));
        pin(announcements[0], shape.log_memory);
        pin(*announcements.last().unwrap(), shape.log_inv_rate);
        for ((&v, &height), floor) in announcements[1..]
            .iter()
            .zip(&shape.table_log_heights)
            .zip(leanvm_verifier::layout::TABLE_LOG_FLOORS)
        {
            row_count(v, &OneHot::new(height, height, height), floor);
        }
    });
    let (c, _) = circuit(code, &between(code, shape.clone(), shape)).expect("admissible shape");
    [prefix, c]
}

/// The classes between `low` and `high`, with the stack log of `high` as the capacity.
fn between(code: &Bytecode, low: Shape, high: Shape) -> Range {
    let capacity = high.layout(code).expect("an admitted class").stack_log;
    Range { low, high, capacity }
}

/// The program in `dir` and the range up to the class in the directory `bound`, or the range of the stack log
/// capacity `bound`.
fn range(dir: &Path, bound: &Path) -> (Bytecode, Range) {
    let (code, low) = class(Some(dir));
    let range = match bound.to_str().and_then(|bound| bound.parse().ok()) {
        Some(capacity) => Range::capacity(&code, capacity).expect("a capacity"),
        None => between(&code, low, shape(bound)),
    };
    (code, range)
}

fn summary(c: &Circuit) -> Vec<usize> {
    let mut counts = vec![
        c.permutations.len(),
        c.gates.len(),
        c.cells,
        c.constants.len(),
        c.public.len(),
    ];
    counts.extend(c.shuffles.iter().map(|s| {
        assert_eq!(s.from.len(), s.to.len());
        s.from.len()
    }));
    counts
}

fn wiring(c: &Circuit) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut word = |v: u64| bytes.extend(v.to_le_bytes());
    for g in &c.gates {
        for i in [g.a, g.b, g.c, g.d].into_iter().flatten() {
            word(i.into());
        }
    }
    for p in &c.permutations {
        for i in [p.input, p.output].into_iter().flatten() {
            word(i.into());
        }
    }
    for s in &c.shuffles {
        for &i in s.from.iter().chain(&s.to).flatten().flatten() {
            word(i.into());
        }
    }
    for &(i, v) in &c.constants {
        word(i.into());
        word(v);
    }
    for &i in &c.public {
        word(i.into());
    }
    bytes
}

/// Prints the counts of the circuit of a class or of a range, and writes its wiring.
fn main() {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let dirs: Vec<&Path> = args.iter().skip(1).map(Path::new).collect();
    let (counts, c) = match dirs[..] {
        [dir, bound] => {
            let (code, range) = range(dir, bound);
            let (c, _) = circuit(&code, &range).expect("an admitted range");
            (summary(&c), c)
        }
        _ => {
            let (code, shape) = class(dirs.first().copied());
            let [prefix, c] = one_class(&code, shape);
            ([summary(&prefix), summary(&c)].concat(), c)
        }
    };
    if let Some(path) = args.first() {
        fs::write(path, wiring(&c)).expect("circuit wiring");
    }
    println!("{}", counts.iter().map(usize::to_string).collect::<Vec<_>>().join(" "));
}
