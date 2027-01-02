#[path = "../../../../crates/leanvm/verifier_circuit/tests/support/cases.rs"]
mod cases;
#[path = "../../../../crates/leanvm/verifier_circuit/tests/support/program.rs"]
mod fixture;
#[allow(dead_code)]
#[path = "../../../../crates/leanvm/rec_2/src/guest.rs"]
mod guest;

use lean_vm_core::cpu::{prove, public_input_bytes};
use leanvm_verifier_circuit::{Range, Shape};
use primitives::field::F192;
use std::{env, fs, path::Path};

fn words(ws: &[u64]) -> Vec<u8> {
    ws.iter().flat_map(|w| w.to_le_bytes()).collect()
}

fn read_words(path: &Path) -> Vec<u64> {
    let bytes = fs::read(path).expect("a vector");
    bytes
        .as_chunks::<8>()
        .0
        .iter()
        .map(|w| u64::from_le_bytes(*w))
        .collect()
}

fn shape_words(shape: &Shape) -> Vec<u8> {
    let mut ns = vec![shape.log_memory, shape.log_inv_rate];
    ns.extend(shape.table_log_heights.iter().map(|&h| h as u64));
    words(&ns)
}

/// The fixture, or the prepared guest proved at the class that `class` holds as `lean_pi1_data class` writes it.
fn proved(args: &[String]) -> (&'static isa::Program, [u8; 32], Vec<u8>) {
    let [class, file] = args else {
        let (program, input) = (fixture::program(), fixture::input());
        let (proof, _) = prove(program, &[], input, 2).expect("honest proof");
        return (program, public_input_bytes(&input), proof);
    };
    let (compiled, witness, input, _) =
        guest::read(&fs::read_to_string(file).expect("a prepared guest")).expect("a guest text");
    let program: &'static _ = Box::leak(Box::new(isa::Program::from(compiled)));
    assert_eq!(
        program.stacked_bytecode(),
        read_words(&Path::new(class).join("code")),
        "the class program"
    );
    let [_, log_inv_rate, ..] = read_words(&Path::new(class).join("shape"))[..] else {
        panic!("a shape")
    };
    let field = |e: &leanvm_verifier::E| F192::new(e.c0, e.c1, e.c2);
    let witness: Vec<_> = witness
        .iter()
        .map(|(name, entries)| {
            (
                name.clone(),
                entries.iter().map(|e| e.iter().map(field).collect()).collect(),
            )
        })
        .collect();
    let input = input.map(|e| field(&e));
    let (proof, _) = prove(program, &witness, input, log_inv_rate as usize).expect("the guest's execution");
    (program, public_input_bytes(&input), proof)
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let dir = Path::new(&args[0]);
    let (program, public, proof) = proved(&args[1..]);
    let bytecode = program.bytecode();
    let summary = leanvm_verifier::verify_execution(bytecode, &public, &proof).expect("accepted proof");
    let shape = Shape::of(&summary);
    let capacity = shape.layout(bytecode).expect("the class").stack_log;
    let range = Range {
        low: shape.clone(),
        high: shape,
        capacity,
    };
    let mut claim = summary.bytecode_point.clone();
    claim.push(bytecode.evaluate(&claim).expect("bytecode claim"));
    let claim = claim.iter().flat_map(|e| [e.c0, e.c1, e.c2]).collect::<Vec<_>>();
    let (c, witness) =
        leanvm_verifier_circuit::build(bytecode, &range, &public, &proof).expect("honest circuit witness");
    let mut ports = public
        .chunks_exact(8)
        .map(|p| u64::from_be_bytes(p.try_into().unwrap()))
        .collect::<Vec<_>>();
    ports.extend(&claim);
    c.check(&witness, &ports).expect("circuit accepts");
    fs::write(dir.join("witness"), words(&witness)).unwrap();
    fs::write(dir.join("code"), words(program.stacked_bytecode())).unwrap();
    fs::write(dir.join("input"), public).unwrap();
    fs::write(dir.join("proof"), &proof).unwrap();
    fs::write(dir.join("claim"), words(&claim)).unwrap();
    fs::write(dir.join("shape"), shape_words(&range.high)).unwrap();
    let mut list = String::new();
    for case in cases::cases(bytecode, &range, public, &proof, &summary) {
        let verdict = cases::verdict(bytecode, &case);
        let at = dir.join("rejected").join(case.name);
        fs::create_dir_all(&at).unwrap();
        fs::write(at.join("input"), case.public_input).unwrap();
        fs::write(at.join("proof"), &case.proof).unwrap();
        fs::write(at.join("shape"), shape_words(&case.range.high)).unwrap();
        fs::write(at.join("witness"), words(&verdict.witness)).unwrap();
        let stock = if case.stock.is_some() { "reject" } else { "accept" };
        list += &format!("{} {stock} {} {}\n", case.name, verdict.read, verdict.satisfied);
    }
    fs::write(dir.join("rejected").join("list"), list).unwrap();
}
