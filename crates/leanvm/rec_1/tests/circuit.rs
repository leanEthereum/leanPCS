// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! A small circuit exercises chained Keccak-f calls, field gates, packed elements, two shuffles and the public
//! ports. The tests check honest openings and rejection of inconsistent tables and streams.

#[path = "lean/layout.rs"]
mod layout;

use layout::layout_words;
use leanvm_rec_1::circuit::{Cell, Circuit, Ext, Gate, Permutation, Shuffle};
use leanvm_rec_1::prover::tables::Tables;
use leanvm_rec_1::prover::{Memory, prove as prove_tables};
use leanvm_rec_1::setup::{INPUT_PORTS, Setup, serialized, words_mut};
use leanvm_rec_1::verifier::{Proof, accepts, claims};
use leanvm_statement::VerifierError;
use leanvm_statement::field::E;
use leanvm_statement::multilinear::{dot, eq_kernel};
use packed_chi::{LANES, PACK};
use primitives::field::F64;
use primitives::hash::keccak_f;
use rand::{RngCore, SeedableRng, rngs::StdRng};
use std::array::from_fn;
use std::{env, fs, path::Path};

/// Variables of the bytecode.
const BYTECODE_VARS: usize = 4;

struct Build {
    circuit: Circuit,
    witness: Vec<u64>,
    zero: Cell,
    rng: StdRng,
}

impl Build {
    fn cell(&mut self, word: u64) -> Cell {
        self.witness.push(word);
        self.circuit.cells += 1;
        self.circuit.cells as Cell - 1
    }

    fn constant(&mut self, word: u64) -> Cell {
        let cell = self.cell(word);
        self.circuit.constants.push((cell, word));
        cell
    }

    fn element(&mut self, x: E) -> Ext {
        [self.cell(x.c0), self.cell(x.c1), self.cell(x.c2)]
    }

    fn word(&self, cell: Cell) -> Ext {
        [cell, self.zero, self.zero]
    }

    fn value(&self, x: Ext) -> E {
        E::new(
            self.witness[x[0] as usize],
            self.witness[x[1] as usize],
            self.witness[x[2] as usize],
        )
    }

    fn gate(&mut self, a: Ext, b: Ext, c: Ext) -> Ext {
        let d = self.element(self.value(a) * self.value(b) + self.value(c));
        self.circuit.gates.push(Gate { a, b, c, d });
        d
    }

    fn keccak(&mut self, input: [Cell; LANES]) -> [Cell; LANES] {
        let mut state = input.map(|c| self.witness[c as usize]);
        keccak_f(&mut state);
        let output = state.map(|word| self.cell(word));
        self.circuit.permutations.push(Permutation { input, output });
        output
    }
}

/// Where the false tables change the honest ones.
struct Sample {
    circuit: Circuit,
    witness: Vec<u64>,
    bytecode: Vec<u64>,
    /// The pack row of `d3`, whose low limb is also a Keccak lane.
    d3: Ext,
}

/// Gate rows 0 through 5 produce `d1` through `d6`, with `d4 = (c, c, c')` and `d6 = o3[1] · 1 + d1`. The last three
/// outputs have no other use. In each half, shuffle 0 occupies rows 0 through 2 and shuffle 1 occupies row 3.
fn sample() -> Sample {
    let mut b = Build {
        circuit: Circuit::default(),
        witness: Vec::new(),
        zero: 0,
        rng: StdRng::seed_from_u64(7),
    };
    b.zero = b.constant(0);
    let one = b.constant(1);
    let k = b.word(one);
    let zero = [b.zero; 3];
    let state: [Cell; LANES] = from_fn(|_| {
        let word = b.rng.next_u64();
        b.cell(word)
    });
    let o1 = b.keccak(state);
    let o2 = b.keccak(o1);
    let x = E::new(b.rng.next_u64(), b.rng.next_u64(), b.rng.next_u64());
    let x = b.element(x);
    let d1 = b.gate(b.word(o2[0]), x, b.word(o1[3]));
    let d2 = b.gate(d1, d1, k);
    let d3 = b.gate(b.word(o2[1]), b.word(o2[2]), zero);
    let mut lanes = o2;
    lanes[5] = d3[0];
    let o3 = b.keccak(lanes);
    let (c, c_other) = (b.rng.next_u64(), b.rng.next_u64());
    let (c, c_other) = (b.cell(c), b.cell(c_other));
    b.gate([c, c, c_other], k, zero);
    b.gate(d2, x, b.word(o3[0]));
    b.gate(b.word(o3[1]), k, d1);

    // Only the mask constrains the high limbs of this word. Its output has no other use.
    let single = b.cell(13);
    b.gate(b.word(single), k, zero);

    let from: Vec<[Ext; 2]> = (0..3).map(|i| [b.word(o1[i]), d1]).collect();
    let to: Vec<[Ext; 2]> = [2, 0, 1]
        .into_iter()
        .map(|i| {
            let [f, g] = from[i].map(|x| b.value(x));
            [b.element(f), b.element(g)]
        })
        .collect();
    b.circuit.shuffles.push(Shuffle { from, to });
    let word = b.rng.next_u64();
    let (lone, element) = (b.cell(word), b.element(E::new(word, 0, 0)));
    let copy_of_one = b.element(E::new(1, 0, 0));
    let row = [x, d2];
    let independent = row.map(|cells| b.element(b.value(cells)));
    b.circuit.shuffles.push(Shuffle {
        from: vec![[element, k], row],
        to: vec![[b.word(lone), copy_of_one], independent],
    });

    let bytecode: Vec<u64> = (0..1 << BYTECODE_VARS).map(|_| b.rng.next_u64()).collect();
    let mut point = vec![b.value(d2)];
    point.extend((1..BYTECODE_VARS).map(|_| E::new(b.rng.next_u64(), b.rng.next_u64(), b.rng.next_u64())));
    let value = dot(
        &eq_kernel(&point),
        &bytecode.iter().map(|&w| E::new(w, 0, 0)).collect::<Vec<_>>(),
    );
    let mut public: Vec<Cell> = o3[..INPUT_PORTS].to_vec();
    public.extend(d2);
    for &p in &point[1..] {
        public.extend(b.element(p));
    }
    public.extend(b.element(value));
    b.circuit.public = public;
    Sample {
        circuit: b.circuit,
        witness: b.witness,
        bytecode,
        d3,
    }
}

fn public(circuit: &Circuit, witness: &[u64]) -> Vec<u64> {
    circuit.public.iter().map(|&c| witness[c as usize]).collect()
}

fn operand(tables: &Tables, x: usize, row: usize) -> E {
    let limb = |j: usize| tables.operands[x][j][row].0;
    E::new(limb(0), limb(1), limb(2))
}

fn set(tables: &mut Tables, x: usize, row: usize, value: E) {
    for (j, limb) in [value.c0, value.c1, value.c2].into_iter().enumerate() {
        tables.operands[x][j][row] = F64(limb);
    }
}

/// A change of the honest tables.
type Change = Box<dyn Fn(&mut Tables)>;

/// The proof and its public input, the first four public values of the tables.
fn prove(setup: &Setup, tables: Tables) -> (Proof, [u8; 32]) {
    let input: Vec<u8> = tables.ports[..INPUT_PORTS]
        .iter()
        .flat_map(|p| p.c0.to_be_bytes())
        .collect();
    (prove_tables(setup, tables, |_| ()).0, input.try_into().unwrap())
}

#[test]
fn honest_proofs_verify_and_false_tables_are_rejected() {
    let sample = sample();
    let circuit = &sample.circuit;
    assert_eq!(
        circuit.check(&sample.witness, &public(circuit, &sample.witness)),
        Ok(())
    );
    let setup = Setup::new(circuit, &sample.bytecode, b"a shape", Memory::Low);
    let honest = || Tables::new(&setup, &sample.witness);
    let (proof, input) = prove(&setup, honest());
    assert!(accepts(&setup.layout, &setup.iv, &input, &proof));

    for memory in [Memory::Fast, Memory::Files] {
        let other = Setup::new(circuit, &sample.bytecode, b"a shape", memory);
        let (other_proof, _) = prove(&other, Tables::new(&other, &sample.witness));
        assert_eq!(other_proof.stream, proof.stream);
        assert_eq!(other_proof.openings, proof.openings);
    }
    let mut other_iv = setup.iv;
    other_iv[0] ^= 1;
    let mut other_input = input;
    other_input[0] ^= 1;
    assert!(!accepts(&setup.layout, &other_iv, &input, &proof));
    assert!(!accepts(&setup.layout, &setup.iv, &other_input, &proof));
    let mut long = proof.stream.clone();
    long.push(0);
    for (stream, error) in [
        (&proof.stream[..proof.stream.len() - 1], VerifierError::StreamExhausted),
        (long.as_slice(), VerifierError::StreamNotConsumed),
    ] {
        assert_eq!(claims(&setup.layout, &setup.iv, &input, stream).unwrap_err(), error);
    }

    let half = setup.records.len() / 2;
    let packs = setup.layout.packs;
    let table = packs.tables()[0];
    let packed_word = table.column(1) + table.row(9, 4, 3, 21);
    let output_lane = packs.b_words() + (LANES + 3) * packs.calls() + 1;
    let pack_row = setup.packed.iter().position(|&t| t == sample.d3).expect("d3 is packed");
    let cases: Vec<(&str, Change)> = vec![
        (
            "a packed word of B",
            Box::new(move |t| words_mut(&mut t.words)[packed_word].0 ^= 1),
        ),
        (
            "a Keccak-f output lane",
            Box::new(move |t| words_mut(&mut t.words)[output_lane].0 ^= 1),
        ),
        (
            "a lane inconsistent with its raw value",
            Box::new(|t| t.lanes[0][7].0 ^= 1),
        ),
        (
            "a masked high limb",
            Box::new(|t| {
                t.operands[0][1][6].0 ^= 1;
                set(t, 3, 6, operand(t, 0, 6));
            }),
        ),
        (
            "the ordinals of distinct records exchanged",
            Box::new(|t| t.ord.swap(0, 1)),
        ),
        ("a repeated ordinal", Box::new(|t| t.ord[0] = t.ord[1])),
        (
            "records exchanged between shuffles",
            Box::new(move |t| {
                // Only the shuffle number distinguishes this exchange of complete records and ordinals.
                for limb in t.fields.iter_mut().flatten() {
                    limb.swap(half, half + 4);
                }
                t.ord.swap(0, 4);
            }),
        ),
        ("the bytecode point", Box::new(|t| t.ports[INPUT_PORTS + 1].c0 ^= 1)),
        ("two public ports exchanged", Box::new(|t| t.ports.swap(0, 1))),
        ("a gate value", Box::new(|t| t.operands[3][0][4].0 ^= 1)),
        ("a copy of a packed limb", Box::new(move |t| t.pack[0][pack_row].0 ^= 1)),
        ("a shuffle field", Box::new(move |t| t.fields[0][0][half].0 ^= 1)),
        (
            "a constant operand",
            Box::new(|t| {
                t.operands[1][0][5].0 = 2;
                set(t, 3, 5, operand(t, 0, 5) * E::new(2, 0, 0) + operand(t, 2, 5));
            }),
        ),
        ("a public input word", Box::new(|t| t.ports[0].c0 ^= 1)),
        (
            "the bytecode's value",
            Box::new(|t| t.ports.last_mut().unwrap().c0 ^= 1),
        ),
        (
            "a record's word operand outside K",
            Box::new(move |t| {
                t.fields[0][1][3].0 = 5;
                t.fields[0][1][half + 3].0 = 5;
            }),
        ),
        (
            "two limbs of one element",
            Box::new(|t| {
                t.operands[0][1][3].0 ^= 1;
                set(t, 3, 3, operand(t, 0, 3));
            }),
        ),
    ];
    for (name, change) in cases {
        let mut tables = honest();
        change(&mut tables);
        let (proof, input) = prove(&setup, tables);
        assert!(!accepts(&setup.layout, &setup.iv, &input, &proof), "{name}");
    }

    let mut other_code = sample.bytecode.clone();
    other_code[0] ^= 1;
    let other_setup = Setup::new(circuit, &other_code, b"a shape", Memory::Low);
    let (bad, input) = prove(&other_setup, Tables::new(&other_setup, &sample.witness));
    assert!(!accepts(&other_setup.layout, &other_setup.iv, &input, &bad));
    assert!(!accepts(&other_setup.layout, &setup.iv, &input, &proof));

    // The mutations cover both halves of each root and each scalar.
    let second = 40 + 24 * (BYTECODE_VARS + 1);
    let roots = [0, 16, second, second + 16];
    let scalars = (40..second).chain(second + 40..proof.stream.len()).step_by(24);
    for at in roots.into_iter().chain(scalars) {
        let mut stream = proof.stream.clone();
        stream[at] ^= 1;
        let tampered = Proof {
            stream,
            openings: proof.openings.clone(),
        };
        assert!(
            !accepts(&setup.layout, &setup.iv, &input, &tampered),
            "stream byte {at}"
        );
    }
    for k in 0..3 {
        let mut openings = proof.openings.clone();
        let last = openings[k].len() - 1;
        openings[k][last] ^= 1;
        assert!(
            !accepts(
                &setup.layout,
                &setup.iv,
                &input,
                &Proof {
                    stream: proof.stream.clone(),
                    openings
                }
            ),
            "opening {k}"
        );
    }
}

#[test]
#[should_panic(expected = "each cell has at most one pin")]
fn setup_rejects_two_pins_of_one_cell() {
    let mut sample = sample();
    let (cell, value) = sample.circuit.constants[0];
    sample.circuit.constants.push((cell, value ^ 1));
    Setup::new(&sample.circuit, &sample.bytecode, b"small", Memory::Low);
}

/// The sample with 700 gates on 2100 new constants. The constants' block is taller than the gate floor of 2^10 rows,
/// so the gate table takes its height.
#[test]
fn a_constant_block_above_the_gate_floor_sets_the_gate_table_height() {
    let sample = sample();
    let zero = sample.circuit.constants[0].0;
    let mut b = Build {
        circuit: sample.circuit,
        witness: sample.witness,
        zero,
        rng: StdRng::seed_from_u64(9),
    };
    let first = b.circuit.gates.len();
    for i in 0..700 {
        let [x, y, z] = [0, 1, 2].map(|j| {
            let cell = b.constant(3 * i + j + 2);
            b.word(cell)
        });
        b.gate(x, y, z);
    }
    let setup = Setup::new(&b.circuit, &sample.bytecode, b"a shape", Memory::Low);
    assert_eq!(setup.layout.gate_vars, 12);
    let honest = || Tables::new(&setup, &b.witness);
    let (proof, input) = prove(&setup, honest());
    assert!(accepts(&setup.layout, &setup.iv, &input, &proof));
    let mut tables = honest();
    tables.operands[0][0][first].0 ^= 1;
    let (proof, input) = prove(&setup, tables);
    assert!(!accepts(&setup.layout, &setup.iv, &input, &proof));
}

/// The sample's setup for the Lean runner `pi1-setup-diff sample` in `formal/tools`: the serialized circuit, the bytecode, the shape's bytes, F's root, the IV and the layout as words.
#[test]
#[ignore = "needs LEAN_SETUP_OUT"]
fn lean_setup_vector() {
    write_setup_vector(&sample(), "LEAN_SETUP_OUT");
}

/// The same files for the two-table sample.
#[test]
#[ignore = "needs LEAN_SETUP_TWO_TABLES_OUT"]
fn lean_setup_vector_of_two_tables() {
    write_setup_vector(&two_tables(), "LEAN_SETUP_TWO_TABLES_OUT");
}

fn write_setup_vector(sample: &Sample, variable: &str) {
    let shape = b"a shape";
    let setup = Setup::new(&sample.circuit, &sample.bytecode, shape, Memory::Low);
    let words = |ws: &[u64]| ws.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>();
    let dir = env::var_os(variable).unwrap_or_else(|| panic!("{variable}: the output directory"));
    fs::create_dir_all(&dir).expect("the output directory");
    for (file, bytes) in [
        ("circuit", serialized(&sample.circuit)),
        ("bytecode", words(&sample.bytecode)),
        ("shape", shape.to_vec()),
        ("root", setup.layout.fixed.to_vec()),
        ("iv", setup.iv.to_vec()),
        ("layout", words(&layout_words(&setup.layout))),
    ] {
        fs::write(Path::new(&dir).join(file), bytes).expect("the vector");
    }
}

/// The sample's proof for the Lean runner `pi1-prover-diff` in `formal/tools`: the serialized circuit, the witness, the bytecode, the shape's bytes, the stream and the three openings.
#[test]
#[ignore = "needs LEAN_PROVER_OUT"]
fn lean_prover_vector() {
    write_prover_vector(&sample(), "LEAN_PROVER_OUT");
}

/// The same files for the two-table sample.
#[test]
#[ignore = "needs LEAN_PROVER_TWO_TABLES_OUT"]
fn lean_prover_vector_of_two_tables() {
    write_prover_vector(&two_tables(), "LEAN_PROVER_TWO_TABLES_OUT");
}

fn write_prover_vector(sample: &Sample, variable: &str) {
    let shape = b"a shape";
    let setup = Setup::new(&sample.circuit, &sample.bytecode, shape, Memory::Low);
    let (proof, _) = prove(&setup, Tables::new(&setup, &sample.witness));
    let words = |ws: &[u64]| ws.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>();
    let dir = env::var_os(variable).unwrap_or_else(|| panic!("{variable}: the output directory"));
    fs::create_dir_all(&dir).expect("the output directory");
    let [first, second, fixed] = proof.openings;
    for (file, bytes) in [
        ("circuit", serialized(&sample.circuit)),
        ("witness", words(&sample.witness)),
        ("bytecode", words(&sample.bytecode)),
        ("shape", shape.to_vec()),
        ("stream", proof.stream),
        ("opening0", first),
        ("opening1", second),
        ("opening2", fixed),
    ] {
        fs::write(Path::new(&dir).join(file), bytes).expect("the vector");
    }
}

/// The sample with a chain of Keccak-f calls up to 81 packs, the smallest circuit with nested packs in the overflow
/// table.
fn two_tables() -> Sample {
    let sample = sample();
    let mut b = Build {
        circuit: sample.circuit,
        witness: sample.witness,
        zero: 0,
        rng: StdRng::seed_from_u64(8),
    };
    let mut state = b.circuit.permutations[2].output;
    while b.circuit.permutations.len() <= 80 * PACK {
        state = b.keccak(state);
    }
    Sample {
        circuit: b.circuit,
        witness: b.witness,
        ..sample
    }
}

#[test]
fn two_tables_prove_in_each_profile_and_reject_a_wrong_row_of_each_table() {
    let sample = two_tables();
    let setup = Setup::new(&sample.circuit, &sample.bytecode, b"a shape", Memory::Low);
    let packs = setup.layout.packs;
    let [main, overflow] = packs.tables()[..] else {
        panic!("two tables")
    };
    let (proof, input) = prove(&setup, Tables::new(&setup, &sample.witness));
    assert!(accepts(&setup.layout, &setup.iv, &input, &proof));
    for memory in [Memory::Fast, Memory::Files] {
        let other = Setup::new(&sample.circuit, &sample.bytecode, b"a shape", memory);
        let (other_proof, _) = prove(&other, Tables::new(&other, &sample.witness));
        assert_eq!(
            (other_proof.stream, other_proof.openings),
            (proof.stream.clone(), proof.openings.clone())
        );
    }
    let cases = [
        (
            "a word of the last page of the main table",
            main.column(2) + main.row(50, 7, 1, 30),
        ),
        (
            "a word of the overflow table",
            overflow.column(4) + overflow.row(0, 3, 4, 5),
        ),
        (
            "a nested word of the overflow table",
            overflow.column(0) + overflow.nested_word(0, 7000),
        ),
        (
            "an input lane of the last call, in the overflow table",
            packs.b_words() + 6 * packs.calls() + PACK * overflow.first,
        ),
        (
            "an input lane past the tables",
            packs.b_words() + 6 * packs.calls() + packs.table_calls(),
        ),
    ];
    for (name, at) in cases {
        let mut tables = Tables::new(&setup, &sample.witness);
        words_mut(&mut tables.words)[at].0 ^= 1;
        let (proof, input) = prove(&setup, tables);
        assert!(!accepts(&setup.layout, &setup.iv, &input, &proof), "{name}");
    }
}
