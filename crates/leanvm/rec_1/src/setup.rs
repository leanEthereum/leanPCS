// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Setup compiles a circuit into the tables used by π1.
//!
//! A copy cycle links occurrences of a word cell, a constant or an element of three cells. Each occurrence occupies
//! a position in an aligned block. The wiring links these positions in increasing order. The fixed table holds the
//! wiring tags, constants, word masks, shuffle numbers and bytecode.
//!
//! The verifier trusts the fixed root. Setup derives it from the circuit and bytecode. For a stock circuit it checks
//! the program IV and range recorded by the builder before committing.

use crate::circuit::{Circuit, Ext};
use crate::domain::tag;
use crate::layout::{CONSTANT_BLOCK, bits, place};
use crate::stack::Memory;
use crate::wiring::{Node, Wiring, records};
use leanvm_statement::transcript::{STATE_BYTES, chain_seed};
use leanvm_verifier::keccak_hash;
use packed_chi::Packs;
use primitives::field::F64;
use quotient::domain::point;
use std::array::from_fn;
use std::iter::once;

pub use crate::domain::{to_basis, to_cosets};
pub use crate::layout::{Block, C1, C2, Column, F, INPUT_PORTS, Layout, Limbs, PORTS, Records, stack_vars};
pub use crate::stack::{Stack, stack_words, words_mut};

/// The compiled circuit, verifier layout and fixed commitment.
pub struct Setup {
    pub layout: Layout,
    /// The chain's initial value `IV_π1`.
    pub iv: [u8; STATE_BYTES],
    pub circuit: Circuit,
    /// Each packed element occupies one row of the pack table.
    pub packed: Vec<Ext>,
    /// The record table's rows, a padding row empty, and the shuffle number of each.
    pub records: Vec<Option<[Ext; 2]>>,
    pub levels: Vec<u64>,
    /// Each copy block's tags of `σ` on `V_r` and on `β_r + V_r`.
    pub sigma: Vec<[Vec<F64>; 2]>,
    /// The masks on `β_G + V_G`.
    pub masks: [Vec<F64>; 4],
    /// Each stack's words in use.
    pub ends: [usize; 3],
    pub fixed: Stack,
    pub memory: Memory,
}

impl Setup {
    /// Compiles `circuit` with the program's stacked bytecode (`2^L` words) and commits `F`. `range` is the bytes of
    /// the range of height classes, which the chain's initial value binds with `F`'s root and the circuit.
    pub fn new(circuit: &Circuit, bytecode: &[u64], range: &[u8], memory: Memory) -> Self {
        if let Some(source) = &circuit.source {
            source.check(bytecode, range);
        }
        assert!(bytecode.len().is_power_of_two(), "a bytecode of 2^L words");
        let bytecode_vars = bytecode.len().trailing_zeros() as usize;
        let element_ports = bytecode_vars + 1;
        assert_eq!(
            circuit.public.len(),
            INPUT_PORTS + 3 * element_ports,
            "the public input, p_bc and v_bc"
        );
        let packs = Packs::for_calls(circuit.permutations.len());
        let gate_floor = bits(circuit.gates.len()).max(packs.lane_degree().ilog2() as usize + 1);
        let (records, levels) = records(circuit);
        let wiring = Wiring::new(circuit, &records, gate_floor, packs.call_vars());
        let (mut layout, ends) = layout(packs, wiring.gate_vars, &wiring, bytecode_vars);
        let (fixed, sigma, masks) = fixed_stack(&layout, &wiring, &levels, bytecode, ends[F], memory);
        layout.fixed = fixed.root();
        let iv = chain_seed(&[
            b"leanVM-middle-iv",
            &fixed.root(),
            range,
            &keccak_hash(&serialized(circuit)).0,
        ]);
        Self {
            layout,
            iv,
            circuit: circuit.clone(),
            packed: wiring.packed,
            records,
            levels,
            sigma,
            masks,
            ends,
            fixed,
            memory,
        }
    }
}

// Columns in each stack follow the order in which the circuit's identities read them.
fn layout(packs: Packs, gate_vars: usize, wiring: &Wiring, bytecode_vars: usize) -> (Layout, [usize; 3]) {
    let blocks_count = wiring.blocks();
    let m = wiring.lists[blocks_count].0;
    let block_vars: Vec<_> = wiring.lists[..blocks_count].iter().map(|(vars, _)| *vars).collect();
    let p = bits(wiring.packed.len()).max(1);
    let kappa = bits(wiring.constants.len()).max(1);
    let (trace, c1_end) = Trace::place(packs, gate_vars, p, m);
    let c2_sizes: Vec<usize> = block_vars
        .iter()
        .flat_map(|&v| [v; 6])
        .chain([m; 6])
        .chain([gate_vars; 3])
        .collect();
    let (c2, c2_end) = place(C2, 0, &c2_sizes);
    let f_sizes: Vec<usize> = block_vars
        .iter()
        .copied()
        .chain([kappa; 3])
        .chain([gate_vars; 4])
        .chain([m + 1, bytecode_vars])
        .collect();
    let (f, f_end) = place(F, 0, &f_sizes);
    let (sigma, fixed) = f.split_at(blocks_count);
    let mut fixed = fixed.iter().copied();
    let constant_limbs: Limbs = take(&mut fixed);
    let masks = take(&mut fixed);
    let [lev, bytecode_column] = take(&mut fixed);
    let values = trace.block_values(constant_limbs);
    assert_eq!(values.len(), blocks_count);
    let mut aux = c2.iter().copied();
    let blocks: Vec<Block> = values
        .into_iter()
        .enumerate()
        .map(|(x, value)| Block {
            offset: wiring.offsets[x],
            vars: block_vars[x],
            value,
            sigma: sigma[x],
            b: take(&mut aux),
            q: take(&mut aux),
        })
        .collect();
    let b = take(&mut aux);
    let q = take(&mut aux);
    let quotient = take(&mut aux);

    let public = wiring.offsets[blocks_count + 1];
    let layout = Layout {
        packs,
        gate_vars,
        operands: trace.operands,
        pack: trace.pack,
        masks,
        quotient,
        lanes: trace.lanes,
        raw: trace.raw,
        blocks,
        records: Records {
            vars: m,
            lev,
            fields: trace.fields,
            ord: trace.ord,
            offset: wiring.offsets[blocks_count],
            b,
            q,
        },
        public,
        ports: (0..wiring.ports)
            .map(|j| tag(wiring.sigma[public as usize + j]))
            .collect(),
        bytecode: bytecode_column,
        stacks: [stack_vars(c1_end), stack_vars(c2_end), stack_vars(f_end)],
        fixed: [0; 40],
    };
    (layout, [c1_end, c2_end, f_end])
}

struct Trace {
    raw: Vec<Column>,
    lanes: Vec<Column>,
    operands: [Limbs; 4],
    pack: Limbs,
    fields: [Limbs; 2],
    ord: Column,
}

impl Trace {
    fn place(packs: Packs, gate_vars: usize, p: usize, m: usize) -> (Self, usize) {
        let h = packs.call_vars();
        // Lane `l` (an input lane for `l < 25`, the output lane `l - 25` else) of call `c` is the raw row `l 2^h + c`.
        let raw: Vec<Column> = (0..PORTS)
            .map(|l| Column {
                stack: C1,
                offset: packs.b_words() + (l << h),
                vars: h,
            })
            .collect();
        let c1_sizes: Vec<usize> = [vec![h; PORTS], vec![gate_vars; 12], vec![p; 3], vec![m + 1; 6], vec![m]].concat();
        let (c1, c1_end) = place(C1, packs.b_words() + (1 << (h + 6)), &c1_sizes);
        let (lanes, columns) = c1.split_at(PORTS);
        let mut columns = columns.iter().copied();
        let operands = from_fn(|_| take(&mut columns));
        let pack = take(&mut columns);
        let fields = from_fn(|_| take(&mut columns));
        let [ord] = take(&mut columns);
        let lanes = lanes.to_vec();

        (
            Self {
                raw,
                lanes,
                operands,
                pack,
                fields,
                ord,
            },
            c1_end,
        )
    }

    fn block_values(&self, constant_limbs: Limbs) -> Vec<Vec<Column>> {
        self.operands
            .iter()
            .map(|x| x.to_vec())
            .chain(self.lanes.iter().map(|&l| vec![l]))
            .chain(self.pack.iter().map(|&c| vec![c]))
            .chain([
                self.pack.to_vec(),
                constant_limbs.to_vec(),
                self.fields[0].to_vec(),
                self.fields[1].to_vec(),
            ])
            .collect()
    }
}

fn take<const N: usize>(columns: &mut impl Iterator<Item = Column>) -> [Column; N] {
    from_fn(|_| columns.next().expect("allocated column"))
}

type Sigma = Vec<[Vec<F64>; 2]>;
type Masks = [Vec<F64>; 4];

fn fixed_stack(
    layout: &Layout,
    wiring: &Wiring,
    levels: &[u64],
    bytecode: &[u64],
    end: usize,
    memory: Memory,
) -> (Stack, Sigma, Masks) {
    let constants = &wiring.constants;
    let constant_limbs = &layout.blocks[CONSTANT_BLOCK].value;
    let kappa = constant_limbs[0].vars;
    let mut words = stack_words(end, memory);
    let mut write = |column: Column, values: &[F64]| {
        words_mut(&mut words)[column.offset..][..values.len()].copy_from_slice(&to_basis(values));
    };
    let mut sigma_values = Vec::with_capacity(layout.blocks.len());
    for block in &layout.blocks {
        let at = block.offset as usize;
        let tags: Vec<F64> = wiring.sigma[at..at + (1 << block.vars)]
            .iter()
            .map(|&s| point(s as usize))
            .collect();
        write(block.sigma, &tags);
        sigma_values.push(tags);
    }
    for (j, &column) in constant_limbs.iter().enumerate() {
        let values: Vec<F64> = (0..1 << kappa)
            .map(|r| F64(constants.get(r).map_or(0, |c| c[j])))
            .collect();
        write(column, &values);
    }
    let mask_values: [Vec<F64>; 4] = from_fn(|x| {
        let masked = |i: usize| matches!(wiring.lists[x].1[i], Some(Node::Word(_)));
        (0..1 << layout.gate_vars).map(|i| F64(u64::from(masked(i)))).collect()
    });
    mask_values
        .iter()
        .zip(&layout.masks)
        .for_each(|(values, &column)| write(column, values));
    write(layout.records.lev, &levels.iter().map(|&l| F64(l)).collect::<Vec<_>>());
    words_mut(&mut words)[layout.bytecode.offset..][..bytecode.len()]
        .iter_mut()
        .zip(bytecode)
        .for_each(|(w, &b)| *w = F64(b));
    let fixed = Stack::commit(words, layout.stacks[F], memory == Memory::Fast);

    let sigma = to_cosets(&sigma_values.iter().map(Vec::as_slice).collect::<Vec<_>>())
        .into_iter()
        .zip(sigma_values)
        .map(|(coset, tags)| [tags, coset])
        .collect();
    let masks = to_cosets(&mask_values.each_ref().map(Vec::as_slice))
        .try_into()
        .expect("four masks");
    (fixed, sigma, masks)
}

/// The circuit digest covers the part counts followed by the words of each part in order.
pub fn serialized(circuit: &Circuit) -> Vec<u8> {
    let counts = [
        circuit.cells,
        circuit.permutations.len(),
        circuit.gates.len(),
        circuit.shuffles.len(),
        circuit.constants.len(),
        circuit.public.len(),
    ];
    let calls = circuit
        .permutations
        .iter()
        .flat_map(|call| call.input.iter().chain(&call.output).map(|&c| c as u64));
    let gates = circuit
        .gates
        .iter()
        .flat_map(|g| g.operands().into_iter().flatten().map(u64::from));
    let shuffles = circuit.shuffles.iter().flat_map(|s| {
        let cells = s
            .from
            .iter()
            .chain(&s.to)
            .flat_map(|r| r.iter().flatten().map(|&c| c as u64));
        once(s.from.len() as u64).chain(cells)
    });
    let pins = circuit.constants.iter().flat_map(|&(cell, word)| [cell as u64, word]);
    let public = circuit.public.iter().map(|&c| c as u64);
    counts
        .into_iter()
        .map(|c| c as u64)
        .chain(calls)
        .chain(gates)
        .chain(shuffles)
        .chain(pins)
        .chain(public)
        .flat_map(u64::to_le_bytes)
        .collect()
}
