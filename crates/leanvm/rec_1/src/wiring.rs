// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The copy cycles of the circuit and the placement of the shuffle records.

use crate::circuit::{Cell, Circuit, Ext, Permutation};
use crate::layout::{INPUT_PORTS, PORTS, bits, place};
use leanvm_statement::{FastMap, FastSet};
use packed_chi::LANES;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Node {
    Word(Cell),
    Constant([u64; 3]),
    Element(u32),
}

struct Nodes {
    pinned: FastMap<Cell, u64>,
    elements: FastMap<Ext, u32>,
    triples: Vec<Ext>,
}

impl Nodes {
    fn word(&self, cell: Cell) -> Node {
        self.pinned
            .get(&cell)
            .map_or(Node::Word(cell), |&word| Node::Constant([word, 0, 0]))
    }

    /// An operand resolves to a constant, word or registered element. An unregistered element returns its three
    /// cells.
    fn operand(&self, x: Ext, gate: bool) -> Result<Node, Ext> {
        match x.map(|cell| self.pinned.get(&cell).copied()) {
            [Some(a), Some(b), Some(c)] => Ok(Node::Constant([a, b, c])),
            [_, Some(0), Some(0)] if gate => Ok(self.word(x[0])),
            _ => self.elements.get(&x).map(|&e| Node::Element(e)).ok_or(x),
        }
    }

    fn node(&self, x: Ext, gate: bool) -> Node {
        self.operand(x, gate).expect("a registered element")
    }

    fn register(&mut self, x: Ext, gate: bool) {
        if let Err(x) = self.operand(x, gate) {
            self.elements.insert(x, self.triples.len() as u32);
            self.triples.push(x);
        }
    }
}

/// The two halves of each shuffle occupy corresponding rows of the record table.
pub(crate) fn records(circuit: &Circuit) -> (Vec<Option<[Ext; 2]>>, Vec<u64>) {
    let records_count = circuit.shuffles.iter().map(|s| {
        assert_eq!(s.from.len(), s.to.len(), "a shuffle of two lists of one length");
        s.from.len()
    });
    let m = bits(records_count.sum()).max(1);
    let half = 1 << m;
    let mut records = vec![None; 2 * half];
    let mut levels = vec![circuit.shuffles.len() as u64; 2 * half];
    let mut row = 0;
    for (level, shuffle) in circuit.shuffles.iter().enumerate() {
        for (i, (from, to)) in shuffle.from.iter().zip(&shuffle.to).enumerate() {
            (records[row + i], records[half + row + i]) = (Some(*from), Some(*to));
            (levels[row + i], levels[half + row + i]) = (level as u64, level as u64);
        }
        row += shuffle.from.len();
    }

    (records, levels)
}

pub(crate) struct Wiring {
    pub lists: Vec<(usize, Vec<Option<Node>>)>,
    /// The gate table's variables, at least those of the pack table and the constants' block.
    pub gate_vars: usize,
    pub offsets: Vec<u64>,
    pub sigma: Vec<u64>,
    pub constants: Vec<[u64; 3]>,
    pub packed: Vec<Ext>,
    pub ports: usize,
}

impl Wiring {
    pub fn new(circuit: &Circuit, records: &[Option<[Ext; 2]>], gate_vars: usize, h: usize) -> Self {
        let half = records.len() / 2;
        let m = bits(half);
        let element_cells = circuit.public[INPUT_PORTS..].as_chunks::<3>().0;
        let nodes = register(circuit, records);
        let packed_ids = packed(circuit, &nodes);
        let packed: Vec<Ext> = packed_ids.iter().map(|&e| nodes.triples[e as usize]).collect();
        let p = bits(packed.len()).max(1);
        let rows = |vars: usize, node: &dyn Fn(usize) -> Option<Node>| (vars, (0..1 << vars).map(node).collect());
        let lane = |call: &Permutation, l: usize| {
            if l < LANES {
                call.input[l]
            } else {
                call.output[l - LANES]
            }
        };
        let mut lists: Vec<(usize, Vec<Option<Node>>)> = Vec::new();
        for x in 0..4 {
            lists.push(rows(gate_vars, &|i| {
                circuit.gates.get(i).map(|g| nodes.node(g.operands()[x], true))
            }));
        }
        for l in 0..PORTS {
            lists.push(rows(h, &|i| {
                circuit.permutations.get(i).map(|call| nodes.word(lane(call, l)))
            }));
        }
        for j in 0..3 {
            lists.push(rows(p, &|r| packed.get(r).map(|t| nodes.word(t[j]))));
        }
        lists.push(rows(p, &|r| packed_ids.get(r).map(|&e| Node::Element(e))));
        let constant_block = lists.len();
        assert_eq!(constant_block, crate::layout::CONSTANT_BLOCK);
        lists.push((0, Vec::new()));
        for k in 0..2 {
            lists.push(rows(m + 1, &|x| records[x].map(|record| nodes.node(record[k], false))));
        }
        let ports: Vec<Node> = circuit.public[..INPUT_PORTS]
            .iter()
            .map(|&c| nodes.word(c))
            .chain(element_cells.iter().map(|&x| nodes.node(x, false)))
            .collect();
        let mut constants: Vec<[u64; 3]> = Vec::new();
        let mut seen = FastSet::default();
        for node in lists.iter().flat_map(|(_, list)| list.iter().flatten()).chain(&ports) {
            if let Node::Constant(value) = node
                && seen.insert(*value)
            {
                constants.push(*value);
            }
        }
        let kappa = bits(constants.len()).max(1);
        let gate_vars = gate_vars.max(p).max(kappa);
        for (vars, list) in &mut lists[..4] {
            *vars = gate_vars;
            list.resize(1 << gate_vars, None);
        }
        lists[constant_block] = rows(kappa, &|r| constants.get(r).map(|&c| Node::Constant(c)));
        assert!(
            lists.iter().all(|(vars, _)| *vars <= gate_vars.max(m + 1)),
            "each copy block fits the digits of t"
        );
        lists.push((m, vec![None; half]));
        lists.push((
            bits(ports.len()),
            (0..1 << bits(ports.len())).map(|j| ports.get(j).copied()).collect(),
        ));

        let (offsets, sigma) = cycles(&lists);
        Self {
            lists,
            gate_vars,
            offsets,
            sigma,
            packed,
            constants,
            ports: ports.len(),
        }
    }

    pub fn blocks(&self) -> usize {
        self.lists.len() - 2
    }
}

fn register(circuit: &Circuit, records: &[Option<[Ext; 2]>]) -> Nodes {
    let mut nodes = Nodes {
        pinned: circuit.constants.iter().copied().collect(),
        elements: FastMap::default(),
        triples: Vec::new(),
    };
    assert_eq!(
        nodes.pinned.len(),
        circuit.constants.len(),
        "each cell has at most one pin"
    );
    circuit
        .gates
        .iter()
        .for_each(|g| g.operands().into_iter().for_each(|x| nodes.register(x, true)));
    records
        .iter()
        .flatten()
        .flatten()
        .for_each(|&x| nodes.register(x, false));
    let element_cells = circuit.public[INPUT_PORTS..].as_chunks::<3>().0;
    element_cells.iter().for_each(|&x| nodes.register(x, false));
    nodes
}

fn cycles(lists: &[(usize, Vec<Option<Node>>)]) -> (Vec<u64>, Vec<u64>) {
    let (block_columns, positions) = place(0, 0, &lists.iter().map(|(vars, _)| *vars).collect::<Vec<_>>());
    let offsets: Vec<u64> = block_columns.iter().map(|c| c.offset as u64).collect();
    let mut sigma: Vec<u64> = (0..positions as u64).collect();
    let mut ends: FastMap<Node, (u64, u64)> = FastMap::default();
    let mut order: Vec<usize> = (0..lists.len()).collect();
    order.sort_by_key(|&b| offsets[b]);
    for b in order {
        for (i, node) in lists[b].1.iter().enumerate() {
            let Some(node) = node else { continue };
            let position = offsets[b] + i as u64;
            match ends.get_mut(node) {
                Some((_, last)) => {
                    sigma[*last as usize] = position;
                    *last = position;
                }
                None => {
                    ends.insert(*node, (position, position));
                }
            }
        }
    }
    ends.values().for_each(|&(first, last)| sigma[last as usize] = first);
    (offsets, sigma)
}

/// The packed elements, by their registration order.
fn packed(circuit: &Circuit, nodes: &Nodes) -> Vec<u32> {
    const NONE: u64 = u64::MAX;
    const SHARED: u64 = u64::MAX - 1;
    const WORD: u64 = u64::MAX - 2;
    let mut slot = vec![NONE; circuit.cells];
    let mut mark = |cell: Cell, s: u64| {
        let x = &mut slot[cell as usize];
        *x = if *x == NONE || *x == s { s } else { SHARED };
    };
    let calls = circuit
        .permutations
        .iter()
        .flat_map(|call| call.input.iter().chain(&call.output));
    calls.for_each(|&cell| mark(cell, WORD));
    circuit.public[..INPUT_PORTS].iter().for_each(|&cell| mark(cell, WORD));
    circuit.constants.iter().for_each(|&(cell, _)| mark(cell, WORD));
    for g in &circuit.gates {
        for x in g.operands() {
            if let Ok(Node::Word(cell)) = nodes.operand(x, true) {
                mark(cell, WORD);
            }
        }
    }
    for (e, triple) in nodes.triples.iter().enumerate() {
        triple
            .iter()
            .enumerate()
            .for_each(|(j, &cell)| mark(cell, 3 * e as u64 + j as u64));
    }
    (0..nodes.triples.len() as u32)
        .filter(|&e| {
            nodes.triples[e as usize]
                .iter()
                .any(|&cell| slot[cell as usize] == SHARED)
        })
        .collect()
}
