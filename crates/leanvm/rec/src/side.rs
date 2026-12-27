// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! **The hybrid verifiers** (docs/pareto.md §2, p2 and p5; docs/hybrid.md): π1-rec4's verifier split between the
//! PIOP contract and π2. The contract computes some runs ("segments") of π1's transcript chain on `KECCAKF1600`, from
//! the bytes they absorb, which the frame's transcript carries; π2's circuit proves the rest of π1's verifier, the
//! values that cross the cut its public inputs, bound by ports:
//!
//! - **into the contract**: a segment's input state, the 40-byte state of π1's hash before it (π2's), sent in π2's
//!   stream right before the segment's bytes, and ported in π2's circuit (five limbs, as a root);
//! - **into π2**: each challenge drawn from a segment's hash that π2's part reads (three limbs), the segment's
//!   last state if π2's next hash absorbs it (five limbs), and the segment's stream scalars π2's part reads (three
//!   limbs), each port's value the contract's: computed ([`SideSpec::evaluate`], [`SideSpec::record`]) or read.
//!
//! π2's transcript absorbs its whole stream before its first challenge, the segments' bytes included, so every public
//! value is fixed before `α, γ`. The contract's hashes and π2's are π1's chain, bit for bit: each segment's first hash
//! is the chain hash of the 40 bytes the port binds to π2's state and the bytes after them, its next hashes keep their
//! state, and π2's hash after a segment absorbs the state the contract computed (`docs/hybrid.md` §2).
//!
//! The public scalars of π2's verifier are the public input's four words, its reads (the side region's last: each
//! segment's input state, a root's two scalars, then its bytes' 24-byte scalars), then the contract's computed values
//! ([`SideSpec::outputs`]); a side scalar `i` is the public scalar `side_base + i` (`spec::Source::Side`,
//! `spec::Source::SideRoot`).

use std::collections::BTreeMap;
use std::ops::Range;

use leanvm_statement::evm::record::{Graph, Node, Sym, prefix};
use leanvm_statement::field::E;
use leanvm_statement::transcript::{
    STATE_BYTES, chain_rate, chain_seed, challenge_at, challenge_of, scalar_bytes, state_of,
};
use primitives::hash::RATE;

use crate::pi2::circuit::Read;
use crate::pi2::verifier::{CLAIM_BYTES, MSG_AT};

/// The cuts, by π2's size (docs/pareto.md §2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cut {
    /// p2, π2 at `2^22`: π1's claims encoded and hashed by the contract, and the first [`P2_ROUNDS`] of Flock's
    /// rounds on chain.
    Hybrid22,
    /// p5, π2 at `2^21`: π1's seed, `C1`'s call, Flock's skip and rounds, `C2`'s call and the batch on chain; π2
    /// keeps the values at `t` (docs/hybrid.md). Keeping `C2`'s call in π2 too (`0..40, 42..54`) fits `2^21` at 99.2%
    /// for 98,304 gas less, but its 39 blocks take the contract to 31,183 B, past EIP-170.
    Hybrid21,
}

/// Flock's rounds the contract computes in [`Cut::Hybrid22`]: the fewest that put π2 at `2^22` with the contract within
/// EIP-170 (`tests/hybrid.rs`'s `sweep`: 24 put π2 at `2^22`, but π2 then fills it to 99.3% in 36 blocks, whose
/// indicators take the contract to 30,897 B; at 30, 21 blocks and 23,793 B).
pub const P2_ROUNDS: usize = 30;

/// π1-rec4's chain at 8 signatures (`tests/hybrid.rs`'s `survey`): the seed (0), `C1`'s call (1), Flock's skip (2,
/// 192 bytes), Flock's 37 rounds (3 … 39, 48 bytes each), `C2`'s call (40, 1,600 bytes), the values at `t` (41, 2,832
/// bytes), the batch's 11 pairs (42 … 52, 192 bytes each) and its plain round (53, 48 bytes).
const FIRST_ROUND: usize = 3;

impl Cut {
    /// `PI2_CUT`: `22` or `21`, or none (unset).
    pub fn from_env() -> Option<Self> {
        match std::env::var("PI2_CUT").as_deref() {
            Err(_) => None,
            Ok("22") => Some(Cut::Hybrid22),
            Ok("21") => Some(Cut::Hybrid21),
            Ok(other) => panic!("PI2_CUT={other}: 22 or 21"),
        }
    }

    /// π2's positions: `2^log_n`.
    pub fn log_n(self) -> u8 {
        match self {
            Cut::Hybrid22 => 22,
            Cut::Hybrid21 => 21,
        }
    }

    /// The chain's hashes the contract computes (indices in π1's chain, the seed 0), as runs.
    pub fn segments(self) -> Vec<Range<usize>> {
        match self {
            Cut::Hybrid22 => vec![FIRST_ROUND..FIRST_ROUND + P2_ROUNDS],
            Cut::Hybrid21 => vec![0..41, 42..54],
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Cut::Hybrid22 => "hybrid-22",
            Cut::Hybrid21 => "hybrid-21",
        }
    }
}

/// What the contract computes of π1's chain, as π2's verifier runs it (the circuit's [`crate::circuit::spec::Circuit`]
/// carries it; the IV binds it through the circuit's digest).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SideSpec {
    /// The side region's reads, the last of π2's: each segment's input state (a root's read, its 40 bytes) unless it
    /// starts at π1's seed, then its bytes as 24-byte scalars.
    pub reads: Vec<Read>,
    pub segments: Vec<SideSegment>,
    /// The values the contract computes, in order: the side scalars after the side region's.
    pub outputs: Vec<SideOutput>,
}

/// A run of π1's chain the contract computes.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SideSegment {
    /// If the run starts at π1's seed: the seed's constant prefix (π1's name and contract IV); its data is then the
    /// resolved claim's message (π1's public input). Else its first hash is of the 40 bytes at `hashes[0].start` (the
    /// input state) and the bytes after them.
    pub seed: Option<Vec<u8>>,
    /// Each hash's data in the side region (offsets from its start); the seed's is unused.
    pub hashes: Vec<Range<u32>>,
}

/// A value the contract computes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SideOutput {
    /// Challenge `k` of hash `hash` of segment `segment` (`k = 0`: its state's low 192 bits; else of a wide draw, the
    /// rate's bytes `16 + 24k .. 40 + 24k`): one scalar.
    Low { segment: u16, hash: u16, k: u8 },
    /// The segment's last state: two scalars, its bytes `0 .. 16` (the head) and `16 .. 40`, as a root's read.
    State { segment: u16 },
}

/// Whether hashes of `len` bytes after a kept state can be a side run's (`Node::SideRun`): one block, or two whose
/// second is whole words.
fn run_length(len: u32) -> bool {
    len < 96 || ((len - 96) % 32 == 0 && len - 96 < 135)
}

/// A state's bytes `0 .. 16`, as a 16-byte read.
fn head_of(state: &[u8; STATE_BYTES]) -> E {
    let be = |b: &[u8]| u64::from_be_bytes(b.try_into().expect("8 bytes"));
    E::new(be(&state[8..16]), be(&state[0..8]), 0)
}

/// The scalar of `len` (16 or 24) big-endian bytes at `at` of `bytes`, as π1's reads take it.
pub fn scalar_at(bytes: &[u8], at: usize, len: usize) -> E {
    let be = |b: &[u8]| u64::from_be_bytes(b.try_into().expect("8 bytes"));
    let b = &bytes[at..at + len];
    match len {
        24 => E::new(be(&b[16..24]), be(&b[8..16]), be(&b[0..8])),
        16 => E::new(be(&b[8..16]), be(&b[0..8]), 0),
        // An integer of at most 8 bytes.
        _ => E::new(b.iter().fold(0u64, |acc, &x| acc << 8 | x as u64), 0, 0),
    }
}

impl SideSpec {
    /// The scalars of the side region's reads.
    pub fn read_scalars(&self) -> usize {
        self.reads.iter().map(|r| r.scalars()).sum()
    }

    /// The scalars the contract computes.
    pub fn computed(&self) -> usize {
        self.outputs
            .iter()
            .map(|o| match o {
                SideOutput::Low { .. } => 1,
                SideOutput::State { .. } => 2,
            })
            .sum()
    }

    /// The side region's bytes.
    pub fn region_bytes(&self) -> usize {
        self.reads.iter().map(|r| r.bytes()).sum()
    }

    /// Where the side region starts in π2's calldata (the resolved claim, then the stream), its reads the last of
    /// `reads`.
    pub fn base(&self, reads: &[Read]) -> usize {
        let own = reads.len() - self.reads.len();
        assert_eq!(&reads[own..], &self.reads[..], "the side region's reads are the last");
        CLAIM_BYTES + reads[..own].iter().map(|r| r.bytes()).sum::<usize>()
    }

    /// The computed values on π2's `calldata` (the resolved claim, then the stream), the side region at `base`.
    pub fn evaluate(&self, calldata: &[u8], base: usize) -> Vec<E> {
        // Each hash's state and rate (the seed's rate unused: no wide draw of it).
        let states: Vec<Vec<([u8; STATE_BYTES], [u8; RATE])>> = self
            .segments
            .iter()
            .map(|seg| {
                let mut states: Vec<([u8; STATE_BYTES], [u8; RATE])> = Vec::with_capacity(seg.hashes.len());
                for (k, range) in seg.hashes.iter().enumerate() {
                    let data = &calldata[base + range.start as usize..base + range.end as usize];
                    let rate = match (k, &seg.seed) {
                        (0, Some(prefix)) => {
                            states.push((chain_seed(&[prefix, &calldata[MSG_AT..MSG_AT + 32]]), [0; RATE]));
                            continue;
                        }
                        (0, None) => chain_rate(&[data]),
                        _ => chain_rate(&[&states[k - 1].0, data]),
                    };
                    states.push((state_of(&rate), rate));
                }
                states
            })
            .collect();
        self.outputs
            .iter()
            .flat_map(|o| match *o {
                SideOutput::Low { segment, hash, k } => {
                    let (state, rate) = &states[segment as usize][hash as usize];
                    vec![if k == 0 { challenge_of(state) } else { challenge_at(rate, k as usize) }]
                }
                SideOutput::State { segment } => {
                    let (last, _) = states[segment as usize].last().expect("a hash");
                    vec![head_of(last), challenge_of(last)]
                }
            })
            .collect()
    }

    /// The computed values on the recorder's symbol: the contract's side chains (`Node::SideSeed`,
    /// `Node::SideHash`, one buffer each), the side region at `base`.
    pub fn record(&self, base: usize) -> Vec<Sym> {
        let _phase = leanvm_statement::scalar::enter("side: π1's chain segments");
        let at = |x: u32| base as u32 + x;
        // Each hash's node, or its run's and its index in it: runs of two or more hashes of one length after a
        // segment's first, one loop each in the contract (`Node::SideRun`).
        let states: Vec<Vec<(Sym, Option<u16>)>> = self
            .segments
            .iter()
            .enumerate()
            .map(|(si, seg)| {
                let mut states: Vec<(Sym, Option<u16>)> = Vec::with_capacity(seg.hashes.len());
                // A hash with a wide draw is no run's (its challenges past the first are copied from its buffer).
                let wide = |k: usize| {
                    self.outputs.iter().any(|o| {
                        matches!(*o, SideOutput::Low { segment, hash, k: w } if segment as usize == si && hash as usize == k && w > 0)
                    })
                };
                let len = |k: usize| seg.hashes[k].end - seg.hashes[k].start;
                let mut k = 0;
                while k < seg.hashes.len() {
                    let range = &seg.hashes[k];
                    let mut end = k + 1;
                    if k > 0 && run_length(len(k)) && !wide(k) {
                        while end < seg.hashes.len() && len(end) == len(k) && !wide(end) {
                            end += 1;
                        }
                    }
                    if end - k >= 2 {
                        let node = Node::SideRun(states[k - 1].0.0, at(range.start), len(k) as u16, (end - k) as u16);
                        let run = Sym::new(node);
                        states.extend((0..end - k).map(|i| (run, Some(i as u16))));
                        k = end;
                        continue;
                    }
                    let node = match (k, &seg.seed) {
                        (0, Some(p)) => Node::SideSeed(prefix(p), MSG_AT as u32, MSG_AT as u32 + 32),
                        (0, None) => Node::SideSeed(prefix(&[]), at(range.start), at(range.end)),
                        _ => Node::SideHash(states[k - 1].0.0, at(range.start), at(range.end)),
                    };
                    states.push((Sym::new(node), None));
                    k += 1;
                }
                states
            })
            .collect();
        let low = |(state, i): (Sym, Option<u16>)| match i {
            None => Sym::new(Node::Low(state.0)),
            Some(i) => Sym::new(Node::RunLow(state.0, i)),
        };
        self.outputs
            .iter()
            .flat_map(|o| match *o {
                SideOutput::Low { segment, hash, k } => {
                    let state = states[segment as usize][hash as usize];
                    if k == 0 {
                        vec![low(state)]
                    } else {
                        assert!(state.1.is_none(), "a wide draw of a hash outside a run");
                        vec![Sym::new(Node::Wide(state.0.0, k))]
                    }
                }
                SideOutput::State { segment } => {
                    let last = *states[segment as usize].last().expect("a hash");
                    vec![Sym::new(Node::StateHead(last.0.0)), low(last)]
                }
            })
            .collect()
    }

    /// The bytes the circuit's digest hashes of it.
    pub fn digest_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        let mut put = |n: u64| out.extend_from_slice(&n.to_le_bytes());
        put(self.reads.len() as u64);
        for r in &self.reads {
            put(r.bytes() as u64);
        }
        put(self.segments.len() as u64);
        for seg in &self.segments {
            match &seg.seed {
                None => put(0),
                Some(p) => {
                    put(1 + p.len() as u64);
                    for &b in p {
                        put(b as u64);
                    }
                }
            }
            put(seg.hashes.len() as u64);
            for h in &seg.hashes {
                put(h.start as u64);
                put(h.end as u64);
            }
        }
        put(self.outputs.len() as u64);
        for o in &self.outputs {
            match *o {
                SideOutput::Low { segment, hash, k } => {
                    put(if k == 0 { 0 } else { 2 });
                    put(segment as u64);
                    put(hash as u64);
                    if k > 0 {
                        put(k as u64);
                    }
                }
                SideOutput::State { segment } => {
                    put(1);
                    put(segment as u64);
                }
            }
        }
        out
    }
}

/// A cut on π1's expanded graph (`circuit::compile::expand`), what the compiler needs: which nodes the contract
/// computes, what crosses, and the prover's **extended stream**: π1's stream then a tail holding the values the
/// contract computes and the segments' input states, from which the compiler's free words are given
/// (`compile::Given`), so that the witness plan replays them as it replays the stream.
#[derive(Clone, Debug)]
pub struct CutPlan {
    pub cut: Cut,
    pub side: SideSpec,
    /// The expanded graph's nodes the contract computes: the segments' hashes and their challenges.
    pub contract: Vec<bool>,
    /// The hashes before the segments (π2's) whose states the contract reads: each with its side scalar (the head's;
    /// the low's the next).
    pub exported: Vec<(u32, u32)>,
    /// The contract's states π2's next hash absorbs: each its side scalar (the head's) and its offset in the
    /// extended stream (40 bytes).
    pub given_states: BTreeMap<u32, (u32, u32)>,
    /// The contract's challenges π2 reads: each its side scalar and its offset in the extended stream (24 bytes).
    pub given_elements: BTreeMap<u32, (u32, u32)>,
    /// The segments' stream scalars, by their offset in π1's stream: each its side scalar.
    pub reads: BTreeMap<u32, u32>,
    /// The segments' roots (π1's `C2`'s, in p5), by their offset in π1's stream: each its side scalar (its head's).
    pub roots: BTreeMap<u32, u32>,
    /// The segments' integers (`C1`'s row counts, in p5), by their offset: each its length.
    pub ints: BTreeMap<u32, u8>,
    /// Each side scalar's bytes in the extended stream: offset and length (16 or 24).
    pub scalars: Vec<(u32, u8)>,
    /// π1's stream and the tail.
    pub stream_len: usize,
    /// π1's chain: each hash's stream range (the seed's empty).
    chain: Vec<Range<u32>>,
    /// The tail: each segment's input state, then each computed value: a chain index and a kind (0 its state, 40
    /// bytes; `1 + k` its challenge `k`, 24 bytes).
    tail: Vec<(usize, u8)>,
}

impl CutPlan {
    /// The plan of `cut` on π1's expanded graph `g` (its stream `stream_len` bytes). `seed_prefix`: π1's name and
    /// contract IV, which its seed hashes before the public input.
    pub fn new(cut: Cut, g: &Graph, stream_len: usize, seed_prefix: &[u8]) -> Self {
        Self::with_segments(cut, cut.segments(), g, stream_len, seed_prefix)
    }

    /// [`CutPlan::new`] with other segments than the cut's (`tests/hybrid.rs`'s sweep).
    pub fn with_segments(
        cut: Cut,
        segments: Vec<Range<usize>>,
        g: &Graph,
        stream_len: usize,
        seed_prefix: &[u8],
    ) -> Self {
        let n = g.nodes.len();
        let chain_nodes: Vec<u32> = (0..n as u32)
            .filter(|&id| matches!(g.nodes[id as usize], Node::Seed | Node::Hash(..)))
            .collect();
        let chain: Vec<Range<u32>> = chain_nodes
            .iter()
            .map(|&id| match g.nodes[id as usize] {
                Node::Hash(_, from, to) => from..to,
                _ => 0..0,
            })
            .collect();
        let mut contract = vec![false; n];
        for seg in &segments {
            assert!(seg.end <= chain.len() && seg.start < seg.end, "a segment of the chain");
        }
        for pair in segments.windows(2) {
            // Adjacent segments are one (its first hash would take its state from π2, which does not compute it).
            assert!(pair[0].end < pair[1].start, "segments in order, not adjacent: {:?}", pair);
        }
        for seg in &segments {
            for k in seg.clone() {
                contract[chain_nodes[k] as usize] = true;
            }
        }
        for (id, node) in g.nodes.iter().enumerate() {
            if let Node::Low(h) | Node::Wide(h, _) = *node
                && contract[h as usize]
            {
                contract[id] = true;
            }
        }
        // π1's reads by offset.
        let inputs: BTreeMap<u32, u8> = g
            .nodes
            .iter()
            .filter_map(|node| match *node {
                Node::Input { offset, len } => Some((offset, len)),
                _ => None,
            })
            .collect();
        let mut reads_list: Vec<Read> = Vec::new();
        let mut side_segments: Vec<SideSegment> = Vec::new();
        let mut scalars: Vec<(u32, u8)> = Vec::new();
        let mut reads: BTreeMap<u32, u32> = BTreeMap::new();
        let mut roots: BTreeMap<u32, u32> = BTreeMap::new();
        let mut ints: BTreeMap<u32, u8> = BTreeMap::new();
        let mut exported: Vec<(u32, u32)> = Vec::new();
        let mut tail: Vec<(usize, u8)> = Vec::new();
        let mut tail_len = 0u32;
        let mut tail_at = |len: u32| {
            tail_len += len;
            stream_len as u32 + tail_len - len
        };
        let mut region = 0u32;
        for seg in &segments {
            let mut hashes: Vec<Range<u32>> = Vec::new();
            let start = region;
            let seed = if seg.start == 0 {
                hashes.push(0..0);
                Some(seed_prefix.to_vec())
            } else {
                // The input state: π2's hash before the segment, read as a root, right before the segment's bytes.
                let at = tail_at(STATE_BYTES as u32);
                exported.push((chain_nodes[seg.start - 1], scalars.len() as u32));
                scalars.push((at, 16));
                scalars.push((at + 16, 24));
                tail.push((seg.start - 1, 0));
                reads_list.push(Read::Root);
                region += STATE_BYTES as u32;
                None
            };
            let first = if seed.is_some() { seg.start + 1 } else { seg.start };
            for k in first..seg.end {
                let range = chain[k].clone();
                // The first hash's data starts at the input state.
                let from = if k == seg.start { start } else { region };
                // The hash's bytes, as π1's reads: 24-byte scalars, read in order.
                let mut at = range.start;
                while at < range.end {
                    match inputs.get(&at) {
                        Some(&24) => {
                            reads.insert(at, scalars.len() as u32);
                            scalars.push((at, 24));
                            reads_list.push(Read::Scalar);
                            at += 24;
                        }
                        // A root (`C2`'s): its bytes `0 .. 16`, then `16 .. 40`.
                        Some(&16) => {
                            assert_eq!(inputs.get(&(at + 16)), Some(&24), "a root's read");
                            roots.insert(at, scalars.len() as u32);
                            scalars.push((at, 16));
                            scalars.push((at + 16, 24));
                            reads_list.push(Read::Root);
                            at += STATE_BYTES as u32;
                        }
                        // An integer (`C1`'s row counts, 4 bytes): its bits are π2's (`compile`).
                        Some(&len) if len <= 8 => {
                            reads.insert(at, scalars.len() as u32);
                            ints.insert(at, len);
                            scalars.push((at, len));
                            reads_list.push(Read::Integer(len));
                            at += len as u32;
                        }
                        other => panic!("a segment's read at {at}: {other:?}"),
                    }
                }
                region += range.end - range.start;
                hashes.push(from..region);
            }
            side_segments.push(SideSegment { seed, hashes });
        }
        // The computed values π2 reads: the segments' challenges, then their last states that π2's next hash absorbs.
        let mut outputs: Vec<SideOutput> = Vec::new();
        let mut given_elements: BTreeMap<u32, (u32, u32)> = BTreeMap::new();
        let mut given_states: BTreeMap<u32, (u32, u32)> = BTreeMap::new();
        let used_outside = {
            let mut used = vec![false; n];
            for (id, node) in g.nodes.iter().enumerate() {
                if contract[id] {
                    continue;
                }
                let ops: Vec<u32> = match *node {
                    Node::Add(a, b) | Node::Mul(a, b) => vec![a, b],
                    Node::Hash(s, ..) | Node::Low(s) | Node::Wide(s, _) | Node::Bits(s, ..) => vec![s],
                    Node::RingWeight(..) => panic!("an expanded graph"),
                    _ => vec![],
                };
                for o in ops {
                    used[o as usize] = true;
                }
            }
            used
        };
        for (s, seg) in segments.iter().enumerate() {
            for k in seg.clone() {
                let h = chain_nodes[k];
                for (id, node) in g.nodes.iter().enumerate() {
                    let draw = match *node {
                        Node::Low(x) if x == h => 0,
                        Node::Wide(x, w) if x == h => w,
                        _ => continue,
                    };
                    let index = scalars.len() as u32;
                    let at = tail_at(24);
                    scalars.push((at, 24));
                    given_elements.insert(id as u32, (index, at));
                    outputs.push(SideOutput::Low {
                        segment: s as u16,
                        hash: (k - seg.start) as u16,
                        k: draw,
                    });
                    tail.push((k, 1 + draw));
                }
            }
            let last = chain_nodes[seg.end - 1];
            if used_outside[last as usize] {
                let index = scalars.len() as u32;
                let at = tail_at(STATE_BYTES as u32);
                scalars.push((at, 16));
                scalars.push((at + 16, 24));
                given_states.insert(last, (index, at));
                outputs.push(SideOutput::State { segment: s as u16 });
                tail.push((seg.end - 1, 0));
            }
        }
        let side = SideSpec {
            reads: reads_list,
            segments: side_segments,
            outputs,
        };
        assert_eq!(side.read_scalars() + side.computed(), scalars.len(), "every side scalar");
        Self {
            cut,
            side,
            contract,
            exported,
            given_states,
            given_elements,
            reads,
            roots,
            ints,
            scalars,
            stream_len: stream_len + tail_len as usize,
            chain,
            tail,
        }
    }

    /// The extended stream: π1's `stream` then the tail (the segments' input states, the computed values), from π1's
    /// chain run on it from its seed `seed` (`transcript::chain_seed` of π1's name, contract IV and public input).
    pub fn extended(&self, seed: [u8; STATE_BYTES], stream: &[u8]) -> Vec<u8> {
        let mut states = vec![(seed, [0u8; RATE])];
        for range in &self.chain[1..] {
            let last = states.last().expect("the seed").0;
            let rate = chain_rate(&[&last, &stream[range.start as usize..range.end as usize]]);
            states.push((state_of(&rate), rate));
        }
        let mut out = stream.to_vec();
        for &(k, kind) in &self.tail {
            let (state, rate) = &states[k];
            match kind {
                0 => out.extend(state),
                1 => out.extend(scalar_bytes(challenge_of(state))),
                w => out.extend(scalar_bytes(challenge_at(rate, w as usize - 1))),
            }
        }
        assert_eq!(out.len(), self.stream_len, "the extended stream");
        out
    }

    /// The side scalars on the extended stream.
    pub fn side_values(&self, extended: &[u8]) -> Vec<E> {
        side_values(&self.scalars, extended)
    }
}

/// Side scalars from their bytes in the extended stream.
pub fn side_values(scalars: &[(u32, u8)], extended: &[u8]) -> Vec<E> {
    scalars
        .iter()
        .map(|&(at, len)| scalar_at(extended, at as usize, len as usize))
        .collect()
}
