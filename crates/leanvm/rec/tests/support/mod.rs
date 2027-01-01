// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! What the integration tests share (`mod support;`): a deep stack, hex, a fixed random stream, M's proof of a prepared
//! guest, the Lean runners' circuit text, and an evaluator of π2's circuit from its description alone ([`Audit`], from
//! the adversarial reviews of the leanPCS switch and of D8t).
#![allow(dead_code)]

use std::collections::HashMap;
use std::fmt::Write;
use std::path::Path;

use leanvm_rec::circuit::compile::LOG_WIDTH;
use leanvm_rec::circuit::spec::{CallWord, Circuit, Formula, PublicInputs, Source};
use leanvm_rec::inner::Recording;
use leanvm_rec::pipeline::{CAPACITY, Guest, Options, Pass, Pipeline};
use leanvm_statement::field::{E, K};

/// `f` on a thread of a 1 GiB stack (the recorder's and the compiler's recursion), its panic passed on.
pub fn deep<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
    match std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(f)
        .expect("a thread")
        .join()
    {
        Ok(r) => r,
        Err(panic) => std::panic::resume_unwind(panic),
    }
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The Lean module of the deployment of the guest's program: the guest's file name without its trailing digits (the
/// count of signatures) and with a capital first letter, for example `Xmss` for `xmss8.guest`.
pub fn module_name(guest: &Path) -> String {
    let stem = guest.file_stem().expect("a file").to_string_lossy();
    let program = stem.trim_end_matches(|c: char| c.is_ascii_digit());
    program[..1].to_uppercase() + &program[1..]
}

/// A 32-byte word in hex without its leading zeros (`0` for zero).
pub fn word_hex(bytes: &[u8; 32]) -> String {
    let h = hex(bytes);
    let t = h.trim_start_matches('0');
    if t.is_empty() { "0".into() } else { t.into() }
}

/// xorshift64, a fixed stream.
pub fn xorshift(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

/// Runs the guest pipeline at the requested row width and keeps π2's witness for the test. The caller supplies a
/// thread with a deep stack.
pub fn middle_pass(log_width: u8) -> (Pipeline, Pass) {
    parallel::init();
    let file = std::env::var_os("LEANVM_GUEST").expect("LEANVM_GUEST: a prepared guest");
    let guest = Guest::load(Path::new(&file)).expect("a prepared guest");
    let options = Options {
        log_width,
        fast: false,
        files: false,
    };
    let pipeline = Pipeline::new(&guest.program, CAPACITY, options).expect("the deployment");
    let pass = pipeline
        .prove(&guest, true, &|_| {})
        .expect("a run within the capacity");
    (pipeline, pass)
}

/// Returns M's recorded verifier, public input and proof stream for the prepared guest. The caller supplies a
/// thread with a deep stack.
pub fn middle_proof() -> (Recording, [u8; 32], Vec<u8>) {
    let (pipeline, pass) = middle_pass(LOG_WIDTH);
    let middle = &pipeline.middle;
    (
        Recording::middle(&middle.layout, middle.iv),
        pass.public,
        pass.middle.stream,
    )
}

fn formula_text(f: &Formula) -> String {
    match f {
        Formula::Forward => "F".into(),
        Formula::Expr(p) => {
            let mut s = format!("E {}", p.linear.len());
            for &(c, k) in &p.linear {
                write!(s, " {c}:{:x}", k.0).unwrap();
            }
            write!(s, " {}", p.quadratic.len()).unwrap();
            for &(a, b, k) in &p.quadratic {
                write!(s, " {a}:{b}:{:x}", k.0).unwrap();
            }
            if p.constant.0 != 0 {
                write!(s, " C{:x}", p.constant.0).unwrap();
            }
            s
        }
        Formula::Port(limbs) => {
            format!(
                "P {}{}",
                limbs.len(),
                limbs.iter().map(|l| format!(" {l}")).collect::<String>()
            )
        }
    }
}

fn source_text(s: Source) -> String {
    match s {
        Source::Statement => "S".into(),
        Source::Root(i) => format!("R {i}"),
        Source::Element(i) => format!("E {i}"),
        Source::Zero => "Z".into(),
        Source::Pad => "P".into(),
        Source::ClaimHash(i) => format!("H {i}"),
    }
}

/// The circuit as `formal/`'s `pi2-circuit-diff` runner prints its own: the regions (the formulas' constant terms
/// included), blocks, ports, calls, the hashed claims, `κ`, `σ` by an FNV-1a hash and its
/// Keccak-256 (of its little-endian `u32`s, as `pi2::circuit::Circuit::digest` hashes it), and the digest of the PIOP's
/// circuit (`pi2::adapt`).
pub fn circuit_text(c: &Circuit) -> String {
    let mut out = String::new();
    let o = &mut out;
    writeln!(o, "circuit").unwrap();
    writeln!(o, "log_n {} log_width {}", c.log_n, c.log_width).unwrap();
    writeln!(o, "regions {}", c.regions.len()).unwrap();
    for r in &c.regions {
        writeln!(o, "region {}", r.name).unwrap();
        for f in &r.roles {
            writeln!(o, " {}", formula_text(f)).unwrap();
        }
    }
    writeln!(o, "blocks {}", c.blocks.len()).unwrap();
    for b in &c.blocks {
        writeln!(o, "block {} {} {}", b.row, b.log_rows, b.region).unwrap();
    }
    writeln!(o, "ports {}", c.ports.len()).unwrap();
    for p in &c.ports {
        writeln!(o, "port {} {}", p.position, source_text(p.source)).unwrap();
    }
    writeln!(o, "calls {}", c.calls.len()).unwrap();
    for call in &c.calls {
        let words: String = call
            .iter()
            .map(|w| match *w {
                CallWord::Const(bytes) => format!(" C{}", word_hex(&bytes)),
                CallWord::Root(i) => format!(" R{i}"),
                CallWord::RootTail(i) => format!(" T{i}"),
                CallWord::Element(i) => format!(" E{i}"),
                CallWord::Pair { element, coordinate } => format!(" Q{element}:{coordinate}"),
            })
            .collect();
        writeln!(o, "call {}{words}", call.len()).unwrap();
    }
    let list = |l: &[u32]| l.iter().map(|i| format!(" {i}")).collect::<String>();
    writeln!(o, "hashed {}{}", c.hashed.len(), list(&c.hashed)).unwrap();
    writeln!(o, "kappa {}", c.kappa.len()).unwrap();
    for &(i, k) in &c.kappa {
        writeln!(o, "k {i} {:x}", k.0).unwrap();
    }
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &s in &c.sigma {
        h = (h ^ s as u64).wrapping_mul(0x0000_0100_0000_01b3);
    }
    writeln!(o, "sigma {} {h:x}", c.sigma.len()).unwrap();
    let sigma: Vec<u8> = c.sigma.iter().flat_map(|s| s.to_le_bytes()).collect();
    writeln!(o, "sigma_keccak {}", hex(&primitives::hash::hash(&sigma))).unwrap();
    writeln!(o, "digest {}", hex(&leanvm_rec::pi2::adapt::adapt(c).digest())).unwrap();
    writeln!(o, "end").unwrap();
    out
}

pub const FREE: u32 = u32::MAX;
pub const HOLE: u32 = u32::MAX - 1;

/// A forced push: the formula's plus a difference, or a word.
#[derive(Clone, Copy)]
pub enum Force {
    Add(K),
    Set(K),
}

/// π2's circuit read from its description alone (`spec::Circuit`: regions, blocks, σ, κ, ports), without the layout
/// framework: where each position's value comes from, and the witness recomputed from its given words.
pub struct Audit<'a> {
    pub c: &'a Circuit,
    pub w: usize,
    pub row_regions: Vec<u16>,
    pub kappa: Vec<K>,
    /// Per position: the expression slot whose push it holds, FREE (a forward-only cycle) or HOLE.
    pub origin: Vec<u32>,
    /// Per position: 0 not an expression slot, 1 an ordinary one, 2 a bit (`c^2` of itself), 3 another self-reference.
    pub kind: Vec<u8>,
    /// The ordinary expression slots, operands first.
    pub order: Vec<u32>,
}

impl<'a> Audit<'a> {
    pub fn formula(&self, i: usize) -> &Formula {
        self.c.formula(&self.row_regions, i)
    }

    /// The name of position `p`'s region.
    pub fn region(&self, p: usize) -> &str {
        match self.row_regions[p / self.w] {
            u16::MAX => "(none)",
            r => &self.c.regions[r as usize].name,
        }
    }

    pub fn new(c: &'a Circuit) -> Self {
        c.check_shape().expect("the shape");
        let (n, w) = (c.n(), c.width());
        let row_regions = c.row_regions();
        let kappa = c.kappa_column();
        let mut pred = vec![u32::MAX; n];
        for (i, &s) in c.sigma.iter().enumerate() {
            if (s as usize) < n {
                assert_eq!(pred[s as usize], u32::MAX, "sigma injective");
                pred[s as usize] = i as u32;
            }
        }
        let is_forward = |i: usize| matches!(c.formula(&row_regions, i), Formula::Forward);
        let mut origin = vec![FREE; n];
        for q in 0..n {
            let mut j = pred[q];
            if j == u32::MAX {
                assert!(
                    matches!(c.formula(&row_regions, q), Formula::Port(_)),
                    "only a hole has no push into it"
                );
                origin[q] = HOLE;
                continue;
            }
            let mut free = false;
            while is_forward(j as usize) {
                if j as usize == q {
                    free = true;
                    break;
                }
                j = pred[j as usize];
                assert_ne!(j, u32::MAX, "a forward is pushed to");
            }
            origin[q] = if free { FREE } else { j };
            if !free {
                assert!(
                    matches!(c.formula(&row_regions, j as usize), Formula::Expr(_)),
                    "a port pushes outside"
                );
            }
        }
        let mut kind = vec![0u8; n];
        for p in 0..n {
            let Formula::Expr(poly) = c.formula(&row_regions, p) else {
                continue;
            };
            let row = p & !(w - 1);
            let selfref = poly.reads().any(|cell| origin[row + cell as usize] == p as u32);
            kind[p] = if !selfref {
                1
            } else if poly.linear.is_empty()
                && poly.quadratic == vec![((p - row) as u8, (p - row) as u8, K(1))]
                && kappa[p] == K(0)
            {
                2
            } else {
                3
            };
        }
        let mut a = Self {
            c,
            w,
            row_regions,
            kappa,
            origin,
            kind,
            order: Vec::new(),
        };
        a.sort();
        a
    }

    /// The ordinary expression slots in an order where each comes after those it reads; panics on a cycle.
    fn sort(&mut self) {
        let n = self.c.n();
        let mut state = vec![0u8; n];
        let mut order = Vec::new();
        let mut stack: Vec<(u32, u8)> = Vec::new();
        for p0 in 0..n {
            if self.kind[p0] != 1 || state[p0] != 0 {
                continue;
            }
            state[p0] = 1;
            stack.push((p0 as u32, 0));
            while let Some(&(p, k)) = stack.last() {
                let p = p as usize;
                let Formula::Expr(poly) = self.formula(p) else {
                    unreachable!()
                };
                let reads: Vec<u8> = poly.reads().collect();
                let row = p & !(self.w - 1);
                let mut pushed = false;
                let mut k = k as usize;
                while k < reads.len() {
                    let o = self.origin[row + reads[k] as usize];
                    k += 1;
                    if o == FREE || o == HOLE || self.kind[o as usize] != 1 {
                        continue;
                    }
                    let o = o as usize;
                    match state[o] {
                        0 => {
                            stack.last_mut().expect("a frame").1 = k as u8;
                            state[o] = 1;
                            stack.push((o as u32, 0));
                            pushed = true;
                            break;
                        }
                        1 => panic!("a cycle of expression slots through {o} and {p}"),
                        _ => {}
                    }
                }
                if !pushed {
                    state[p] = 2;
                    order.push(p as u32);
                    stack.pop();
                }
            }
        }
        self.order = order;
    }

    /// The witness recomputed from `given` (its words at the bits, the other self-references, the free cycles and the
    /// holes; every other position from the formulas), the pushes of the `forced` slots replaced (a cheating prover's
    /// consistent witness downstream of a wrong value).
    pub fn evaluate(&self, given: &[K], forced: &HashMap<usize, Force>) -> Vec<K> {
        let n = self.c.n();
        let mut push = vec![K(0); n];
        let value_of = |push: &[K], q: usize| -> K {
            match self.origin[q] {
                FREE | HOLE => given[q],
                o => match self.kind[o as usize] {
                    1 => push[o as usize],
                    _ => given[o as usize],
                },
            }
        };
        let mut cells = vec![K(0); self.w];
        for &p in &self.order {
            let p = p as usize;
            let Formula::Expr(poly) = self.formula(p) else {
                unreachable!()
            };
            let row = p & !(self.w - 1);
            for cell in poly.reads() {
                cells[cell as usize] = value_of(&push, row + cell as usize);
            }
            push[p] = match forced.get(&p) {
                None => poly.eval(&cells) + self.kappa[p],
                Some(Force::Add(d)) => poly.eval(&cells) + self.kappa[p] + *d,
                Some(Force::Set(v)) => *v,
            };
        }
        (0..n).map(|q| value_of(&push, q)).collect()
    }

    /// Each port's limb cells.
    pub fn port_cells(&self) -> Vec<Vec<usize>> {
        self.c
            .ports
            .iter()
            .map(|port| {
                let Formula::Port(cells) = self.formula(port.position as usize) else {
                    unreachable!()
                };
                let row = port.position as usize & !(self.w - 1);
                cells.iter().map(|&cell| row + cell as usize).collect()
            })
            .collect()
    }

    /// Per position: the ports its value reaches (bit `J % 128` of word `J / 128`).
    pub fn port_masks(&self) -> Vec<[u128; 2]> {
        let n = self.c.n();
        assert!(self.c.ports.len() <= 256);
        let mut mask = vec![[0u128; 2]; n];
        for (j, cells) in self.port_cells().iter().enumerate() {
            for &q in cells {
                match self.origin[q] {
                    FREE => mask[q][j / 128] |= 1 << (j % 128),
                    HOLE => panic!("a port reads a hole"),
                    o => mask[o as usize][j / 128] |= 1 << (j % 128),
                }
            }
        }
        for &p in self.order.iter().rev() {
            let p = p as usize;
            let m = mask[p];
            if m == [0, 0] {
                continue;
            }
            let Formula::Expr(poly) = self.formula(p) else {
                unreachable!()
            };
            let row = p & !(self.w - 1);
            for cell in poly.reads() {
                let q = row + cell as usize;
                let at = match self.origin[q] {
                    FREE => q,
                    HOLE => panic!("slot {p} in the ports' cone reads a hole"),
                    o => o as usize,
                };
                mask[at][0] |= m[0];
                mask[at][1] |= m[1];
            }
        }
        mask
    }

    /// The public inputs the witness `w`'s ports hold (the zero ports aside), the others `like`'s.
    pub fn public_of(&self, w: &[K], like: &PublicInputs) -> PublicInputs {
        let mut public = like.clone();
        for (port, cells) in self.c.ports.iter().zip(self.port_cells()) {
            let limbs: Vec<u64> = cells.iter().map(|&q| w[q].0).collect();
            match port.source {
                Source::Statement => {
                    for (l, x) in limbs.iter().enumerate() {
                        public.statement[8 * l..8 * l + 8].copy_from_slice(&x.to_be_bytes());
                    }
                }
                Source::ClaimHash(i) => {
                    for (l, x) in limbs.iter().enumerate() {
                        public.claim_hashes[i as usize][8 * l..8 * l + 8].copy_from_slice(&x.to_be_bytes());
                    }
                }
                Source::Root(i) => {
                    for (l, x) in limbs.iter().enumerate() {
                        public.roots[i as usize][32 - 8 * l..40 - 8 * l].copy_from_slice(&x.to_be_bytes());
                    }
                }
                Source::Element(i) => public.elements[i as usize] = E::new(limbs[0], limbs[1], limbs[2]),
                Source::Zero | Source::Pad => {}
            }
        }
        public
    }
}
