// Part of this repository (from the adversarial review of D8t, `docs/night/rd8t.md`). The evaluator is
// `tests/circuit_audit.rs`'s (`Audit`), with several forced pushes. MIT OR Apache-2.0; see AGENTS.md.
//! Attacks on D8t's Keccak-f gadget (`circuit::keccak8`, rows of 8) and on π2's PIOP in rows of 8 (`r = 3`), on a
//! small circuit built with the compiler's own units: a one-block Keccak-256 whose digest is the statement's port, a
//! two-block sponge read on 13 lanes (three planes of its last round made, the other D values in `keccak8/d` rows,
//! its second block's bits XORed at fused slots) whose lanes are element ports, and `E` units whose slot operand is
//! copied first (rows of 8 have no forwarded unit).
//!
//! A dishonest witness is made by an evaluator that reads the circuit's description alone (`spec::Circuit`): one or
//! several pushes are forced to a wrong value and **everything downstream is recomputed**, so the witness holds
//! everywhere but at the forced slots, and the public inputs are read back from its ports (a prover claiming the wrong
//! digest). Each must be rejected by `spec::Circuit::check` at a forced slot and, end to end, leave a false claim of
//! π2's verifier (`prove_with` on the dishonest witness, `claims_hold`):
//!
//! - a wrong push at every role of a Θ row, a Χ row and a `d` row (a `b`, a `C` at either copy, a spare role's push,
//!   a χ output, a `D`), with a bit flipped and with a non-bit;
//! - `C` swapped between two columns, the two copies of one `C` disagreeing;
//! - a wrong `D` (the rotation dropped; θ skipped: every `D` of a round zero);
//! - a round skipped (its outputs its inputs: the first, a middle and the last one, of a whole permutation and of
//!   those whose last round makes one and three planes), ι skipped;
//! - a wrong padding or capacity constant, a wrong XOR of a later block, a wrong copy of an `E` unit's operand;
//! - a raw change of one cell of every role (no recomputation): rejected, but at a Χ row's role 7, a forward no
//!   formula reads, which is free and changes nothing;
//! - other message bits, recomputed: the witness holds and its ports are Keccak-256's and the sponge's of the new
//!   message (the gadget computes Keccak-f on the prover's bits, whatever they are);
//! - the stream: each of the 8 fold values, `σ(t)` and `κ(t)` changed leaves its claim false (π2v7, `docs/night/rlcvp.md`).
//!
//! `cargo test --release -p leanvm_rec --test d8t_attacks -- --nocapture`

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

use std::collections::HashMap;

use leanvm_rec::circuit::keccak::{Bit, RATE_BITS, Run, Sponge};
use leanvm_rec::circuit::layout::{Builder, Finished, Value};
use leanvm_rec::circuit::spec::{Circuit, Failure, Formula, PublicInputs, Source};
use leanvm_rec::circuit::units::{Arith, Bools, Op, Packer, Ports};
use leanvm_rec::pi2::adapt;
use leanvm_rec::pi2::prover::{self, Setup, claims_hold, open, prove, prove_with, verify_openings};
use leanvm_rec::pi2::verifier::{Spec, verify};
use leanvm_statement::field::{E, K};
use leanvm_statement::transcript::{Checks, keccak256, keccak256_rate};

const FREE: u32 = u32::MAX;
const HOLE: u32 = u32::MAX - 1;
const W: usize = 8;

/// A forced push: the formula's plus a difference, or a word.
#[derive(Clone, Copy)]
enum Force {
    Add(K),
    Set(K),
}

/// `tests/circuit_audit.rs`'s evaluator: the circuit from its description alone.
struct Audit<'a> {
    c: &'a Circuit,
    row_regions: Vec<u16>,
    kappa: Vec<K>,
    /// Per position: the expression slot whose push it holds, FREE (a forward-only cycle) or HOLE.
    origin: Vec<u32>,
    /// Per position: 0 not an expression slot, 1 an ordinary one, 2 a bit (`c^2` of itself), 3 another self-reference.
    kind: Vec<u8>,
    order: Vec<u32>,
}

impl<'a> Audit<'a> {
    fn formula(&self, i: usize) -> &Formula {
        self.c.formula(&self.row_regions, i)
    }

    fn region(&self, p: usize) -> &str {
        match self.row_regions[p / W] {
            u16::MAX => "(none)",
            r => &self.c.regions[r as usize].name,
        }
    }

    fn new(c: &'a Circuit) -> Self {
        c.check_shape().expect("the shape");
        assert_eq!(c.width(), W);
        let n = c.n();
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
                assert!(matches!(c.formula(&row_regions, q), Formula::Port(_)), "only a hole has no push into it");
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
            }
            origin[q] = if free { FREE } else { j };
        }
        let mut kind = vec![0u8; n];
        for p in 0..n {
            let Formula::Expr(poly) = c.formula(&row_regions, p) else { continue };
            let row = p & !(W - 1);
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
        let mut a = Self { c, row_regions, kappa, origin, kind, order: Vec::new() };
        a.sort();
        a
    }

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
                let Formula::Expr(poly) = self.formula(p) else { unreachable!() };
                let reads: Vec<u8> = poly.reads().collect();
                let row = p & !(W - 1);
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
    /// holes), the pushes of the `forced` slots replaced.
    fn evaluate(&self, given: &[K], forced: &HashMap<usize, Force>) -> Vec<K> {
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
        let mut cells = vec![K(0); W];
        for &p in &self.order {
            let p = p as usize;
            let Formula::Expr(poly) = self.formula(p) else { unreachable!() };
            let row = p & !(W - 1);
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
}

/// The public inputs a witness's ports hold.
fn public_of(c: &Circuit, w: &[K], like: &PublicInputs) -> PublicInputs {
    let row_regions = c.row_regions();
    let mut public = like.clone();
    for port in &c.ports {
        let Formula::Port(cells) = c.formula(&row_regions, port.position as usize) else { unreachable!() };
        let row = port.position as usize & !(W - 1);
        let limbs: Vec<u64> = cells.iter().map(|&cell| w[row + cell as usize].0).collect();
        match port.source {
            Source::Statement => {
                for (l, x) in limbs.iter().enumerate() {
                    public.statement[8 * l..8 * l + 8].copy_from_slice(&x.to_be_bytes());
                }
            }
            Source::Element(i) => public.elements[i as usize] = E::new(limbs[0], limbs[1], limbs[2]),
            other => panic!("no {other:?} port here"),
        }
    }
    public
}

fn xorshift(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

const LEN_A: usize = 100;
const LEN_B: usize = 200;
const LANES_B: usize = 13;

struct Built {
    f: Finished,
    runs: Vec<Run>,
    public: PublicInputs,
    /// The messages' bits' self-loops, as (region, index among the region's bits in creation order).
    bits_a: usize,
    bits_b_first: usize,
    bits_b_later: usize,
}

/// The public inputs of the messages: the statement Keccak-256 of `a`; the elements the first 12 lanes of the sponge's
/// rate after `b`, three lanes each, then the product, the sum and the square of elements 0 and 1.
fn reference(a: &[u8], b: &[u8]) -> PublicInputs {
    let rate = keccak256_rate(b);
    let lane = |l: usize| u64::from_le_bytes(rate[8 * l..8 * l + 8].try_into().expect("8 bytes"));
    let mut elements: Vec<E> = (0..4).map(|i| E::new(lane(3 * i), lane(3 * i + 1), lane(3 * i + 2))).collect();
    let (x, y) = (elements[0], elements[1]);
    elements.extend([x * y, x + y, y * y]);
    PublicInputs { statement: keccak256(a), roots: vec![], elements, claim_hashes: vec![] }
}

fn build(a: &[u8], m: &[u8]) -> Built {
    assert_eq!((a.len(), m.len()), (LEN_A, LEN_B));
    let mut b = Builder::new(3);
    let mut sponge = Sponge::new(&mut b);
    let mut bools = Bools::new(&mut b);
    let mut packer = Packer::new(&mut b);
    let mut arith = Arith::new(&mut b);
    let mut ports = Ports::new(&mut b);
    let bit = |bytes: &[u8], i: usize| bytes[i / 8] >> (i % 8) & 1 == 1;
    // A: one block, its bits copied into the permutation.
    let bits_a: Vec<Bit> = (0..8 * LEN_A).map(|i| Bit::V(bools.bit_and_copy(&mut b, bit(a, i)).1)).collect();
    // B: its first block's bits copied, its second block's fused with their XOR slot (as `compile` makes them).
    let mut bits_b: Vec<Bit> = (0..RATE_BITS).map(|i| Bit::V(bools.bit_and_copy(&mut b, bit(m, i)).1)).collect();
    for i in RATE_BITS..8 * LEN_B {
        let (v, slot) = bools.bit_fused(&mut b, bit(m, i));
        sponge.fused.insert(v, slot);
        bits_b.push(Bit::V(v));
    }
    let digest = sponge.keccak256(&mut b, &bits_a);
    let lanes = sponge.keccak256_lanes(&mut b, &bits_b, LANES_B);
    assert_eq!(sponge.close_fused(&mut b), 0);
    // The statement's limbs: limb `l` the big-endian word of the digest's bytes `8l .. 8l + 8`.
    let statement: Vec<Value> = (0..4)
        .map(|l| {
            let bits: Vec<(usize, Value)> = (0..64).map(|e| (e, digest[8 * (8 * l + 7 - e / 8) + e % 8])).collect();
            packer.pack(&mut b, &mut sponge.constants, &bits)
        })
        .collect();
    ports.port(&mut b, &statement, Source::Statement);
    // The elements: three lanes each, a lane's bit `e` at exponent `e`.
    let limb = |b: &mut Builder, packer: &mut Packer, sponge: &mut Sponge, l: usize| {
        let bits: Vec<(usize, Value)> = (0..64).map(|e| (e, lanes[64 * l + e])).collect();
        packer.pack(b, &mut sponge.constants, &bits)
    };
    let elements: Vec<[Value; 3]> = (0..4)
        .map(|i| std::array::from_fn(|k| limb(&mut b, &mut packer, &mut sponge, 3 * i + k)))
        .collect();
    for (i, e) in elements.iter().enumerate() {
        ports.port(&mut b, e, Source::Element(i as u32));
    }
    // `E` units whose slot operand does not end there: copied first in rows of 8.
    let product = arith.op(&mut b, Op::Mul, elements[0], elements[1], false);
    let sum = arith.op(&mut b, Op::Add, elements[0], elements[1], false);
    let square = arith.op(&mut b, Op::Square, elements[1], elements[1], false);
    for (i, e) in [product, sum, square].iter().enumerate() {
        ports.port(&mut b, e, Source::Element(4 + i as u32));
    }
    sponge.constants.close(&mut b);
    let runs = sponge.runs.clone();
    Built {
        f: b.finish(),
        runs,
        public: reference(a, m),
        bits_a: 8 * LEN_A,
        bits_b_first: RATE_BITS,
        bits_b_later: 8 * LEN_B - RATE_BITS,
    }
}

/// π2's PIOP on the circuit.
struct Piop {
    circuit: leanvm_rec::pi2::circuit::Circuit,
    spec: Spec,
    setup: Setup,
    iv: [u8; 32],
}

impl Piop {
    fn new(c: &Circuit) -> Self {
        let circuit = adapt::adapt(c);
        assert_eq!(circuit.log_row, 3, "rows of 8");
        let spec = Spec::of(&circuit);
        assert_eq!(spec.values(), 8 + 1, "8 fold values and σ(t)");
        let setup = Setup::new(&circuit);
        let iv = prover::iv(&[0x11; 32], &circuit.digest(), &setup.root(), setup.ood(), circuit.log_n);
        Self { circuit, spec, setup, iv }
    }

    /// The claims a proof made from `w` (a witness or not) leaves, each held or not.
    fn claims(&self, w: &[K], public: &PublicInputs) -> [bool; 3] {
        let (statement, values) = adapt::public_values(public);
        let proved =
            prove_with(&self.circuit, &self.spec, &self.setup, &self.iv, &statement, &values, &adapt::witness(w), false);
        claims_hold(&proved, &self.setup)
    }
}

struct Fixture {
    built: Built,
    piop: Piop,
}

impl Fixture {
    fn c(&self) -> &Circuit {
        &self.built.f.circuit
    }

    /// The final position of role `role` of creation row `row`.
    fn at(&self, row: u32, role: usize) -> usize {
        self.built.f.row_map[row as usize] as usize * W + role
    }

    /// Run `run`'s Θ row of column `(x, z)` in round `j` (creation row).
    fn theta(&self, run: usize, j: usize, x: usize, z: usize) -> u32 {
        self.built.runs[run].rows.start + (640 * j + 64 * x + z) as u32
    }

    /// Run `run`'s Χ row `(y, z)` in round `j` (creation row); the last round's only for the planes made.
    fn chi(&self, run: usize, j: usize, y: usize, z: usize) -> u32 {
        self.built.runs[run].rows.start + (640 * j + 320 + 64 * y + z) as u32
    }

    /// The planes run `run`'s last round makes.
    fn last_planes(&self, run: usize) -> usize {
        let made = self.built.runs[run].output.iter().filter(|&&v| v != leanvm_rec::circuit::keccak::UNMADE).count();
        made / 320
    }

    /// The dishonest witness of `forced` on the honest bits, checked: `Circuit::check` rejects it at a forced slot with
    /// the public inputs its ports hold (and rejects it with the honest ones); with `e2e`, π2's proof from it leaves a
    /// false claim. Returns the witness.
    fn cheat(&self, a: &Audit, label: &str, forced: &[(usize, Force)], e2e: bool) -> Vec<K> {
        let honest = &self.built.f.witness;
        let map: HashMap<usize, Force> = forced.iter().copied().collect();
        for &p in map.keys() {
            assert_eq!(a.kind[p], 1, "{label}: {p} ({}) is an ordinary slot", a.region(p));
        }
        let w = a.evaluate(honest, &map);
        assert!(w != *honest, "{label}: the cheat changes the witness");
        let public = public_of(self.c(), &w, &self.built.public);
        match self.c().check(&w, &public) {
            Err(Failure::Push { position, .. }) => {
                assert!(map.contains_key(&(position as usize)), "{label}: rejected at {position}, not a forced slot")
            }
            other => panic!("{label}: {other:?}"),
        }
        assert!(self.c().check(&w, &self.built.public).is_err(), "{label}: with the honest public inputs");
        let moved = public != self.built.public;
        if e2e {
            let holds = self.piop.claims(&w, &public);
            assert!(holds.contains(&false), "{label}: π2's claims all hold: {holds:?}");
            println!("{label}: rejected at a forced slot (ports moved: {moved}); π2's claims {holds:?}");
        } else {
            println!("{label}: rejected at a forced slot (ports moved: {moved})");
        }
        w
    }
}

fn messages(seed: &mut u64) -> (Vec<u8>, Vec<u8>) {
    let a = (0..LEN_A).map(|_| xorshift(seed) as u8).collect();
    let b = (0..LEN_B).map(|_| xorshift(seed) as u8).collect();
    (a, b)
}

fn deep<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
    std::thread::Builder::new().stack_size(1 << 30).spawn(f).expect("a thread").join().expect("no panic")
}

#[test]
fn d8t_attacks() {
    deep(attacks);
}

fn attacks() {
    let mut seed = 0x0dd8_7a77_ac45_0001u64;
    let (msg_a, msg_b) = messages(&mut seed);
    let built = build(&msg_a, &msg_b);
    let piop = Piop::new(&built.f.circuit);
    let fx = Fixture { built, piop };
    let c = fx.c();
    let honest = fx.built.f.witness.clone();
    let n = c.n();
    println!(
        "N = 2^{}, {} positions used, {} pairs, rows {:?}",
        c.log_n, fx.built.f.stats.positions_used, fx.built.f.stats.pairs, fx.built.f.stats.rows
    );
    // The honest witness: the ports are Keccak-256's and the sponge's (the reference), the evaluator reproduces it,
    // π2's proof of it leaves three true claims and its openings verify.
    assert_eq!(c.check(&honest, &fx.built.public), Ok(()));
    assert_eq!(public_of(c, &honest, &fx.built.public), fx.built.public);
    let a = Audit::new(c);
    assert!(a.evaluate(&honest, &HashMap::new()) == honest, "the witness is the formulas' on its bits");
    let (statement, values) = adapt::public_values(&fx.built.public);
    let witness = adapt::witness(&honest);
    let p = &fx.piop;
    let mut proved = prove(&p.circuit, &p.spec, &p.setup, &p.iv, &statement, &values, &witness);
    assert_eq!(claims_hold(&proved, &p.setup), [true; 3], "the honest proof's claims hold");

    // The stream's last nine scalars are the 8 fold values and σ(t) (π2v8: `κ(t)` is the verifier's own, zero here):
    // each changed leaves its claim false (W's for a fold value; the setup's for σ(t), which the claim on `Q` reads too).
    let stream = proved.stream.clone();
    let honest_reduced = proved.reduced.clone();
    for k in 0..9 {
        let mut bad = stream.clone();
        bad[stream.len() - 24 * (9 - k) + 7] ^= 0x10;
        let (other, _) = verify(&p.spec, &p.iv, &statement, &[], &bad, Checks::Enforce).expect("no degenerate challenge");
        proved.reduced = other;
        let holds = claims_hold(&proved, &p.setup);
        match k {
            0..8 => assert!(!holds[0], "fold value {k} changed: {holds:?}"),
            _ => assert!(!holds[1] && !holds[2], "σ(t) changed: {holds:?}"),
        }
    }
    println!("the 8 fold values and σ(t): each changed leaves its claim false");
    proved.reduced = honest_reduced;
    let (reduced, roots, openings) = open(proved, &p.setup);
    assert_eq!(
        verify_openings(p.circuit.log_n, &reduced, &roots, &p.setup.root(), p.setup.ood(), &openings),
        Ok(()),
        "the honest openings verify"
    );

    // The honest witness with other public inputs: the port's check, and exactly the claim on `Q` false.
    let mut other = fx.built.public.clone();
    other.statement[17] ^= 0x04;
    assert!(matches!(c.check(&honest, &other), Err(Failure::Public { .. })));
    assert_eq!(p.claims(&honest, &other), [true, true, false], "a digest bit changed in the public input");
    let mut other = fx.built.public.clone();
    other.elements[2] = other.elements[2] + E::new(0, 1 << 40, 0);
    assert!(matches!(c.check(&honest, &other), Err(Failure::Public { .. })));
    assert_eq!(p.claims(&honest, &other), [true, true, false], "a lane changed in the public input");

    // 1. A wrong push at every role of a Θ row, a Χ row and a `d` row, consistent downstream.
    let slots = |region: &str, role: usize| -> Vec<usize> {
        (0..n).filter(|&q| q % W == role && a.kind[q] == 1 && a.region(q) == region && c.sigma[q] as usize != q).collect()
    };
    for (region, roles) in [("keccak8/theta", 0..8), ("keccak8/chi", 0..7), ("keccak8/d", 0..8)] {
        for role in roles {
            let pool = slots(region, role);
            assert!(!pool.is_empty(), "{region} role {role}: no live slot");
            for k in 0..4 {
                let q = pool[xorshift(&mut seed) as usize % pool.len()];
                fx.cheat(&a, &format!("{region} role {role} at {q}, + 1"), &[(q, Force::Add(K(1)))], k == 0);
            }
            // A non-bit.
            let q = pool[xorshift(&mut seed) as usize % pool.len()];
            fx.cheat(&a, &format!("{region} role {role} at {q}, a non-bit"), &[(q, Force::Add(K(0x1_0000_0002)))], role % 3 == 0);
        }
    }

    // 2. C: swapped between two columns of a round; its two copies disagreeing.
    for (run, j) in [(0usize, 0usize), (1, 7), (2, 23)] {
        let (x1, z1) = (xorshift(&mut seed) as usize % 5, xorshift(&mut seed) as usize % 64);
        // Another column whose C differs.
        let c1 = honest[c.sigma[fx.at(fx.theta(run, j, x1, z1), 5)] as usize];
        let (x2, z2) = (0..320)
            .map(|k| (k / 64, k % 64))
            .find(|&(x, z)| honest[c.sigma[fx.at(fx.theta(run, j, x, z), 5)] as usize] != c1)
            .expect("a column of another parity");
        let c2 = c1 + K(1);
        let forced: Vec<(usize, Force)> = [5usize, 6]
            .iter()
            .flat_map(|&role| {
                [
                    (fx.at(fx.theta(run, j, x1, z1), role), Force::Set(c2)),
                    (fx.at(fx.theta(run, j, x2, z2), role), Force::Set(c1)),
                ]
            })
            .collect();
        fx.cheat(&a, &format!("run {run} round {j}: C swapped between columns ({x1}, {z1}) and ({x2}, {z2})"), &forced, true);
        let q = fx.at(fx.theta(run, j, x1, z1), 6);
        fx.cheat(&a, &format!("run {run} round {j}: C's second copy alone wrong at ({x1}, {z1})"), &[(q, Force::Add(K(1)))], true);
    }

    // 3. D: the D slot of column (x, z) is the push into its Θ row's role 7.
    let d_slot = |run: usize, j: usize, x: usize, z: usize| -> usize {
        let q = a.origin[fx.at(fx.theta(run, j, x, z), 7)] as usize;
        assert!(a.kind[q] == 1 && (a.region(q) == "keccak8/chi" || a.region(q) == "keccak8/d"));
        q
    };
    for (run, j) in [(0usize, 3usize), (0, 23), (1, 23), (2, 23), (2, 0)] {
        // θ skipped: every D of the round zero.
        let forced: Vec<(usize, Force)> =
            (0..320).map(|k| (d_slot(run, j, k / 64, k % 64), Force::Set(K(0)))).collect();
        fx.cheat(&a, &format!("run {run} round {j}: θ skipped (every D zero)"), &forced, true);
        // The rotation dropped: D[x][z] = C[x−1][z] + C[x+1][z].
        let cv = |x: usize, z: usize| honest[c.sigma[fx.at(fx.theta(run, j, x, z), 5)] as usize];
        let forced: Vec<(usize, Force)> = (0..320)
            .map(|k| (k / 64, k % 64))
            .map(|(x, z)| (d_slot(run, j, x, z), Force::Set(cv((x + 4) % 5, z) + cv((x + 1) % 5, z))))
            .collect();
        fx.cheat(&a, &format!("run {run} round {j}: D without its rotation"), &forced, j == 23);
    }

    // 4. A round skipped: its outputs (the Χ rows' roles 0..5) its inputs (the Θ rows' cells 0..5). ι skipped.
    for run in 0..3 {
        let last = fx.last_planes(run);
        println!("run {run}: its last round makes {last} planes");
        for j in [0usize, 11, 23] {
            let planes = if j == 23 { last } else { 5 };
            let mut forced = Vec::new();
            for y in 0..planes {
                for z in 0..64 {
                    for x in 0..5 {
                        let input = honest[fx.at(fx.theta(run, j, x, z), y)];
                        forced.push((fx.at(fx.chi(run, j, y, z), x), Force::Set(input)));
                    }
                }
            }
            fx.cheat(&a, &format!("run {run}: round {j} skipped"), &forced, true);
            // ι's ones: the plane-0 Χ rows whose cell 7 holds a one (π2v8: the `one` region's, no `κ`).
            let iota: Vec<(usize, Force)> = (0..64)
                .map(|z| fx.chi(run, j, 0, z))
                .filter(|&row| honest[fx.at(row, 7)] == K(1))
                .map(|row| (fx.at(row, 0), Force::Add(K(1))))
                .collect();
            assert!(!iota.is_empty());
            fx.cheat(&a, &format!("run {run}: round {j}'s ι skipped"), &iota, j == 0);
        }
    }
    assert_eq!((0..3).map(|run| fx.last_planes(run)).collect::<Vec<_>>(), vec![1, 5, 3]);

    // 5. The constants of a permutation's input (padding, capacity): the spare slots (zeros) and the `one` region's
    // slots (ones) pushing into a first round's Θ row; the later block's XORs (fused slots: `bit+xor`'s odd roles); the
    // `E` units' copies and limbs.
    for run in [0usize, 1] {
        let consts: Vec<usize> = (0..320 * 5)
            .map(|k| a.origin[fx.at(fx.theta(run, 0, (k / 5) / 64, (k / 5) % 64), k % 5)] as usize)
            .filter(|&q| (a.region(q) == "keccak8/theta" && q % W == 7) || a.region(q) == "one")
            .collect();
        let ones: Vec<usize> = consts.iter().copied().filter(|&q| a.region(q) == "one").collect();
        // No setup constant: a one's push is its formula's constant (its pull a free end).
        assert!(consts.iter().all(|&q| a.kappa[q] == K(0)));
        println!("run {run}: {} input constants in Θ rows' spare role, {} of them one", consts.len(), ones.len());
        // A's one block holds pad10*1's two ones; B's first block is all message, its capacity zeros.
        assert_eq!(ones.len(), if run == 0 { 2 } else { 0 }, "pad10*1's two ones");
        assert_eq!(consts.len(), if run == 0 { 1600 - 8 * LEN_A } else { 1600 - RATE_BITS });
        for &q in &ones {
            fx.cheat(&a, &format!("run {run}: a padding one at {q} made zero"), &[(q, Force::Add(K(1)))], true);
        }
        for _ in 0..3 {
            let q = consts[xorshift(&mut seed) as usize % consts.len()];
            fx.cheat(&a, &format!("run {run}: an input constant at {q} changed"), &[(q, Force::Add(K(1)))], true);
        }
    }
    // B's padding is in its second block: two ones XORed into the state in `xor` units, each a constant at the
    // unit's forward.
    let pad: Vec<usize> = (0..W)
        .step_by(2)
        .flat_map(|role| slots("xor", role))
        .map(|q| a.origin[q + 1] as usize)
        .filter(|&o| a.region(o) == "one")
        .collect();
    assert_eq!(pad.len(), 2, "pad10*1's two ones of the second block");
    for &q in &pad {
        fx.cheat(&a, &format!("run 2: a padding one at {q} made zero"), &[(q, Force::Add(K(1)))], true);
    }
    for (region, role) in [("bit+xor", 1usize), ("bit+xor", 5), ("xor", 0), ("copy", 0), ("e-mul", 1), ("e-add", 2), ("pack", 7), ("pack-top3", 3), ("bit+copy", 3)] {
        let pool = slots(region, role);
        assert!(!pool.is_empty(), "{region} role {role}: no live slot");
        let q = pool[xorshift(&mut seed) as usize % pool.len()];
        fx.cheat(&a, &format!("{region} role {role} at {q}, + 1"), &[(q, Force::Add(K(1)))], true);
    }

    // 6. A raw change of one cell (nothing recomputed), every role of the three regions' live rows: rejected (π2v8: a
    // Χ row's role 7 too, ι's cell).
    let mut free = 0;
    for (region, row_role) in [("keccak8/theta", 5usize), ("keccak8/chi", 0), ("keccak8/d", 0)] {
        let rows: Vec<usize> = slots(region, row_role).iter().map(|q| q / W).collect();
        for role in 0..W {
            // A `d` row's live units (a unit never used is a self-loop: its first cell is free and unread).
            let live = if region == "keccak8/d" { slots(region, role) } else { rows.iter().map(|y| y * W + role).collect() };
            for k in 0..6 {
                let q = live[xorshift(&mut seed) as usize % live.len()];
                let mut w = honest.clone();
                w[q] = w[q] + K(1 + k);
                let result = c.check(&w, &fx.built.public);
                // π2v8: a Χ row's role 7 is ι's cell (read by role 0), no longer a free self-loop.
                if region == "keccak8/chi" && role == 7 {
                    assert!(matches!(a.formula(q), Formula::Forward) && c.sigma[q] as usize != q);
                    free += 1;
                }
                {
                    assert!(result.is_err(), "{region} role {role} at {q}: a raw change is not caught");
                    if k == 0 {
                        let holds = fx.piop.claims(&w, &fx.built.public);
                        assert!(holds.contains(&false), "{region} role {role} at {q}: π2's claims all hold");
                    }
                }
            }
        }
    }
    println!("raw changes of one cell: rejected at every role, the Χ rows' role 7 (ι's cell, {free} tried) included");

    // 7. A non-bit at a message bit's self-loop: rejected at its own loop.
    let bit_loops = |region: &str| -> Vec<usize> { (0..n).filter(|&q| a.kind[q] == 2 && a.region(q) == region).collect() };
    for region in ["bit+copy", "bit+xor"] {
        let pool = bit_loops(region);
        let q = pool[xorshift(&mut seed) as usize % pool.len()];
        let mut given = honest.clone();
        given[q] = K(2);
        let w = a.evaluate(&given, &HashMap::new());
        let public = public_of(c, &w, &fx.built.public);
        match c.check(&w, &public) {
            Err(Failure::Push { position, .. }) => assert_eq!(a.origin[position as usize], q as u32),
            other => panic!("a non-bit at {q} ({region}): {other:?}"),
        }
        assert!(fx.piop.claims(&w, &public).contains(&false));
    }

    // 8. Other messages on the same circuit, the witness recomputed from their bits by the evaluator: it holds, and
    // its ports are the reference's of the new messages. The bits' self-loops are in creation order: A's, B's first
    // block's (`bit+copy`, roles 0, 2, 4, 6 of its rows), B's second block's (`bit+xor`).
    let loops_in_creation_order = |region: &str| -> Vec<usize> {
        let row_regions = c.row_regions();
        let mut out = Vec::new();
        for &final_row in &fx.built.f.row_map {
            let r = row_regions[final_row as usize];
            if r != u16::MAX && c.regions[r as usize].name == region {
                out.extend((0..W).step_by(2).map(|role| final_row as usize * W + role).filter(|&q| a.kind[q] == 2));
            }
        }
        out
    };
    let copied = loops_in_creation_order("bit+copy");
    let fused = loops_in_creation_order("bit+xor");
    assert_eq!(copied.len(), fx.built.bits_a + fx.built.bits_b_first);
    assert_eq!(fused.len(), fx.built.bits_b_later);
    for trial in 0..4 {
        let (ma, mb) = match trial {
            0 => (vec![0u8; LEN_A], vec![0u8; LEN_B]),
            1 => (vec![0xffu8; LEN_A], vec![0xffu8; LEN_B]),
            _ => messages(&mut seed),
        };
        let bit = |bytes: &[u8], i: usize| K((bytes[i / 8] >> (i % 8) & 1) as u64);
        let mut given = honest.clone();
        for (i, &q) in copied.iter().enumerate() {
            given[q] = if i < 8 * LEN_A { bit(&ma, i) } else { bit(&mb, i - 8 * LEN_A) };
        }
        for (i, &q) in fused.iter().enumerate() {
            given[q] = bit(&mb, RATE_BITS + i);
        }
        let w = a.evaluate(&given, &HashMap::new());
        let public = reference(&ma, &mb);
        assert_eq!(c.check(&w, &public), Ok(()), "trial {trial}: the recomputed witness holds with the reference's ports");
        assert_eq!(public_of(c, &w, &public), public);
        if trial == 2 {
            assert_eq!(fx.piop.claims(&w, &public), [true; 3]);
            // … and not with the first messages' public inputs.
            assert_eq!(fx.piop.claims(&w, &fx.built.public), [true, true, false]);
        }
    }
    println!("other messages, recomputed from their bits: Keccak-256 and the sponge's lanes at the ports");
}
