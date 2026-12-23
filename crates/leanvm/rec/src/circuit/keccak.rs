// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Keccak-256 as rows (docs/recursion.md): [`Sponge`], Keccak-256 over D8t's Keccak-f\[1600\] template
//! (`keccak8`, rows of 8): the first block's rate from the input bits and the padding (fresh constants),
//! its capacity known zero; later blocks XORed into the rate; the digest the first four lanes.

use leanvm_statement::field::K;

use super::keccak8::D8;
use super::keccak8p::D8p;
use super::keccak32::S32;
use super::layout::{Builder, PolyBuilder, Units, Value, forwards};
use super::spec::{Formula, Poly};

/// Keccak-256's rate, in lanes and bits.
pub const RATE_LANES: usize = 17;
pub const RATE_BITS: usize = 64 * RATE_LANES;

/// An output bit a permutation did not make (its lane is not read).
pub const UNMADE: Value = u32::MAX;

/// Fresh constants. A zero is an expression slot of formula 0 (its pull a free end): other regions' spare roles when
/// offered, else rows of its own. A one is a slot of the `one` region, whose every role's formula is the constant 1
/// (`docs/recursion.md`: no setup constant `κ`); [`Constants::close`] fills its rows to a power of two, so no block
/// pads it with rows whose constant pushes would not be their pulls. [`Constants::fresh`] makes no other word: the
/// compiler packs them from ones (`compile`), so its circuits have no `κ`; [`Constants::setup_constant`] makes the
/// setup's `κ` at a zero slot, for tests of the verifier's sum of `κ`.
pub struct Constants {
    units: Option<Units>,
    spare: Vec<(u32, usize)>,
    /// The `one` region, its rows made, and the ones made and not handed out (popped last first).
    one: Option<u16>,
    one_rows: usize,
    ones: Vec<Value>,
    /// Constants made, and the rows of their own.
    pub made: usize,
    pub own_rows: usize,
}

/// A spare role: an expression slot pushing 0, which a constant may take (`κ`) or which stays dead.
pub fn spare() -> Formula {
    Formula::Expr(Poly::default())
}

/// A role of the `one` region: the constant 1.
pub fn one() -> Formula {
    Formula::Expr(Poly {
        constant: K(1),
        ..Poly::default()
    })
}

impl Constants {
    pub fn new() -> Self {
        Self {
            units: None,
            spare: Vec::new(),
            one: None,
            one_rows: 0,
            ones: Vec::new(),
            made: 0,
            own_rows: 0,
        }
    }

    /// Offer a spare role (its formula [`spare`]).
    pub fn offer(&mut self, row: u32, role: usize) {
        self.spare.push((row, role));
    }

    /// A row of the `one` region, its every slot made.
    fn one_row(&mut self, b: &mut Builder) {
        let w = b.width();
        let region = *self
            .one
            .get_or_insert_with(|| b.region("one", (0..w).map(|_| one()).collect()));
        let row = b.row(region);
        self.one_rows += 1;
        let made: Vec<Value> = (0..w).map(|role| b.produce(row, role)).collect();
        self.ones.extend(made.into_iter().rev());
    }

    /// At least `n` ones made and not handed out: a permutation's are made before its rows, which are consecutive
    /// (`Sponge::absorb`).
    fn reserve_ones(&mut self, b: &mut Builder, n: usize) {
        while self.ones.len() < n {
            self.one_row(b);
        }
    }

    /// The `one` region's rows filled to a power of two (the ones not handed out end at free ends, as junk).
    pub fn close(&mut self, b: &mut Builder) {
        if self.one.is_some() {
            while !self.one_rows.is_power_of_two() {
                self.one_row(b);
            }
        }
    }

    /// A new value of word `k`, a zero or a one (no setup constant `κ`: a wider word packs from ones, `compile`).
    pub fn fresh(&mut self, b: &mut Builder, k: K) -> Value {
        assert!(
            k == K(0) || k == K(1),
            "a fresh constant is 0 or 1 (no setup constant κ), not {}",
            k.0
        );
        self.made += 1;
        if k == K(1) {
            if self.ones.is_empty() {
                self.one_row(b);
            }
            return self.ones.pop().expect("a one");
        }
        self.zero_slot(b, K(0))
    }

    /// A new value of word `k` at a zero slot whose push is the setup's constant `κ = k`: the compiler makes none (its
    /// circuits have no `κ`); for tests of the verifier's sum of `κ` (`tests/d8t_attacks.rs`).
    pub fn setup_constant(&mut self, b: &mut Builder, k: K) -> Value {
        self.made += 1;
        self.zero_slot(b, k)
    }

    /// A zero slot (a spare role offered, else a row of its own) pushing `κ = k` (nothing when `k` is 0).
    fn zero_slot(&mut self, b: &mut Builder, k: K) -> Value {
        let (row, role) = match self.spare.pop() {
            Some(slot) => slot,
            None => {
                let units = self.units.get_or_insert_with(|| {
                    let w = b.width();
                    let r = b.region("const", (0..w).map(|_| spare()).collect());
                    Units::new(r, 1, w)
                });
                let (row, role) = units.next(b);
                if role == 0 {
                    self.own_rows += 1;
                }
                (row, role)
            }
        };
        b.set_kappa(row, role, k);
        b.produce(row, role)
    }
}

impl Default for Constants {
    fn default() -> Self {
        Self::new()
    }
}

/// One input bit of a Keccak-256 call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bit {
    /// A value that may end at the permutation's slot (it has no other slot placement).
    V(Value),
    Zero,
    One,
}

/// XOR units for the later blocks: `a ⊕ b` at the slot reading its own pull `a` and the forward `b`.
pub struct Xors {
    units: Units,
}

impl Xors {
    pub fn new(b: &mut Builder) -> Self {
        let w = b.width();
        let mut roles = forwards(w);
        for u in 0..w / 2 {
            roles[2 * u] = Formula::Expr(PolyBuilder::new().linear(2 * u, 1).linear(2 * u + 1, 1).build());
        }
        let r = b.region("xor", roles);
        Self {
            units: Units::new(r, 2, w / 2),
        }
    }

    /// `a ⊕ b`: `a` ends here, `b` is forwarded.
    pub fn xor(&mut self, bld: &mut Builder, a: Value, b: Value) -> Value {
        let (row, base) = self.units.next(bld);
        bld.place(row, base, a);
        bld.place(row, base + 1, b);
        bld.produce(row, base)
    }
}

/// Keccak-f's template, by the rows' width: [`D8`] in rows of 8 (π2's circuits, the default), [`S32`] in rows of 32
/// (`docs/recursion.md`).
pub enum Template {
    D8(D8),
    S32(S32),
    /// D8t on two permutations a cell (`keccak8p`, `notes/x6h-arith.md`), and the permutation waiting for its
    /// partner.
    D8p(D8p, Option<Pending>),
}

/// The first permutation of a packed pair: its input, the lanes read, and its output's reserved values.
pub struct Pending {
    input: Vec<Bit>,
    lanes: usize,
    out: Vec<Value>,
}

impl Template {
    fn permute(&mut self, b: &mut Builder, constants: &mut Constants, input: &[Bit], lanes: usize) -> Vec<Value> {
        match self {
            Template::D8(t) => t.permute(b, constants, input, lanes),
            Template::S32(t) => t.permute(b, constants, input, lanes),
            Template::D8p(t, pending) => match pending.take() {
                // The first of a pair: its output's words now (the permutation of its input's words), as reserved
                // values that the pair's rows bind once the second permutation's input is known.
                None => {
                    let mut state = [0u64; 25];
                    for (i, &x) in input.iter().enumerate() {
                        let w = match x {
                            Bit::V(v) => b.word(v),
                            Bit::Zero => K(0),
                            Bit::One => K(1),
                        };
                        assert!(w.0 <= 1, "a permutation's input is bits");
                        state[i / 64] |= w.0 << (i % 64);
                    }
                    primitives::hash::keccak_f(&mut state);
                    let out: Vec<Value> = (0..1600)
                        .map(|i| {
                            if i < 64 * lanes {
                                b.reserve(K(state[i / 64] >> (i % 64) & 1))
                            } else {
                                UNMADE
                            }
                        })
                        .collect();
                    *pending = Some(Pending {
                        input: input.to_vec(),
                        lanes,
                        out: out.clone(),
                    });
                    out
                }
                Some(first) => {
                    t.permute_pair(
                        b,
                        constants,
                        &first.input,
                        input,
                        (first.lanes, lanes),
                        Some(&first.out),
                    )
                    .1
                }
            },
        }
    }

    /// The packed template's values that must be zero (`D8p::take_checks`); none for the others.
    fn take_checks(&mut self) -> Vec<Value> {
        match self {
            Template::D8p(t, _) => t.take_checks(),
            _ => Vec::new(),
        }
    }

    /// A packed permutation left without a partner runs with the zero state's.
    fn flush(&mut self, b: &mut Builder, constants: &mut Constants) {
        if let Template::D8p(t, pending) = self
            && let Some(first) = pending.take()
        {
            let zeros = vec![Bit::Zero; 1600];
            t.permute_pair(b, constants, &first.input, &zeros, (first.lanes, 1), Some(&first.out));
        }
    }
}

/// Keccak-256's sponge on rows.
pub struct Sponge {
    /// Keccak-f's template ([`D8`], rows of 8; [`S32`], rows of 32).
    pub permutation: Template,
    pub constants: Constants,
    pub xors: Xors,
    /// Permutations run.
    pub permutations: usize,
    /// The last rounds' planes not made, over the permutations (a last block whose caller reads fewer lanes than 25:
    /// D8t's 64 Χ rows a plane).
    pub planes_unmade: usize,
    /// Each permutation run: its rows, input and output (for the witness plan, `super::plan`).
    pub runs: Vec<Run>,
    /// Free bits with an XOR slot of their own (`units::Bools::bit_fused`): a later block XORs its state bit there
    /// instead of in an XOR unit, once a bit.
    pub fused: std::collections::HashMap<Value, (u32, usize)>,
}

/// A permutation run: the creation rows `rows` it made (consecutive), its input and its output values.
#[derive(Clone, Debug)]
pub struct Run {
    pub rows: std::ops::Range<u32>,
    pub input: Vec<Bit>,
    pub output: Vec<Value>,
}

impl Sponge {
    /// The sponge on D8t's permutation template (rows of 8; S32's in rows of 32), its rows' regions made first.
    pub fn new(b: &mut Builder) -> Self {
        Self::new_with(b, false)
    }

    /// [`Sponge::new`]; with `packed`, in rows of 8, two permutations a cell (`keccak8p`: the circuit layer only).
    pub fn new_with(b: &mut Builder, packed: bool) -> Self {
        let permutation = match b.width() {
            8 if packed => Template::D8p(D8p::new(b), None),
            8 => Template::D8(D8::new(b)),
            32 => Template::S32(S32::new(b)),
            w => panic!("no Keccak-f template in rows of {w}"),
        };
        Self {
            permutation,
            constants: Constants::new(),
            xors: Xors::new(b),
            permutations: 0,
            planes_unmade: 0,
            runs: Vec::new(),
            fused: std::collections::HashMap::new(),
        }
    }

    /// `s ⊕ v`, `s` a state bit (it ends here): at `v`'s own XOR slot if it has one unused, else in an XOR unit.
    fn xor(&mut self, b: &mut Builder, s: Value, v: Value) -> Value {
        match self.fused.remove(&v) {
            Some((row, role)) => {
                b.place(row, role, s);
                b.produce(row, role)
            }
            None => self.xors.xor(b, s, v),
        }
    }

    /// The values the caller must send to zero ports (the packed template's booleanity checks, `keccak8p`), once
    /// every permutation is made ([`Sponge::close_fused`]).
    pub fn take_checks(&mut self) -> Vec<Value> {
        self.permutation.take_checks()
    }

    /// Every unused XOR slot of a fused bit gets a fresh zero (its push, the bit, is junk), and the `one` region is
    /// closed ([`Constants::close`]): the sponge's last step. Returns how many slots were unused.
    pub fn close_fused(&mut self, b: &mut Builder) -> usize {
        self.permutation.flush(b, &mut self.constants);
        let mut slots: Vec<(u32, usize)> = self.fused.drain().map(|(_, slot)| slot).collect();
        slots.sort_unstable();
        for &(row, role) in &slots {
            let zero = self.constants.fresh(b, K(0));
            b.place(row, role, zero);
        }
        self.constants.close(b);
        slots.len()
    }

    /// Keccak-256 of `message` (bits in byte order, low bit first): the digest's 256 bits, likewise.
    pub fn keccak256(&mut self, b: &mut Builder, message: &[Bit]) -> Vec<Value> {
        self.keccak256_lanes(b, message, 4)
    }

    /// Keccak-256's sponge on `message`: its first `lanes` lanes after the last permutation (`4 ≤ lanes ≤ 17`: the
    /// digest, then the rest of the rate, `transcript::keccak256_rate`), `64 · lanes` bits in byte order.
    pub fn keccak256_lanes(&mut self, b: &mut Builder, message: &[Bit], lanes: usize) -> Vec<Value> {
        assert!((4..=RATE_LANES).contains(&lanes), "the digest's lanes and the rate's");
        assert!(message.len().is_multiple_of(8), "whole bytes");
        let blocks = message.len() / RATE_BITS + 1;
        let state = self.absorb(b, None, message, 0..blocks, lanes);
        self.lanes(state, lanes)
    }

    /// `K320(m) = keccak256(m ‖ 0x00) ‖ keccak256(m ‖ 0x01)[0..8]` (`pcs_claim::lean_pcs::k320`, a frame payload): its
    /// 320 bits in byte order. The two hashes share every block that lies within `m`: they are absorbed once, and the
    /// second hash's last block reads copies of that state (`copies`), so it costs one permutation more, not a hash.
    pub fn k320(&mut self, b: &mut Builder, copies: &mut super::units::Copies, message: &[Bit]) -> Vec<Value> {
        assert!(message.len().is_multiple_of(8), "whole bytes");
        let with = |suffix: u8| -> Vec<Bit> {
            let mut m = message.to_vec();
            m.extend((0..8).map(|j| if suffix >> j & 1 == 1 { Bit::One } else { Bit::Zero }));
            m
        };
        let (m0, m1) = (with(0), with(1));
        let blocks = m0.len() / RATE_BITS + 1;
        // The blocks within `m`: the same in both messages.
        let shared = (message.len() / RATE_BITS).min(blocks - 1);
        let (first, second) = if shared == 0 {
            // One block: no state to share; the second hash reads copies of the message's values.
            let m1: Vec<Bit> = m1
                .iter()
                .map(|&bit| match bit {
                    Bit::V(v) => Bit::V(copies.copy(b, v)),
                    constant => constant,
                })
                .collect();
            (self.keccak256(b, &m0), self.keccak256(b, &m1))
        } else {
            let state = self.absorb(b, None, message, 0..shared, 25);
            let copied: Vec<Value> = state.iter().map(|&v| copies.copy(b, v)).collect();
            let s0 = self.absorb(b, Some(state), &m0, shared..blocks, 4);
            let s1 = self.absorb(b, Some(copied), &m1, shared..blocks, 4);
            (self.lanes(s0, 4), self.lanes(s1, 4))
        };
        [&first[..], &second[..64]].concat()
    }

    /// The first `lanes` lanes of a state, every bit made.
    fn lanes(&self, state: Vec<Value>, lanes: usize) -> Vec<Value> {
        let out = state[..64 * lanes].to_vec();
        assert!(!out.contains(&UNMADE), "the lanes asked for are made");
        out
    }

    /// The sponge's blocks `blocks` of `message` (padded with pad10*1 after its last bit), from `state` (the state
    /// after the blocks before them; `None` for a fresh sponge, whose first block is the input itself): the state after
    /// them, the last permutation making `lanes` lanes (a later block reads the whole state).
    fn absorb(
        &mut self,
        b: &mut Builder,
        state: Option<Vec<Value>>,
        message: &[Bit],
        blocks: std::ops::Range<usize>,
        lanes: usize,
    ) -> Vec<Value> {
        let total = message.len() / RATE_BITS + 1;
        let padded_len = total * RATE_BITS;
        // pad10*1: 0x01 after the message, 0x80 in the last byte.
        let bit_of = |i: usize| -> Bit {
            if i < message.len() {
                message[i]
            } else if i == message.len() || i == padded_len - 1 {
                Bit::One
            } else {
                Bit::Zero
            }
        };
        let mut state = state;
        let end = blocks.end;
        for block in blocks {
            let mut input: Vec<Bit> = vec![Bit::Zero; 1600];
            match &state {
                None => {
                    for (i, slot) in input.iter_mut().enumerate().take(RATE_BITS) {
                        *slot = bit_of(block * RATE_BITS + i);
                    }
                }
                Some(state) => {
                    for (i, slot) in input.iter_mut().enumerate() {
                        let bit = if i < RATE_BITS {
                            bit_of(block * RATE_BITS + i)
                        } else {
                            Bit::Zero
                        };
                        *slot = Bit::V(match bit {
                            Bit::V(v) => self.xor(b, state[i], v),
                            Bit::Zero => state[i],
                            Bit::One => {
                                let one = self.constants.fresh(b, K(1));
                                self.xors.xor(b, state[i], one)
                            }
                        });
                    }
                }
            }
            // The ones the permutation takes (ι's, the input's), made before its rows, which are consecutive.
            let iota = super::keccak8::iota_ones();
            self.constants
                .reserve_ones(b, iota + input.iter().filter(|&&x| x == Bit::One).count());
            let first_row = b.rows() as u32;
            // A later block reads the whole state; the last, the lanes asked for.
            let read = if block + 1 == end { lanes } else { 25 };
            let out = self.permutation.permute(b, &mut self.constants, &input, read);
            self.runs.push(Run {
                rows: first_row..b.rows() as u32,
                input,
                output: out.clone(),
            });
            self.permutations += 1;
            self.planes_unmade += 5 - read.div_ceil(5);
            state = Some(out);
        }
        state.expect("a block")
    }
}
