-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Ball.Gadgets

/-!
# The SampleInBall circuit, as the values of its cells

`crates/mldsa/circuit/src/circuit.rs`, `sample_in_ball`, transcribed cell by cell on the gadgets of `Mldsa.Bits.Gadgets`
(at `K`) and `Mldsa.Ball.Gadgets`' `pack`. Its inputs are the 1088 bits of `SHAKE256(c̃)`'s first block (`s n`, bit
`n mod 8` of byte `n / 8`, as `byte_bits`) and, for each of the 60 steps `t`, the 8 free bits `jb t k` of `j`
(`bits_of(j, 8)`, bit cells); every other cell is a function of these. Its constraints (`Sat`) are the two `assert_eq`s:
the register's bit 8 is `1` after the bytes, and each step's repacked `j` equals `selected[t]`. Its output (`ballC`) is
`c` as `K` values: `0` for `0`, `2 = x` for `+1`, `1` for `−1`.

The Rust's loops over `k` that read and write only `c[k]` (or `count[t]`, `selected[t]`) are pointwise updates here;
`count`'s update runs `t` downwards so that it reads the old `count[t − 1]`, as here.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Ball

open Spec.Field Mldsa.Bits

/-! ## The bytes: selection -/

/-- The selection's registers: the 9-bit `i` (bit `k < 9`), the one-hot `count` (`t ≤ 60`, 61 cells) and the 60
`selected` words. -/
structure Sel where
  /-- Bit `k` of the register `i`, low first. -/
  i : Nat → K
  /-- `count[t]`. -/
  count : Nat → K
  /-- `selected[t]`. -/
  selected : Nat → K

/-- Before the bytes: `i = 196 = N − τ` as constant bits, `count = [1, 0, …]`, `selected = 0`. -/
def selInit : Sel where
  i k := bitF ((196 : Nat).testBit k)
  count t := if t = 0 then 1 else 0
  selected _ := 0

/-- `x > y` on the low `n` bits, low bit first (`Gb::gt`): `gt ← mux(a ⊕ b, gt, a)`. -/
def gGt (x y : Nat → K) : Nat → K
  | 0 => 0
  | n + 1 => muxG (xorG (x n) (y n)) (gGt x y n) (x n)

/-- The carry into bit `k` of `i + c`: `carry ← mul(bit, carry)` from `c`. -/
def carry (i : Nat → K) (c : K) : Nat → K
  | 0 => c
  | k + 1 => andG (i k) (carry i c k)

/-- Byte `p`'s bits as cells, low first. -/
def byteCell (s : Nat → Bool) (p : Nat) : Nat → K := fun k ↦ bitF (s (8 * p + k))

/-- Byte `p`'s `accept = ¬(byte > i_low ∨ i_8)`. -/
def acceptCell (s : Nat → Bool) (p : Nat) (st : Sel) : K := notG (orG (gGt (byteCell s p) st.i 8) (st.i 8))

/-- Byte `p`'s rows: `accept`; `i += accept`; `selected[t] ^= accept·count[t]·pack(byte)` for `t < min(60, p − 7)`;
`count` shifted up by `accept`. -/
def byteStep (s : Nat → Bool) (p : Nat) (st : Sel) : Sel where
  i k := if k < 9 then xorG (st.i k) (carry st.i (acceptCell s p st) k) else st.i k
  count t :=
    if t ≤ 60 then muxG (acceptCell s p st) (st.count t) (if t = 0 then 0 else st.count (t - 1)) else st.count t
  selected t :=
    if t < min 60 (p - 7) then
      xorG (st.selected t) (andG (andG (acceptCell s p st) (st.count t)) (gPackFrom (byteCell s p) 0 8))
    else st.selected t

/-- The registers after bytes `8, …, 8 + n − 1`. -/
def selAfter (s : Nat → Bool) (n : Nat) : Sel :=
  (List.range n).foldl (fun st q ↦ byteStep s (8 + q) st) selInit

/-- The registers after the bytes `8 … 135`. -/
def selPhase (s : Nat → Bool) : Sel := selAfter s 128

/-! ## The steps -/

/-- The one-hot decoder of the `n` bits `f k, …`, most significant first:
`onehot ← flatMap(e ↦ [andn(b, e), mul(e, b)])` from `[1]`. -/
def decoder (f : Nat → K) : Nat → Nat → List K
  | _, 0 => [1]
  | k, n + 1 => (decoder f (k + 1) n).flatMap (fun e ↦ [andnG (f k) e, andG e (f k)])

/-- Step `i` with sign bit `sign` and `j`'s bits `jb`: `old = Σ_{k<i} onehot[k]·c[k]`, `c[i] ← old`,
`s = row(sign, 1, 3)`, then `c[k] ← mux(onehot[k], c[k], s)` for `k ≤ i`. -/
def cStep (sign : Bool) (jb : Nat → Bool) (i : Nat) (c : Nat → K) : Nat → K :=
  let onehot := decoder (fun k ↦ bitF (jb k)) 0 8
  let oh := fun k ↦ onehot.getD k 0
  let old := (List.range i).foldl (fun acc k ↦ xorG acc (andG (oh k) (c k))) 0
  let c1 := fun k ↦ if k = i then old else c k
  let sv := gate (bitF sign) 1 Spec.Membership.three
  fun k ↦ if k ≤ i then muxG (oh k) (c1 k) sv else c1 k

/-- `c` after the first `n` steps, `i = 196 + t`, sign bit `s t`. -/
def stepsAfter (s : Nat → Bool) (jb : Nat → Nat → Bool) (n : Nat) : Nat → K :=
  (List.range n).foldl (fun c t ↦ cStep (s t) (jb t) (196 + t) c) (fun _ ↦ 0)

/-- The circuit's `c` (positions `< 256`), as `K` values. -/
def ballC (s : Nat → Bool) (jb : Nat → Nat → Bool) : Nat → K := stepsAfter s jb 60

/-- The circuit's constraints on SampleInBall's cells: `assert_eq(i_8, 1)`, and `pack(jb_t) = selected[t]` for each
step. -/
def Sat (s : Nat → Bool) (jb : Nat → Nat → Bool) : Prop :=
  (selPhase s).i 8 = 1 ∧ ∀ t < 60, gPackFrom (fun k ↦ bitF (jb t k)) 0 8 = (selPhase s).selected t

end Mldsa.Ball
