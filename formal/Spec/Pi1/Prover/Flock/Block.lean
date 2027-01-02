module

public import Spec.Pi1.Prover.Trace
public import Spec.Pi1.Terminal

/-!
# π1-rec4's prover: the Keccak-f block's witness and rows

`crates/leanvm/flock/src/keccak.rs` (`pi_rho_theta`, `round`, `build_block_witness`, `derive_ab`, the module's rows)
and `crates/leanvm/univariate/src/prover/trace.rs` (`Trace::keccak_flock`):

* **`q_flock`'s words** (`qflockOf`): one Keccak-f block a placed `SHA3` row, its input lanes the row's `in_l` with
  `END_BIT` added to lane 16, `2^11` words a block (`build_block_witness`'s `z`; `generate_witness_z_and_lincheck`
  with one real block a slot, blocks concatenated).
* **`A₀ z` and `B₀ z`** (`abWords`, `derive_ab`): every row's left and right factor, bit by bit, from `z`.
* **The rows' forms** (`rowForm`): which columns each row's `A₀` and `B₀` read (the module's five row kinds), for the
  lincheck's column marginal (`marginal_walk`).
-/

@[expose] public section

namespace Spec.Pi1.FlockBlock

open LeanVM.Parameters Spec.Pi1.Keccak Spec.Pi1.Prover
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- `u64::rotate_left`. -/
def rotl (x : UInt64) (r : Nat) : UInt64 :=
  let r := r % 64
  if r = 0 then x else (x <<< r.toUInt64) ||| (x >>> (64 - r).toUInt64)

/-- **`pi_rho_theta(a)`**: one round's `b = π ρ θ (a)`. -/
def piRhoTheta (a : Array UInt64) : Array UInt64 :=
  let c := Array.ofFn (n := 5) fun x ↦
    a[x.val]! ^^^ a[x.val + 5]! ^^^ a[x.val + 10]! ^^^ a[x.val + 15]! ^^^ a[x.val + 20]!
  let d := Array.ofFn (n := 5) fun x ↦ c[(x.val + 4) % 5]! ^^^ rotl c[(x.val + 1) % 5]! 1
  Array.ofFn (n := lanes) fun i ↦
    let (src, rot) := source[i.val]!
    rotl (a[src]! ^^^ d[src % 5]!) rot

/-- **`round(a, j)`**: `b`, χ's products `t` and the round's output `b + t` with ι on lane 0. -/
def round (a : Array UInt64) (j : Nat) : Array UInt64 × Array UInt64 × Array UInt64 :=
  let b := piRhoTheta a
  let t := Array.ofFn (n := lanes) fun i ↦
    let (x, y) := (i.val % 5, i.val / 5)
    ~~~ b[(x + 1) % 5 + 5 * y]! &&& b[(x + 2) % 5 + 5 * y]!
  let out := Array.ofFn (n := lanes) fun i ↦ b[i.val]! ^^^ t[i.val]!
  (b, t, out.set! 0 (out[0]! ^^^ rc j))

/-- `WORDS`: `2^11` words a block. -/
def words : Nat := 2 ^ (logSize - packing)

/-- **`build_block_witness(input)`'s `z`**: the constant rows (every quad's `Y`, the `x` quad's `X` and `V`), the
input lanes, each round's products `t_j` and state `A_j` (`A_23` the output port's `X`), the output's copy `V`. -/
def blockWords (input : Array UInt64) : Array UInt64 := Id.run do
  let mut z : Array UInt64 := Array.replicate words 0
  for q in List.range quads do
    z := z.set! (portWord q roleY) 1
  z := z.set! (portWord xQuad roleX) 2
  z := z.set! (portWord xQuad roleV) 2
  for l in List.range lanes do
    z := z.set! (portWord l roleC) input[l]!
  let mut s := input
  for j in List.range rounds do
    let (_, t, out) := round s j
    for l in List.range lanes do
      z := z.set! (tWord j l) t[l]!
      z := z.set! (stateWord j l) out[l]!
    s := out
  for l in List.range lanes do
    z := z.set! (portWord l roleV) s[l]!
  pure z

/-- **A placed `SHA3` row's block input** (`Trace::keccak_flock`): its `in_l` lanes, `END_BIT` added to lane 16. -/
def rowInput (trace : Trace) (row : Nat) : Array UInt64 :=
  let columns := trace.tables.getD KeccakVm.opSha3 #[]
  Array.ofFn (n := lanes) fun l ↦
    let lane := ((columns.getD (KeccakVm.colIndex KeccakVm.sha3Columns s!"in_{l.val}") #[]).getD row 0).lane
    if l.val = KeccakVm.endLane then lane ^^^ KeccakVm.endBit else lane

end Spec.Pi1.FlockBlock

namespace Spec.Pi1.Prover

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- **`q_flock`'s words** (`Trace::keccak_flock`'s `z`): one Keccak-f block a placed `SHA3` row (`2^h_SHA3` of them,
padding rows included), block `i` at words `2^11 i …`. -/
def qflockOf (trace : Trace) : Array K :=
  let rows := 2 ^ trace.shape.heights.getD KeccakVm.opSha3 0
  (List.range rows).foldl (fun acc i ↦
    acc ++ (FlockBlock.blockWords (FlockBlock.rowInput trace i)).map K.ofLane) #[]

end Spec.Pi1.Prover

namespace Spec.Pi1.FlockBlock

open Spec.Pi1.Keccak

/-- **`derive_block`**: one block's `A₀ z` and `B₀ z` words from its `z` words. A word's `(a, b)` is `(z, z)` on the
constant rows, `(z, !0)` on the lin-id rows (inputs, states, outputs, copies), `(!b[x+1, y], b[x+2, y])` on `t_j`'s
product rows (`b = π ρ θ (A_{j-1})` read from `z`), `(0, 0)` on the empty rows. -/
def blockAB (z : Array UInt64) : Array UInt64 × Array UInt64 := Id.run do
  let mut a : Array UInt64 := Array.replicate words 0
  let mut b : Array UInt64 := Array.replicate words 0
  for w in List.range (4 * quads) do
    let (q, r) := (w / 4, w % 4)
    if r = roleY ∨ (q = xQuad ∧ r ≠ roleC) then
      a := a.set! w z[w]!
      b := b.set! w z[w]!
    else if q < lanes then
      a := a.set! w z[w]!
      b := b.set! w (~~~ 0)
  for j in List.range rounds do
    let state := Array.ofFn (n := lanes) fun l ↦ z[stateWord ((j : Int) - 1) l.val]!
    let bl := piRhoTheta state
    for l in List.range lanes do
      let (x, y) := (l % 5, l / 5)
      a := a.set! (tWord j l) (~~~ bl[(x + 1) % 5 + 5 * y]!)
      b := b.set! (tWord j l) bl[(x + 2) % 5 + 5 * y]!
      if j + 1 < rounds then
        a := a.set! (tWord j l + 32) z[tWord j l + 32]!
        b := b.set! (tWord j l + 32) (~~~ 0)
  pure (a, b)

/-- **`derive_ab`** of whole blocks: `A₀ z` and `B₀ z` of every block. -/
def abWords (z : Array UInt64) : Array UInt64 × Array UInt64 :=
  (List.range (z.size / words)).foldl (fun (a, b) i ↦
    let (ai, bi) := blockAB (z.extract (words * i) (words * (i + 1)))
    (a ++ ai, b ++ bi)) (#[], #[])

/-! ## The rows' forms (`keccak.rs`' rows, `port_row`, `b_forms`) -/

/-- A row's form: the columns it sums (each once), and whether it adds the constant column. -/
structure Form where
  columns : List Nat
  one : Bool

/-- The constant form `[1]`. -/
def Form.constant : Form := ⟨[], true⟩

/-- The empty form. -/
def Form.empty : Form := ⟨[], false⟩

/-- **`b[l][z]`'s eleven slots** in round `j` (`b_forms`): `θ(A_{j-1})[src]` at `z' = z − rot`, `(src, rot) =
SOURCE[l]`: the lane's own bit, column `x − 1`'s five at `z'`, column `x + 1`'s five at `z' − 1`. -/
def bSlots (j l z : Nat) : List Nat :=
  let (src, rot) := source[l]!
  let x := src % 5
  let zp := (z + 64 - rot) % 64
  let at_ := fun (lane bit : Nat) ↦ 64 * stateWord ((j : Int) - 1) lane + bit
  [at_ src zp] ++ (List.range 5).map (fun y ↦ at_ ((x + 4) % 5 + 5 * y) zp) ++
    (List.range 5).map (fun y ↦ at_ ((x + 1) % 5 + 5 * y) ((zp + 63) % 64))

/-- `A_j[l][z]`'s lin-id form: `b[l][z] + t_j[l][z] + RC_j[z]·[l = 0]`. -/
def stateForm (j l z : Nat) : Form :=
  ⟨bSlots j l z ++ [64 * tWord j l + z], l == 0 && (rc j >>> z.toUInt64) &&& 1 == 1⟩

/-- **Row `s`'s `A₀` and `B₀` forms** (the module's five kinds): constant, free input, lin-id (states, outputs,
copies), product (`t_j`), empty. -/
def rowForm (s : Nat) : Form × Form :=
  let w := s / 64
  let z := s % 64
  if w < 4 * quads then
    let (q, role) := (w / 4, w % 4)
    if role = roleY then (if z = 0 then (.constant, .constant) else (.empty, .empty))
    else if q < lanes then
      if role = roleX then (stateForm (rounds - 1) q z, .constant)
      else if role = roleC then (⟨[s], false⟩, .constant)
      else (⟨[64 * portWord q roleX + z], false⟩, .constant)
    else if q = xQuad ∧ (role = roleX ∨ role = roleV) ∧ z = 1 then (.constant, .constant)
    else (.empty, .empty)
  else
    let j := w / 64 - 2
    let off := w % 64
    if j < rounds ∧ off < lanes then
      let (x, y) := (off % 5, off / 5)
      (⟨bSlots j ((x + 1) % 5 + 5 * y) z, true⟩, ⟨bSlots j ((x + 2) % 5 + 5 * y) z, false⟩)
    else if j + 1 < rounds ∧ 32 ≤ off ∧ off < 32 + lanes then (stateForm j (off - 32) z, .constant)
    else (.empty, .empty)

end Spec.Pi1.FlockBlock

end
