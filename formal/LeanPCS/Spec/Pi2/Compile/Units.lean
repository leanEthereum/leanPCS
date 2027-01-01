module

public import LeanPCS.Spec.Pi2.Compile.Builder

/-!
# π2's compiler: constants and the small units

`crates/leanvm/rec_2/src/circuit/keccak.rs` (`Constants`: zeros at spare slots, ones from the `one` region, whose
formula is the constant 1; `Xors`) and `crates/leanvm/rec_2/src/circuit/units.rs` (`Bools`: free bits, with a copy or
with an XOR slot; `Copies`; `Packer`: Horner by windows of 7 bits, the top window of at most 3; `Arith`: `E` units on
`K`-limbs; `Ports`), in the builder's monad.
-/

@[expose] public section

namespace LeanPCS.Spec.Pi2.Compile

open Spec.Field Spec.Pi2.Layout Builder

/-! ## Constants (`keccak::Constants`) -/

/-- A spare role: an expression slot pushing 0 (`keccak::spare`). -/
def spare : Layout.Formula := .expr ⟨[], [], 0⟩

/-- A role of the `one` region: the constant 1 (`keccak::one`). -/
def oneFormula : Layout.Formula := .expr ⟨[], [], 1⟩

/-- Offer a spare role (`Constants::offer`). -/
def offer (row role : Nat) : BM Unit := modify fun s ↦ { s with spare := s.spare.push (row, role) }

/-- A row of the `one` region, its every slot made, handed out role 0 first (`Constants::one_row`). -/
def oneRow : BM Unit := do
  let w ← width
  let region ← match (← get).oneRegion with
    | some r => pure r
    | none => do
      let r ← Builder.region "one" (Array.replicate w oneFormula)
      modify fun s ↦ { s with oneRegion := some r }
      pure r
  let r ← row region
  modify fun s ↦ { s with oneRows := s.oneRows + 1 }
  let mut made : Array Nat := #[]
  for role in [0:w] do made := made.push (← produce r role)
  modify fun s ↦ { s with ones := s.ones ++ made.reverse }

/-- At least `n` ones made and not handed out (`Constants::reserve_ones`). -/
def reserveOnes (n : Nat) : BM Unit := do
  for _ in [0:n] do
    if (← get).ones.size < n then oneRow

/-- The `one` region's rows filled to a power of two (`Constants::close`). -/
def closeOnes : BM Unit := do
  if (← get).oneRegion.isSome then
    for _ in [0:(← get).oneRows] do
      if (← get).oneRows != nextPow2 (← get).oneRows then oneRow

/-- A zero slot: a spare role offered (the last first), else a role of the `const` region's rows
(`Constants::zero_slot`); `κ = k` there. -/
def zeroSlot (k : K) : BM Nat := do
  let (row, role) ← match (← get).spare.back? with
    | some slot => do
      modify fun s ↦ { s with spare := s.spare.pop }
      pure slot
    | none => do
      let u ← match (← get).constUnits with
        | some u => pure u
        | none => do
          let w ← width
          let r ← Builder.region "const" (Array.replicate w spare)
          pure (Units.new r 1 w)
      let (u, row, role) ← u.next
      modify fun s ↦ { s with constUnits := some u }
      pure (row, role)
  setKappa row role k
  produce row role

/-- **A fresh constant**, `0` or `1` (`Constants::fresh`): a one from the `one` region, a zero at a zero slot. -/
def fresh (one : Bool) : BM Nat := do
  if one then
    if (← get).ones.isEmpty then oneRow
    modifyGet fun s ↦ (s.ones.back!, { s with ones := s.ones.pop })
  else zeroSlot 0

/-! ## XOR units (`keccak::Xors`) -/

/-- The `xor` region: role `2u` pushes `c_(2u) + c_(2u+1)`. -/
def xorRoles (w : Nat) : Array Layout.Formula := (Array.range w).map fun c ↦
  if c % 2 == 0 then expr ((PolyBuilder.mk []).linear c 1 |>.linear (c + 1) 1) else .forward

/-- `Xors::new`. -/
def initXors : BM Unit := do
  let w ← width
  let r ← Builder.region "xor" (xorRoles w)
  modify fun s ↦ { s with xorUnits := Units.new r 2 (w / 2) }

/-- `a ⊕ b`: `a` ends here, `b` is forwarded (`Xors::xor`). -/
def xorUnit (a b : Nat) : BM Nat := do
  let (u, r, base) ← (← get).xorUnits.next
  modify fun s ↦ { s with xorUnits := u }
  place r base a
  place r (base + 1) b
  produce r base

/-! ## Free bits (`units::Bools`) -/

/-- The `bit+copy` region: `c²` at even roles, the copy `c_(c−1)` at odd ones. -/
def bitCopyRoles (w : Nat) : Array Layout.Formula := (Array.range w).map fun c ↦
  if c % 2 == 0 then expr ((PolyBuilder.mk []).quadratic c c 1) else expr ((PolyBuilder.mk []).linear (c - 1) 1)

/-- The `bit+xor` region: `c²` at even roles, `c_(c−1) + c_c` at odd ones. -/
def bitXorRoles (w : Nat) : Array Layout.Formula := (Array.range w).map fun c ↦
  if c % 2 == 0 then expr ((PolyBuilder.mk []).quadratic c c 1)
  else expr ((PolyBuilder.mk []).linear (c - 1) 1 |>.linear c 1)

/-- `Bools::new`. -/
def initBools : BM Unit := do
  let w ← width
  let r ← Builder.region "bit+copy" (bitCopyRoles w)
  modify fun s ↦ { s with bitCopied := Units.new r 2 (w / 2) }

/-- A free bit and a copy of it: `(b, b')` (`Bools::bit_and_copy`). -/
def bitAndCopy : BM (Nat × Nat) := do
  let (u, r, role) ← (← get).bitCopied.next
  modify fun s ↦ { s with bitCopied := u }
  let v ← produce r role
  place r role v
  return (v, ← produce r (role + 1))

/-- A free bit with an XOR slot: `(b, (row, role))` (`Bools::bit_fused`). -/
def bitFused : BM (Nat × Nat × Nat) := do
  let u ← match (← get).bitFused with
    | some u => pure u
    | none => do
      let w ← width
      pure (Units.new (← Builder.region "bit+xor" (bitXorRoles w)) 2 (w / 2))
  let (u, r, role) ← u.next
  modify fun s ↦ { s with bitFused := some u }
  let v ← produce r role
  place r role v
  return (v, r, role + 1)

/-! ## Copies (`units::Copies`) -/

/-- The `copy` region: role `2u` pushes the forward `c_(2u+1)`. -/
def copyRoles (w : Nat) : Array Layout.Formula := (Array.range w).map fun c ↦
  if c % 2 == 0 then expr ((PolyBuilder.mk []).linear (c + 1) 1) else .forward

/-- `Copies::new`: its units on the `copy` region. -/
def copyUnits : BM Units := do
  let w ← width
  return Units.new (← Builder.region "copy" (copyRoles w)) 2 (w / 2)

/-- A copy of `v` on `u`'s units (`Copies::copy`). -/
def copyOn (u : Units) (v : Nat) : BM (Units × Nat) := do
  let (u, r, base) ← u.next
  place r (base + 1) v
  return (u, ← produce r base)

/-- A copy by the compiler's `Copies`. -/
def copy (v : Nat) : BM Nat := do
  let (u, c) ← copyOn (← get).copies v
  modify fun s ↦ { s with copies := u }
  return c

/-! ## Packings (`units::Packer`) -/

/-- Horner's window in rows of 8 (`WINDOW`) and the top window's width (`TOP`). -/
def window : Nat := 7
def topBits : Nat := 3

/-- The `pack` region: at `8u + 7`, `acc · x^7 + Σ_(i<7) c_(8u+i) x^i`. -/
def packRoles (w : Nat) : Array Layout.Formula := Id.run do
  let mut roles := forwards w
  for u in [0:w / (window + 1)] do
    let base := (window + 1) * u
    let mut p := (PolyBuilder.mk []).linear (base + window) ((1 : UInt64) <<< window.toUInt64)
    for i in [0:window] do p := p.linear (base + i) ((1 : UInt64) <<< i.toUInt64)
    roles := roles.set! (base + window) (expr p)
  return roles

/-- The `pack-top3` region: at `4u + 3`, `Σ_(i<3) c_(4u+i) x^i`. -/
def topRoles (w : Nat) : Array Layout.Formula := Id.run do
  let mut roles := forwards w
  for u in [0:w / (topBits + 1)] do
    let base := (topBits + 1) * u
    let mut p : PolyBuilder := {}
    for i in [0:topBits] do p := p.linear (base + i) ((1 : UInt64) <<< i.toUInt64)
    roles := roles.set! (base + topBits) (expr p)
  return roles

/-- `Packer::new`. -/
def initPacker : BM Unit := do
  let w ← width
  let next ← Builder.region "pack" (packRoles w)
  let top ← Builder.region "pack-top3" (topRoles w)
  modify fun s ↦ { s with packTop := Units.new top (topBits + 1) (w / (topBits + 1)),
                          packNext := Units.new next (window + 1) (w / (window + 1)) }

/-- **`Σ b x^e` over `(e, b)`**, exponents distinct and below 64 (`Packer::pack`): windows from the top, absent
exponents reading a shared zero. -/
def pack (bits : List (Nat × Nat)) : BM Nat := do
  let at_ : Array (Option Nat) := bits.foldl (fun a (e, v) ↦ a.set! e (some v)) (Array.replicate 64 none)
  let topE := bits.foldl (fun m t ↦ max m t.1) 0
  let tTop := topE / window
  let topK := topE - window * tTop + 1
  let kOf := fun (t : Nat) ↦ if t == tTop && topK ≤ topBits then topBits else window
  let absent := (List.range (tTop + 1)).any fun t ↦ (List.range (kOf t)).any fun i ↦ (at_.getD (window * t + i) none).isNone
  if absent && (← get).packZero.isNone then
    let z ← fresh false
    modify fun s ↦ { s with packZero := some z }
  let mut acc : Option Nat := none
  for t' in [0:tTop + 1] do
    let t := tTop - t'
    let k := kOf t
    let zero := (← get).packZero
    let cells := (List.range k).map fun i ↦ ((at_.getD (window * t + i) none).orElse fun _ ↦ zero).getD 0
    let (r, base, accRole) ← match acc with
      | none =>
        if k == topBits then do
          let (u, r, base) ← (← get).packTop.next
          modify fun s ↦ { s with packTop := u }
          pure (r, base, base + topBits)
        else do
          let (u, r, base) ← (← get).packNext.next
          modify fun s ↦ { s with packNext := u }
          let z ← fresh false
          place r (base + window) z
          pure (r, base, base + window)
      | some prev => do
        let (u, r, base) ← (← get).packNext.next
        modify fun s ↦ { s with packNext := u }
        place r (base + window) prev
        pure (r, base, base + window)
    for (v, i) in cells.zipIdx do place r (base + i) v
    acc := some (← produce r accRole)
  return acc.getD 0

/-! ## `E` units (`units::Arith`) -/

/-- The `E` operations. -/
inductive Op where
  | mul
  | add
  | square
  deriving DecidableEq, Inhabited

/-- The limbs of `a·b`, `a + b`, `a²` as polynomials of the cells `a` at `ra`, `b` at `rb` (`op_polys`). -/
def opPolys (op : Op) (ra rb : Array Nat) : Array PolyBuilder := Id.run do
  let q := fun (p : PolyBuilder) (i j : Nat) ↦ p.quadratic (ra.getD i 0) (rb.getD j 0) 1
  let mut c : Array PolyBuilder := #[{}, {}, {}]
  match op with
  | .add =>
    for l in [0:3] do c := c.modify l fun p ↦ (p.linear (ra.getD l 0) 1).linear (rb.getD l 0) 1
  | .mul =>
    for (i, j) in [(0, 0), (1, 2), (2, 1)] do c := c.modify 0 (q · i j)
    for (i, j) in [(0, 1), (1, 0), (1, 2), (2, 1), (2, 2)] do c := c.modify 1 (q · i j)
    for (i, j) in [(0, 2), (1, 1), (2, 0), (2, 2)] do c := c.modify 2 (q · i j)
  | .square =>
    c := c.modify 0 fun p ↦ p.quadratic (ra.getD 0 0) (ra.getD 0 0) 1
    c := c.modify 1 fun p ↦ p.quadratic (ra.getD 2 0) (ra.getD 2 0) 1
    c := c.modify 2 fun p ↦ (p.quadratic (ra.getD 1 0) (ra.getD 1 0) 1).quadratic (ra.getD 2 0) (ra.getD 2 0) 1
  return c

/-- An ended unit's size: 6 roles, or in rows of 32 or more an aligned block of 8 (the block fold's layout: a unit's
products in one half of the row; `Arith::new`). -/
def endedSize (w : Nat) : Nat := if w ≥ 32 then 8 else 6

/-- An ended unit's region: units of `s = endedSize w` roles, slots `su + l` reading `a` at `su .. su+3`, `b` at
`su+3 .. su+6`. -/
def endedRoles (op : Op) (w : Nat) : Array Layout.Formula := Id.run do
  let s := endedSize w
  let mut roles := forwards w
  for u in [0:w / s] do
    let ps := opPolys op #[s * u, s * u + 1, s * u + 2] #[s * u + 3, s * u + 4, s * u + 5]
    for l in [0:3] do roles := roles.set! (s * u + l) (expr (ps.getD l {}))
  return roles

/-- `Arith::new`: `e-mul`, `e-add`, then its `Copies`. -/
def initArith : BM Unit := do
  let w ← width
  let em ← Builder.region "e-mul" (endedRoles .mul w)
  let ea ← Builder.region "e-add" (endedRoles .add w)
  let cu ← copyUnits
  let s := endedSize w
  modify fun st ↦ { st with ended := #[Units.new em s (w / s), Units.new ea s (w / s)], arithCopies := cu }

/-- **`op(a, b)`** (`b` ignored for a square, `a·a`; `Arith::op`): with `endA`, `a`'s limbs end at the unit, else
copies of them do. -/
def arith (op : Op) (a b : Array Nat) (endA : Bool) : BM (Array Nat) := do
  let (k, b) := match op with
    | .mul => (0, b)
    | .square => (0, a)
    | .add => (1, b)
  let mut a := a
  if !endA then
    let mut cs : Array Nat := #[]
    for l in [0:3] do
      let (u, c) ← copyOn (← get).arithCopies (a.getD l 0)
      modify fun s ↦ { s with arithCopies := u }
      cs := cs.push c
    a := cs
  let (u, r, base) ← ((← get).ended.getD k default).next
  modify fun s ↦ { s with ended := s.ended.set! k u }
  for l in [0:3] do
    place r (base + l) (a.getD l 0)
    place r (base + 3 + l) (b.getD l 0)
  let mut out : Array Nat := #[]
  for l in [0:3] do out := out.push (← produce r (base + l))
  return out

/-! ## Ports (`units::Ports`) -/

/-- A port region: role `W − 1` pushes the fingerprint of cells `0 .. limbs`. -/
def portRoles (w limbs : Nat) : Array Layout.Formula := (forwards w).set! (w - 1) (.port (List.range limbs))

/-- The units of ports of `limbs` limbs, made when first asked for (`Ports::units_of`). -/
def portUnitsOf (limbs : Nat) : BM Units := do
  match (← get).portUnits.getD (limbs - 3) none with
  | some u => pure u
  | none =>
    let w ← width
    let u := Units.new (← Builder.region s!"port{limbs}" (portRoles w limbs)) w 1
    modify fun s ↦ { s with portUnits := s.portUnits.set! (limbs - 3) (some u) }
    pure u

/-- `Ports::new`: ports of 3 and 4 limbs. -/
def initPorts : BM Unit := do
  let _ ← portUnitsOf 3
  let _ ← portUnitsOf 4

/-- A port row: roles `0 .. L` forward the limbs, the last role binds `source` (`Ports::port`). -/
def portOf (limbs : Array Nat) (source : Source) : BM Unit := do
  let w ← width
  let (u, r, _) ← (← portUnitsOf limbs.size).next
  modify fun s ↦ { s with portUnits := s.portUnits.set! (limbs.size - 3) (some u) }
  for (v, l) in limbs.zipIdx do place r l v
  port r (w - 1) source

end LeanPCS.Spec.Pi2.Compile

end
