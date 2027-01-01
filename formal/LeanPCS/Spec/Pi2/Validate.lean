module

public import LeanPCS.Spec.Pi2.Cantor

/-!
# π2: the circuit's validity

`crates/leanvm/rec_2/src/pi2/circuit.rs`'s `Circuit::validate`, which `Spec::of` asserts and `contract::Instance::new`
takes: the sizes, aligned pairs on distinct positions, formulas reading their row, distinct push tags below `2^28`, an
outside push for every pull-less position and a public term for every outside push (once each), internal pushes in
`K`, no push to a pull-less position, no formula reading a pull-less cell of its row, `κ` only at expression slots.
`σ` is the setup's column (`Layout.Circuit.sigma`).
-/

@[expose] public section

namespace LeanPCS.Spec.Pi2

/-- The pair covering each position (`pair_of`), or `none` if two pairs cover one position. -/
def Circuit.pairOf (c : Circuit) : Option (Array (Option Nat)) :=
  c.pairs.toList.zipIdx.foldlM (fun (out : Array (Option Nat)) (pair, p) ↦
    (List.range (2 ^ pair.logRows)).foldlM (fun out y ↦
      let i := (pair.firstRow + y) * 2 ^ c.logRow + pair.role
      match out.getD i none with
      | none => some (out.set! i (some p))
      | some _ => none) out) (Array.replicate (2 ^ c.logN) none)

/-- Whether each position pulls (`pulls`): not if a pull-less pair covers it. -/
def Circuit.pulls (c : Circuit) : Array Bool :=
  c.pairs.foldl (fun out pair ↦ if pair.pulls then out else
    (List.range (2 ^ pair.logRows)).foldl (fun out y ↦
      out.set! ((pair.firstRow + y) * 2 ^ c.logRow + pair.role) false) out) (Array.replicate (2 ^ c.logN) true)

/-- **The circuit is valid** with the setup column `σ` (`Circuit::validate`). -/
def Circuit.validate (c : Circuit) (sigma : Array Nat) : Bool := Id.run do
  let (n, width, rows) := (2 ^ c.logN, 2 ^ c.logRow, 2 ^ (c.logN - c.logRow))
  if sigma.size ≠ n || c.logN + 3 > tagBits || c.logN < c.logRow + 1 then return false
  for pair in c.pairs do
    if pair.role ≥ width || pair.formula ≥ c.formulas.size || pair.firstRow % 2 ^ pair.logRows ≠ 0 ||
        pair.firstRow + 2 ^ pair.logRows > rows then return false
  for f in c.formulas do
    if f.cells.any (· ≥ width) then return false
  let some pairOf := c.pairOf | return false
  let pulls := c.pulls
  let base := c.formulas.map Formula.isBase
  let slot := fun i ↦ match pairOf.getD i none with
    | none => false
    | some p => (c.pairs.getD p default).pulls
  for (i, _) in c.kappa do
    if i ≥ n || !slot i then return false
  let mut pushed : Array Bool := Array.replicate n false
  let mut outside : Array Nat := #[]
  for i in List.range n do
    let tag := sigma.getD i 0
    let inside := tag < n
    if tag ≥ 2 ^ tagBits || (inside && pushed.getD tag false) then return false
    if inside then pushed := pushed.set! tag true else outside := outside.push tag
    if !pulls.getD i true && inside then return false
    match pairOf.getD i none with
    | some p => if inside && !base.getD (c.pairs.getD p default).formula true then return false
    | none => pure ()
    if inside && !pulls.getD tag true then return false
  if (List.range n).countP (fun i ↦ !pulls.getD i true) ≠ outside.size then return false
  let terms := (c.publicTerms.map (·.tag)).mergeSort (· ≤ ·)
  let outsideSorted := outside.toList.mergeSort (· ≤ ·)
  if terms ≠ outsideSorted || terms.eraseDups.length ≠ terms.length then return false
  for y in List.range rows do
    let pullLess := (List.range width).filter fun k ↦ !pulls.getD (y * width + k) true
    if !pullLess.isEmpty then
      for k in List.range width do
        match pairOf.getD (y * width + k) none with
        | some p =>
          let cells := (c.formulas.getD (c.pairs.getD p default).formula default).cells
          if cells.any pullLess.contains then return false
        | none => pure ()
  return true

end LeanPCS.Spec.Pi2

end
