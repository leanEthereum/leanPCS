module

public import LeanPCS.Spec.Pi2.Cantor
public import LeanPCS.Spec.Pi2.Validate

/-!
# π2: the verifier's view of a circuit

`crates/leanvm/rec_2/src/pi2/verifier.rs`'s `Spec::of`: each pair's block size and `Ẑ_s(c_p)`; the pairs grouped by
(role, formula), or in rows of 32 or more by their formula relative to their role (every cell `c` read as
`c ⊕ role`), with the groups' formulas as sums of shared atoms (`SumPlan`); the ports of nonzero value (the public
side's terms); `κ`'s nonzero entries (none in the deployed circuits); the normalised vanishing polynomials'
constants; the fold (`Fold::Values` in rows below 32, `Fold::Block` from 32) and, with the block fold, each group's
pairs as indicator runs (`IndicatorRun`); whether every product lies in one half of the row (`block_diagonal`, which
the block fold needs); `stack_vars`.
-/

@[expose] public section

namespace LeanPCS.Spec.Pi2

open Spec.Field

/-- **The fold**: the row's cells at `t` from the fold values (D8t) or by the one-round block fold, for
circuits whose products lie in one half of the row (S32) (`Fold`). -/
inductive Fold where
  | values
  | block
  deriving Inhabited, DecidableEq

/-- A pair as the verifier needs it: its block size `s` and `Ẑ_s(c_p)` (`SpecPair`). -/
structure SpecPair where
  logRows : Nat
  z : K
  deriving Inhabited, DecidableEq

/-- The pairs of one role and formula, pulling or all pull-less (`Group`). -/
structure Group where
  role : Nat
  formula : Formula
  pulls : Bool
  pairs : List Nat
  deriving Inhabited, DecidableEq

/-- A port of nonzero value: its outside tag and its value on the public scalars (`PortTerm`). -/
structure PortTerm where
  tag : Nat
  value : Lin
  deriving Inhabited, DecidableEq

/-- The groups' formulas as sums of shared atoms (`SumPlan`): atoms `0 .. 2^r` the row's cells, then `products`
(two cells), then `pairs` (two earlier atoms); per group its constant and atoms, or `none`. -/
structure SumPlan where
  products : List (Nat × Nat)
  pairs : List (Nat × Nat)
  groups : List (Option (K × List Nat))
  deriving Inhabited, DecidableEq

/-- Pairs of one group in one block whose roles are a coset of a subspace of the row (`IndicatorRun`): the run's first
pair and `Z_j(g_j)` for the subspace's basis. -/
structure IndicatorRun where
  pair : Nat
  steps : List K
  deriving Inhabited, DecidableEq

/-- **The verifier's view** of a circuit (`Spec`). -/
structure VerifierSpec where
  logN : Nat
  logRow : Nat
  pairs : Array SpecPair
  groups : List Group
  pullLess : List Nat
  /-- `Ẑ_s`'s recursion constants `c_1, …`: `Ẑ_s(x) = Ẑ_(s−1)(x) + c_s Ẑ_(s−1)(x)²`. -/
  c : List K
  reads : List Read
  portTerms : List PortTerm
  kappa : List (SpecPair × K)
  ports : Nat
  maxGamma : Nat
  sums : Option SumPlan
  fold : Fold
  runs : List (List IndicatorRun)
  deriving Inhabited

/-- `Ẑ_s`'s recursion constants from the blocks' constants `e` (`normalised_constants`): `c_s = Π_(j<s) e_j / e_s`. -/
def normalisedConstants (e : List K) : List K :=
  (e.foldl (fun (out, norm) x ↦ (out ++ [norm * x⁻¹], norm * x)) (([] : List K), (1 : K))).1

/-- `f` with every cell `c` it reads made `c ⊕ role` (`shifted`). -/
def Formula.shifted (f : Formula) (role : Nat) : Formula :=
  let lin := fun (l : Lin) ↦ (⟨l.terms.map fun (k, c) ↦ (k, c ^^^ role), l.constant⟩ : Lin)
  ⟨lin f.lin, f.products.map fun (k, a, b) ↦ (k, lin a, lin b)⟩

/-- A linear form is zero: a port of value zero (`is_zero`). -/
def Lin.isZero (l : Lin) : Bool :=
  l.terms.isEmpty && (match l.constant with | none => true | some c => c.value == 0)

/-- `κ`'s nonzero entries as the verifier takes them, each the pair of its one position (`kappa_terms`). -/
def kappaTerms (c : Circuit) : List (SpecPair × K) :=
  let e := cosetConstants c.logRow (c.logN - c.logRow)
  c.kappa.filterMap fun (i, k) ↦
    if k = 0 then none else
      let (z, norm) := pairConstants ⟨i / 2 ^ c.logRow, 0, i % 2 ^ c.logRow, 0, true⟩ c.logRow e
      some (⟨0, z * norm⁻¹⟩, k)

/-! ## The sum plan (rows of 32) -/

/-- A linear form that is one cell with coefficient one and no constant (`SumPlan::new`'s `single`). -/
def Lin.single (l : Lin) : Option Nat :=
  match l.terms, l.constant with
  | [(k, c)], none => if k.isOne then some c else none
  | _, _ => none

/-- A sorted list with equal neighbours cancelled in pairs (characteristic 2). -/
def cancelPairs (atoms : List Nat) : List Nat :=
  (atoms.foldl (fun kept a ↦ match kept with
    | b :: rest => if a = b then rest else a :: kept
    | [] => [a]) []).reverse

/-- One group's atoms (`SumPlan::new`'s per-group closure): its products interned in `products` (kept even if a later
product of the group fails, as the Rust's), or `none`. -/
def groupAtoms (width : Nat) (products : List (Nat × Nat)) (g : Group) :
    List (Nat × Nat) × Option (K × List Nat) :=
  let f := g.formula
  if g.role ≠ 0 || !f.isBase || !f.lin.terms.all (·.1.isOne) then (products, none) else
    let step := fun (acc : List (Nat × Nat) × Option (List Nat)) (prod : Coeff × Lin × Lin) ↦
      match acc with
      | (products, none) => (products, none)
      | (products, some atoms) =>
        let (k, a, b) := prod
        match a.single, b.single with
        | some a, some b =>
          if !k.isOne then (products, none) else
            let key := (min a b, max a b)
            match products.idxOf? key with
            | some i => (products, some (atoms ++ [width + i]))
            | none => (products ++ [key], some (atoms ++ [width + products.length]))
        | _, _ => (products, none)
    let (products, atoms) := f.products.foldl step (products, some (f.lin.terms.map (·.2)))
    match atoms with
    | none => (products, none)
    | some atoms =>
      let constant := match f.lin.constant with | none => 0 | some c => c.value.c0
      (products, some (constant, cancelPairs (atoms.mergeSort (· ≤ ·))))

/-- The pairs `(a, b)`, `a < b`, of the sets' atoms, counted, the most frequent first and among those the least pair
(`SumPlan::new`'s choice: `max_by` count, then the least key). -/
def mostShared (sets : List (List Nat)) : Option ((Nat × Nat) × Nat) :=
  let all := sets.flatMap fun set ↦
    set.zipIdx.flatMap fun (a, i) ↦ (set.drop (i + 1)).map fun b ↦ (a, b)
  let sorted := all.mergeSort fun x y ↦ x.1 < y.1 || (x.1 = y.1 && x.2 ≤ y.2)
  let runs := sorted.foldl (fun (acc : List ((Nat × Nat) × Nat)) p ↦ match acc with
    | (q, n) :: rest => if q = p then (q, n + 1) :: rest else (p, 1) :: acc
    | [] => [(p, 1)]) []
  -- `runs` is in decreasing key order: the last maximum is the least key of the largest count.
  runs.foldl (fun best r ↦ match best with
    | none => some r
    | some b => if r.2 ≥ b.2 then some r else some b) none

/-- The greedy pairing of `SumPlan::new`: while a pair of atoms is held by two sets or more, it becomes a new atom
`next`; `fuel` bounds the rounds (each removes an atom from a set). -/
def pairAtoms : Nat → Nat → List (Nat × Nat) → List (Option (K × List Nat)) →
    List (Nat × Nat) × List (Option (K × List Nat))
  | 0, _, pairs, sets => (pairs, sets)
  | fuel + 1, next, pairs, sets =>
    match mostShared (sets.filterMap fun s ↦ s.map (·.2)) with
    | none => (pairs, sets)
    | some ((a, b), n) =>
      if n < 2 then (pairs, sets) else
        let sets := sets.map fun s ↦ s.map fun (k, set) ↦
          if set.contains a && set.contains b then
            (k, ((set.filter fun x ↦ x ≠ a && x ≠ b) ++ [next]).mergeSort (· ≤ ·))
          else (k, set)
        pairAtoms fuel (next + 1) (pairs ++ [(a, b)]) sets

/-- **The sum plan** of the groups in rows of `width` (`SumPlan::new`). -/
def SumPlan.new (groups : List Group) (width : Nat) : SumPlan :=
  let (products, sets) := groups.foldl (fun (products, sets) g ↦
    let (products, s) := groupAtoms width products g
    (products, sets ++ [s])) (([] : List (Nat × Nat)), ([] : List (Option (K × List Nat))))
  let fuel := (sets.filterMap fun s ↦ s.map (·.2.length)).sum + 1
  let (pairs, sets) := pairAtoms fuel (width + products.length) [] sets
  ⟨products, pairs, sets⟩

/-! ## Indicator runs (the block fold) -/

/-- The points of the span of `basis` (`subspaces`' order: each vector doubles the list). -/
def spanPoints (basis : List Nat) : List Nat :=
  basis.foldl (fun points b ↦ points ++ points.map (· ^^^ b)) [0]

/-- The subspaces of `F_2^r` as (points, basis), every basis in reduced echelon form, largest first, a stable sort
(`subspaces`). -/
def subspaces (r : Nat) : List (List Nat × List Nat) :=
  let all := (List.range (2 ^ r)).flatMap fun leads ↦
    let lead := (List.range r).filter fun b ↦ leads / 2 ^ b % 2 = 1
    let free := lead.map fun l ↦ (List.range l).filter fun b ↦ leads / 2 ^ b % 2 = 0
    let choices := (free.map List.length).sum
    (List.range (2 ^ choices)).map fun pick ↦
      let (basis, _) := (lead.zip free).foldl (fun (basis, pick) (l, f) ↦
        let (v, pick) := f.foldl (fun (v, pick) b ↦ (if pick % 2 = 1 then v ||| 2 ^ b else v, pick / 2))
          (2 ^ l, pick)
        (basis ++ [v], pick)) (([] : List Nat), pick)
      (spanPoints basis, basis)
  all.mergeSort fun x y ↦ x.1.length ≥ y.1.length

/-- One block's pairs (role ↦ pair, increasing roles) split into runs: the largest coset `k + R` left, `k` its least
role, until none is left (`indicator_runs`' inner loop); `fuel` bounds the runs. -/
def blockRuns (all : List (List Nat × List Nat)) (gammaOf : Nat → K) :
    Nat → List (Nat × Nat) → List IndicatorRun
  | 0, _ => []
  | _, [] => []
  | fuel + 1, left@((first, _) :: _) =>
    let has := fun x ↦ left.any (·.1 = x)
    let found := all.findSome? fun (points, basis) ↦
      (left.map (·.1)).find? (fun k ↦ points.all fun x ↦ has (k ^^^ x)) |>.map fun k ↦ (k, basis)
    let (k, basis) := found.getD (first, [])
    let points := spanPoints basis
    let pair := ((left.find? (·.1 = k)).map (·.2)).getD 0
    let left := left.filter fun (role, _) ↦ !points.any fun x ↦ role = k ^^^ x
    let steps := basis.foldl (fun steps b ↦ steps ++ [steps.foldl (fun z kap ↦ z * (z + kap)) (gammaOf b)]) []
    ⟨pair, steps⟩ :: blockRuns all gammaOf fuel left

/-- Each group's pairs as runs (`indicator_runs`): by block (increasing `(first row, log rows)`), each block's roles
split greedily into the largest cosets of subspaces. -/
def indicatorRuns (c : Circuit) (groups : List Group) : List (List IndicatorRun) :=
  let e := cosetConstants c.logRow (c.logN - c.logRow)
  let all := subspaces c.logRow
  groups.map fun g ↦
    let keyOf := fun p ↦ let pair := c.pairs.getD p default; (pair.firstRow, pair.logRows)
    let keys := ((g.pairs.map keyOf).eraseDups).mergeSort fun x y ↦ x.1 < y.1 || (x.1 = y.1 && x.2 ≤ y.2)
    keys.flatMap fun (row, s) ↦
      let pairs := g.pairs.filter fun p ↦ keyOf p = (row, s)
      let norm := (e.take s).foldl (· * ·) 1
      let gammaOf := fun role ↦ vanishing (point role) e s * norm⁻¹
      let left := (pairs.map fun p ↦ ((c.pairs.getD p default).role, p)).mergeSort fun x y ↦ x.1 ≤ y.1
      blockRuns all gammaOf (left.length + 1) left

/-! ## The view -/

/-- The groups: pairs by (role, pulls, formula), in rows of 32 or more by their formula relative to their role, role
`0` (`Spec::of`'s grouping). -/
def groupsOf (c : Circuit) : List Group :=
  let relative := c.logRow ≥ 5
  (c.pairs.toList.zipIdx.foldl (fun (groups : Array Group) (p, index) ↦
    let f := c.formulas.getD p.formula default
    let (role, formula) := if relative then (0, f.shifted p.role) else (p.role, f)
    match groups.findIdx? fun g ↦ g.role = role && g.pulls = p.pulls && g.formula = formula with
    | some i => groups.modify i fun g ↦ { g with pairs := g.pairs ++ [index] }
    | none => groups.push ⟨role, formula, p.pulls, [index]⟩) #[]).toList

/-- The view with `fold` (`Spec::with_fold`): with the block fold, the groups' indicator runs. The Rust asserts the
view block-diagonal there (`blockDiagonal`). -/
def VerifierSpec.withFold (spec : VerifierSpec) (c : Circuit) (fold : Fold) : VerifierSpec :=
  { spec with fold, runs := match fold with | .values => [] | .block => indicatorRuns c spec.groups }

/-- **The view of a circuit** (`Spec::of`): the fold values in rows below 32, the block fold from 32. The Rust asserts
the circuit valid first (`Circuit.validate`, with its `σ`). -/
def VerifierSpec.of (c : Circuit) : VerifierSpec :=
  let (m, r) := (c.logN, c.logRow)
  let e := cosetConstants r (m - r)
  let groups := groupsOf c
  let relative := r ≥ 5
  let spec : VerifierSpec :=
    { logN := m, logRow := r
      pairs := c.pairs.map fun p ↦ let (z, norm) := pairConstants p r e; ⟨p.logRows, z * norm⁻¹⟩
      groups
      pullLess := (List.range c.pairs.size).filter fun p ↦ !(c.pairs.getD p default).pulls
      c := normalisedConstants e
      reads := c.reads
      portTerms := (c.publicTerms.filter fun t ↦ !t.value.isZero).map fun t ↦ ⟨t.tag, t.value⟩
      kappa := kappaTerms c
      ports := c.publicTerms.length
      maxGamma := c.maxGamma
      sums := if relative then some (SumPlan.new groups (2 ^ r)) else none
      fold := .values
      runs := [] }
  spec.withFold c (if relative then .block else .values)

/-- **The block fold's condition** (`Spec::block_diagonal`): every product the formulas read is of two cells of one
half of the row (`0 .. 2^(r−1)` or the rest; a product of constants reads none), the sum plan's products likewise. -/
def VerifierSpec.blockDiagonal (spec : VerifierSpec) : Bool :=
  let top := 2 ^ (spec.logRow - 1)
  let same := fun (a b : Nat) ↦ (a &&& top) == (b &&& top)
  let planned := fun gi ↦ match spec.sums with
    | none => false
    | some plan => (plan.groups.getD gi none).isSome
  (match spec.sums with
    | none => true
    | some plan => plan.products.all fun (a, b) ↦ same a b) &&
  spec.groups.zipIdx.all fun (g, gi) ↦ planned gi || g.formula.products.all fun (_, a, b) ↦
    match a.cells ++ b.cells with
    | [] => true
    | first :: rest => rest.all fun c ↦ same c first

/-- The largest block size (`max_log_rows`). -/
def VerifierSpec.maxLogRows (spec : VerifierSpec) : Nat := spec.pairs.foldl (fun acc p ↦ max acc p.logRows) 0

/-- The smallest stack leanPCS takes, `2^16` words (`lean_pcs::MIN_VARIABLES`). -/
def minLogStack : Nat := 16

/-- **The variables of π2's three stacks** at `2^logN` positions (`stack_vars`): `W`, `Q` (sixteen slots), the setup. -/
def stackVars (logN : Nat) : Nat × Nat × Nat :=
  (max logN minLogStack, max (logN + 4) minLogStack, max logN minLogStack)

end LeanPCS.Spec.Pi2

end
