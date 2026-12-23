module

public import Spec.Pi2.VerifierSpec
public import Spec.Pi2.Stream
public import Spec.Pi2.Layout
public import Spec.Frame.Oracle

/-!
# π2v10: the verifier

`crates/leanvm/rec/src/pi2/verifier.rs` (`reduce`, `reduce_sumcheck`, `quotient_claim`, `at_t`, `pushes_bilinear`,
`eq_cells`, `verify`, `public_input_of`, `seed`, `statement`) and `pi2/contract.rs` (`claim_words`,
`expected_claims`, `Instance::new`, the statement the contract returns), over `E` with the Keccak-256 chain made of a
permutation `π` (`Stream`), the deployed chain at `π = keccakPerm` (Keccak-f[1600]).

The stream: the public data (`Read`s: π1's claim hashes first), `W`'s root and out-of-domain answer, then `α, γ`;
`Q`'s, then `t`. With the fold values (D8t): the row's `2^r` fold values `a_k` and `σ(t)`, then `ρ`; the identity at
`t` (`docs/night/rlcvp.md` §2) gives the claim on `Q`. With the sumcheck (S32, `docs/night/s32diet.md`): `2r` rounds
of degree 2 over `(k₁, k₂)` (three coefficients the first, whose `c₁ + c₂` is `Θ`, two the others), then
`ĝ(r₁)/eq(0, r₁)`, `ĝ(r₂)/eq(0, r₂)`; `σ(t)` is solved from the last round. The claims: `W` (twice with the sumcheck),
the setup (`σ`) at `t`'s digits, `Q`. The contract returns `pcs_statement` of π1's claims (their hashes from the
stream; any other encoded from π1's calls) and π2's.
-/

@[expose] public section

namespace Spec.Pi2

open LeanVM.Parameters LeanVM.Semantics

/-- The transcript's name with the fold values (`NAME`). -/
def name : Bytes := ascii "leanvm-rec-pi2v10"

/-- The transcript's name with the sumcheck fold (`NAME_SUMCHECK`). -/
def nameSumcheck : Bytes := ascii "leanvm-rec-pi2v10-sumcheck"

/-- The fold's transcript name (`Spec::name`). -/
def Fold.name : Fold → Bytes
  | .values => Spec.Pi2.name
  | .sumcheck => nameSumcheck

/-- The fold's row width: D8t's rows of 8, S32's of 32. -/
def Fold.rows : Fold → Rows
  | .values => .eight
  | .sumcheck => .thirtyTwo

/-- π2's own claims (`Spec::claims`): three, four with the sumcheck fold (`W` twice). -/
def Fold.ownClaims : Fold → Nat
  | .values => 3
  | .sumcheck => 4

/-- A claim: its point (a stack's whole coordinates) and value. -/
abbrev Claim := List E × E

/-- **What the reduction leaves** (`Reduced`): the public scalars and their pair points, the claim hashes and π1's roots
as the stream carries them (40 bytes each), `W`'s and `Q`'s roots (40 bytes) and out-of-domain answers, the claims. -/
structure Reduced where
  scalars : List E
  pairPoints : List (E × E)
  hashes : List Bytes
  publicRoots : List Bytes
  witnessRoot : Bytes
  quotientRoot : Bytes
  witnessOod : E
  quotientOod : E
  witness : Claim
  quotient : Claim
  setup : Claim
  witness2 : Option Claim
  deriving Inhabited

/-! ## Arithmetic helpers -/

/-- `xs[i]`, `0` past the end. -/
def at! (xs : Array E) (i : Nat) : E := xs.getD i 0

/-- `[1, x, …, x^(count−1)]` (`scalar::powers`). -/
def powers (x : E) (count : Nat) : Array E :=
  ((List.range count).foldl (fun (out, p) _ ↦ (out.push p, p * x)) ((#[] : Array E), (1 : E))).1

/-- `t`'s digits `w_0 = t`, `w_(l+1) = w_l² + w_l`, up to `w_m` (`digits`). -/
def digits (t : E) (m : Nat) : Array E :=
  (List.range m).foldl (fun w _ ↦ let x := w.back!; w.push (x * x + x)) #[t]

/-- `Ẑ_s(t)` for every block size (`block_vanishing`). -/
def blockVanishing (spec : VerifierSpec) (t : E) : Array E :=
  (List.range spec.maxLogRows).foldl (fun zt s ↦ let z := zt.back!; zt.push (z + kE (spec.c.getD s 0) * (z * z)))
    #[t]

/-- One more term `value / denominator` of a running fraction (`N ← N d + D v`, `D ← D d`). -/
def addFraction (acc : Option (E × E)) (value denominator : E) : Option (E × E) :=
  match acc with
  | none => some (value, denominator)
  | some (a, b) => some (a * denominator + b * value, b * denominator)

/-- A running fraction's numerator and denominator (`0 / 1` if empty). -/
def fractionOf (acc : Option (E × E)) : E × E := acc.getD (0, 1)

/-- The public side `c(α) = C_n / C_d = Σ_J F_J / (α + ω_(τ_J))` (`public_side`). -/
def publicSide (spec : VerifierSpec) (scalars : Array E) (alpha : E) (gammas : Nat → E) : E × E :=
  (spec.portTerms.foldl (fun acc j ↦
    addFraction acc (j.value.eval (at! scalars) gammas) (alpha + kE (point j.tag))) none |> fractionOf)

/-- `κ(t)`'s share of the pushes, a one-position pair each: `κ_i / (t + ω_i)` (`Ẑ_0(t) = t`). -/
def kappaShare (spec : VerifierSpec) (t : E) (acc : Option (E × E)) : Option (E × E) :=
  spec.kappa.foldl (fun acc (pair, k) ↦ addFraction acc (kE k) (t + kE pair.z)) acc

/-- The two coordinates of the extension over `K` and the scale of their weights (`quotient::scalar::extension`). -/
def extension : (E × E) × E :=
  let (y, y2) := (yE, yE * yE)
  let (d0, d1) := (1 + y, 1 + y2)
  ((y * d0⁻¹, y2 * d1⁻¹), (d0 * d1)⁻¹)

/-- A point padded with zeros to a stack's variables (`padded`). -/
def padded (point : List E) (vars : Nat) : List E := point ++ List.replicate (vars - point.length) 0

/-- A pair's coordinates at its challenge `z` (`transcript::pair_point`): `y_1 = z² + z`, `y_0 = z + β_1 y_1`
(`Pi1.cantorBeta1`). -/
def pairPoint (z : E) : E × E := let y1 := z * z + z; (z + Pi1.cantorBeta1 * y1, y1)

/-! ## The reduction -/

section Reduce

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The public data from the stream after the public input's four words (`reduce`'s reads): the scalars, the claim
hashes and π1's roots as their bytes. -/
def readPublic (reads : List Read) (statement : List E) : ChanM m (List E × List Bytes × List Bytes) :=
  reads.foldlM (fun (scalars, hashes, roots) r ↦ match r with
    | .integer b => do return (scalars ++ [← nextInteger b], hashes, roots)
    | .root => do
      let ((head, scalar), bytes) ← nextRoot
      return (scalars ++ [head, scalar], hashes, roots ++ [bytes])
    | .scalar => do return (scalars ++ [← nextScalar], hashes, roots)
    | .narrow => do return (scalars ++ [← nextNarrow], hashes, roots)
    | .hash => do
      let b ← take 40
      return (scalars ++ (List.range 5).map (fun k ↦ ofK (beK (slice b (8 * k) (8 * k + 8)))), hashes ++ [b], roots))
    (statement, [], [])

/-- The identity at `t` as the claim on `Q` (`quotient_claim`): `num₁` from `w_m`, `α + t`, `α + σ(t)`, `c_h`; one
inversion of `w_m Y₁ Y₂ B C_d c_h` (nonzero required), the digits' inverses down from `1/w_m`. -/
def quotientClaim (w : Array E) (alpha t sigmaT den cDen : E) (num1 : E → E → E → E → E) : ChanM m Claim := do
  let mm := w.size - 1
  let z := at! w mm
  let aT := alpha + t
  let aS := alpha + sigmaT
  let cH := aT * aS
  let tz := t * z
  let y1 := cH + tz
  let y2 := cH + tz * z
  let n1 := num1 z aT aS cH
  let p1 := z * y1
  let p2 := p1 * y2
  let p3 := p2 * den
  let p4 := p3 * cDen
  let all := p4 * cH
  requireNonzero all
  let invAll := all⁻¹
  let invP4 := invAll * cH
  let invP3 := invP4 * cDen
  let invP2 := invP3 * den
  let invY2 := invP2 * p1
  let invP1 := invP2 * y2
  let invY1 := invP1 * z
  let invZ := invP1 * y1
  -- `1/w_l = (1 + w_l) / w_(l+1)`, down from `1/w_m`: `wInvs[l]`, `l = 0 … m`.
  let wInvs := ((List.range mm).reverse.foldl (fun (acc : List E) l ↦ (1 + at! w l) * acc.headD 0 :: acc) [invZ])
  let ((ey0, ey1), scale) := extension
  let z0 := tz * invY1
  let z1 := tz * z * invY2
  let value := scale * t * cH * n1 * invP4
  let u := (List.range mm).map fun l ↦ 1 + wInvs.getD l 0 + wInvs.getD (l + 1) 0
  let (_, qv, _) := stackVars mm
  return (padded (u ++ [z0, z1, ey0, ey1]) qv, value)

/-- What the reduction has read and drawn up to `t`. -/
structure Head where
  scalars : List E
  hashes : List Bytes
  publicRoots : List Bytes
  witnessRoot : Bytes
  quotientRoot : Bytes
  witnessOod : E
  quotientOod : E
  alpha : E
  gamma : E
  t : E

/-- The row's cells from the fold values (`reduce`'s fold): the top variable first, siblings at `z` and `z + 1`. -/
def foldCells (w : Array E) (a : Array E) (r : Nat) : Array E :=
  let layers := (List.range r).reverse.foldl (fun (layer : List (Array E)) l ↦
    let half := 2 ^ l
    layer.zipIdx.flatMap fun (parent, k) ↦
      let z := at! w l + kE (point (2 * k))
      let d := (List.range half).map fun j ↦ at! parent j + at! parent (j + half)
      let even := (List.range half).map fun j ↦ at! parent j + z * d.getD j 0
      let odd := (List.range half).map fun j ↦ even.getD j 0 + d.getD j 0
      [even.toArray, odd.toArray]) [a]
  (layers.map fun v ↦ at! v 0).toArray

/-- The witness's claim with the fold values: `ρ`'s squares, then `t`'s digits `r … m−1`; the value folds the `a_k`. -/
def witnessByValues (a : Array E) (rho : E) (w : Array E) (r mm : Nat) : Claim :=
  let rhos := (List.range r).foldl (fun (out : Array E) _ ↦ out.push (let x := out.back!; x * x)) #[rho] |>.take r
  let fold := (List.range r).reverse.foldl (fun (f : Array E) l ↦
    let half := 2 ^ l
    ((List.range half).map fun j ↦ at! f j + at! rhos l * (at! f j + at! f (j + half))).toArray) a
  let (wv, _, _) := stackVars mm
  (padded (rhos.toList ++ (w.toList.drop r).take (mm - r)) wv, at! fold 0)

/-- **The reduction with the fold values** after `t` (`reduce`, D8t). -/
def reduceValuesWith (spec : VerifierSpec) (head : Head) : ChanM m Reduced := do
  let (mm, r) := (spec.logN, spec.logRow)
  let a := (← nextScalars (2 ^ r)).toArray
  let sigmaT ← nextScalar
  let rho ← sampleWith π
  let w := digits head.t mm
  let cells := foldCells w a r
  let v0 := at! cells 0
  let zt := blockVanishing spec head.t
  -- Each group's indicators summed: `Σ_p 1/d_p = N_g / D_g`.
  let groups := spec.groups.map fun g ↦
    let dens := g.pairs.map fun p ↦ let sp := spec.pairs.getD p default; at! zt sp.logRows + kE sp.z
    (dens.drop 1).foldl (fun (n, d) x ↦ (n * x + d, d * x)) ((1 : E), dens.headD 0)
  let gammas := at! (powers head.gamma (spec.maxGamma + 1))
  let (cNum, cDen) := publicSide spec head.scalars.toArray head.alpha gammas
  let acc := (spec.groups.zip groups).foldl (fun acc (g, (numerator, denominator)) ↦
    let value := g.formula.eval (fun c ↦ at! cells (c ^^^ g.role)) gammas + v0
    addFraction acc (if g.pairs.length = 1 then value else numerator * value) denominator) none
  let (num, den) := fractionOf (kappaShare spec (at! zt 0) acc)
  let quotient ← quotientClaim w head.alpha head.t sigmaT den cDen fun z aT aS cH ↦
    z * cH * cNum * den + head.t * cDen * (den * (v0 * aS + v0 * aT) + z * num * aT)
  let (_, _, sv) := stackVars mm
  return { scalars := head.scalars, pairPoints := head.scalars.map pairPoint, hashes := head.hashes
           publicRoots := head.publicRoots, witnessRoot := head.witnessRoot, quotientRoot := head.quotientRoot
           witnessOod := head.witnessOod, quotientOod := head.quotientOod
           witness := witnessByValues a rho w r mm, quotient
           setup := (padded (w.toList.take mm) sv, sigmaT), witness2 := none }

/-! ## The sumcheck fold -/

/-- The quantities at `t` that read no cell (`AtT`): digits, `Ẑ_s(t)`, each group's indicators by runs (a numerator
`none` is one), `γ`'s powers, the public side. -/
structure AtT where
  w : Array E
  zt : Array E
  groups : List (Option E × E)
  gammas : Nat → E
  cNum : E
  cDen : E

/-- `AtT` (`at_t`): a run's fraction `(c_R, Z_R(X))`, `X` its first pair's denominator; a group's, its runs' summed. -/
def atT (spec : VerifierSpec) (scalars : Array E) (alpha gamma t : E) : AtT :=
  let w := digits t spec.logN
  let zt := blockVanishing spec t
  let groups := spec.runs.map fun runs ↦
    let acc := runs.foldl (fun (acc : Option (Option E × E)) run ↦
      let pair := spec.pairs.getD run.pair default
      let x := at! zt pair.logRows + kE pair.z
      let d := run.steps.foldl (fun z kap ↦ z * (z + kE kap)) x
      let c := run.steps.foldl (fun acc kap ↦ acc * kap) (1 : K)
      let n : Option E := if c = 1 then none else some (kE c)
      some (match acc with
        | none => (n, d)
        | some (an, ad) =>
          let left := match an with | none => d | some an => an * d
          let right := match n with | none => ad | some n => n * ad
          (some (left + right), ad * d))) none
    acc.getD (none, 1)
  let gammas := at! (powers gamma (spec.maxGamma + 1))
  let (cNum, cDen) := publicSide spec scalars alpha gammas
  ⟨w, zt, groups, gammas, cNum, cDen⟩

/-- A formula in the sumcheck's last round (`formula_bilinear`): its linear part at `p`, a product
`(a(p) + a_c)(b(q) + b_c) + a_c (b(p) + b(q))` (`b` without its constant in the last term). -/
def Formula.bilinear (f : Formula) (p q : Nat → E) (gammas : Nat → E) : E :=
  f.products.foldl (fun acc (c, a, b) ↦
    let x := a.eval p gammas * b.eval q gammas
    let x := match a.constant with
      | none => x
      | some ac => let bare : Lin := ⟨b.terms, none⟩; x + ac.eval gammas * (bare.eval p gammas + bare.eval q gammas)
    acc + c.eval gammas * x) (f.lin.eval p gammas)

/-- The pushes' fraction `A / B` in the last round (`pushes_bilinear`): every group's formula bilinear at `(p, q)`, or
by the sum plan's atoms (a cell `p_c`, a product `p_a q_b`, a sum of two atoms); `v_0` as `p_0`. -/
def pushesBilinear (spec : VerifierSpec) (at_ : AtT) (p q : Array E) : E × E :=
  let v0 := at! p 0
  let atoms : Array E := match spec.sums with
    | none => #[]
    | some plan =>
      let atoms := plan.products.foldl (fun (atoms : Array E) (a, b) ↦ atoms.push (at! p a * at! q b)) p
      plan.pairs.foldl (fun (atoms : Array E) (a, b) ↦ atoms.push (at! atoms a + at! atoms b)) atoms
  let planned := fun gi ↦ match spec.sums with
    | none => none
    | some plan => (plan.groups.getD gi none)
  let acc := (spec.groups.zip at_.groups).zipIdx.foldl (fun acc ((g, (numerator, denominator)), gi) ↦
    let e := match planned gi with
      | some (constant, set) => set.foldl (fun acc a ↦ acc + at! atoms a) (kE constant)
      | none => g.formula.bilinear (fun c ↦ at! p (c ^^^ g.role)) (fun c ↦ at! q (c ^^^ g.role)) at_.gammas
    let value := e + v0
    addFraction acc (match numerator with | none => value | some n => n * value) denominator) none
  fractionOf (kappaShare spec (at! at_.zt 0) acc)

/-- `p_c = root · eq(y(c), ρ)` for the row's cells, `y_l(c) = w_l + ω_(c >> l)` (`eq_cells`). -/
def eqCells (w : Array E) (rho : List E) (root : E) : Array E :=
  ((List.range rho.length).reverse.foldl (fun (layer : List E) l ↦
    layer.zipIdx.flatMap fun (parent, k) ↦
      let f := 1 + at! w l + rho.getD l 0 + kE (point (2 * k))
      let even := parent * f
      [even, even + parent]) [root]).toArray

/-- The sumcheck's rounds (`reduce_sumcheck`): round `i` binds variable `2r − 1 − i`; returns `Θ`, the point and the
last value. -/
def sumcheckRounds (vars : Nat) : ChanM m (E × Array E × E) := do
  let first ← nextScalars 3
  let theta := first.getD 1 0 + first.getD 2 0
  let mut coefficients := (first.getD 0 0, first.getD 1 0, first.getD 2 0)
  let mut sum := theta
  let mut pointX : Array E := Array.replicate vars 0
  for round in List.range vars do
    if round > 0 then
      let c0 ← nextScalar
      let c2 ← nextScalar
      coefficients := (c0, sum + c2, c2)
    let x ← sampleWith π
    pointX := pointX.set! (vars - 1 - round) x
    let (c0, c1, c2) := coefficients
    sum := c0 + x * (c1 + x * c2)
  return (theta, pointX, sum)

/-- **The reduction with the sumcheck fold** after `t` (`reduce_sumcheck`, S32): `σ(t)` solved from the last round,
`σ(t) = t + (F(r) + e₁e₂ Y A) / (e₁e₂ t C_d B p₀)`. -/
def reduceSumcheckWith (spec : VerifierSpec) (head : Head) : ChanM m Reduced := do
  let (mm, r) := (spec.logN, spec.logRow)
  let (theta, pointX, last) ← sumcheckRounds π (2 * r)
  let g1 ← nextScalar
  let g2 ← nextScalar
  let r1 := pointX.toList.take r
  let r2 := pointX.toList.drop r
  let at_ := atT spec head.scalars.toArray head.alpha head.gamma head.t
  let w := at_.w
  let p := eqCells w r1 g1
  let q := eqCells w r2 g2
  let (num, den) := pushesBilinear spec at_ p q
  let e1 := r1.foldl (fun acc x ↦ acc * (1 + x)) 1
  let e2 := r2.foldl (fun acc x ↦ acc * (1 + x)) 1
  let e12 := e1 * e2
  let zm := w.back!
  let t := head.t
  let yCoefficient := t * at_.cDen * zm * (head.alpha + t)
  let solve := e12 * t * at_.cDen * den * at! p 0
  requireNonzero solve
  let sigmaT := t + (last + e12 * yCoefficient * num) * solve⁻¹
  let quotient ← quotientClaim w head.alpha t sigmaT den at_.cDen fun z _ _ cH ↦ z * cH * at_.cNum * den + theta
  let (wv, _, sv) := stackVars mm
  let witnessPoint := fun (rho : List E) ↦ padded (rho ++ (w.toList.drop r).take (mm - r)) wv
  return { scalars := head.scalars, pairPoints := head.scalars.map pairPoint, hashes := head.hashes
           publicRoots := head.publicRoots, witnessRoot := head.witnessRoot, quotientRoot := head.quotientRoot
           witnessOod := head.witnessOod, quotientOod := head.quotientOod
           witness := (witnessPoint r1, g1 * e1), quotient
           setup := (padded (w.toList.take mm) sv, sigmaT), witness2 := some (witnessPoint r2, g2 * e2) }

/-! ## The block fold -/

/-- The transcript's name with the block fold (`NAME_BLOCK`). -/
def nameBlock : Bytes := ascii "leanvm-rec-pi2v10-block"

/-- A formula with its constant terms weighed `k` (`formula_weighted`): its linear part at `p` plus `k` times its
constant; a product `(a(u) + a_c)(b(u) + b_c)` as `a(p) b(q) + b_c a(p) + a_c b(p) + k a_c b_c` (`a, b` without
their constants). -/
def Formula.weighted (f : Formula) (p q : Nat → E) (gammas : Nat → E) (k : E) : E :=
  let bare := fun (l : Lin) ↦ (⟨l.terms, none⟩ : Lin)
  let init := (bare f.lin).eval p gammas + match f.lin.constant with
    | none => 0
    | some c => k * c.eval gammas
  f.products.foldl (fun acc (c, a, b) ↦
    let aP := (bare a).eval p gammas
    let x := aP * (bare b).eval q gammas
    let x := match b.constant with
      | none => x
      | some bc => x + bc.eval gammas * aP
    let x := match a.constant with
      | none => x
      | some ac =>
        let x := x + ac.eval gammas * (bare b).eval p gammas
        match b.constant with
        | none => x
        | some bc => x + k * ac.eval gammas * bc.eval gammas
    acc + c.eval gammas * x) init

/-- `κ(t)`'s share of the pushes with its values weighed `k`: `k κ_i / (t + ω_i)`. -/
def kappaShareWeighted (spec : VerifierSpec) (t k : E) (acc : Option (E × E)) : Option (E × E) :=
  spec.kappa.foldl (fun acc (pair, kap) ↦ addFraction acc (k * kE kap) (t + kE pair.z)) acc

/-- **The pushes' fraction `A / B` with the constants weighed `k`** (`pushes_weighted`): every group's formula weighed
at `(p, q)`, or by the sum plan's atoms (a cell `p_c`, a product `p_a q_b`, a sum of two atoms) plus `k` times its
constant; `v_0` as `p_0`; `κ`'s values weighed `k`. -/
def pushesWeighted (spec : VerifierSpec) (at_ : AtT) (p q : Array E) (k : E) : E × E :=
  let v0 := at! p 0
  let atoms : Array E := match spec.sums with
    | none => #[]
    | some plan =>
      let atoms := plan.products.foldl (fun (atoms : Array E) (a, b) ↦ atoms.push (at! p a * at! q b)) p
      plan.pairs.foldl (fun (atoms : Array E) (a, b) ↦ atoms.push (at! atoms a + at! atoms b)) atoms
  let planned := fun gi ↦ match spec.sums with
    | none => none
    | some plan => (plan.groups.getD gi none)
  let acc := (spec.groups.zip at_.groups).zipIdx.foldl (fun acc ((g, (numerator, denominator)), gi) ↦
    let e := match planned gi with
      | some (constant, set) => set.foldl (fun acc a ↦ acc + at! atoms a) 0 + k * kE constant
      | none => g.formula.weighted (fun c ↦ at! p (c ^^^ g.role)) (fun c ↦ at! q (c ^^^ g.role)) at_.gammas k
    let value := e + v0
    addFraction acc (match numerator with | none => value | some n => n * value) denominator) none
  fractionOf (kappaShareWeighted spec (at! at_.zt 0) k acc)

/-- **The row's cells of the block fold** (`block_cells`): both halves made of the same `2^(r−1)` values `b`, each by
`foldCells`' folds below the top variable (the first half's subtree, then the second's). -/
def blockCells (w : Array E) (b : Array E) (r : Nat) : Array E :=
  let layers := (List.range (r - 1)).reverse.foldl (fun (layer : List (Array E)) l ↦
    let half := 2 ^ l
    layer.zipIdx.flatMap fun (parent, k) ↦
      let z := at! w l + kE (point (2 * k))
      let d := (List.range half).map fun j ↦ at! parent j + at! parent (j + half)
      let even := (List.range half).map fun j ↦ at! parent j + z * d.getD j 0
      let odd := (List.range half).map fun j ↦ even.getD j 0 + d.getD j 0
      [even.toArray, odd.toArray]) [b, b]
  (layers.map fun v ↦ at! v 0).toArray

/-- The block fold's atoms at `μ = x` (`block_atoms`): `p = (1 + x) u` on the first half, `x u` on the second; the
constants' weight `1 + x`. -/
def blockAtoms (u : Array E) (x : E) : Array E × E :=
  let half := u.size / 2
  (u.zipIdx.map fun (v, c) ↦ if c < half then (1 + x) * v else x * v, 1 + x)

/-- **The reduction with the block fold** after `t` (`reduce_block`, S32): `P`'s four coefficients (`Θ = c₁ + c₂ +
c₃`), `x`, the half row's `2^(r−1)` values `b`, `ρ`; `σ(t)` solved from `P(x) = X p₀ + Y A(p, u)`,
`σ(t) = t + (P(x) + Y A) / (t C_d B p₀)`; `W`'s claim D8t's on `b` with `t`'s digit `r − 1` moved by `x`, at
`(ρ, …, ρ^(2^(r−2)), w_(r−1) + x, w_r, …)`. -/
def reduceBlockWith (spec : VerifierSpec) (head : Head) : ChanM m Reduced := do
  let (mm, r) := (spec.logN, spec.logRow)
  let c ← nextScalars 4
  let theta := c.getD 1 0 + c.getD 2 0 + c.getD 3 0
  let x ← sampleWith π
  let last := c.getD 0 0 + x * (c.getD 1 0 + x * (c.getD 2 0 + x * c.getD 3 0))
  let b := (← nextScalars (2 ^ (r - 1))).toArray
  let rho ← sampleWith π
  let at_ := atT spec head.scalars.toArray head.alpha head.gamma head.t
  let w := at_.w
  let u := blockCells w b r
  let atoms := blockAtoms u x
  let fraction := pushesWeighted spec at_ atoms.1 u atoms.2
  let t := head.t
  let yCoefficient := t * at_.cDen * w.back! * (head.alpha + t)
  let solve := t * at_.cDen * fraction.2 * at! atoms.1 0
  requireNonzero solve
  let sigmaT := t + (last + yCoefficient * fraction.1) * solve⁻¹
  let quotient ← quotientClaim w head.alpha t sigmaT fraction.2 at_.cDen fun z _ _ cH ↦
    z * cH * at_.cNum * fraction.2 + theta
  let (_, _, sv) := stackVars mm
  return { scalars := head.scalars, pairPoints := head.scalars.map pairPoint, hashes := head.hashes
           publicRoots := head.publicRoots, witnessRoot := head.witnessRoot, quotientRoot := head.quotientRoot
           witnessOod := head.witnessOod, quotientOod := head.quotientOod
           witness := witnessByValues b rho (w.set! (r - 1) (at! w (r - 1) + x)) (r - 1) mm, quotient
           setup := (padded (w.toList.take mm) sv, sigmaT), witness2 := none }

/-- **The verifier's reduction** over `π` (`reduce`): the public data, `W`'s commitment, `α, γ`, `Q`'s commitment,
`t`, then the fold's. -/
def reduceAnyWith (spec : VerifierSpec) (statement : List E) : ChanM m Reduced := do
  let (scalars, hashes, publicRoots) ← readPublic spec.reads statement
  let (_, witnessRoot) ← nextRoot
  let witnessOod ← nextScalar
  let alpha ← sampleWith π
  let gamma ← sampleWith π
  let (_, quotientRoot) ← nextRoot
  let quotientOod ← nextScalar
  let t ← sampleWith π
  let head : Head := ⟨scalars, hashes, publicRoots, witnessRoot, quotientRoot, witnessOod, quotientOod, alpha, gamma, t⟩
  match spec.fold with
  | .values => reduceValuesWith π spec head
  | .sumcheck => reduceSumcheckWith π spec head

end Reduce

/-! ## The claims, the statement, the frame -/

/-- The bytes of the proof frame's key (`KEY_BYTES`), message (`MSG_BYTES`), resolved claim (`CLAIM_BYTES`). -/
def keyBytes : Nat := 32
def msgBytes : Nat := 32
def claimBytesLen : Nat := 2 + keyBytes + msgBytes

/-- The message (π1's public input) of a resolved claim if it is π2's (`public_input_of`): `k = 32`, `m = 32`, 66
bytes, an empty `piop_key` (the key's 12 bytes after the 20-byte address zero). -/
def publicInputOf (claim : Bytes) : Option Bytes :=
  match claim with
  | k :: mLen :: _ =>
    if claim.length = claimBytesLen ∧ k.toNat = keyBytes ∧ mLen.toNat = msgBytes ∧
        (slice claim (2 + Frame.piopBytes) (2 + keyBytes)).all (· = 0) then
      some (claim.drop (2 + keyBytes))
    else none
  | _ => none

/-- The public input's four words, low limbs of `E` (`statement_words`). -/
def statementWords (publicInput : Bytes) : List E :=
  (List.range 4).map fun k ↦ ofK (beK (slice publicInput (8 * k) (8 * k + 8)))

/-- **What a contract is built for** (`contract::Instance`): the circuit, the setup's commitment (of `σ`), π1's
contract IV, and π1's claims the contract encodes (those the circuit does not hash). -/
structure Instance where
  circuit : Circuit
  setup : LeanPcs.Commitment
  pi1Iv : Bytes
  pi1Calls : List (List Layout.CallWord)
  deriving Inhabited

/-- The verifier's view of the instance's circuit. -/
def Instance.spec (inst : Instance) : VerifierSpec := VerifierSpec.of inst.circuit

/-- The IV's tag (`prover::iv`). -/
def ivTag : Bytes := ascii "leanvm-rec-iv-v4"

/-- **The IV** (`prover::iv`): Keccak-256 of `leanvm-rec-iv-v4`, π1's contract IV, the setup's root and out-of-domain
answer, the circuit's digest and `log N`. -/
def Instance.iv (inst : Instance) : Bytes :=
  keccak256 (ivTag ++ inst.pi1Iv ++ LeanPcs.digestBytes inst.setup.root ++
    elementBytes inst.setup.oodValue ++ inst.circuit.digest ++ [inst.circuit.logN.toUInt8])

/-- **The shape of `W`'s commitment** for a circuit (`stack_vars`), at leanPCS's rate. -/
def Circuit.witnessShape (c : Circuit) : LeanPcs.Shape := ⟨(stackVars c.logN).1, Frame.logInvRate⟩

/-- **The shape of the setup's commitment** for a circuit, `σ` alone (`stack_vars`), at leanPCS's rate. -/
def Circuit.setupShape (c : Circuit) : LeanPcs.Shape := ⟨(stackVars c.logN).2.2, Frame.logInvRate⟩

/-- **`W`'s commitment as a transcript names it** (`reduce`'s reads): its root and out-of-domain answer after the
public data, if the transcript holds them. -/
def Instance.witnessCommitment (inst : Instance) (transcript : Bytes) : Option LeanPcs.Commitment :=
  let read : ChanM Id LeanPcs.Commitment := do
    let _ ← readPublic (m := Id) inst.spec.reads []
    let (_, root) ← nextRoot
    return ⟨LeanPcs.digestOfBytes root, ← nextScalar⟩
  (read.run' (Chan.init [] transcript)).run

/-- An element's contract word: 8 zero bytes, then its 24 bytes (`element_word`). -/
def elementWord (x : E) : Bytes := List.replicate 8 0 ++ elementBytes x

/-- A leanPCS claim's bytes from its words (`PcsClaim::of_words`, then `encode`): the root's 32 bytes and its tail
word's top 8, the out-of-domain answer (its top 8 bytes cleared if they repeat the root's last 8), the point, the
value, each element its word's low 24 bytes. -/
def claimOfWords (root0 root1 ood : Bytes) (point : List Bytes) (value : Bytes) : Bytes :=
  let root := root0 ++ root1.take 8
  let ood := if ood.take 8 = root.drop 32 then List.replicate 8 0 ++ ood.drop 8 else ood
  [Frame.version, point.length.toUInt8] ++ root ++ ood.drop 8 ++ point.flatMap (·.drop 8) ++ value.drop 8

/-- A claim's bytes from its root (40 bytes), out-of-domain answer, point and value (`PcsClaim::encode`). -/
def claimBytesOf (root : Bytes) (ood : E) (claim : Claim) : Bytes :=
  [Frame.version, claim.1.length.toUInt8] ++ root ++ elementBytes ood ++ claim.1.flatMap elementBytes ++
    elementBytes claim.2

/-- The public scalars' indices of the elements read (`read_indices`). -/
def elementIndices (reads : List Read) : List Nat :=
  (reads.foldl (fun (out, at_) r ↦ (match r with | .scalar | .narrow => out ++ [at_] | _ => out, at_ + r.scalars))
    (([] : List Nat), 4)).1

/-- A word of one of π1's claims the contract encodes (`claim_words`' `word`). -/
def callWord (spec : VerifierSpec) (reduced : Reduced) : Layout.CallWord → Bytes
  | .const bytes => bytes
  | .root i => (reduced.publicRoots.getD i []).take 32
  | .rootTail i => (reduced.publicRoots.getD i []).drop 32 ++ List.replicate 24 0
  | .element i => elementWord (reduced.scalars.getD ((elementIndices spec.reads).getD i 0) 0)
  | .pair e k =>
    let (y0, y1) := reduced.pairPoints.getD ((elementIndices spec.reads).getD e 0) (0, 0)
    elementWord (if k = 0 then y0 else y1)

/-- **The claims the contract encodes**, in order (`expected_claims`): π1's it does not hash (from their words), then
π2's: `W`, the setup, `Q`, and with the sumcheck `W`'s second. -/
def Instance.claims (inst : Instance) (reduced : Reduced) : List Bytes :=
  let spec := inst.spec
  let pi1 := inst.pi1Calls.map fun c ↦
    let w := c.map (callWord spec reduced)
    claimOfWords (w.getD 0 []) (w.getD 1 []) (w.getD 2 []) ((w.drop 3).take (w.length - 4)) (w.getD (w.length - 1) [])
  let pi2 := [claimBytesOf reduced.witnessRoot reduced.witnessOod reduced.witness,
    claimBytesOf (LeanPcs.digestBytes inst.setup.root) inst.setup.oodValue reduced.setup,
    claimBytesOf reduced.quotientRoot reduced.quotientOod reduced.quotient] ++
    (reduced.witness2.map fun c ↦ claimBytesOf reduced.witnessRoot reduced.witnessOod c).toList
  pi1 ++ pi2

section Frame

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The verifier** over `π` (`verify`): the resolved claim π2's, the seed `keccak256(name ‖ IV ‖ claim)`, the
reduction, the stream read whole. -/
def Instance.verifyWith (inst : Instance) (claim stream : Bytes) : m (Option Reduced) := do
  match publicInputOf claim with
  | none => return none
  | some publicInput =>
    let spec := inst.spec
    let seed ← keccak256With π (spec.fold.name ++ inst.iv ++ claim)
    let run : ChanM m Reduced := do
      let reduced ← reduceAnyWith π spec (statementWords publicInput)
      finish
      return reduced
    return (← (run.run (Chan.init seed stream)).run).map (·.1)

/-- **The PIOP contract's function** over `π` on `claim ‖ transcript`: the statement, `pcs_statement` of π1's claim
hashes as the stream carries them and of the claims it encodes (`Instance::claims`), or `none` (it reverts). -/
def Instance.verifyFrameWith (inst : Instance) (input : Bytes) : m (Option Bytes) := do
  match ← inst.verifyWith π (input.take claimBytesLen) (input.drop claimBytesLen) with
  | none => return none
  | some reduced =>
    let hashes ← (inst.claims reduced).mapM (Frame.claimHashWith π)
    return some (← Frame.statementOfHashesWith π (reduced.hashes ++ hashes))

end Frame

/-- The verifier at the deployed chain. -/
def Instance.verify (inst : Instance) (claim stream : Bytes) : Option Reduced :=
  Id.run (inst.verifyWith keccakPerm claim stream)

/-- The PIOP contract's function at the deployed chain. -/
def Instance.verifyFrame (inst : Instance) (input : Bytes) : Option Bytes :=
  Id.run (inst.verifyFrameWith keccakPerm input)

end Spec.Pi2

end
