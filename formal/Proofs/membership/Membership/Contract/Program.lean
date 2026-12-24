-- The program transcribes `quotient::v5z::verifier::reduce` (crates/membership/quotient/src/v5z/verifier.rs),
-- `scalar::inverse` (crates/membership/quotient/src/scalar.rs) and the recorder's smart constructors
-- (crates/membership/evm/src/record.rs, `Sym`'s `Add`, `Mul`, `frobenius`), as b928045d:formal/legacy/Evm5/Evm5/Program.lean
-- (this repository; MIT OR Apache-2.0, see AGENTS.md) did for the previous graph.
module

public import Membership.Contract.Eval

/-!
# The verifier's reduction, read off the deployed graph

`quotient::v5z::verifier::reduce` again, over node indices: every operation the Rust verifier does on its scalars,
after its transcript reads, is looked up in the deployed graph (`look`), after the folds the recorder does on
constants (`add`, `mul`, `frob`: constants fold, `0` and `1` drop, `x + x = 0`, operands ordered). The program is
`reduceIds`. `reduceIds_eq` checks, by evaluation in the kernel, that it finds every node it asks for and that the
points and values of the three claims the contract returns are, node for node, the program's; `checkId_eq`, that the
node it requires nonzero is the program's `all · s · Z'(s)`. The constants are written out (`tauK`, `pinPointsK`, …);
`Constants.lean` proves them the statement's.

Nothing here is trusted: a node the program asks for and the graph lacks makes `reduceIds` `none` and
`reduceIds_eq` fail.
-/

@[expose] public section

namespace Membership.Contract.Program

open Spec Spec.Evm LeanVM.Parameters

/-! ## Constants -/

/-- `rows_vanishing(23)`'s coefficients `τ₀ … τ₂₂`. -/
def tauK : List K := [K.ofLane 12574829467031319600, K.ofLane 5412467898386589124, K.ofLane 376418937769132462,
  K.ofLane 12807901542430970830, K.ofLane 16874527197428644132, K.ofLane 761358524559585181,
  K.ofLane 16944651310356736696, K.ofLane 13450852293578251329, K.ofLane 16504180293718936755,
  K.ofLane 12929083807067838750, K.ofLane 2294489027496840849, K.ofLane 5339217141573596510,
  K.ofLane 18301408546150464634, K.ofLane 6531211566752151411, K.ofLane 17131653214840492612,
  K.ofLane 6868745207040840145, K.ofLane 12861222185595957664, K.ofLane 5110855267711007986,
  K.ofLane 17145096228969496078, K.ofLane 5980824841849896569, K.ofLane 17296736649452092676,
  K.ofLane 6302990251345341097, K.ofLane 1]

/-- The pins' points `p_k = point(2k + 1)`. -/
def pinPointsK : List K := [K.ofLane 1, K.ofLane 1858076378458151939, K.ofLane 11637837820279650197,
  K.ofLane 13279093613986655127, K.ofLane 6753221685647269129, K.ofLane 4931852572726296843,
  K.ofLane 18174738647891815069, K.ofLane 16568903688902243999, K.ofLane 13363258058013790411,
  K.ofLane 11581818954338995401, K.ofLane 1797556034875041631]

/-- The pins' Lagrange weights `λ_k`. -/
def pinWeightsK : List K := [K.ofLane 12404181768937795784, K.ofLane 1138091936817112716,
  K.ofLane 18260824244493577499, K.ofLane 6810757554037128031, K.ofLane 18174738647891815068,
  K.ofLane 1471640032698489694, K.ofLane 2003779738599850249, K.ofLane 17553676061639045323,
  K.ofLane 18231312010719220160, K.ofLane 13166419680609547846, K.ofLane 5456714987496728454]

/-- `λ_k v_k` of the constant anchors `k = 9, 10` (`v = 1, 3`). -/
def pinConstK (k : Nat) : K := if k = 9 then K.ofLane 13166419680609547846 else K.ofLane 15910777555550939274

/-- `γ + 1 = point(2^23) + 1`. -/
def gammaK : K := K.ofLane 16795880002821687769

/-- `Y³ = Y + 1`. -/
def y3E : E := ⟨K.ofLane 1, K.ofLane 1, K.ofLane 0⟩

/-- The limb coordinates `ε₀ = Y²/(1 + Y²)`, `ε₁ = Y/(1 + Y)` and their scale `1/((1 + Y)(1 + Y²))`. -/
def e0E : E := ⟨K.ofLane 1, K.ofLane 1, K.ofLane 0⟩
def e1E : E := ⟨K.ofLane 1, K.ofLane 1, K.ofLane 1⟩
def scaleE : E := ⟨K.ofLane 1, K.ofLane 1, K.ofLane 1⟩

/-! ## Looking up nodes -/

/-- The first index from `i` of a node in a list. -/
def findFrom (n : Node) : List Node → Nat → Option Nat
  | [], _ => none
  | x :: xs, i => if x = n then some i else findFrom n xs (i + 1)

/-- The index of a node in the graph. -/
def look (n : Node) : Option Nat := findFrom n nodesL 0

/-- The constant at an index, if that node is one. -/
def constAt (i : Nat) : Option E :=
  match nodesL[i]? with
  | some (.const c) => some c
  | _ => none

/-- `S::constant`. -/
def cnst (c : E) : Option Nat := look (.const c)

/-- `Sym + Sym`: two constants fold, zero is dropped, `x + x` is zero. -/
def add (a b : Nat) : Option Nat :=
  match constAt a, constAt b with
  | some x, some y => cnst (x + y)
  | _, _ =>
    if constAt a = some 0 then some b
    else if constAt b = some 0 then some a
    else if a = b then cnst 0
    else look (.add (min a b) (max a b))

/-- `Sym * Sym`: two constants fold, zero absorbs, one is dropped. -/
def mul (a b : Nat) : Option Nat :=
  match constAt a, constAt b with
  | some x, some y => cnst (x * y)
  | _, _ =>
    if constAt a = some 0 ∨ constAt b = some 0 then cnst 0
    else if constAt a = some 1 then some b
    else if constAt b = some 1 then some a
    else look (.mul (min a b) (max a b))

/-- `Sym::frobenius`. -/
def frob (a : Nat) : Option Nat :=
  match constAt a with
  | some x => cnst (E.frobenius x)
  | none => look (.frob a)

/-! ## The leaves -/

/-- The leaves, as the transcript leaves them: the constants one and zero, the statement's eight `K`-words, the
challenges `α, s, t, r`, the values `X, C, S, next_u, next_v`. -/
structure Leaves where
  one : Nat
  zero : Nat
  s : List Nat
  alpha : Nat
  sp : Nat
  x : Nat
  c : Nat
  sum : Nat
  nu : Nat
  nv : Nat
  tc : Nat
  r : Nat
  deriving Repr, DecidableEq

/-- The deployed graph's leaves. -/
def leaves₀ : Leaves :=
  { one := 1, zero := 2, s := [3, 4, 5, 6, 7, 8, 9, 10], alpha := 15, sp := 20, x := 21, c := 22, sum := 23,
    nu := 24, nv := 25, tc := 27, r := 29 }

/-! ## The arithmetic of `reduce` -/

/-- `w_0 .. w_n`: `w_{k+1} = w_k^2 + w_k`. -/
def wChain (t : Nat) : Nat → Option (List Nat)
  | 0 => some [t]
  | n + 1 => do
    let ws ← wChain t n
    let w := ws.getLastD 0
    let sq ← mul w w
    let w' ← add sq w
    pure (ws ++ [w'])

/-- A fold of `reduce`, over a list of indices. -/
def foldO (f : Nat → Nat → Option Nat) : Nat → List Nat → Option Nat
  | acc, [] => some acc
  | acc, k :: ks => do
    let acc' ← f acc k
    foldO f acc' ks

/-- A map of `reduce`, over a list of indices. -/
def mapO (f : Nat → Option Nat) : List Nat → Option (List Nat)
  | [] => some []
  | k :: ks => do
    let r ← f k
    let rs ← mapO f ks
    pure (r :: rs)

/-- `x^(2^n)`, by `n` squarings. -/
def squareN (x : Nat) : Nat → Option Nat
  | 0 => some x
  | n + 1 => do
    let y ← squareN x n
    mul y y

/-- One round of `inverse`'s loop: `ones = norm^(2^k - 1)` becomes `norm^(2^(2k+1) - 1)`. -/
def invRound (norm : Nat) (p : Nat × Nat) : Option (Nat × Nat) := do
  let shifted ← squareN p.1 p.2
  let ones ← mul shifted p.1
  let sq ← mul ones ones
  let ones' ← mul sq norm
  pure (ones', 2 * p.2 + 1)

/-- Rounds of `inverse`'s loop. -/
def invRounds (norm : Nat) : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, p => some p
  | n + 1, p => do
    let q ← invRound norm p
    invRounds norm n q

/-- `scalar::inverse`: `x^-1 = m · N^(2^64 - 2)`, `m = σ(x) σ²(x)`, `N = x m`. -/
def inverse (x : Nat) : Option Nat := do
  let f1 ← frob x
  let f2 ← frob f1
  let m ← mul f1 f2
  let norm ← mul x m
  let p ← invRounds norm 5 (norm, 1)
  let sq ← mul p.1 p.1
  mul m sq

/-- The prefix products: `prefix[i]` the product of the first `i` values. -/
def prefixes : Nat → List Nat → Option (List Nat)
  | acc, [] => some [acc]
  | acc, d :: ds => do
    let acc' ← mul acc d
    let rest ← prefixes acc' ds
    pure (acc :: rest)

/-- The inverses, from the last: `inverses[i] = running · prefix[i]`, then `running ·= d_i`. The pairs
`(prefix[i], d_i)` come last first; the result too. -/
def backInv : Nat → List (Nat × Nat) → Option (List Nat)
  | _, [] => some []
  | running, (p, d) :: rest => do
    let inv ← mul running p
    let running' ← mul running d
    let tail ← backInv running' rest
    pure (inv :: tail)

/-- What the first stage of `reduce` leaves: the `w` chain (`w_23 = Z'(s)`), `ζ = Z'(s) s`, `γ`, `D_u`, `D_v` and
their product. -/
structure StageA where
  w : List Nat
  zeta : Nat
  gamma : Nat
  du : Nat
  dv : Nat
  dd : Nat
  deriving Repr, DecidableEq

/-- `reduce`, up to the denominators. -/
def stageA (L : Leaves) : Option StageA := do
  let w ← wChain L.sp 23
  let zeta ← mul (w.getD 23 0) L.sp
  let gamma ← cnst (ofK gammaK)
  let as ← add L.alpha L.sp
  let anu ← add L.alpha L.nu
  let du ← mul as anu
  let asg ← add as gamma
  let anv ← add L.alpha L.nv
  let dv ← mul asg anv
  let dd ← mul du dv
  pure { w, zeta, gamma, du, dv, dd }

/-- What the second stage leaves: the denominators, their prefix products, their product and the value required
nonzero. -/
structure StageB where
  dens : List Nat
  pre : List Nat
  all : Nat
  check : Nat
  deriving Repr, DecidableEq

/-- `reduce`'s denominators (every `1 + w_k`, `k < 23`, `1 + ζ`, `ζ + D_u D_v`, every `s + p_k`, `1 + t + s`), their
prefix products, and the value it requires nonzero, `all · s · Z'(s)`. -/
def stageB (L : Leaves) (A : StageA) : Option StageB := do
  let ws ← mapO (fun k ↦ add L.one (A.w.getD k 0)) (List.range 23)
  let oz ← add L.one A.zeta
  let zp ← add A.zeta A.dd
  let ps ← mapO (fun k ↦ do
      let p ← cnst (ofK (pinPointsK.getD k 0))
      add L.sp p) (List.range 11)
  let ot ← add L.one L.tc
  let ots ← add ot L.sp
  let dens := ws ++ [oz, zp] ++ ps ++ [ots]
  let pre ← prefixes L.one dens
  let all := pre.getD dens.length 0
  let as ← mul all L.sp
  let check ← mul as (A.w.getD 23 0)
  pure { dens, pre, all, check }

/-- What `reduce` leaves, as indices: each claim's point and value. -/
structure Out where
  wPt : List Nat
  wVal : Nat
  fPt : List Nat
  fVal : Nat
  cPt : List Nat
  cVal : Nat
  deriving Repr, DecidableEq

/-- The pins' term of anchor `k` (`reduce`'s loop): a word's `λ_k`-weighted statement word, the constant `λ_k v_k`
of `1` and `3`, nothing for `0`. -/
def pinStep (L : Leaves) (pinInv : Nat → Nat) (acc k : Nat) : Option Nat :=
  if k < 8 then do
    let lam ← cnst (ofK (pinWeightsK.getD k 0))
    let weight ← mul (L.s.getD k 0) lam
    let term ← mul weight (pinInv k)
    add acc term
  else if k = 8 then some acc
  else do
    let weight ← cnst (ofK (pinConstK k))
    let term ← mul weight (pinInv k)
    add acc term

/-- The witness claim's point in `W`'s masked layout (`embed_point`): `1` and `0` inserted after the first `19`
coordinates. -/
def embed (L : Leaves) (pt : List Nat) : List Nat := pt.take 19 ++ [L.one, L.zero] ++ pt.drop 19

/-- `reduce`'s one inversion, and the claims. -/
def stageC (L : Leaves) (A : StageA) (B : StageB) : Option Out := do
  let h := 23
  let one := L.one
  let s := L.sp
  let w := A.w
  let dens := B.dens
  let running ← inverse B.all
  let invsRev ← backInv running ((List.range dens.length).reverse.map fun i ↦ (B.pre.getD i 0, dens.getD i 0))
  let inverses := invsRev.reverse
  let p ← mapO (fun k ↦ mul (w.getD k 0) (inverses.getD k 0)) (List.range h)
  let zetaInverse := inverses.getD h 0
  let copyInverse := inverses.getD (h + 1) 0
  let pinInv (k : Nat) : Nat := inverses.getD (h + 2 + k) 0
  let conicInverse := inverses.getD (h + 2 + 11) 0
  let nRest ← foldO (fun acc k ↦ mul acc (inverses.getD k 0)) (inverses.getD 1 0) (List.range' 2 (h - 2))
  let nAll ← mul nRest (inverses.getD 0 0)
  -- the witness claim
  let ts ← add L.tc s
  let c0 ← mul ts conicInverse
  let t2 ← mul L.tc L.tc
  let ot2 ← add one t2
  let tt2 ← add L.tc t2
  let q1 ← mul ot2 L.x
  let q2 ← mul t2 L.c
  let q3 ← add q1 q2
  let q4 ← mul tt2 L.sum
  let q5 ← add q3 q4
  let nc ← mul nRest conicInverse
  let wVal ← mul nc q5
  -- the wiring claim
  let r1 ← add one L.r
  let f1 ← mul r1 L.nu
  let f2 ← mul L.r L.nv
  let f3 ← add f1 f2
  let fVal ← mul nAll f3
  -- the copy claim
  let g2 ← add L.sum L.c
  let g3 ← mul L.x L.c
  let gate ← add g2 g3
  let tau0 ← cnst (ofK (tauK.getD 0 0))
  let zr ← foldO (fun acc k ↦ do
      let tk ← cnst (ofK (tauK.getD k 0))
      let m ← mul tk (w.getD k 0)
      add acc m) tau0 (List.range h)
  let pp ← foldO (fun acc k ↦ mul acc (pinInv k)) one (List.range 11)
  let p0 ← mul L.x pp
  let pinned ← foldO (pinStep L pinInv) p0 (List.range 11)
  let ns ← add s L.nu
  let xs ← mul L.x ns
  let a1 ← mul xs A.dv
  let sg ← add s A.gamma
  let sgn ← add sg L.nv
  let ys ← mul L.c sgn
  let a2 ← mul ys A.du
  let a3 ← add a1 a2
  let y3 ← cnst y3E
  let zp ← mul (w.getD h 0) pinned
  let zpd ← mul zp A.dv
  let zg ← mul zr gate
  let inner ← add zpd zg
  let yi ← mul y3 inner
  let rest ← add a3 yi
  let sc ← cnst scaleE
  let v1 ← mul sc nAll
  let v2 ← mul v1 zetaInverse
  let v3 ← mul v2 s
  let v4 ← mul v3 rest
  let cVal ← mul v4 copyInverse
  let kappa ← mul A.dd copyInverse
  let digit ← mul A.zeta zetaInverse
  let e0 ← cnst e0E
  let e1 ← cnst e1E
  pure {
    wPt := embed L ([c0] ++ p.drop 1 ++ [L.tc]), wVal
    fPt := p ++ [L.r], fVal
    cPt := p.take 20 ++ [e0, e1, L.zero] ++ p.drop 20 ++ [digit, kappa], cVal }

/-- **`reduce`, over the graph.** -/
def reduceIds : Option Out := do
  let A ← stageA leaves₀
  let B ← stageB leaves₀ A
  stageC leaves₀ A B

/-- The value `reduce` requires nonzero. -/
def checkId : Option Nat := do
  let A ← stageA leaves₀
  let B ← stageB leaves₀ A
  pure B.check

/-- The claims' points and values, as words. -/
def outClaims (o : Out) : List (List Word × Word) :=
  [(o.wPt.map .node, .node o.wVal), (o.fPt.map .node, .node o.fVal), (o.cPt.map .node, .node o.cVal)]

set_option maxRecDepth 100000 in
/-- **The graph is `reduce`'s**: every node the program asks for is in the graph, and the points and values of
the claims the contract returns are, node for node, the program's. -/
theorem reduceIds_eq : reduceIds.map outClaims = some (Spec.Membership.Data.graph.claims.map fun c ↦ (c.point, c.value)) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The value it requires nonzero is the one the contract requires nonzero. -/
theorem checkId_eq : checkId.map (fun c ↦ [c]) = some Spec.Membership.Data.graph.nonzero := by
  decide +kernel


/-- info: 'Membership.Contract.Program.reduceIds_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.Program.reduceIds_eq

/-- info: 'Membership.Contract.Program.checkId_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.Program.checkId_eq

end Membership.Contract.Program

end
