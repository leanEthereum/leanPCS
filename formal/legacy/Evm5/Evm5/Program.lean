-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Transcribes `quotient::v5z::verifier::reduce` (crates/membership/quotient/src/v5z/verifier.rs) and the smart
-- constructors of `crates/membership/evm/src/record.rs` (`Sym`'s `Add`, `Mul`, `frobenius`), as
-- `formal/Implementation/Program.lean` does today's `reduce`.
import Evm5.Interp
import Implementation.Program

/-!
# v5c's reduction, read off the graph

`quotient::v5z::verifier::reduce` again, over node indices: every operation the Rust verifier does on its scalars is
looked up in v5c's emitted graph (`look`), after the folds `record.rs`'s `Sym` does on constants (`add`, `mul`,
`frob`, as `Implementation.Program`'s). The program is `reduceIds`; `reduceIds_eq` checks, by evaluation in the
kernel, that it finds every node it asks for and that the three PCS claims the contract checks declared (`claims`,
resolved to their output words) are word for word the program's (`claimWords`: each claim's root, out-of-domain
answer, point and value), and `checkId_eq` that the value it requires nonzero is `nonzero`'s: the product of the
inverted denominators, then of `s` and `Z'(s)` (the Rust's `all * s * z`). So the graph holds the Rust verifier's
computation in the order of `reduce`, and `Semantics.lean` can read its values off this program.

Nothing here is trusted: a node the program asks for and the graph lacks makes `reduceIds` `none` and
`reduceIds_eq` fail.
-/

namespace Evm5.Program

open Implementation Implementation.Program Evm5.Emitted

/-! ## Looking up nodes -/

/-- The index of a node in the graph. -/
def look (n : Node) : Option Nat := findFrom n nodes 0

/-- The constant at an index, if that node is one. -/
def constAt (i : Nat) : Option Nat :=
  match nodes[i]? with
  | some (.const c) => some c
  | _ => none

/-- `S::constant`. -/
def cnst (c : Nat) : Option Nat := look (.const c)

/-- `Sym + Sym`: two constants fold, zero is dropped, `x + x` is zero. -/
def add (a b : Nat) : Option Nat :=
  match constAt a, constAt b with
  | some x, some y => cnst (x ^^^ y)
  | _, _ =>
    if constAt a = some 0 then some b
    else if constAt b = some 0 then some a
    else if a = b then cnst 0
    else look (.add (min a b) (max a b))

/-- `Sym * Sym`: two constants fold, zero absorbs, one is dropped. -/
def mul (a b : Nat) : Option Nat :=
  match constAt a, constAt b with
  | some x, some y => cnst (mulE x y)
  | _, _ =>
    if constAt a = some 0 ∨ constAt b = some 0 then cnst 0
    else if constAt a = some 1 then some b
    else if constAt b = some 1 then some a
    else look (.mul (min a b) (max a b))

/-- `Sym::frobenius`. -/
def frob (a : Nat) : Option Nat :=
  match constAt a with
  | some x => cnst (frobE x)
  | none => look (.frob a)

/-! ## The transcript (`contract::Recorder`) -/

/-- The leaves: the constants one and zero, the statement's eight `K`-words, the challenges, the out-of-domain
answers and the proof's other scalars, as `reduce` reads them (`sp` the point `s`, `tc` the challenge `t`). -/
structure Leaves where
  one : Nat
  zero : Nat
  s : List Nat
  oods : List Nat
  alpha : Nat
  sp : Nat
  v : List Nat
  nu : Nat
  nv : Nat
  tc : Nat
  r : Nat
  deriving Repr, DecidableEq

/-- The transcript as the recorder writes it: `W`'s commitment (its root's two scalars, its out-of-domain answer),
`α`; `T`'s commitment, `s`; `X, C, S, next_u, next_v`, `t`; `r`. -/
def chain : Option Leaves := do
  let seed ← look .seed
  let one ← cnst 1
  let z0 ← cnst 0
  let s ← [0, 1, 2, 3, 4, 5, 6, 7].mapM fun k => look (.statement k)
  let r0 ← look (.root 0)
  let r1 ← look (.root 1)
  let wo ← look (.input 0)
  let st1 ← look (.hash seed [r0, r1, wo])
  let alpha ← look (.low st1)
  let t0 ← look (.root 2)
  let t1 ← look (.root 3)
  let tz ← look (.input 1)
  let st2 ← look (.hash st1 [t0, t1, tz])
  let sp ← look (.low st2)
  let v ← [2, 3, 4].mapM fun i => look (.input i)
  let nu ← look (.input 5)
  let nv ← look (.input 6)
  let st3 ← look (.hash st2 (v ++ [nu, nv]))
  let tc ← look (.low st3)
  let st4 ← look (.hash st3 [])
  let r ← look (.low st4)
  pure { one, zero := z0, s, oods := [wo, tz], alpha, sp, v, nu, nv, tc, r }

/-- The leaves of the graph. -/
def leaves₀ : Leaves :=
  { one := 1, zero := 2, s := [3, 4, 5, 6, 7, 8, 9, 10], oods := [13, 18], alpha := 15, sp := 20,
    v := [21, 22, 23], nu := 24, nv := 25, tc := 27, r := 29 }

set_option maxRecDepth 20000 in
theorem chain_eq : chain = some leaves₀ := by decide +kernel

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

/-- Five rounds. -/
def invRounds (norm : Nat) : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, p => some p
  | n + 1, p => do
    let q ← invRound norm p
    invRounds norm n q

/-- `protocol::inverse`: `x^-1 = m · N(x)^(2^64 - 2)`, `m = x^(2^64) x^(2^128)`, `N(x) = x m`. -/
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
  let h := 23
  let w ← wChain L.sp h
  let zeta ← mul (w.getD h 0) L.sp
  let gamma ← cnst (Emitted.gamma ^^^ 1)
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

/-- `reduce`'s denominators (every `1 + w_k`, `k < 23`, `1 + ζ`, `ζ + D_u D_v`, every `s + p_k`, `1 + t + s`), their prefix
products, and the value it requires nonzero, `all · s · Z'(s)`. -/
def stageB (L : Leaves) (A : StageA) : Option StageB := do
  let ws ← mapO (fun k => add L.one (A.w.getD k 0)) (List.range 23)
  let oz ← add L.one A.zeta
  let zp ← add A.zeta A.dd
  let ps ← mapO (fun k => do
      let p ← cnst (Emitted.pinPoints.getD k 0)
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
    let lam ← cnst (Emitted.pinWeights.getD k 0)
    let weight ← mul (L.s.getD k 0) lam
    let term ← mul weight (pinInv k)
    add acc term
  else if k = 8 then some acc
  else do
    let weight ← cnst (mulE (Emitted.pinWeights.getD k 0) (if k = 9 then 1 else 3))
    let term ← mul weight (pinInv k)
    add acc term

/-- The witness claim's point in `W`'s masked layout (`embed_point`): `1` and `0` inserted after the first `19`
coordinates of `(c₀, p₁ … p₂₂, t)`. -/
def embed (L : Leaves) (pt : List Nat) : List Nat := pt.take 19 ++ [L.one, L.zero] ++ pt.drop 19

/-- `reduce`'s one inversion, and the claims. -/
def stageC (L : Leaves) (A : StageA) (B : StageB) : Option Out := do
  let h := 23
  let one := L.one
  let s := L.sp
  let w := A.w
  let x := L.v.getD 0 0
  let c := L.v.getD 1 0
  let sum := L.v.getD 2 0
  let dens := B.dens
  let running ← inverse B.all
  let invsRev ← backInv running ((List.range dens.length).reverse.map fun i => (B.pre.getD i 0, dens.getD i 0))
  let inverses := invsRev.reverse
  let p ← mapO (fun k => mul (w.getD k 0) (inverses.getD k 0)) (List.range h)
  let zetaInverse := inverses.getD h 0
  let copyInverse := inverses.getD (h + 1) 0
  let pinInv (k : Nat) : Nat := inverses.getD (h + 2 + k) 0
  let conicInverse := inverses.getD (h + 2 + 11) 0
  let nRest ← foldO (fun acc k => mul acc (inverses.getD k 0)) (inverses.getD 1 0) (List.range' 2 (h - 2))
  let nAll ← mul nRest (inverses.getD 0 0)
  -- the witness claim: the conic's `c₀ = (t + s)/(1 + t + s)`, then `[(1 + t²) X + t² C + (t + t²) S]`
  let ts ← add L.tc s
  let c0 ← mul ts conicInverse
  let t2 ← mul L.tc L.tc
  let ot2 ← add one t2
  let tt2 ← add L.tc t2
  let q1 ← mul ot2 x
  let q2 ← mul t2 c
  let q3 ← add q1 q2
  let q4 ← mul tt2 sum
  let q5 ← add q3 q4
  let nc ← mul nRest conicInverse
  let wVal ← mul nc q5
  -- the wiring claim
  let r1 ← add one L.r
  let f1 ← mul r1 L.nu
  let f2 ← mul L.r L.nv
  let f3 ← add f1 f2
  let fVal ← mul nAll f3
  -- the copy claim: the gate, `Z_{R'}(s + 1)`, `(X + v)/Z_{P'}`, `rest`
  let g2 ← add sum c
  let g3 ← mul x c
  let gate ← add g2 g3
  let tau0 ← cnst (Emitted.tau.getD 0 0)
  let zr ← foldO (fun acc k => do
      let tk ← cnst (Emitted.tau.getD k 0)
      let m ← mul tk (w.getD k 0)
      add acc m) tau0 (List.range h)
  let pp ← foldO (fun acc k => mul acc (pinInv k)) one (List.range 11)
  let p0 ← mul x pp
  let pinned ← foldO (pinStep L pinInv) p0 (List.range 11)
  let ns ← add s L.nu
  let xs ← mul x ns
  let a1 ← mul xs A.dv
  let sg ← add s A.gamma
  let sgn ← add sg L.nv
  let ys ← mul c sgn
  let a2 ← mul ys A.du
  let a3 ← add a1 a2
  let y3 ← cnst Emitted.y3
  let zp ← mul (w.getD h 0) pinned
  let zpd ← mul zp A.dv
  let zg ← mul zr gate
  let inner ← add zpd zg
  let yi ← mul y3 inner
  let rest ← add a3 yi
  let sc ← cnst Emitted.scale
  let v1 ← mul sc nAll
  let v2 ← mul v1 zetaInverse
  let v3 ← mul v2 s
  let v4 ← mul v3 rest
  let cVal ← mul v4 copyInverse
  let kappa ← mul A.dd copyInverse
  let digit ← mul A.zeta zetaInverse
  let e0 ← cnst Emitted.e0
  let e1 ← cnst Emitted.e1
  pure {
    wPt := embed L ([c0] ++ (p.drop 1).take (h - 1) ++ [L.tc]), wVal
    fPt := p ++ [L.r], fVal
    cPt := p.take 20 ++ [e0, e1, L.zero] ++ p.drop 20 ++ [digit, kappa], cVal }

/-- **`reduce`, over the graph.** -/
def reduceIds : Option Out := do
  let L ← chain
  let A ← stageA L
  let B ← stageB L A
  stageC L A B

/-- The value `reduce` requires nonzero. -/
def checkId : Option Nat := do
  let L ← chain
  let A ← stageA L
  let B ← stageB L A
  pure B.check

/-- **The words of the three claims** from what `reduce` leaves: each its root's word, its out-of-domain answer's,
its point's and its value's; in the order of `Claims::on`, the roots of `W` and of `T` the calldata's words at `64`
and `96` (the previous PCS's 32-byte roots), the circuit's commitment the stored one. -/
def claimWords (L : Leaves) (o : Out) : List (Word × Word × List Word × Word) :=
  [(.calldata 64, .node (L.oods.getD 0 0), o.wPt.map .node, .node o.wVal),
   (.storedRoot, .storedOod, o.fPt.map .node, .node o.fVal),
   (.calldata 96, .node (L.oods.getD 1 0), o.cPt.map .node, .node o.cVal)]

/-- An output word by its index (`Word.const 0` past the end). -/
def outAt (i : Nat) : Word := outputs.getD i (.const 0)

/-- A claim of `Graph.lean`'s `claims`, its indices resolved to the output words. -/
def resolve (c : Nat × Nat × List Nat × Nat) : Word × Word × List Word × Word :=
  (outAt c.1, outAt c.2.1, c.2.2.1.map outAt, outAt c.2.2.2)

/-- **The graph is `reduce`'s**: every node the program asks for is in the graph, and the claims the contract
checks are, word for word, the program's. -/
theorem reduceIds_eq : (do let L ← chain; let o ← reduceIds; pure (claimWords L o)) =
    some (claims.map resolve) := by
  decide +kernel

/-- The value it requires nonzero is the one the contract requires nonzero. -/
theorem checkId_eq : checkId.map (fun c => [c]) = some nonzero := by
  decide +kernel

end Evm5.Program
