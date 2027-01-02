-- The replay transcribes `crates/leanvm/rec_2/src/pi2/verifier.rs` (`reduce`, `reduce_block`, `quotient_claim`,
-- `at_t`, `formula_weighted`, `pushes_weighted`, `block_cells`, `block_atoms`, `inverse`, `frobenius`) on the
-- recorder's symbol (`crates/leanvm/statement/src/evm/record.rs`: `Sym`, `Recorder`) and `pi2/contract.rs`'s
-- `claim_words`.
module

public import Base.Evm.Look
public import Spec.Pi2.Verifier
public import Spec.Evm.Run

/-!
# π2's verifier, replayed against its contract's graph

The deployed contract is compiled from π2's verifier recorded on a symbol (`pi2::contract::record_verifier`). Here the
verifier is run again over node indices of the deployed graph (`Base.Evm.look`): every read of the stream is a calldata
node at the stream's cursor, every challenge a `hash` node of the state and the bytes read since the last then its `low`
node (and for `α, γ` its `wide` node of index `1`), every operation on scalars the node the recorder's folds give
(`Base.Evm.add`, `mul`, …). The program follows `Spec.Pi2`'s verifier step by step, in the Rust's order where the two
differ (a product's coefficient multiplies the product, `c · (a · b)`; `ρ`'s squares stop at `ρ^(2^(r−1))`).

The replay depends on no calldata: it either finds every node and gives the claims' words and the nodes required
nonzero, or fails. The kernel evaluates it at the deployed graphs (`Pi2.Contract.Xmss`).
-/

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2 Base.Evm LeanVM.Parameters

/-- The bytes before the stream: the resolved claim `k ‖ m ‖ key ‖ msg` (`CLAIM_BYTES`). -/
abbrev base : Nat := claimBytesLen

/-- **The replay's channel**: the stream's cursor and the bytes absorbed, the state's node, the nodes required
nonzero, in order, and whether the stream was finished. -/
structure RS where
  cursor : Nat
  absorbed : Nat
  state : Nat
  nonzero : List Nat
  finished : Bool
  deriving Inhabited, DecidableEq

/-- The replay's monad: its channel, and a node the graph lacks (`none`). -/
abbrev RecM := StateT RS Option

/-! ## Constants

`extension` and the Cantor basis behind `point` are products and inverses in `K`, which the kernel evaluates slowly
through `UInt64`'s operations. The replay reads them as literals, equal to them by `betaK_eq` and `extensionK_eq`. -/

/-- The Cantor basis `β_0 … β_35` (`betaExt`). -/
def betaK : Array K := #[⟨1⟩, ⟨1858076378458151938⟩, ⟨11637837820279650196⟩, ⟨6753221685647269128⟩,
  ⟨13363258058013790410⟩, ⟨5916261553440163678⟩, ⟨233317187178767958⟩, ⟨13079698300183580688⟩,
  ⟨4649888325312328428⟩, ⟨58779378574352764⟩, ⟨12670222724308607522⟩, ⟨16426228290995006200⟩,
  ⟨6493543812307835064⟩, ⟨690313347383353928⟩, ⟨1048968237895185732⟩, ⟨11718668939902537562⟩,
  ⟨16820830284098177968⟩, ⟨6001450622792949068⟩, ⟨12480139458255792798⟩, ⟨5372178130052966438⟩,
  ⟨11811188456791687696⟩, ⟨6893087819548098256⟩, ⟨11784223750553547998⟩, ⟨16795880002821687768⟩,
  ⟨17912355520934743958⟩, ⟨6218866736850678610⟩, ⟨12480526167760891192⟩, ⟨6314909037432299316⟩,
  ⟨12751101101690848154⟩, ⟨16952366619910512524⟩, ⟨6117505913754744912⟩, ⟨13143866455446828242⟩,
  ⟨17102365122859196996⟩, ⟨5925241350236191268⟩, ⟨12176818232611127494⟩, ⟨16502291637867083648⟩]

theorem betaK_eq : betaK = betaExt := by decide +kernel

/-- `point` over `betaK`. -/
def pointK (i : Nat) : K :=
  (List.range extBasis).foldl (fun acc k ↦ if i / 2 ^ k % 2 = 1 then acc + betaK.getD k 0 else acc) 0

theorem pointK_eq : pointK = point := by
  funext i
  unfold pointK point beta
  rw [betaK_eq]

/-- `extension`. -/
def extensionK : (E × E) × E := ((⟨⟨1⟩, ⟨1⟩, ⟨1⟩⟩, ⟨⟨1⟩, ⟨1⟩, ⟨0⟩⟩), ⟨⟨1⟩, ⟨1⟩, ⟨1⟩⟩)

theorem extensionK_eq : extensionK = extension := by decide +kernel

section Replay

variable (g : Index)

/-- A replay step that reads no channel. -/
def lift {α : Type} (p : Option α) : RecM α := fun s ↦ p.map (·, s)

/-! ## The channel -/

/-- The next `n` bytes' position in the stream. -/
def takeR (n : Nat) : RecM Nat := fun s ↦ some (s.cursor, { s with cursor := s.cursor + n })

/-- The next `len` bytes as a calldata node (`Recorder::input`). -/
def inputR (len : Nat) : RecM Nat := do
  let p ← takeR len
  lift (look g (.calldata (base + p) len))

/-- `next_root`: its two calldata nodes and its position. -/
def nextRootR : RecM ((Nat × Nat) × Nat) := do
  let p ← takeR 40
  lift do pure ((← look g (.calldata (base + p) 16), ← look g (.calldata (base + p + 16) 24)), p)

/-- A claim hash's 40 bytes as five 8-byte words (`next_integer(8)` five times), and its position. -/
def hashWordsR : RecM (List Nat × Nat) := do
  let p ← takeR 40
  let ws ← lift ((List.range 5).mapM fun k ↦ look g (.calldata (base + p + 8 * k) 8))
  pure (ws, p)

/-- `sample`: the state hashed with the bytes read since the last challenge, its low 192 bits. -/
def sampleR : RecM Nat := fun s ↦ do
  let h ← look g (.hash s.state (base + s.absorbed) (base + s.cursor))
  let l ← look g (.low h)
  pure (l, { s with state := h, absorbed := s.cursor })

/-- `sample_wide(2)` (`α, γ`): the hash node, its `low` node and its `wide` node of index `1`. -/
def samplePairR : RecM (Nat × Nat) := fun s ↦ do
  let h ← look g (.hash s.state (base + s.absorbed) (base + s.cursor))
  let l ← look g (.low h)
  let w ← look g (.wide h 1)
  pure ((l, w), { s with state := h, absorbed := s.cursor })

/-- `require_nonzero`. -/
def requireNonzeroR (x : Nat) : RecM Unit := fun s ↦ some ((), { s with nonzero := s.nonzero ++ [x] })

/-- `finish`. -/
def finishR : RecM Unit := fun s ↦ some ((), { s with finished := true })

/-- `next_scalars`. -/
def nextScalarsR (count : Nat) : RecM (List Nat) := (List.range count).mapM fun _ ↦ inputR g 24

/-! ## Arithmetic -/

/-- `xs[i]`. -/
def atR (xs : Array Nat) (i : Nat) : Option Nat := xs[i]?

/-- `x + y + z`. -/
def add3 (a b c : Nat) : Option Nat := do add g (← add g a b) c

/-- `Limbs::shifted` and `frobenius`: `x + (Y + Y²)(x >> 64) + (1 + Y²)(x >> 128)`. -/
def frobR (x : Nat) : Option Nat := do
  let u ← bits g x 64 64
  let v ← bits g x 128 64
  let cu ← mul g (← cnst g (yE + yE * yE)) u
  let cv ← mul g (← cnst g (1 + yE * yE)) v
  add g (← add g x cu) cv

/-- `inverse`. -/
def inverseR (x : Nat) : Option Nat := inverseWith g (frobR g) x

/-- `powers`. -/
def powersR (x count : Nat) : Option (Array Nat) := do
  let one ← cnst g 1
  let r ← (List.range count).foldlM (fun (p : Array Nat × Nat) _ ↦ do
    pure (p.1.push p.2, ← mul g p.2 x)) (#[], one)
  pure r.1

/-- `digits`. -/
def digitsR (t m : Nat) : Option (Array Nat) :=
  (List.range m).foldlM (fun (w : Array Nat) _ ↦ do
    let x ← w.back?
    pure (w.push (← add g (← mul g x x) x))) #[t]

/-- `block_vanishing`. -/
def blockVanishingR (spec : VerifierSpec) (t : Nat) : Option (Array Nat) :=
  (List.range spec.maxLogRows).foldlM (fun (zt : Array Nat) s ↦ do
    let z ← zt.back?
    let c ← cnst g (kE (spec.c.getD s 0))
    pure (zt.push (← add g z (← mul g c (← mul g z z))))) #[t]

/-- `N ← N d + D v`, `D ← D d`. -/
def addFractionR (acc : Option (Nat × Nat)) (value denominator : Nat) : Option (Option (Nat × Nat)) :=
  match acc with
  | none => pure (some (value, denominator))
  | some (a, b) => do
    let n ← add g (← mul g a denominator) (← mul g b value)
    pure (some (n, ← mul g b denominator))

/-- A fraction's numerator and denominator, `0 / 1` if empty. -/
def fractionOfR : Option (Nat × Nat) → Option (Nat × Nat)
  | none => do pure (← cnst g 0, ← cnst g 1)
  | some p => pure p

/-- `coeff`. -/
def coeffR (gammas : Array Nat) (c : Coeff) : Option Nat := do mul g (← cnst g c.value) (← atR gammas c.gamma)

/-- `lin`. -/
def linR (l : Lin) (cell : Nat → Option Nat) (gammas : Array Nat) : Option Nat := do
  let init ← match l.constant with
    | none => cnst g 0
    | some c => coeffR g gammas c
  l.terms.foldlM (fun acc (c, i) ↦ do add g acc (← mul g (← coeffR g gammas c) (← cell i))) init

/-- `formula`: a product's coefficient times the product. -/
def formulaR (f : Formula) (cell : Nat → Option Nat) (gammas : Array Nat) : Option Nat := do
  f.products.foldlM (fun acc (c, a, b) ↦ do
    let p ← mul g (← linR g a cell gammas) (← linR g b cell gammas)
    add g acc (← mul g (← coeffR g gammas c) p)) (← linR g f.lin cell gammas)

/-- `public_side`. -/
def publicSideR (spec : VerifierSpec) (scalars : Array Nat) (alpha : Nat) (gammas : Array Nat) :
    Option (Nat × Nat) := do
  let acc ← spec.portTerms.foldlM (fun acc j ↦ do
    addFractionR g acc (← linR g j.value (atR scalars) gammas) (← add g alpha (← cnst g (kE (pointK j.tag)))))
    none
  fractionOfR g acc

/-- `κ(t)`'s share of the pushes. -/
def kappaShareR (spec : VerifierSpec) (t : Nat) (acc : Option (Nat × Nat)) : Option (Option (Nat × Nat)) :=
  spec.kappa.foldlM (fun acc (pair, k) ↦ do
    addFractionR g acc (← cnst g (kE k)) (← add g t (← cnst g (kE pair.z)))) acc

/-- A point padded with zeros. -/
def paddedR (point : List Nat) (vars : Nat) : Option (List Nat) := do
  pure (point ++ List.replicate (vars - point.length) (← cnst g 0))

/-- What `quotient_claim` computes before its one inversion. -/
structure QPre (α : Type) where
  z : α
  aT : α
  aS : α
  cH : α
  tz : α
  y1 : α
  y2 : α
  n1 : α
  p1 : α
  p2 : α
  p3 : α
  p4 : α
  all : α
  deriving Inhabited, DecidableEq

/-- `quotient_claim` before its inversion: `num₁`, and the product `w_m Y₁ Y₂ B C_d c_h` to invert. -/
def quotientPreR (w : Array Nat) (alpha t sigmaT den cDen : Nat) (num1 : Nat → Nat → Nat → Nat → Option Nat) :
    Option (QPre Nat) := do
  let z ← atR w (w.size - 1)
  let aT ← add g alpha t
  let aS ← add g alpha sigmaT
  let cH ← mul g aT aS
  let tz ← mul g t z
  let y1 ← add g cH tz
  let y2 ← add g cH (← mul g tz z)
  let n1 ← num1 z aT aS cH
  let p1 ← mul g z y1
  let p2 ← mul g p1 y2
  let p3 ← mul g p2 den
  let p4 ← mul g p3 cDen
  let all ← mul g p4 cH
  pure ⟨z, aT, aS, cH, tz, y1, y2, n1, p1, p2, p3, p4, all⟩

/-- `quotient_claim` after its inversion: the claim's point and value. -/
def quotientPostR (w : Array Nat) (t den cDen : Nat) (q : QPre Nat) : Option (List Nat × Nat) := do
  let mm := w.size - 1
  let invAll ← inverseR g q.all
  let invP4 ← mul g invAll q.cH
  let invP3 ← mul g invP4 cDen
  let invP2 ← mul g invP3 den
  let invY2 ← mul g invP2 q.p1
  let invP1 ← mul g invP2 q.y2
  let invY1 ← mul g invP1 q.z
  let invZ ← mul g invP1 q.y1
  let one ← cnst g 1
  let wInvs ← (List.range mm).reverse.foldlM (fun (acc : List Nat) l ↦ do
    pure ((← mul g (← add g one (← atR w l)) (acc.headD 0)) :: acc)) [invZ]
  let z0 ← mul g q.cH invY2
  let z1 ← mul g q.cH invY1
  let value ← mul g (← mul g (← mul g (← mul g (← cnst g extensionK.2) t) q.cH) q.n1) invP4
  let u ← (List.range mm).mapM fun l ↦ add3 g one (wInvs.getD l 0) (wInvs.getD (l + 1) 0)
  let point ← paddedR g (u ++ [z0, z1, ← cnst g (1 + extensionK.1.1), ← cnst g (1 + extensionK.1.2)])
    (stackVars mm).2.1
  pure (point, value)

/-- `quotient_claim`: the claim on `Q` from the identity at `t`, `num₁` given. -/
def quotientClaimR (w : Array Nat) (alpha t sigmaT den cDen : Nat)
    (num1 : Nat → Nat → Nat → Nat → Option Nat) : RecM (List Nat × Nat) := do
  let q ← lift (quotientPreR g w alpha t sigmaT den cDen num1)
  requireNonzeroR q.all
  lift (quotientPostR g w t den cDen q)

/-! ## The reduction -/

/-- `reduce`'s reads of the public data: the scalars, and the positions of the claim hashes and of the inner proof's
roots. -/
def readPublicR (reads : List Read) (statement : List Nat) : RecM (List Nat × List Nat × List Nat) :=
  reads.foldlM (fun (acc : List Nat × List Nat × List Nat) r ↦ match r with
    | .integer b => do return (acc.1 ++ [← inputR g b], acc.2)
    | .root => do
      let ((head, tail), p) ← nextRootR g
      return (acc.1 ++ [head, tail], acc.2.1, acc.2.2 ++ [p])
    | .scalar => do return (acc.1 ++ [← inputR g 24], acc.2)
    | .hash => do
      let (ws, p) ← hashWordsR g
      return (acc.1 ++ ws, acc.2.1 ++ [p], acc.2.2))
    (statement, [], [])

/-- What the replay has read and drawn up to `t` (`Head`): node indices, and the positions of the claim hashes and of
`W`'s and `Q`'s roots. -/
structure HeadR where
  scalars : List Nat
  hashes : List Nat
  publicRoots : List Nat
  witnessRoot : Nat
  quotientRoot : Nat
  alpha : Nat
  gamma : Nat
  t : Nat
  deriving Inhabited, DecidableEq

/-- What the replay leaves (`Reduced`): the head, and the claims' points and values. -/
structure ReducedR where
  head : HeadR
  witness : List Nat × Nat
  quotient : List Nat × Nat
  setup : List Nat × Nat
  deriving Inhabited, DecidableEq

/-- A parent's two children in the fold of the row's cells: siblings at `z` and `z + 1`. -/
def parentCellsR (w : Array Nat) (l : Nat) : Array Nat × Nat → Option (List (Array Nat))
  | (parent, k) => do
    let half := 2 ^ l
    let z ← add g (← atR w l) (← cnst g (kE (pointK (2 * k))))
    let d ← (List.range half).mapM fun j ↦ do add g (← atR parent j) (← atR parent (j + half))
    let even ← (List.range half).mapM fun j ↦ do add g (← atR parent j) (← mul g z (d.getD j 0))
    let odd ← (List.range half).mapM fun j ↦ add g (even.getD j 0) (d.getD j 0)
    pure [even.toArray, odd.toArray]

/-- The row's cells from the fold values (`reduce`'s fold). -/
def foldCellsR (w a : Array Nat) (r : Nat) : Option (Array Nat) := do
  let layers ← (List.range r).reverse.foldlM (fun (layer : List (Array Nat)) l ↦ do
    pure (← layer.zipIdx.mapM (parentCellsR g w l)).flatten) [a]
  (layers.mapM fun v ↦ atR v 0).map List.toArray

/-- `W`'s claim with the fold values: `ρ, ρ², …, ρ^(2^(r−1))`, then `t`'s digits `r … m−1`; the value folds the
`a_k`. -/
def witnessByValuesR (a : Array Nat) (rho : Nat) (w : Array Nat) (r mm : Nat) : Option (List Nat × Nat) := do
  let rhos ← (List.range (r - 1)).foldlM (fun (out : Array Nat) _ ↦ do
    let x ← out.back?
    pure (out.push (← mul g x x))) #[rho]
  let fold ← (List.range r).reverse.foldlM (fun (f : Array Nat) l ↦ do
    let half := 2 ^ l
    let next ← (List.range half).mapM fun j ↦ do
      add g (← atR f j) (← mul g (← atR rhos l) (← add g (← atR f j) (← atR f (j + half))))
    pure next.toArray) a
  let point ← paddedR g (rhos.toList ++ (w.toList.drop r).take (mm - r)) (stackVars mm).1
  pure (point, ← atR fold 0)

/-- A group's indicators summed, `Σ_p 1/d_p = N_g / D_g`, by `N ← N d + D`, `D ← D d`. -/
def groupFractionR (spec : VerifierSpec) (zt : Array Nat) (grp : Group) : Option (Nat × Nat) := do
  let dens ← grp.pairs.mapM fun p ↦ do
    let sp := spec.pairs.getD p default
    add g (← atR zt sp.logRows) (← cnst g (kE sp.z))
  let one ← cnst g 1
  (dens.drop 1).foldlM (fun (nd : Nat × Nat) x ↦ do
    pure (← add g (← mul g nd.1 x) nd.2, ← mul g nd.2 x)) (one, ← dens.head?)

/-- The pushes' fraction `A / B` with the fold values, and `v_0`. -/
def pushesR (spec : VerifierSpec) (cells gammas zt : Array Nat) (groups : List (Nat × Nat)) :
    Option (Nat × Nat × Nat) := do
  let v0 ← atR cells 0
  let acc ← (spec.groups.zip groups).foldlM (fun acc (grp, (numerator, denominator)) ↦ do
    let value ← add g (← formulaR g grp.formula (fun c ↦ atR cells (c ^^^ grp.role)) gammas) v0
    addFractionR g acc (← if grp.pairs.length = 1 then pure value else mul g numerator value) denominator) none
  let (num, den) ← fractionOfR g (← kappaShareR g spec (← atR zt 0) acc)
  pure (v0, num, den)

/-- **The reduction with the fold values** after `t` (`reduce`, D8t). -/
def reduceValuesR (spec : VerifierSpec) (head : HeadR) : RecM ReducedR := do
  let (mm, r) := (spec.logN, spec.logRow)
  let a := (← nextScalarsR g (2 ^ r)).toArray
  let sigmaT ← inputR g 24
  let rho ← sampleR g
  let (w, cells, zt, groups, gammas, cNum, cDen) ← lift do
    let w ← digitsR g head.t mm
    let cells ← foldCellsR g w a r
    let zt ← blockVanishingR g spec head.t
    let groups ← spec.groups.mapM (groupFractionR g spec zt)
    let gammas ← powersR g head.gamma (spec.maxGamma + 1)
    let (cNum, cDen) ← publicSideR g spec head.scalars.toArray head.alpha gammas
    pure (w, cells, zt, groups, gammas, cNum, cDen)
  let (v0, num, den) ← lift (pushesR g spec cells gammas zt groups)
  let quotient ← quotientClaimR g w head.alpha head.t sigmaT den cDen fun z aT aS cH ↦ do
    let l ← mul g (← mul g (← mul g z cH) cNum) den
    let inner ← add g (← mul g den (← add g (← mul g v0 aS) (← mul g v0 aT))) (← mul g (← mul g z num) aT)
    add g l (← mul g (← mul g head.t cDen) inner)
  lift do
    let witness ← witnessByValuesR g a rho w r mm
    let setupPoint ← paddedR g (w.toList.take mm) (stackVars mm).2.2
    pure { head, witness, quotient, setup := (setupPoint, sigmaT) }

/-! ## The block fold -/

/-- `o · x`, `x` if `o` is none (a numerator `None` is one). -/
def optMulR (o : Option Nat) (x : Nat) : Option Nat :=
  match o with
  | none => some x
  | some n => mul g n x

/-- A run's numerator `c_R`, none if it is one. -/
def numOfR (c : K) : Option (Option Nat) := if c = 1 then some none else (cnst g (kE c)).map some

/-- A group's running fraction with one more run's `(n, d)`. -/
def combineR (acc : Option (Option Nat × Nat)) (n : Option Nat) (d : Nat) : Option (Option (Option Nat × Nat)) :=
  match acc with
  | none => some (some (n, d))
  | some (an, ad) => do
    let left ← optMulR g an d
    let right ← optMulR g n ad
    pure (some (some (← add g left right), ← mul g ad d))

/-- One run of a group's indicators (`at_t`). -/
def runStepR (spec : VerifierSpec) (zt : Array Nat) (acc : Option (Option Nat × Nat)) (run : IndicatorRun) :
    Option (Option (Option Nat × Nat)) := do
  let pair := spec.pairs.getD run.pair default
  let x ← add g (← atR zt pair.logRows) (← cnst g (kE pair.z))
  let d ← run.steps.foldlM (fun z kap ↦ do mul g z (← add g z (← cnst g (kE kap)))) x
  let n ← numOfR g (run.steps.foldl (fun acc kap ↦ acc * kap) (1 : K))
  combineR g acc n d

/-- A group's indicators by runs (`at_t`). -/
def runGroupR (spec : VerifierSpec) (zt : Array Nat) (runs : List IndicatorRun) : Option (Option Nat × Nat) := do
  let acc ← runs.foldlM (runStepR g spec zt) none
  acc

/-- `at_t`'s quantities that read no cell: digits, `Ẑ_s(t)`, the groups' indicators, `γ`'s powers, the public
side. -/
def atTR (spec : VerifierSpec) (head : HeadR) :
    Option (Array Nat × Array Nat × List (Option Nat × Nat) × Array Nat × Nat × Nat) := do
  let w ← digitsR g head.t spec.logN
  let zt ← blockVanishingR g spec head.t
  let groups ← spec.runs.mapM (runGroupR g spec zt)
  let gammas ← powersR g head.gamma (spec.maxGamma + 1)
  let (cNum, cDen) ← publicSideR g spec head.scalars.toArray head.alpha gammas
  pure (w, zt, groups, gammas, cNum, cDen)

/-- The sum plan's atoms: the row's cells at `p`, the products `p_a q_b`, the sums of two atoms. -/
def atomsR (plan : SumPlan) (p q : Array Nat) : Option (Array Nat) := do
  let atoms ← plan.products.foldlM (fun (atoms : Array Nat) (a, b) ↦ do
    pure (atoms.push (← mul g (← atR p a) (← atR q b)))) p
  plan.pairs.foldlM (fun (atoms : Array Nat) (a, b) ↦ do
    pure (atoms.push (← add g (← atR atoms a) (← atR atoms b)))) atoms

/-- The atoms, if the spec has a sum plan. -/
def atomsOfR (spec : VerifierSpec) (p q : Array Nat) : Option (Array Nat) :=
  match spec.sums with
  | none => pure #[]
  | some plan => atomsR g plan p q

/-- `x + y(c)`, `c` a constant a linear form may lack (`x` without it). -/
def addConstR (gammas : Array Nat) (x : Nat) (c : Option Coeff) (y : Nat → Option Nat) : Option Nat :=
  match c with
  | none => pure x
  | some c => do add g x (← y (← coeffR g gammas c))

/-- A product's coefficient times `x`, `x` if the coefficient is one. -/
def coeffMulR (gammas : Array Nat) (c : Coeff) (x : Nat) : Option Nat :=
  if c.isOne then pure x else do mul g (← coeffR g gammas c) x

/-- A product `(a(u) + a_c)(b(u) + b_c)` in `formula_weighted`: `a(p) b(q) + b_c a(p) + a_c b(p) + k a_c b_c`
(`a, b` without their constants). -/
def weightedProductR (p q : Nat → Option Nat) (gammas : Array Nat) (k : Nat) (a b : Lin) : Option Nat := do
  let aP ← linR g ⟨a.terms, none⟩ p gammas
  let x ← mul g aP (← linR g ⟨b.terms, none⟩ q gammas)
  let x ← addConstR g gammas x b.constant (mul g · aP)
  match a.constant with
  | none => pure x
  | some ac => do
    let x ← add g x (← mul g (← coeffR g gammas ac) (← linR g ⟨b.terms, none⟩ p gammas))
    addConstR g gammas x b.constant fun bc ↦ do mul g (← mul g k (← coeffR g gammas ac)) bc

/-- `formula_weighted`: the linear part at `p` without its constant, plus `k` times the constant; each product's
term (`weightedProductR`) times its coefficient. -/
def weightedR (f : Formula) (p q : Nat → Option Nat) (gammas : Array Nat) (k : Nat) : Option Nat := do
  let init ← linR g ⟨f.lin.terms, none⟩ p gammas
  let init ← addConstR g gammas init f.lin.constant (mul g k)
  f.products.foldlM (fun acc (c, a, b) ↦ do
    add g acc (← coeffMulR g gammas c (← weightedProductR g p q gammas k a b))) init

/-- A planned group's value weighed `k`: its atoms summed, plus its constant times `k` (none if zero, `k` if one). -/
def plannedWeightedR (atoms : Array Nat) (constant : K) (set : List Nat) (k : Nat) : Option Nat := do
  let sum ← set.foldlM (fun acc a ↦ do add g acc (← atR atoms a)) (← cnst g 0)
  if constant = 0 then pure sum
  else if constant = 1 then add g sum k
  else add g sum (← mul g k (← cnst g (kE constant)))

/-- A group's value in the block fold's last check. -/
def groupWeightedR (spec : VerifierSpec) (atoms gammas p q : Array Nat) (k : Nat) (grp : Group) (gi : Nat) :
    Option Nat :=
  match spec.sums.bind fun plan ↦ plan.groups.getD gi none with
  | some (constant, set) => plannedWeightedR g atoms constant set k
  | none => weightedR g grp.formula (fun c ↦ atR p (c ^^^ grp.role)) (fun c ↦ atR q (c ^^^ grp.role)) gammas k

/-- `κ(t)`'s share of the pushes, its values weighed `k`. -/
def kappaShareWeightedR (spec : VerifierSpec) (t k : Nat) (acc : Option (Nat × Nat)) :
    Option (Option (Nat × Nat)) :=
  spec.kappa.foldlM (fun acc (pair, kap) ↦ do
    addFractionR g acc (← mul g k (← cnst g (kE kap))) (← add g t (← cnst g (kE pair.z)))) acc

/-- `pushes_weighted`: the pushes' fraction `A / B` at `(p, q)`, the constants weighed `k`. -/
def pushesWeightedR (spec : VerifierSpec) (zt gammas : Array Nat) (groups : List (Option Nat × Nat))
    (p q : Array Nat) (k : Nat) : Option (Nat × Nat) := do
  let v0 ← atR p 0
  let atoms ← atomsOfR g spec p q
  let acc ← ((spec.groups.zip groups).zipIdx).foldlM (fun acc x ↦ do
    let value ← add g (← groupWeightedR g spec atoms gammas p q k x.1.1 x.2) v0
    addFractionR g acc (← optMulR g x.1.2.1 value) x.1.2.2) none
  fractionOfR g (← kappaShareWeightedR g spec (← atR zt 0) k acc)

/-- `block_cells`: both halves of the row from the same `2^(r−1)` values `b`, folded below the top variable. -/
def blockCellsR (w b : Array Nat) (r : Nat) : Option (Array Nat) := do
  let layers ← (List.range (r - 1)).reverse.foldlM (fun (layer : List (Array Nat)) l ↦ do
    pure (← layer.zipIdx.mapM (parentCellsR g w l)).flatten) [b, b]
  (layers.mapM fun v ↦ atR v 0).map List.toArray

/-- `block_atoms`: `p = (1 + x) u` on the first half, `x u` on the second; the constants' weight `1 + x`. -/
def blockAtomsR (u : Array Nat) (x : Nat) : Option (Array Nat × Nat) := do
  let l0 ← add g (← cnst g 1) x
  let p ← u.toList.zipIdx.mapM fun (v, c) ↦ if c < u.size / 2 then mul g l0 v else mul g x v
  pure (p.toArray, l0)

/-- **The reduction with the block fold** after `t` (`reduce_block`, S32). -/
def reduceBlockR (spec : VerifierSpec) (head : HeadR) : RecM ReducedR := do
  let (mm, r) := (spec.logN, spec.logRow)
  let c ← nextScalarsR g 4
  let (c0, c1, c2, c3, theta) ← lift do
    let c0 ← c[0]?
    let c1 ← c[1]?
    let c2 ← c[2]?
    let c3 ← c[3]?
    pure (c0, c1, c2, c3, ← add g (← add g c1 c2) c3)
  let x ← sampleR g
  let last ← lift do add g c0 (← mul g x (← add g c1 (← mul g x (← add g c2 (← mul g x c3)))))
  let b := (← nextScalarsR g (2 ^ (r - 1))).toArray
  let rho ← sampleR g
  let (w, zt, groups, gammas, cNum, cDen) ← lift (atTR g spec head)
  let (num, den, solve, yc) ← lift do
    let u ← blockCellsR g w b r
    let (p, k) ← blockAtomsR g u x
    let (num, den) ← pushesWeightedR g spec zt gammas groups p u k
    let zm ← w.back?
    let yc ← mul g (← mul g (← mul g head.t cDen) zm) (← add g head.alpha head.t)
    let solve ← mul g (← mul g (← mul g head.t cDen) den) (← atR p 0)
    pure (num, den, solve, yc)
  requireNonzeroR solve
  let sigmaT ← lift do
    add g head.t (← mul g (← add g last (← mul g yc num)) (← inverseR g solve))
  let quotient ← quotientClaimR g w head.alpha head.t sigmaT den cDen fun z _ _ cH ↦ do
    add g (← mul g (← mul g (← mul g z cH) cNum) den) theta
  lift do
    let wx ← add g (← atR w (r - 1)) x
    let witness ← witnessByValuesR g b rho (w.set! (r - 1) wx) (r - 1) mm
    let setupPoint ← paddedR g (w.toList.take mm) (stackVars mm).2.2
    pure { head, witness, quotient, setup := (setupPoint, sigmaT) }

/-- **The verifier's reduction** (`reduce`). -/
def reduceR (spec : VerifierSpec) (statement : List Nat) : RecM ReducedR := do
  let (scalars, hashes, publicRoots) ← readPublicR g spec.reads statement
  let (_, witnessRoot) ← nextRootR g
  let (alpha, gamma) ← samplePairR g
  let (_, quotientRoot) ← nextRootR g
  let t ← sampleR g
  let head : HeadR := ⟨scalars, hashes, publicRoots, witnessRoot, quotientRoot, alpha, gamma, t⟩
  match spec.fold with
  | .values => reduceValuesR g spec head
  | .block => reduceBlockR g spec head

/-- The public input's four words (`Recorder::statement`): calldata nodes of the message. -/
def statementR : Option (List Nat) :=
  (List.range 4).mapM fun k ↦ look g (.calldata (2 + keyBytes + 8 * k) 8)

/-- **The replayed verifier**: the seed's node, the public input's, the reduction and `finish`. -/
def verifyR (spec : VerifierSpec) : Option (ReducedR × RS) := do
  let seed ← look g .shakeSeed
  let statement ← statementR g
  (do let r ← reduceR g spec statement; finishR; pure r).run ⟨0, 0, seed, [], false⟩

end Replay

end Pi2.Contract

end
