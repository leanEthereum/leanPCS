-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.Contract.Semantics
public import Membership.Contract.Constants

/-!
# The graph's nodes hold the verifier's claims

`Spec.Membership.claimsAt` at `2^22` rows, over its leaves (`Formula.Vals`: the statement's words, the challenges
`α, s, t, r`, the values `X, C, S`, `next_u`, `next_v`), is `none` exactly when `checkVal` (the denominators'
product times `s Z'(s)`) vanishes, and otherwise `some (claims I)` (`claimsAt_eq`, by unfolding).

`checkId_spec`: on leaves that hold `I` (`LeafOK`), the node the contract requires nonzero holds `checkVal I`;
`reduceIds_spec`: when it does not vanish, the claims' nodes the program leaves (the graph's, `reduceIds_eq`) hold
`claims I`.
-/

@[expose] public section

namespace Membership.Contract

open Spec Spec.Membership LeanVM.Parameters Base.Evm Program
open Membership.Claims (pinPoints_length)

/-! ## The verifier's formulas, named -/

namespace Formula

/-- The leaves of the reduction. -/
structure Vals where
  words : List K
  α : E
  s : E
  t : E
  r : E
  x : E
  c : E
  sum : E
  nU : E
  nV : E

variable (I : Vals)

/-- `w_k(s)`. -/
def wk (k : Nat) : E := (chain I.s (23 + 1)).getD k 0

/-- `Z'(s) = w₂₃(s)`. -/
def z : E := wk I 23

def zeta : E := z I * I.s

def gamma : E := ofK (gamma1 (2 ^ 23))

def du : E := (I.α + I.s) * (I.α + I.nU)

def dv : E := (I.α + I.s + gamma) * (I.α + I.nV)

def dd : E := du I * dv I

/-- **The inverted denominators**: `1 + w_k(s)`, `k < 23`, `1 + ζ`, `ζ + D_u D_v`, `s + p_k`, `1 + t + s`. -/
def den : List E :=
  (List.range 23).map (fun k ↦ 1 + wk I k) ++ [1 + zeta I, zeta I + dd I] ++
    pinPoints.map (fun p ↦ I.s + ofK p) ++ [1 + I.t + I.s]

/-- **What the contract requires nonzero**: the denominators' product times `s Z'(s)`. -/
def checkVal : E := (den I).foldl (· * ·) 1 * I.s * z I

/-- The pins' fold's step. -/
def pinStepF (acc : E) (k : Nat) : E :=
  if k < publicWords then
    acc + ofK (I.words.getD k 0) * ofK (pinWeights.getD k 0) * (I.s + ofK (pinPoints.getD k 0))⁻¹
  else if anchorValues [] k = 0 then acc
  else acc + ofK (pinWeights.getD k 0 * anchorValues [] k) * (I.s + ofK (pinPoints.getD k 0))⁻¹

def p : List E := (List.range 23).map fun k ↦ wk I k * (1 + wk I k)⁻¹

def nRest : E := (List.range' 1 (23 - 1)).foldl (fun acc k ↦ acc * (1 + wk I k)⁻¹) 1

def nAll : E := nRest I * (1 + wk I 0)⁻¹

def zRowsNext : E :=
  (List.range 23).foldl (fun acc k ↦ acc + ofK ((rowsVanishing 23).getD k 0) * wk I k)
    (ofK ((rowsVanishing 23).getD 0 0))

def pinned : E :=
  (List.range publicRows).foldl (pinStepF I)
    (I.x * (List.range publicRows).foldl (fun acc k ↦ acc * (I.s + ofK (pinPoints.getD k 0))⁻¹) 1)

def rest : E :=
  I.x * (I.s + I.nU) * dv I + I.c * (I.s + gamma + I.nV) * du I +
    y3 * (z I * pinned I * dv I + zRowsNext I * (I.sum + I.c + I.x * I.c))

/-- **The claims**, `claimsAt`'s `some` branch. -/
def claims : Claims :=
  ⟨⟨embedPoint ([(I.t + I.s) * (1 + I.t + I.s)⁻¹] ++ (p I).drop 1 ++ [I.t]),
      nRest I * (1 + I.t + I.s)⁻¹ * ((1 + I.t * I.t) * I.x + I.t * I.t * I.c + (I.t + I.t * I.t) * I.sum)⟩,
    ⟨p I ++ [I.r], nAll I * ((1 + I.r) * I.nU + I.r * I.nV)⟩,
    ⟨(p I).take 20 ++ [limbCoordinates.1.1, limbCoordinates.1.2, 0] ++ (p I).drop 20 ++
        [zeta I * (1 + zeta I)⁻¹, dd I * (zeta I + dd I)⁻¹],
      limbCoordinates.2 * nAll I * (1 + zeta I)⁻¹ * I.s * rest I * (zeta I + dd I)⁻¹⟩⟩

/-- **`claimsAt` is `claims`**, off a vanishing `checkVal`. -/
theorem claimsAt_eq : claimsAt 22 I.words I.α I.s I.t I.r I.x I.c I.sum I.nU I.nV =
    if checkVal I = 0 then none else some (claims I) := by
  unfold claimsAt
  rfl

end Formula

open Formula

variable {data : Bytes}

attribute [local irreducible] Base.Evm.W

local notation "V" => Base.Evm.V Spec.Membership.Data.graph
local notation "MUL" => mul_val replayable nodeIndex_sound data
local notation "ADD" => add_val replayable nodeIndex_sound data
local notation "CNST" => cnst_spec replayable nodeIndex_sound data

/-- **The leaves hold `I`**: the statement's eight words, the challenges, the five values. -/
structure LeafOK (data : Bytes) (I : Vals) : Prop where
  s : ∀ k < 8, V data (leaves₀.s.getD k 0) = ofK (I.words.getD k 0)
  α : V data 15 = I.α
  sp : V data 20 = I.s
  x : V data 21 = I.x
  c : V data 22 = I.c
  sm : V data 23 = I.sum
  nU : V data 24 = I.nU
  nV : V data 25 = I.nV
  tc : V data 27 = I.t
  r : V data 29 = I.r

theorem chain_getD (x : E) (n k : Nat) (hk : k < n) : (chain x n).getD k 0 = sq^[k] x := by
  induction n generalizing x k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [chain, List.getD_cons_succ]
      rw [ih _ _ (by omega), Function.iterate_succ_apply]
      rfl

theorem wk_eq (I : Vals) (k : Nat) (hk : k < 24) : wk I k = sq^[k] I.s := chain_getD _ _ _ hk

/-! ## The stages -/

variable (data) in
/-- What the first stage leaves (`stageA`). -/
structure AOK (I : Vals) (A : StageA) : Prop where
  w : ∀ k < 24, V data (A.w.getD k 0) = wk I k
  zeta : V data A.zeta = zeta I
  gamma : V data A.gamma = gamma
  du : V data A.du = du I
  dv : V data A.dv = dv I
  dd : V data A.dd = dd I

variable (data) in
/-- What the second stage leaves (`stageB`): the denominators, their prefix products, the value checked. -/
structure BOK (I : Vals) (B : StageB) : Prop where
  dens : B.dens.map (V data) = den I
  pre : ∀ i ≤ B.dens.length, V data (B.pre.getD i 0) = ((B.dens.take i).map (V data)).prod
  all : B.all = B.pre.getD B.dens.length 0
  check : V data B.check = V data B.all * I.s * z I

/-- A step of a program: bind, with the specification of its first operation. -/
local macro "stp " h:term:max " => " x:ident hx:ident : tactic =>
  `(tactic| ((try dsimp only); apply Holds.bind; refine Holds.weaken $h fun $x $hx => ?_))

theorem one_val : V data leaves₀.one = 1 := V_const replayable data (c := 1) (by decide +kernel)

theorem zero_val : V data leaves₀.zero = 0 := V_const replayable data (c := 0) (by decide +kernel)

theorem stageA_spec (I : Vals) (hI : LeafOK data I) : Holds (stageA leaves₀) (AOK data I) := by
  unfold stageA
  stp (wChain_spec (data := data) 20 23) => w hw
  obtain ⟨-, hwv⟩ := hw
  have hW : ∀ k < 24, V data (w.getD k 0) = wk I k := fun k hk ↦ by
    rw [hwv k hk, wk_eq I k hk, hI.sp]
  stp (MUL _ _) => zeta hzeta
  stp (CNST _) => gamma hgamma
  stp (ADD _ _) => as has
  stp (ADD _ _) => anu hanu
  stp (MUL _ _) => du hdu
  stp (ADD _ _) => asg hasg
  stp (ADD _ _) => anv hanv
  stp (MUL _ _) => dv hdv
  stp (MUL _ _) => dd hdd
  apply Holds.pure
  have hG : V data gamma = Formula.gamma := by rw [hgamma.1, Formula.gamma, gamma_eq]
  have hDu : V data du = Formula.du I := by
    rw [hdu, has, hanu]; simp only [leaves₀]; rw [hI.α, hI.sp, hI.nU]; rfl
  have hDv : V data dv = Formula.dv I := by
    rw [hdv, hasg, has, hanv, hG]; simp only [leaves₀]; rw [hI.α, hI.sp, hI.nV]; rfl
  refine ⟨hW, ?_, hG, hDu, hDv, ?_⟩
  · rw [hzeta, hW 23 (by norm_num)]; simp only [leaves₀]; rw [hI.sp]; rfl
  · rw [hdd, hDu, hDv]; rfl

theorem pinPoints_map (I : Vals) : pinPoints.map (fun p ↦ I.s + ofK p) =
    (List.range 11).map (fun k ↦ I.s + ofK (pinPoints.getD k 0)) := by
  apply List.ext_getElem (by simp [pinPoints_length])
  intro k h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < pinPoints.length by simpa using h1)]

theorem length_den (I : Vals) : (den I).length = 37 := by simp [den, pinPoints_length]

theorem stageB_spec (I : Vals) (hI : LeafOK data I) (A : StageA) (hA : AOK data I A) :
    Holds (stageB leaves₀ A) (BOK data I) := by
  have hone := one_val (data := data)
  unfold stageB
  stp (mapO_spec (data := data) (fun k ↦ 1 + wk I k) (List.range 23)
    (fun k hk ↦ (ADD _ _).weaken fun r hr ↦ by
      rw [hr, hone, hA.w k (by simp at hk; omega)])) => ws hws
  stp (ADD _ _) => oz hoz
  stp (ADD _ _) => zp hzp
  stp (mapO_spec (data := data) (fun k ↦ I.s + ofK (pinPoints.getD k 0)) (List.range 11)
    (fun k _ ↦ by
      stp (CNST _) => p hp
      exact (ADD _ _).weaken fun r hr ↦ by
        rw [hr, hp.1, pinPoints_eq]; simp only [leaves₀]; rw [hI.sp])) => ps hps
  stp (ADD _ _) => ot hot
  stp (ADD _ _) => ots hots
  stp (prefixes_spec (data := data) (ws ++ [oz, zp] ++ ps ++ [ots]) leaves₀.one) => pre hpre
  obtain ⟨-, hprev⟩ := hpre
  stp (MUL _ _) => as has
  stp (MUL _ _) => check hcheck
  apply Holds.pure
  refine ⟨?_, fun i hi ↦ by rw [hprev i hi, hone, one_mul], rfl, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil, hws, hps, hoz, hzp, hone, hA.zeta, hA.dd,
      Formula.den, pinPoints_map, hots, hot]
    simp only [leaves₀]
    rw [hI.sp, hI.tc]
  · rw [hcheck, has, hA.w 23 (by norm_num)]
    simp only [leaves₀]
    rw [hI.sp]
    rfl

theorem dens_length (I : Vals) (B : StageB) (hB : BOK data I B) : B.dens.length = 37 := by
  have := congrArg List.length hB.dens
  simp only [List.length_map, length_den] at this
  exact this

theorem foldl_mul_eq_prod (l : List E) : l.foldl (· * ·) 1 = l.prod := by
  rw [List.prod_eq_foldl]

theorem all_val (I : Vals) (B : StageB) (hB : BOK data I B) : V data B.all = (den I).prod := by
  rw [hB.all, hB.pre _ le_rfl, List.take_length, hB.dens]

set_option maxRecDepth 100000 in
/-- The value the batch inversion inverts is a word node. -/
theorem all_isWord : ((stageA leaves₀).bind fun A ↦ (stageB leaves₀ A).bind fun B ↦ some (isWord nodesL B.all)) =
    some true := by
  decide +kernel

/-- **What the graph requires nonzero** is `checkVal`. -/
theorem checkId_spec (I : Vals) (hI : LeafOK data I) : Holds checkId fun c ↦ V data c = checkVal I := by
  unfold checkId
  stp (stageA_spec (data := data) I hI) => A hA
  stp (stageB_spec (data := data) I hI A hA) => B hB
  exact Holds.pure (by rw [hB.check, all_val I B hB, checkVal, foldl_mul_eq_prod])

theorem getD_of_map_eq {l : List Nat} {g : List E} (h : l.map (V data) = g) (i : Nat) (hi : i < g.length) :
    V data (l.getD i 0) = g.getD i 0 := by
  have hl : l.length = g.length := by simpa using congrArg List.length h
  have := congrArg (fun l ↦ l[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem (show i < l.length by omega),
    List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact this

theorem prod_take_eq (l : List Nat) (i : Nat) (hi : i ≤ l.length) :
    ((l.take i).map (V data)).prod = ((List.range i).map fun j ↦ V data (l.getD j 0)).prod := by
  have e : (l.take i).map (V data) = (List.range i).map fun j ↦ V data (l.getD j 0) := by
    apply List.ext_getElem (by simp; omega)
    intro j h1 h2
    simp only [List.length_map, List.length_take, List.length_range] at h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < l.length by omega)]
  rw [e]

/-! ## The denominators, one by one -/

theorem den_w (I : Vals) (k : Nat) (hk : k < 23) : (den I).getD k 0 = 1 + wk I k := by
  unfold den
  rw [List.getD_append _ _ _ _ (by simp [pinPoints_length]; omega),
    List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, hk]

theorem den_23 (I : Vals) : (den I).getD 23 0 = 1 + zeta I := by
  unfold den
  rw [List.getD_append _ _ _ _ (by simp [pinPoints_length]), List.getD_append _ _ _ _ (by simp),
    List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem den_24 (I : Vals) : (den I).getD 24 0 = zeta I + dd I := by
  unfold den
  rw [List.getD_append _ _ _ _ (by simp [pinPoints_length]), List.getD_append _ _ _ _ (by simp),
    List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem den_pin (I : Vals) (k : Nat) (hk : k < 11) :
    (den I).getD (25 + k) 0 = I.s + ofK (pinPoints.getD k 0) := by
  unfold den
  rw [List.getD_append _ _ _ _ (by simp [pinPoints_length]; omega),
    List.getD_append_right _ _ _ _ (by simp), pinPoints_map]
  simp [List.getD_eq_getElem?_getD, hk]

theorem den_conic (I : Vals) : (den I).getD 36 0 = 1 + I.t + I.s := by
  unfold den
  rw [List.getD_append_right _ _ _ _ (by simp [pinPoints_length])]
  simp [pinPoints_length]

/-- The pins' fold step on the graph is the verifier's. -/
theorem pinStep_spec (I : Vals) (hI : LeafOK data I) (pinInv : Nat → Nat)
    (hpi : ∀ k < 11, V data (pinInv k) = (I.s + ofK (pinPoints.getD k 0))⁻¹) (acc k : Nat) (hk : k < 11) :
    Holds (pinStep leaves₀ pinInv acc k) fun r ↦ V data r = pinStepF I (V data acc) k := by
  unfold pinStep pinStepF
  by_cases h8 : k < 8
  · simp only [h8, show k < publicWords by simp [publicWords]; omega, ↓reduceIte]
    stp (CNST _) => lam hlam
    stp (MUL _ _) => weight hweight
    stp (MUL _ _) => term hterm
    refine (ADD _ _).weaken fun r hr ↦ ?_
    rw [hr, hterm, hweight, hlam.1, hI.s k h8, hpi k hk, pinWeights_eq]
  · rcases (by omega : k = 8 ∨ k = 9 ∨ k = 10) with rfl | rfl | rfl
    · have h1 : anchorValues [] 8 = 0 := by decide +kernel
      simp only [show ¬ (8 : Nat) < 8 by decide, show ¬ (8 : Nat) < publicWords by decide, h1, ↓reduceIte]
      exact Holds.some rfl
    · have h1 : anchorValues [] 9 ≠ 0 := by decide +kernel
      simp only [show ¬ (9 : Nat) < 8 by decide, show ¬ (9 : Nat) = 8 by decide,
        show ¬ (9 : Nat) < publicWords by decide, h1, ↓reduceIte]
      stp (CNST _) => weight hweight
      stp (MUL _ _) => term hterm
      refine (ADD _ _).weaken fun r hr ↦ ?_
      rw [hr, hterm, hweight.1, ← pinConst_eq 9 (by omega), hpi 9 hk]
    · have h1 : anchorValues [] 10 ≠ 0 := by decide +kernel
      simp only [show ¬ (10 : Nat) < 8 by decide, show ¬ (10 : Nat) = 8 by decide,
        show ¬ (10 : Nat) < publicWords by decide, h1, ↓reduceIte]
      stp (CNST _) => weight hweight
      stp (MUL _ _) => term hterm
      refine (ADD _ _).weaken fun r hr ↦ ?_
      rw [hr, hterm, hweight.1, ← pinConst_eq 10 (by omega), hpi 10 hk]

/-- **The one inversion** (`backInv` after `inverse`): when the denominators do not vanish, the nodes it leaves
hold, reversed, the inverses of the 37 denominators. -/
theorem inverses_spec (I : Vals) (B : StageB) (hB : BOK data I B) (hnz : (den I).prod ≠ 0) (running : Nat)
    (hrunning : V data running = (V data B.all)⁻¹) :
    Holds (backInv running ((List.range B.dens.length).reverse.map fun i ↦ (B.pre.getD i 0, B.dens.getD i 0)))
      fun invsRev ↦ ∀ i < 37, V data (invsRev.reverse.getD i 0) = ((den I).getD i 0)⁻¹ := by
  set P : Nat → E := fun i ↦ ((List.range i).map fun j ↦ V data (B.dens.getD j 0)).prod with hPdef
  have hPs : ∀ i, P (i + 1) = P i * V data (B.dens.getD i 0) := fun i ↦ by
    simp [hPdef, List.range_succ]
  have hPn : P B.dens.length = (den I).prod := by
    rw [hPdef]; dsimp only
    rw [← prod_take_eq _ _ le_rfl, List.take_length, hB.dens]
  refine (backInv_spec (data := data) (fun i ↦ B.pre.getD i 0) (fun i ↦ B.dens.getD i 0) P hPs _ running
    (fun i hi ↦ by rw [hB.pre i hi.le, prod_take_eq _ _ hi.le])
    (by rw [hrunning, all_val I B hB, hPn]) (by rw [hPn]; exact hnz)).weaken fun invsRev h i hi ↦ ?_
  rw [dens_length I B hB] at h
  rw [h.2 i hi, getD_of_map_eq hB.dens i (by rw [length_den]; exact hi)]

/-- **The witness claim's nodes** (`reduce`'s): `c₀ = (t + s)(1 + t + s)⁻¹` and the claim's value, from the nodes
of `N_rest` and of `(1 + t + s)⁻¹`. -/
theorem witness_spec {α : Type} (I : Vals) (hI : LeafOK data I) (conicInv nRest : Nat)
    (hcon : V data conicInv = (1 + I.t + I.s)⁻¹) (hNR : V data nRest = Formula.nRest I)
    {k : Nat → Nat → Option α} {Q : α → Prop}
    (h : ∀ c0 wVal, V data c0 = (I.t + I.s) * (1 + I.t + I.s)⁻¹ → V data wVal = (claims I).witness.value →
      Holds (k c0 wVal) Q) :
    Holds (do
      let ts ← add nodeIndex leaves₀.tc leaves₀.sp
      let c0 ← mul nodeIndex ts conicInv
      let t2 ← mul nodeIndex leaves₀.tc leaves₀.tc
      let ot2 ← add nodeIndex leaves₀.one t2
      let tt2 ← add nodeIndex leaves₀.tc t2
      let q1 ← mul nodeIndex ot2 leaves₀.x
      let q2 ← mul nodeIndex t2 leaves₀.c
      let q3 ← add nodeIndex q1 q2
      let q4 ← mul nodeIndex tt2 leaves₀.sum
      let q5 ← add nodeIndex q3 q4
      let nc ← mul nodeIndex nRest conicInv
      let wVal ← mul nodeIndex nc q5
      k c0 wVal) Q := by
  stp (ADD _ _) => ts hts
  stp (MUL _ _) => c0 hc0
  stp (MUL _ _) => t2 ht2
  stp (ADD _ _) => ot2 hot2
  stp (ADD _ _) => tt2 htt2
  stp (MUL _ _) => q1 hq1
  stp (MUL _ _) => q2 hq2
  stp (ADD _ _) => q3 hq3
  stp (MUL _ _) => q4 hq4
  stp (ADD _ _) => q5 hq5
  stp (MUL _ _) => nc hnc
  stp (MUL _ _) => wVal hwVal
  refine h c0 wVal ?_ ?_
  · rw [hc0, hts, hcon]; simp only [leaves₀]; rw [hI.tc, hI.sp]
  · rw [hwVal, hnc, hNR, hcon, hq5, hq4, hq3, hq2, hq1, htt2, hot2, ht2, one_val]
    simp only [leaves₀]
    rw [hI.tc, hI.x, hI.c, hI.sm]
    rfl

/-- **The copy claim's sums** (`reduce`'s nodes): the gate `Σ + C + X·C`, `Z_rows(next)` from `τ` and the
`w_k(s)`, and the pinned values' sum `pinned`, from the nodes of the `w_k(s)` and of the pins' inverses. -/
theorem copySums_spec {α : Type} (I : Vals) (hI : LeafOK data I) (w : List Nat)
    (hW : ∀ k < 24, V data (w.getD k 0) = wk I k) (pinInv : Nat → Nat)
    (hpi : ∀ k < 11, V data (pinInv k) = (I.s + ofK (pinPoints.getD k 0))⁻¹)
    {k : Nat → Nat → Nat → Option α} {Q : α → Prop}
    (h : ∀ gate zr pinned, V data gate = I.sum + I.c + I.x * I.c → V data zr = zRowsNext I →
      V data pinned = Formula.pinned I → Holds (k gate zr pinned) Q) :
    Holds (do
      let g2 ← add nodeIndex leaves₀.sum leaves₀.c
      let g3 ← mul nodeIndex leaves₀.x leaves₀.c
      let gate ← add nodeIndex g2 g3
      let tau0 ← cnst nodeIndex (ofK (tauK.getD 0 0))
      let zr ← foldO (fun acc k ↦ do
          let tk ← cnst nodeIndex (ofK (tauK.getD k 0))
          let m ← mul nodeIndex tk (w.getD k 0)
          add nodeIndex acc m) tau0 (List.range 23)
      let pp ← foldO (fun acc k ↦ mul nodeIndex acc (pinInv k)) leaves₀.one (List.range 11)
      let p0 ← mul nodeIndex leaves₀.x pp
      let pinned ← foldO (pinStep leaves₀ pinInv) p0 (List.range 11)
      k gate zr pinned) Q := by
  stp (ADD _ _) => g2 hg2
  stp (MUL _ _) => g3 hg3
  stp (ADD _ _) => gate hgate
  stp (CNST _) => tau0 htau0
  stp (foldO_spec (data := data)
    (fun acc k ↦ acc + ofK ((rowsVanishing 23).getD k 0) * wk I k) (List.range 23)
    (fun acc k hk ↦ by
      stp (CNST _) => tk htk
      stp (MUL _ _) => m hm
      refine (ADD _ _).weaken fun r hr ↦ ?_
      rw [hr, hm, htk.1, hW k (by simp at hk; omega), tau_eq]) tau0) => zr hzr
  stp (foldO_spec (data := data) (fun acc k ↦ acc * (I.s + ofK (pinPoints.getD k 0))⁻¹) (List.range 11)
    (fun acc k hk ↦ (MUL _ _).weaken fun r hr ↦ by
      rw [hr, hpi k (by simpa using hk)]) leaves₀.one) => pp hpp
  stp (MUL _ _) => p0 hp0
  stp (foldO_spec (data := data) (pinStepF I) (List.range 11)
    (fun acc k hk ↦ pinStep_spec I hI _ hpi acc k (by simpa using hk)) p0) => pinned hpinned
  refine h gate zr pinned ?_ ?_ ?_
  · rw [hgate, hg3, hg2]; simp only [leaves₀]; rw [hI.sm, hI.c, hI.x]
  · rw [hzr, htau0.1, ← tau_eq]; rfl
  · rw [hpinned, hp0, hpp, one_val]
    simp only [leaves₀]
    rw [hI.x]
    rfl

/-- **The copy claim's `rest`** (`reduce`'s nodes): `X(s + ν_U)D_v + C(s + γ + ν_V)D_u + y₃(Z'(s)·pinned·D_v +
Z_rows(next)·gate)`, from the first stage's nodes and those of the copy claim's sums. -/
theorem rest_spec {α : Type} (I : Vals) (hI : LeafOK data I) (A : StageA) (hA : AOK data I A)
    (gate zr pinned : Nat) (hgate : V data gate = I.sum + I.c + I.x * I.c) (hZR : V data zr = zRowsNext I)
    (hPin : V data pinned = Formula.pinned I) {k : Nat → Option α} {Q : α → Prop}
    (h : ∀ rest, V data rest = Formula.rest I → Holds (k rest) Q) :
    Holds (do
      let ns ← add nodeIndex leaves₀.sp leaves₀.nu
      let xs ← mul nodeIndex leaves₀.x ns
      let a1 ← mul nodeIndex xs A.dv
      let sg ← add nodeIndex leaves₀.sp A.gamma
      let sgn ← add nodeIndex sg leaves₀.nv
      let ys ← mul nodeIndex leaves₀.c sgn
      let a2 ← mul nodeIndex ys A.du
      let a3 ← add nodeIndex a1 a2
      let y3 ← cnst nodeIndex y3E
      let zp ← mul nodeIndex (A.w.getD 23 0) pinned
      let zpd ← mul nodeIndex zp A.dv
      let zg ← mul nodeIndex zr gate
      let inner ← add nodeIndex zpd zg
      let yi ← mul nodeIndex y3 inner
      let rest ← add nodeIndex a3 yi
      k rest) Q := by
  stp (ADD _ _) => ns hns
  stp (MUL _ _) => xs hxs
  stp (MUL _ _) => a1 ha1
  stp (ADD _ _) => sg hsg
  stp (ADD _ _) => sgn hsgn
  stp (MUL _ _) => ys hys
  stp (MUL _ _) => a2 ha2
  stp (ADD _ _) => a3 ha3
  stp (CNST _) => y3n hy3n
  stp (MUL _ _) => zp hzp
  stp (MUL _ _) => zpd hzpd
  stp (MUL _ _) => zg hzg
  stp (ADD _ _) => inner hinner
  stp (MUL _ _) => yi hyi
  stp (ADD _ _) => rest hrest
  refine h rest ?_
  rw [hrest, hyi, hinner, hzg, hzpd, hzp, ha3, ha2, ha1, hys, hsgn, hsg, hxs, hns, hy3n.1, ← y3_eq, hPin, hZR,
    hgate, hA.du, hA.dv, hA.gamma, hA.w 23 (by norm_num)]
  simp only [leaves₀]
  rw [hI.sp, hI.x, hI.c, hI.nU, hI.nV]
  rfl

/-- **The witness claim's point**: the embedding of `c₀`, the coordinates `p` but the first, and `t`. -/
theorem witness_point_spec (I : Vals) (hI : LeafOK data I) {c0 : Nat} {p : List Nat}
    (hC0 : V data c0 = (I.t + I.s) * (1 + I.t + I.s)⁻¹) (hP : p.map (V data) = Formula.p I) :
    (embed leaves₀ ([c0] ++ p.drop 1 ++ [leaves₀.tc])).map (V data) = (claims I).witness.point := by
  have hone := one_val (data := data)
  have hzero := zero_val (data := data)
  have hl : ([V data c0] ++ (p.map (V data)).drop 1 ++ [V data leaves₀.tc]).length = 24 := by
    rw [hP]; simp [Formula.p]
  have e : (claims I).witness.point =
      embedPoint ([V data c0] ++ (p.map (V data)).drop 1 ++ [V data leaves₀.tc]) := by
    rw [hC0, hP]; simp only [leaves₀]; rw [hI.tc]; rfl
  rw [e]
  simp only [embedPoint, hl, embed, List.map_append, List.map_take, List.map_drop, List.map_cons,
    List.map_nil, hone, hzero]
  rfl

/-- **The point's coordinates and the normalizers** (`stageC`'s nodes): from the nodes of the `(1 + w_k(s))⁻¹`, the
coordinates `p_k = w_k(s)(1 + w_k(s))⁻¹`, `N_rest` and `N_all`. -/
theorem coords_spec {α : Type} (I : Vals) (A : StageA) (hA : AOK data I A) (inv : List Nat)
    (hIw : ∀ k < 23, V data (inv.getD k 0) = (1 + wk I k)⁻¹) {k : List Nat → Nat → Nat → Option α}
    {Q : α → Prop} (h : ∀ p nRest nAll, p.map (V data) = Formula.p I → V data nRest = Formula.nRest I →
      V data nAll = Formula.nAll I → Holds (k p nRest nAll) Q) :
    Holds (do
      let p ← mapO (fun k ↦ mul nodeIndex (A.w.getD k 0) (inv.getD k 0)) (List.range 23)
      let nRest ← foldO (fun acc k ↦ mul nodeIndex acc (inv.getD k 0)) (inv.getD 1 0) (List.range' 2 (23 - 2))
      let nAll ← mul nodeIndex nRest (inv.getD 0 0)
      k p nRest nAll) Q := by
  stp (mapO_spec (data := data) (fun k ↦ wk I k * (1 + wk I k)⁻¹) (List.range 23)
    (fun k hk ↦ (MUL _ _).weaken fun r hr ↦ by
      have hk' : k < 23 := by simpa using hk
      rw [hr, hA.w k (by omega), hIw k hk'])) => p hp
  stp (foldO_spec (data := data) (fun acc k ↦ acc * (1 + wk I k)⁻¹)
    (List.range' 2 (23 - 2)) (fun acc k hk ↦ (MUL _ _).weaken fun r hr ↦ by
      have hk' : k < 23 := by simp at hk; omega
      rw [hr, hIw k hk']) (inv.getD 1 0)) => nRest hnRest
  have hNR : V data nRest = Formula.nRest I := by
    rw [hnRest, hIw 1 (by norm_num), Formula.nRest,
      show List.range' 1 (23 - 1) = 1 :: List.range' 2 (23 - 2) from rfl, List.foldl_cons, one_mul]
  stp (MUL _ _) => nAll hnAll
  exact h p nRest nAll hp hNR (by rw [hnAll, hNR, hIw 0 (by norm_num)]; rfl)

/-- **The wiring claim's value** (`stageC`'s nodes): `N_all ((1 + r) ν_U + r ν_V)`, from the node of `N_all`. -/
theorem wiringValue_spec {α : Type} (I : Vals) (hI : LeafOK data I) (nAll : Nat)
    (hNA : V data nAll = Formula.nAll I) {k : Nat → Option α} {Q : α → Prop}
    (h : ∀ fVal, V data fVal = (claims I).wiring.value → Holds (k fVal) Q) :
    Holds (do
      let r1 ← add nodeIndex leaves₀.one leaves₀.r
      let f1 ← mul nodeIndex r1 leaves₀.nu
      let f2 ← mul nodeIndex leaves₀.r leaves₀.nv
      let f3 ← add nodeIndex f1 f2
      let fVal ← mul nodeIndex nAll f3
      k fVal) Q := by
  stp (ADD _ _) => r1 hr1
  stp (MUL _ _) => f1 hf1
  stp (MUL _ _) => f2 hf2
  stp (ADD _ _) => f3 hf3
  stp (MUL _ _) => fVal hfVal
  refine h fVal ?_
  rw [hfVal, hNA, hf3, hf1, hf2, hr1, one_val (data := data)]
  simp only [leaves₀]
  rw [hI.r, hI.nU, hI.nV]
  rfl

/-- **The copy claim's value** (`stageC`'s nodes): `scale · N_all · (1 + ζ)⁻¹ · s · rest · (ζ + d)⁻¹`, from the nodes
of `N_all`, `rest` and the two inverses. -/
theorem copyValue_spec {α : Type} (I : Vals) (hI : LeafOK data I) (nAll zetaInv copyInv rest : Nat)
    (hNA : V data nAll = Formula.nAll I) (hIz : V data zetaInv = (1 + zeta I)⁻¹)
    (hIc : V data copyInv = (zeta I + dd I)⁻¹) (hRest : V data rest = Formula.rest I) {k : Nat → Option α}
    {Q : α → Prop} (h : ∀ cVal, V data cVal = (claims I).copy.value → Holds (k cVal) Q) :
    Holds (do
      let sc ← cnst nodeIndex scaleE
      let v1 ← mul nodeIndex sc nAll
      let v2 ← mul nodeIndex v1 zetaInv
      let v3 ← mul nodeIndex v2 leaves₀.sp
      let v4 ← mul nodeIndex v3 rest
      let cVal ← mul nodeIndex v4 copyInv
      k cVal) Q := by
  stp (CNST _) => sc hsc
  stp (MUL _ _) => v1 hv1
  stp (MUL _ _) => v2 hv2
  stp (MUL _ _) => v3 hv3
  stp (MUL _ _) => v4 hv4
  stp (MUL _ _) => cVal hcVal
  refine h cVal ?_
  rw [hcVal, hv4, hv3, hv2, hv1, hsc.1, hNA, hIz, hRest, hIc]
  simp only [leaves₀]
  rw [hI.sp, show scaleE = limbCoordinates.2 by rw [limbCoordinates_eq]]
  rfl

/-- **The claims' nodes** (`stageC`): when the denominators do not vanish, the nodes it leaves hold the verifier's
claims. The inversion (`inverses_spec`), the coordinates (`coords_spec`), then each claim's value (`witness_spec`,
`wiringValue_spec`, `copySums_spec`, `rest_spec` and `copyValue_spec`), then the points. -/
theorem stageC_spec (I : Vals) (hI : LeafOK data I) (A : StageA) (hA : AOK data I A) (B : StageB)
    (hB : BOK data I B) (hnz : (den I).prod ≠ 0) (hall : isWord nodesL B.all = true) :
    Holds (stageC leaves₀ A B) fun o ↦
      o.wPt.map (V data) = (claims I).witness.point ∧ V data o.wVal = (claims I).witness.value ∧
      o.fPt.map (V data) = (claims I).wiring.point ∧ V data o.fVal = (claims I).wiring.value ∧
      o.cPt.map (V data) = (claims I).copy.point ∧ V data o.cVal = (claims I).copy.value := by
  unfold stageC
  -- the inverses
  stp (inverse_spec (data := data) _ hall) => running hrunning
  stp (inverses_spec I B hB hnz running hrunning) => invsRev hInv
  have hIw : ∀ k < 23, V data (invsRev.reverse.getD k 0) = (1 + wk I k)⁻¹ := fun k hk ↦ by
    rw [hInv k (by omega), den_w I k hk]
  have hpi : ∀ k < 11, V data (invsRev.reverse.getD (23 + 2 + k) 0) = (I.s + ofK (pinPoints.getD k 0))⁻¹ :=
    fun k hk ↦ by rw [hInv _ (by omega), show 23 + 2 + k = 25 + k by omega, den_pin I k hk]
  have hIz : V data (invsRev.reverse.getD 23 0) = (1 + zeta I)⁻¹ := by
    rw [hInv 23 (by norm_num), den_23]
  have hIc : V data (invsRev.reverse.getD (23 + 1) 0) = (zeta I + dd I)⁻¹ := by
    rw [hInv 24 (by norm_num), den_24]
  -- the coordinates, then the claims' values
  refine coords_spec I A hA _ hIw fun p nRest nAll hP hNR hNA ↦ ?_
  refine witness_spec I hI _ nRest (by rw [hInv _ (by norm_num), den_conic]) hNR fun c0 wVal hC0 hWV ↦ ?_
  refine wiringValue_spec I hI nAll hNA fun fVal hFV ↦ ?_
  refine copySums_spec I hI _ hA.w _ hpi fun gate zr pinned hgate hZR hPin ↦ ?_
  refine rest_spec I hI A hA gate zr pinned hgate hZR hPin fun rest hRest ↦ ?_
  refine copyValue_spec I hI nAll _ _ rest hNA hIz hIc hRest fun cVal hCV ↦ ?_
  -- the points
  stp (MUL _ _) => kappa hkappa
  stp (MUL _ _) => digit hdigit
  stp (CNST _) => e0 he0
  stp (CNST _) => e1 he1
  apply Holds.pure
  refine ⟨witness_point_spec I hI hC0 hP, hWV, ?_, hFV, ?_, hCV⟩
  · rw [List.map_append, hP, List.map_singleton]
    simp only [leaves₀]
    rw [hI.r]
    rfl
  · simp only [List.map_append, List.map_cons, List.map_nil, List.map_take, List.map_drop, hP, he0.1, he1.1,
      zero_val (data := data), hdigit, hkappa, hA.zeta, hA.dd, hIz, hIc]
    rw [show e0E = limbCoordinates.1.1 by rw [limbCoordinates_eq],
      show e1E = limbCoordinates.1.2 by rw [limbCoordinates_eq]]
    rfl

/-- **What the graph's claim nodes hold.** The nodes `reduceIds` leaves (the graph's, `reduceIds_eq`) hold the
verifier's claims at the leaves' values, when `checkVal` does not vanish. -/
theorem reduceIds_spec (I : Vals) (hI : LeafOK data I) (hnz : checkVal I ≠ 0) :
    Holds reduceIds fun o ↦
      o.wPt.map (V data) = (claims I).witness.point ∧ V data o.wVal = (claims I).witness.value ∧
      o.fPt.map (V data) = (claims I).wiring.point ∧ V data o.fVal = (claims I).wiring.value ∧
      o.cPt.map (V data) = (claims I).copy.point ∧ V data o.cVal = (claims I).copy.value := by
  intro o ho
  simp only [reduceIds, Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
  obtain ⟨A, hA, B, hB, hC⟩ := ho
  have hAok := stageA_spec (data := data) I hI A hA
  have hBok := stageB_spec (data := data) I hI A hAok B hB
  have hall : isWord nodesL B.all = true := by
    have e := all_isWord
    rw [hA, Option.bind_some, hB, Option.bind_some] at e
    exact Option.some.inj e
  have hprod : (den I).prod ≠ 0 := fun h ↦ hnz (by rw [checkVal, foldl_mul_eq_prod, h, zero_mul, zero_mul])
  exact stageC_spec I hI A hAok B hBok hprod hall o hC

/-- info: 'Membership.Contract.Formula.claimsAt_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.Formula.claimsAt_eq

/-- info: 'Membership.Contract.checkId_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.checkId_spec

/-- info: 'Membership.Contract.reduceIds_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.reduceIds_spec

end Membership.Contract

end
