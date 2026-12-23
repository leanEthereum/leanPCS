-- Ported from formal/legacy/Evm5/Evm5/{Formula,Reduce}.lean (this repository; MIT OR Apache-2.0, see AGENTS.md),
-- restated against `Spec.Membership.claimsAt`.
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

open Spec Spec.Membership LeanVM.Parameters Program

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

local notation "MUL" => mul_spec (data := data)
local notation "ADD" => add_spec (data := data)
local notation "CNST" => cnst_spec (data := data)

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
macro "stp " h:term:max " => " x:ident hx:ident : tactic =>
  `(tactic| ((try dsimp only); apply Holds.bind; refine Holds.weaken $h fun $x $hx => ?_))

theorem one_val : V data leaves₀.one = 1 := V_const (c := 1) (by decide +kernel)

theorem zero_val : V data leaves₀.zero = 0 := V_const (c := 0) (by decide +kernel)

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

theorem length_pinPoints : pinPoints.length = 11 := by rw [pinPoints_eq]; rfl

theorem pinPoints_map (I : Vals) : pinPoints.map (fun p ↦ I.s + ofK p) =
    (List.range 11).map (fun k ↦ I.s + ofK (pinPoints.getD k 0)) := by
  apply List.ext_getElem (by simp [length_pinPoints])
  intro k h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < pinPoints.length by simpa using h1)]

theorem length_den (I : Vals) : (den I).length = 37 := by simp [den, length_pinPoints]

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

/-- **What the graph requires nonzero** is `checkVal`. -/
theorem checkId_spec (I : Vals) (hI : LeafOK data I) : Holds checkId fun c ↦ V data c = checkVal I := by
  unfold checkId
  stp (stageA_spec (data := data) I hI) => A hA
  stp (stageB_spec (data := data) I hI A hA) => B hB
  exact Holds.pure (by rw [hB.check, all_val I B hB, checkVal, foldl_mul_eq_prod])

end Membership.Contract

end
