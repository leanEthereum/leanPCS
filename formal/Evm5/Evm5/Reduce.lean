-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- `formal/Implementation/Reduce.lean` for v5c's reduction.
import Evm5.Constants
import Implementation.Reduce

/-!
# v5c's graph's nodes hold the Statement's formulas

`reduceIds_spec`: the program of `Program.lean`, which `reduceIds_eq` checks against v5c's graph, leaves nodes whose
elements (in `E`, with its Rust limbs) are the Statement's claims (`Formula.claims`, which is `claimsAt5`'s `some`
branch, `Formula.claimsAt5_eq`), given leaves that hold the leaves' values (`LeafOK`), when the inverted
denominators do not vanish; and `checkId_spec`: the node the contract requires nonzero is the product of those
denominators times `s Z'(s)` (`Formula.degenerate_iff`: zero exactly on `degenerate5`).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace Evm5

open LeanVM.Parameters PcsQuotient PcsQuotient.Domain PcsQuotient5 Implementation Evm5.Program Evm5.Emitted

variable {e : Env}

local notation "V" => val limbsEquiv e
local notation "EL" => elem limbsEquiv
local notation "hF" => isF192_primitives
local notation "MUL" => mul_spec (e := e) isF192_primitives
local notation "ADD" => add_spec (e := e) isF192_primitives
local notation "CNST" => cnst_spec (e := e) isF192_primitives

/-- **The leaves hold `I`**: the statement's eight words, the challenges, the five values. -/
structure LeafOK (e : Env) (I : Formula.Vals) : Prop where
  s : ∀ k < 8, val limbsEquiv e (leaves₀.s.getD k 0) = ofK (I.stmt.words.getD k 0)
  α : val limbsEquiv e 15 = I.α
  sp : val limbsEquiv e 20 = I.s
  x : val limbsEquiv e 21 = I.vals 0
  c : val limbsEquiv e 22 = I.vals 1
  sm : val limbsEquiv e 23 = I.vals 2
  nU : val limbsEquiv e 24 = I.nU
  nV : val limbsEquiv e 25 = I.nV
  tc : val limbsEquiv e 27 = I.t
  r : val limbsEquiv e 29 = I.r

theorem wAt_eq (I : Formula.Vals) (k : ℕ) (hk : k < 24) : Formula.wAt I k = sq^[k] I.s :=
  (wfold_spec I.s 23).2 k (by omega)

/-! ## The stages -/

variable (e) in
/-- What the first stage leaves (`stageA`). -/
structure AOK (I : Formula.Vals) (A : StageA) : Prop where
  w : ∀ k < 24, val limbsEquiv e (A.w.getD k 0) = Formula.wAt I k
  zeta : val limbsEquiv e A.zeta = Formula.zeta I
  gamma : val limbsEquiv e A.gamma = Formula.gamma
  du : val limbsEquiv e A.du = (I.α + I.s) * (I.α + I.nU)
  dv : val limbsEquiv e A.dv = (I.α + I.s + Formula.gamma) * (I.α + I.nV)
  dd : val limbsEquiv e A.dd = Formula.dd I

variable (e) in
/-- What the second stage leaves (`stageB`): the denominators, their prefix products, the value checked. -/
structure BOK (I : Formula.Vals) (B : StageB) : Prop where
  dens : B.dens.map (val limbsEquiv e) = Formula.den I
  pre : ∀ i ≤ B.dens.length, val limbsEquiv e (B.pre.getD i 0) =
    ((B.dens.take i).map (val limbsEquiv e)).prod
  all : B.all = B.pre.getD B.dens.length 0
  check : val limbsEquiv e B.check = val limbsEquiv e B.all * I.s * Formula.z I

/-- A step of a program: bind, with the spec of its first operation. -/
macro "stp5 " h:term:max " => " x:ident hx:ident : tactic =>
  `(tactic| ((try dsimp only); apply Spec.bind; refine Spec.weaken $h fun $x $hx => ?_))

theorem one_val : V leaves₀.one = 1 := by
  show V 1 = 1
  rw [val_const hF (k := 1) (c := 1) (by decide +kernel), elem_one hF]

theorem zero_val : V leaves₀.zero = 0 := by
  show V 2 = 0
  rw [val_const hF (k := 2) (c := 0) (by decide +kernel), elem_zero hF]

theorem stageA_spec (I : Formula.Vals) (hI : LeafOK e I) : Spec (stageA leaves₀) (AOK e I) := by
  unfold stageA
  have ht : V leaves₀.sp = I.s := hI.sp
  have hα : V leaves₀.alpha = I.α := hI.α
  have hnu : V leaves₀.nu = I.nU := hI.nU
  have hnv : V leaves₀.nv = I.nV := hI.nV
  stp5 (wChain_spec (e := e) hF 20 23) => w hw
  obtain ⟨-, hwv⟩ := hw
  have hW : ∀ k < 24, V (w.getD k 0) = Formula.wAt I k := fun k hk => by
    rw [hwv k hk, wAt_eq I k hk]
    show sq^[k] (V 20) = _
    rw [hI.sp]
  stp5 (MUL _ _) => zeta hzeta
  stp5 (CNST _) => gamma hgamma
  stp5 (ADD _ _) => as has
  stp5 (ADD _ _) => anu hanu
  stp5 (MUL _ _) => du hdu
  stp5 (ADD _ _) => asg hasg
  stp5 (ADD _ _) => anv hanv
  stp5 (MUL _ _) => dv hdv
  stp5 (MUL _ _) => dd hdd
  apply Spec.pure
  have hG : V gamma = Formula.gamma := by rw [hgamma, elem_gamma]; rfl
  have hDu : V du = (I.α + I.s) * (I.α + I.nU) := by rw [hdu, has, hanu, hα, ht, hnu]
  have hDv : V dv = (I.α + I.s + Formula.gamma) * (I.α + I.nV) := by
    rw [hdv, hasg, has, hanv, hα, ht, hnv, hG]
  refine ⟨hW, ?_, hG, hDu, hDv, ?_⟩
  · rw [hzeta, hW 23 (by norm_num), ht]; rfl
  · rw [hdd, hDu, hDv]; rfl

theorem pinPoints_map (I : Formula.Vals) : pinPoints5.map (fun p ↦ I.s + ofK p) =
    (List.range 11).map (fun k => I.s + ofK (pinPoints5.getD k 0)) := by
  apply List.ext_getElem (by simp [pinPoints5_length])
  intro k h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < pinPoints5.length by simpa using h1)]

theorem den0_length (I : Formula.Vals) : (Formula.den0 I).length = 36 := by
  simp [Formula.den0, pinPoints5_length]

theorem den_length (I : Formula.Vals) : (Formula.den I).length = 37 := by
  simp [Formula.den, den0_length]

theorem den_getD_lt (I : Formula.Vals) (k : ℕ) (hk : k < 36) : (Formula.den I).getD k 0 = (Formula.den0 I).getD k 0 := by
  unfold Formula.den
  rw [List.getD_append _ _ _ _ (by rw [den0_length]; exact hk)]

theorem stageB_spec (I : Formula.Vals) (hI : LeafOK e I) (A : StageA) (hA : AOK e I A) :
    Spec (stageB leaves₀ A) (BOK e I) := by
  have hone := one_val (e := e)
  have ht : V leaves₀.sp = I.s := hI.sp
  unfold stageB
  stp5 (mapO_spec (e := e) hF (fun k => 1 + Formula.wAt I k) (List.range 23)
    (fun k hk => (ADD _ _).weaken fun r hr => by rw [hr, hone, hA.w k (by simp at hk; omega)])) => ws hws
  stp5 (ADD _ _) => oz hoz
  stp5 (ADD _ _) => zp hzp
  stp5 (mapO_spec (e := e) hF (fun k => I.s + ofK (pinPoints5.getD k 0)) (List.range 11)
    (fun k hk => by
      stp5 (CNST _) => p hp
      exact (ADD _ _).weaken fun r hr => by rw [hr, hp, ht, elem_pinPoint])) => ps hps
  stp5 (ADD _ _) => ot hot
  stp5 (ADD _ _) => ots hots
  have htc : V leaves₀.tc = I.t := hI.tc
  stp5 (prefixes_spec (e := e) hF (ws ++ [oz, zp] ++ ps ++ [ots]) leaves₀.one) => pre hpre
  obtain ⟨-, hprev⟩ := hpre
  stp5 (MUL _ _) => as has
  stp5 (MUL _ _) => check hcheck
  apply Spec.pure
  refine ⟨?_, fun i hi => by rw [hprev i hi, hone, one_mul], rfl, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil, hws, hps, hoz, hzp, hone, hA.zeta, hA.dd,
      Formula.den, Formula.den0, pinPoints_map, hots, hot, ht, htc]
  · rw [hcheck, has, ht, hA.w 23 (by norm_num)]
    rfl

theorem dens_length (I : Formula.Vals) (B : StageB) (hB : BOK e I B) : B.dens.length = 37 := by
  have := congrArg List.length hB.dens
  simp only [List.length_map, den_length] at this
  exact this

theorem all_val (I : Formula.Vals) (B : StageB) (hB : BOK e I B) : V B.all = (Formula.den I).prod := by
  rw [hB.all, hB.pre _ le_rfl, List.take_length, hB.dens]

/-- **What the graph requires nonzero** is the product of the inverted denominators times `s Z'(s)`. -/
theorem checkId_spec (I : Formula.Vals) (hI : LeafOK e I) :
    Spec checkId fun c => V c = (Formula.den I).prod * I.s * Formula.z I := by
  unfold checkId
  rw [chain_eq]
  apply Spec.bind
  apply Spec.some
  stp5 (stageA_spec (e := e) I hI) => A hA
  stp5 (stageB_spec (e := e) I hI A hA) => B hB
  exact Spec.pure (by rw [hB.check, all_val I B hB])

theorem getD_of_map_eq {l : List Nat} {g : List E} (h : l.map V = g) (i : Nat) (hi : i < g.length) :
    V (l.getD i 0) = g.getD i 0 := by
  have hl : l.length = g.length := by simpa using congrArg List.length h
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem (show i < l.length by omega),
    List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact this

theorem prod_take_eq (l : List Nat) (i : Nat) (hi : i ≤ l.length) :
    ((l.take i).map V).prod = ((List.range i).map fun j => V (l.getD j 0)).prod := by
  have e : (l.take i).map V = (List.range i).map fun j => V (l.getD j 0) := by
    apply List.ext_getElem (by simp; omega)
    intro j h1 h2
    simp only [List.length_map, List.length_take, List.length_range] at h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < l.length by omega)]
  rw [e]

/-! ## The denominators, one by one -/

theorem den_w (I : Formula.Vals) (k : ℕ) (hk : k < 23) : (Formula.den I).getD k 0 = 1 + Formula.wAt I k := by
  rw [den_getD_lt I k (by omega)]
  unfold Formula.den0
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, hk]

theorem den_23 (I : Formula.Vals) : (Formula.den I).getD 23 0 = 1 + Formula.zeta I := by
  rw [den_getD_lt I 23 (by omega)]
  unfold Formula.den0
  rw [List.getD_append _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem den_24 (I : Formula.Vals) : (Formula.den I).getD 24 0 = Formula.zeta I + Formula.dd I := by
  rw [den_getD_lt I 24 (by omega)]
  unfold Formula.den0
  rw [List.getD_append _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem den_pin (I : Formula.Vals) (k : ℕ) (hk : k < 11) :
    (Formula.den I).getD (25 + k) 0 = I.s + ofK (pinPoints5.getD k 0) := by
  rw [den_getD_lt I _ (by omega)]
  unfold Formula.den0
  rw [List.getD_append_right _ _ _ _ (by simp), pinPoints_map]
  simp [List.getD_eq_getElem?_getD, hk]

theorem den_conic (I : Formula.Vals) : (Formula.den I).getD 36 0 = 1 + I.t + I.s := by
  unfold Formula.den
  rw [List.getD_append_right _ _ _ _ (by rw [den0_length])]
  simp [den0_length]

/-! ## `reduce`'s formulas, at `h = 23` -/

/-- The pins' fold's step (`pinnedAt5`'s). -/
def pinStepF (I : Formula.Vals) (acc : E) (k : ℕ) : E :=
  if k < publicWords then
    acc + ofK (I.stmt.words.getD k 0) * ofK (pinWeights5.getD k 0) * (I.s + ofK (pinPoints5.getD k 0))⁻¹
  else if anchorValues [] k = 0 then acc
  else acc + ofK (pinWeights5.getD k 0 * anchorValues [] k) * (I.s + ofK (pinPoints5.getD k 0))⁻¹

theorem pinnedAt5_eq (I : Formula.Vals) (x : E) : pinnedAt5 I.stmt I.s x =
    (List.range 11).foldl (pinStepF I)
      (x * (List.range 11).foldl (fun acc k ↦ acc * (I.s + ofK (pinPoints5.getD k 0))⁻¹) 1) := rfl

/-- The pins' fold step on the graph is the Statement's. -/
theorem pinStep_spec (I : Formula.Vals) (hI : LeafOK e I) (pinInv : Nat → Nat)
    (hpi : ∀ k < 11, V (pinInv k) = (I.s + ofK (pinPoints5.getD k 0))⁻¹) (acc k : Nat) (hk : k < 11) :
    Spec (pinStep leaves₀ pinInv acc k) fun r => V r = pinStepF I (V acc) k := by
  unfold pinStep pinStepF
  by_cases h8 : k < 8
  · rw [if_pos h8, if_pos (show k < publicWords by simp [publicWords]; omega)]
    stp5 (CNST _) => lam hlam
    stp5 (MUL _ _) => weight hweight
    stp5 (MUL _ _) => term hterm
    refine (ADD _ _).weaken fun r hr => ?_
    rw [hr, hterm, hweight, hlam, hI.s k h8, elem_pinWeight k hk, hpi k hk]
  · rcases (by omega : k = 8 ∨ k = 9 ∨ k = 10) with rfl | rfl | rfl
    · have hv : anchorValues [] 8 = 0 := rfl
      rw [if_neg (show ¬ (8 : ℕ) < 8 by decide), if_pos rfl, if_neg (show ¬ (8 : ℕ) < publicWords by decide), hv,
        if_pos rfl]
      exact Spec.some rfl
    · have hv : anchorValues [] 9 = 1 := rfl
      have hc := elem_pinConst 9 (by omega)
      rw [if_pos rfl] at hc
      rw [if_neg (show ¬ (9 : ℕ) < 8 by decide), if_neg (show ¬ (9 : ℕ) = 8 by decide),
        if_neg (show ¬ (9 : ℕ) < publicWords by decide), hv, if_neg one_ne_zero, if_pos rfl]
      stp5 (CNST _) => weight hweight
      stp5 (MUL _ _) => term hterm
      refine (ADD _ _).weaken fun r hr => ?_
      rw [hr, hterm, hweight, hc, hpi 9 hk, hv]
    · have hv : anchorValues [] 10 = three := rfl
      have h3 : three ≠ 0 := by decide
      have hc := elem_pinConst 10 (by omega)
      rw [if_neg (show ¬ (10 : ℕ) = 9 by decide)] at hc
      rw [if_neg (show ¬ (10 : ℕ) < 8 by decide), if_neg (show ¬ (10 : ℕ) = 8 by decide),
        if_neg (show ¬ (10 : ℕ) < publicWords by decide), hv, if_neg h3,
        if_neg (show ¬ (10 : ℕ) = 9 by decide)]
      stp5 (CNST _) => weight hweight
      stp5 (MUL _ _) => term hterm
      refine (ADD _ _).weaken fun r hr => ?_
      rw [hr, hterm, hweight, hc, hpi 10 hk, hv]

/-- `claims` with `h = 23` and `m = 24` written out. -/
theorem claims_eq (I : Formula.Vals) : Formula.claims I =
    { witness := ⟨MaskHA.embedPoint ([conicC05 I.t I.s] ++ ((coords5 I.s 23).drop 1).take 22 ++ [I.t]),
        normRest5 I.s 23 * wRead5 (conicC05 I.t I.s) I.t I.s (expand5 I.vals)⟩
      wiring := ⟨coords5 I.s 23 ++ [I.r], normAll5 I.s 23 * ((1 + I.r) * I.nU + I.r * I.nV)⟩
      copy := ⟨MaskKer.point 24 (coords5 I.s 23) limbCoordinates.1.1 limbCoordinates.1.2
          (Formula.zeta I * (1 + Formula.zeta I)⁻¹) (Formula.dd I * (Formula.zeta I + Formula.dd I)⁻¹),
        limbCoordinates.2 * normAll5 I.s 23 * (1 + Formula.zeta I)⁻¹ * I.s *
          restAt5 PcsQuotient5.y3 I.α I.s Formula.gamma I.nU I.nV (Formula.z I * pinnedAt5 I.stmt I.s (I.vals 0))
            (rowsNextAt5 I.s 23) I.vals * (Formula.zeta I + Formula.dd I)⁻¹⟩ } := rfl

set_option maxRecDepth 10000 in
/-- **The conic's reading**: with `1 + t + s ≠ 0` and `c₀ = (t + s)/(1 + t + s)`, the witness claim reads `W`
through `(X, C, S)` as `[(1 + t²) X + t² C + (t + t²) S]/(1 + t + s)` (`docs/night/mgas.md`, §2). -/
theorem wRead5_conic (t s : E) (vals : Fin 3 → E) (hne : 1 + t + s ≠ 0) :
    wRead5 (conicC05 t s) t s (expand5 vals) =
      (1 + t + s)⁻¹ * ((1 + t * t) * vals 0 + t * t * vals 1 + (t + t * t) * vals 2) := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hu : (1 + t + s) * (1 + t + s)⁻¹ = 1 := mul_inv_cancel₀ hne
  set u := (1 + t + s)⁻¹ with hudef
  have h1 : 1 + (t + s) * u = u := by
    linear_combination (-1 : E) * hu + ((t + s) * u) * h2
  simp only [wRead5, rankOne5, partials5, expand5, conicC05, ← hudef, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, h1]
  linear_combination (u * (t * vals 0 + s * (1 + t) * (vals 0 + vals 2) + t * s * vals 1)) * h2

/-- **The claims' nodes** (`stageC`): when the denominators do not vanish, the nodes it leaves hold the
Statement's claims. -/
theorem stageC_spec (I : Formula.Vals) (hI : LeafOK e I) (A : StageA) (hA : AOK e I A) (B : StageB)
    (hB : BOK e I B) (hnz : (Formula.den I).prod ≠ 0) :
    Spec (stageC leaves₀ A B) fun o =>
      o.wPt.map V = (Formula.claims I).witness.point ∧ V o.wVal = (Formula.claims I).witness.value ∧
      o.fPt.map V = (Formula.claims I).wiring.point ∧ V o.fVal = (Formula.claims I).wiring.value ∧
      o.cPt.map V = (Formula.claims I).copy.point ∧ V o.cVal = (Formula.claims I).copy.value := by
  have hone := one_val (e := e)
  have hzero := zero_val (e := e)
  have hW := hA.w
  have hdlen := dens_length I B hB
  have hall := all_val I B hB
  have ht : V leaves₀.sp = I.s := hI.sp
  have hx : V (leaves₀.v.getD 0 0) = I.vals 0 := hI.x
  have hc : V (leaves₀.v.getD 1 0) = I.vals 1 := hI.c
  have hsm : V (leaves₀.v.getD 2 0) = I.vals 2 := hI.sm
  have hnu : V leaves₀.nu = I.nU := hI.nU
  have hnv : V leaves₀.nv = I.nV := hI.nV
  have htc : V leaves₀.tc = I.t := hI.tc
  have hr : V leaves₀.r = I.r := hI.r
  rw [claims_eq]
  unfold stageC
  -- the inverses
  stp5 (inverse_spec (e := e) hF (frobOK hF) _) => running hrunning
  set P : Nat → E := fun i => ((List.range i).map fun j => V (B.dens.getD j 0)).prod with hPdef
  have hPs : ∀ i, P (i + 1) = P i * V (B.dens.getD i 0) := fun i => by
    simp [hPdef, List.range_succ]
  have hPn : P B.dens.length = (Formula.den I).prod := by
    rw [hPdef]; dsimp only
    rw [← prod_take_eq _ _ le_rfl, List.take_length, hB.dens]
  stp5 (backInv_spec (e := e) hF (fun i => B.pre.getD i 0)
    (fun i => B.dens.getD i 0) P hPs _ running
    (fun i hi => by rw [hB.pre i hi.le, prod_take_eq _ _ hi.le])
    (by rw [hrunning, hall, hPn]) (by rw [hPn]; exact hnz)) => invsRev hinvs
  obtain ⟨-, hinvs⟩ := hinvs
  rw [hdlen] at hinvs
  have hInv : ∀ i < 37, V (invsRev.reverse.getD i 0) = ((Formula.den I).getD i 0)⁻¹ := fun i hi => by
    rw [hinvs i hi, getD_of_map_eq hB.dens i (by rw [den_length]; exact hi)]
  have hIw : ∀ k < 23, V (invsRev.reverse.getD k 0) = (1 + Formula.wAt I k)⁻¹ := fun k hk => by
    rw [hInv k (by omega), den_w I k hk]
  have hIz : V (invsRev.reverse.getD 23 0) = (1 + Formula.zeta I)⁻¹ := by
    rw [hInv 23 (by norm_num), den_23]
  have hIc : V (invsRev.reverse.getD (23 + 1) 0) = (Formula.zeta I + Formula.dd I)⁻¹ := by
    rw [hInv 24 (by norm_num), den_24]
  have hpi : ∀ k < 11, V (invsRev.reverse.getD (23 + 2 + k) 0) = (I.s + ofK (pinPoints5.getD k 0))⁻¹ :=
    fun k hk => by rw [hInv _ (by omega), show 23 + 2 + k = 25 + k by omega, den_pin I k hk]
  have hne : 1 + I.t + I.s ≠ 0 := fun h0 =>
    hnz (List.prod_eq_zero (by simp [Formula.den, h0]))
  have hIcon : V (invsRev.reverse.getD (23 + 2 + 11) 0) = (1 + I.t + I.s)⁻¹ := by
    rw [hInv _ (by norm_num), den_conic]
  -- the coordinates
  stp5 (mapO_spec (e := e) hF (fun k => Formula.wAt I k * (1 + Formula.wAt I k)⁻¹) (List.range 23)
    (fun k hk => (MUL _ _).weaken fun r hr => by
      have hk' : k < 23 := by simpa using hk
      rw [hr, hW k (by omega), hIw k hk'])) => p hp
  have hP : p.map V = coords5 I.s 23 := by rw [hp]; rfl
  stp5 (foldO_spec (e := e) hF (fun acc k => acc * (1 + Formula.wAt I k)⁻¹)
    (List.range' 2 (23 - 2)) (fun acc k hk => (MUL _ _).weaken fun r hr => by
      have hk' : k < 23 := by simp at hk; omega
      rw [hr, hIw k hk']) (invsRev.reverse.getD 1 0)) => nRest hnRest
  have hNR : V nRest = normRest5 I.s 23 := by rw [hnRest, hIw 1 (by norm_num)]; rfl
  stp5 (MUL _ _) => nAll hnAll
  have hNA : V nAll = normAll5 I.s 23 := by rw [hnAll, hNR, hIw 0 (by norm_num)]; rfl
  -- the witness claim
  stp5 (ADD _ _) => ts hts
  stp5 (MUL _ _) => c0 hc0
  stp5 (MUL _ _) => t2 ht2
  stp5 (ADD _ _) => ot2 hot2
  stp5 (ADD _ _) => tt2 htt2
  stp5 (MUL _ _) => q1 hq1
  stp5 (MUL _ _) => q2 hq2
  stp5 (ADD _ _) => q3 hq3
  stp5 (MUL _ _) => q4 hq4
  stp5 (ADD _ _) => q5 hq5
  stp5 (MUL _ _) => nc hnc
  stp5 (MUL _ _) => wVal hwVal
  have hC0 : V c0 = conicC05 I.t I.s := by
    rw [hc0, hts, hIcon, htc, ht]
    rfl
  have hWV : V wVal = normRest5 I.s 23 * wRead5 (conicC05 I.t I.s) I.t I.s (expand5 I.vals) := by
    rw [hwVal, hnc, hNR, hIcon, hq5, hq4, hq3, hq2, hq1, htt2, hot2, ht2, hone, htc, hx, hc, hsm]
    rw [wRead5_conic _ _ _ hne]
    ring
  -- the wiring claim
  stp5 (ADD _ _) => r1 hr1
  stp5 (MUL _ _) => f1 hf1
  stp5 (MUL _ _) => f2 hf2
  stp5 (ADD _ _) => f3 hf3
  stp5 (MUL _ _) => fVal hfVal
  have hFV : V fVal = normAll5 I.s 23 * ((1 + I.r) * I.nU + I.r * I.nV) := by
    rw [hfVal, hNA, hf3, hf1, hf2, hr1, hone, hr, hnu, hnv]
  -- the copy claim
  stp5 (ADD _ _) => g2 hg2
  stp5 (MUL _ _) => g3 hg3
  stp5 (ADD _ _) => gate hgate
  stp5 (CNST _) => tau0 htau0
  stp5 (foldO_spec (e := e) hF
    (fun acc k => acc + ofK ((rowsVanishing5 23).getD k 0) * Formula.wAt I k) (List.range 23)
    (fun acc k hk => by
      stp5 (CNST _) => tk htk
      stp5 (MUL _ _) => m hm
      refine (ADD _ _).weaken fun r hr => ?_
      rw [hr, hm, htk, hW k (by simp at hk; omega), elem_tau]) tau0) => zr hzr
  have hZR : V zr = rowsNextAt5 I.s 23 := by rw [hzr, htau0, elem_tau]; rfl
  stp5 (foldO_spec (e := e) hF (fun acc k => acc * (I.s + ofK (pinPoints5.getD k 0))⁻¹) (List.range 11)
    (fun acc k hk => (MUL _ _).weaken fun r hr => by
      rw [hr, hpi k (by simpa using hk)]) leaves₀.one) => pp hpp
  stp5 (MUL _ _) => p0 hp0
  stp5 (foldO_spec (e := e) hF (pinStepF I) (List.range 11)
    (fun acc k hk => pinStep_spec I hI _ hpi acc k (by simpa using hk)) p0) => pinned hpinned
  have hPin : V pinned = pinnedAt5 I.stmt I.s (I.vals 0) := by
    rw [hpinned, hp0, hpp, hone, hx, pinnedAt5_eq]
  stp5 (ADD _ _) => ns hns
  stp5 (MUL _ _) => xs hxs
  stp5 (MUL _ _) => a1 ha1
  stp5 (ADD _ _) => sg hsg
  stp5 (ADD _ _) => sgn hsgn
  stp5 (MUL _ _) => ys hys
  stp5 (MUL _ _) => a2 ha2
  stp5 (ADD _ _) => a3 ha3
  stp5 (CNST _) => y3n hy3n
  stp5 (MUL _ _) => zp hzp
  stp5 (MUL _ _) => zpd hzpd
  stp5 (MUL _ _) => zg hzg
  stp5 (ADD _ _) => inner hinner
  stp5 (MUL _ _) => yi hyi
  stp5 (ADD _ _) => rest hrest
  have hRest : V rest = restAt5 PcsQuotient5.y3 I.α I.s Formula.gamma I.nU I.nV (Formula.z I * pinnedAt5 I.stmt I.s (I.vals 0))
      (rowsNextAt5 I.s 23) I.vals := by
    rw [hrest, hyi, hinner, hzg, hzpd, hzp, ha3, ha2, ha1, hys, hsgn, hsg, hxs, hns, hy3n, elem_y3, hPin, hZR,
      hgate, hg3, hg2, hA.du, hA.dv, hA.gamma, hW 23 (by norm_num), ht, hx, hc, hsm, hnu, hnv]
    simp only [restAt5]
    rfl
  stp5 (CNST _) => sc hsc
  stp5 (MUL _ _) => v1 hv1
  stp5 (MUL _ _) => v2 hv2
  stp5 (MUL _ _) => v3 hv3
  stp5 (MUL _ _) => v4 hv4
  stp5 (MUL _ _) => cVal hcVal
  stp5 (MUL _ _) => kappa hkappa
  stp5 (MUL _ _) => digit hdigit
  stp5 (CNST _) => e0 he0
  stp5 (CNST _) => e1 he1
  apply Spec.pure
  have hCV : V cVal = limbCoordinates.2 * normAll5 I.s 23 * (1 + Formula.zeta I)⁻¹ * I.s *
      restAt5 PcsQuotient5.y3 I.α I.s Formula.gamma I.nU I.nV (Formula.z I * pinnedAt5 I.stmt I.s (I.vals 0))
        (rowsNextAt5 I.s 23) I.vals * (Formula.zeta I + Formula.dd I)⁻¹ := by
    rw [hcVal, hv4, hv3, hv2, hv1, hsc, elem_scale5, hNA, hIz, ht, hRest, hIc]
  refine ⟨?_, hWV, ?_, hFV, ?_, hCV⟩
  · have hl : ([conicC05 I.t I.s] ++ ((coords5 I.s 23).drop 1).take 22 ++ [I.t]).length = 24 := by
      simp [coords5]
    simp only [embed, List.map_append, List.map_cons, List.map_nil, List.map_take, List.map_drop, hP, hC0, htc,
      hone, hzero, MaskHA.embedPoint, hl]
    rfl
  · rw [List.map_append, hP, List.map_singleton, hr]
  · simp only [List.map_append, List.map_cons, List.map_nil, List.map_take, List.map_drop, hP, he0, he1,
      elem_e0, elem_e1, hzero, hdigit, hkappa, hA.zeta, hA.dd, hIz, hIc, MaskKer.point]
    rfl

/-- **What the graph's claim nodes hold.** The nodes `reduceIds` leaves (the graph's, `reduceIds_eq`) hold the
Statement's claims at the leaves' values, when the inverted denominators do not vanish. -/
theorem reduceIds_spec (I : Formula.Vals) (hI : LeafOK e I) (hnz : (Formula.den I).prod ≠ 0) :
    Spec reduceIds fun o =>
      o.wPt.map V = (Formula.claims I).witness.point ∧ V o.wVal = (Formula.claims I).witness.value ∧
      o.fPt.map V = (Formula.claims I).wiring.point ∧ V o.fVal = (Formula.claims I).wiring.value ∧
      o.cPt.map V = (Formula.claims I).copy.point ∧ V o.cVal = (Formula.claims I).copy.value := by
  unfold reduceIds
  rw [chain_eq]
  apply Spec.bind
  apply Spec.some
  stp5 (stageA_spec (e := e) I hI) => A hA
  stp5 (stageB_spec (e := e) I hI A hA) => B hB
  exact stageC_spec I hI A hA B hB hnz

end Evm5
