-- New here: the revealed values of the witness's columns against those of no cell, by the padding rows.
module

public import Membership.Zk.Compose.EndClose.Hops
public import Membership.Zk.Compose.Link.Reveal
public import Membership.Completeness.Tables
public import Membership.Completeness.Cells.Outputs

/-!
# The padding rows hide the witness's columns

`gameLate witnessCells` and `gameLate (fun _ ↦ #[])` differ only in the columns whose revealed values they send. The
padding words are drawn just before (`padD`), uniform on the lists of `paddingCount` words, which are the lists of
`paddingOf x c e` (`padList`, a bijection from three tables of the padding rows' words). By `revealed_uniform`, for
`s ∉ K` and `x` off the set `Bad`, the revealed `X, C, S` have the same law over `c, e` whatever the cells.

* `pr_padD_bind`: an event after the padding words is the average over the three tables;
* `pr_padD_le`: two continuations that agree on average over `c, e` for every `x` off `Bad` differ by at most the
  uniform probability of `Bad`, `badX`;
* `badX_le`: `badX ≤ 2^-126`, the deployed circuit having at least `191,677` padding rows (`paddingRows_ge`);
* **`gameLate_le`**: `gameLate witnessCells` and `gameLate (fun _ ↦ #[])` output `true` within the probability that
  the decision is not constant and `s ∈ K`, plus `badX`, both ways.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

/-! ## The padding rows -/

/-- The deployed circuit's padding rows: `2^22 − usedRows` of them. -/
abbrev PadX : Type := PadRow deployedIndex → K

/-- Three tables of the padding rows' words: `x`, then `c` and `e` (`y`). -/
abbrev PadT : Type := PadX × (PadX × PadX)

/-- **The padding words of three tables**, in the prover's order. -/
def padList (t : PadT) : List K := (paddingOf t.1 t.2.1 t.2.2).toList

/-- The padding words the prover draws, in the model's coins. -/
noncomputable def padD : ProbComp (List K) := (draws paddingCount uniformWord).toProbComp

/-- At least `191,677` padding rows: the builder's rows are at most `4,002,123` (`S_le`). -/
theorem paddingRows_ge : 191677 ≤ 2 ^ deployedIndex.circuit.logRows - deployedIndex.circuit.usedRows := by
  rw [Membership.Completeness.deployedIndex_circuit, Membership.Completeness.deployed_logRows,
    show (logRows : Nat) = 22 from rfl, Membership.Completeness.Honest.dUsed, Membership.F0.Kc5Circuit.usedR_eq]
  have h := Membership.F0.Kc3Closed.S_le
  omega

theorem paddingCount_eq : paddingCount = 3 * (2 ^ deployedIndex.circuit.logRows - deployedIndex.circuit.usedRows) :=
  rfl

/-- The tables are read back from their padding words. -/
theorem padList_injective : Function.Injective padList := by
  intro t t' h
  have h' : paddingOf t.1 t.2.1 t.2.2 = paddingOf t'.1 t'.2.1 t'.2.2 := by
    have := congrArg List.toArray h
    simpa [padList] using this
  obtain ⟨hx, he, hc⟩ := padWord_paddingOf (index := deployedIndex) t.1 t.2.1 t.2.2
  obtain ⟨hx', he', hc'⟩ := padWord_paddingOf (index := deployedIndex) t'.1 t'.2.1 t'.2.2
  rw [h'] at hx he hc
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := t'
  simp only at hx he hc hx' he' hc'
  rw [← hx, hx', ← he, he', ← hc, hc']

/-- **Every list of `paddingCount` words is the padding words of three tables.** -/
theorem mem_range_padList {l : List K} (hl : l.length = paddingCount) : l ∈ Set.range padList := by
  set N := 2 ^ deployedIndex.circuit.logRows - deployedIndex.circuit.usedRows
  refine ⟨(fun i ↦ l.getD (3 * i.val) 0, fun i ↦ l.getD (3 * i.val + 2) 0, fun i ↦ l.getD (3 * i.val + 1) 0), ?_⟩
  have key : ∀ (j : ℕ) (hj : j < l.length), l.getD j 0 = l[j] := fun j hj ↦ by
    simp [List.getD_eq_getElem?_getD, hj]
  apply List.ext_getElem
  · simp [padList, paddingOf, hl, paddingCount_eq]
  · intro k h1 h2
    simp only [padList, paddingOf, Array.getElem_toList, Array.getElem_ofFn]
    split_ifs with ha hb
    · rw [show 3 * (k / 3) = k by omega]; exact key k h2
    · rw [show 3 * (k / 3) + 1 = k by omega]; exact key k h2
    · rw [show 3 * (k / 3) + 2 = k by omega]; exact key k h2

/-- The lists of `paddingCount` words are the padding words of the three tables. -/
theorem range_padList :
    Set.range padList = {w : List K | w.length = paddingCount ∧ ∀ x ∈ w, x ∈ (Set.univ : Set K)} := by
  ext l
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, fun _ _ ↦ Set.mem_univ _⟩
    simp [padList, paddingOf, paddingCount_eq]
  · rintro ⟨hl, -⟩
    exact mem_range_padList hl

/-- **Each list of padding words has probability `1 / |PadT|`.** -/
theorem pr_padD_eq (l : List K) :
    Pr{let y ← padD}[y = l] = if l ∈ Set.range padList then (Fintype.card PadT : ℝ≥0∞)⁻¹ else 0 := by
  classical
  have hU := LeanPcs.Zk.draws_zUniformOn LeanPcs.Zk.uniformWord_zUniformOn paddingCount
  rw [padD, Rpm.prEvent_toProbComp, hU.2.2 l, ← range_padList]
  split_ifs with h
  · rw [Set.ncard_range_of_injective padList_injective, Nat.card_eq_fintype_card, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_one,
      ENNReal.ofReal_natCast, one_div]
  · simp

/-- **An event after the padding words** is the average, over the three tables, of the event after their words. -/
theorem pr_padD_bind {β : Type} (G : List K → ProbComp β) (q : β → Prop) :
    Pr{let y ← padD >>= G}[q y] = ∑' t : PadT, (Fintype.card PadT : ℝ≥0∞)⁻¹ * Pr{let y ← G (padList t)}[q y] := by
  classical
  rw [prEvent_bind_eq_tsum]
  simp only [pr_padD_eq]
  refine (padList_injective.tsum_eq (f := fun l ↦ (if l ∈ Set.range padList then
    (Fintype.card PadT : ℝ≥0∞)⁻¹ else 0) * Pr{let y ← G l}[q y]) ?_).symm.trans ?_
  · intro l hl
    by_contra hr
    exact hl (by dsimp only; rw [ite_eq_right hr, zero_mul])
  · refine tsum_congr fun t ↦ ?_
    rw [ite_eq_left (Set.mem_range_self t)]

/-! ## Two continuations of the padding words -/

/-- **The uniform probability of the bad `x`-words.** -/
noncomputable def badX : ℝ≥0∞ := (uniformPmf PadX).toOuterMeasure (Bad (padPoint deployedIndex))

/-- **Two continuations that agree on average over `c, e` for every `x` off `Bad`** differ by at most `badX`. -/
theorem pr_padD_le {β : Type} (G₁ G₂ : List K → ProbComp β) (q : β → Prop)
    (h : ∀ x ∉ Bad (padPoint deployedIndex), ∑' ce : PadX × PadX, Pr{let y ← G₁ (padList (x, ce))}[q y] =
      ∑' ce : PadX × PadX, Pr{let y ← G₂ (padList (x, ce))}[q y]) :
    Pr{let y ← padD >>= G₁}[q y] ≤ Pr{let y ← padD >>= G₂}[q y] + badX := by
  classical
  have hp : ∀ F : PadT → ℝ≥0∞, ∑' t, F t = ∑' x : PadX, ∑' ce : PadX × PadX, F (x, ce) :=
    fun F ↦ tsum_prod (f := fun x ce ↦ F (x, ce))
  rw [pr_padD_bind, pr_padD_bind, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hp, hp]
  set B := Bad (padPoint deployedIndex)
  have hx : ∀ x : PadX, ∑' ce : PadX × PadX, Pr{let y ← G₁ (padList (x, ce))}[q y] ≤
      ∑' ce : PadX × PadX, Pr{let y ← G₂ (padList (x, ce))}[q y] +
        if x ∈ B then (Fintype.card (PadX × PadX) : ℝ≥0∞) else 0 := by
    intro x
    by_cases hb : x ∈ B
    · rw [ite_eq_left hb]
      refine le_add_left ?_
      calc ∑' ce : PadX × PadX, Pr{let y ← G₁ (padList (x, ce))}[q y]
          ≤ ∑' _ : PadX × PadX, (1 : ℝ≥0∞) := tsum_le_tsum fun _ ↦ prEvent_le_one _
        _ = _ := by rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    · rw [ite_eq_right hb, add_zero, h x hb]
  have hsum := tsum_le_tsum hx
  rw [tsum_add] at hsum
  have hbad : ∑' x : PadX, (if x ∈ B then (Fintype.card (PadX × PadX) : ℝ≥0∞) else 0) =
      (Fintype.card B : ℝ≥0∞) * Fintype.card (PadX × PadX) := by
    rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
  rw [hbad] at hsum
  have hcard : (Fintype.card PadT : ℝ≥0∞) = Fintype.card PadX * Fintype.card (PadX × PadX) := by
    rw [Fintype.card_prod (α := PadX) (β := PadX × PadX), Nat.cast_mul]
  have hX0 : (Fintype.card PadX : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hC0 : (Fintype.card (PadX × PadX) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hbadX : badX = (Fintype.card B : ℝ≥0∞) / Fintype.card PadX := by
    rw [badX, toOuterMeasure_uniformPmf_apply]
  calc (Fintype.card PadT : ℝ≥0∞)⁻¹ * ∑' x : PadX, ∑' ce : PadX × PadX, Pr{let y ← G₁ (padList (x, ce))}[q y]
      ≤ (Fintype.card PadT : ℝ≥0∞)⁻¹ * (∑' x : PadX, ∑' ce : PadX × PadX, Pr{let y ← G₂ (padList (x, ce))}[q y] +
          (Fintype.card B : ℝ≥0∞) * Fintype.card (PadX × PadX)) := by gcongr
    _ = (Fintype.card PadT : ℝ≥0∞)⁻¹ * ∑' x : PadX, ∑' ce : PadX × PadX, Pr{let y ← G₂ (padList (x, ce))}[q y] +
          badX := by
      rw [mul_add, hbadX, hcard, ENNReal.mul_inv (Or.inl hX0) (Or.inl (ENNReal.natCast_ne_top _)),
        mul_comm (Fintype.card B : ℝ≥0∞), ← mul_assoc, mul_assoc _ _ (Fintype.card (PadX × PadX) : ℝ≥0∞),
        ENNReal.inv_mul_cancel hC0 (ENNReal.natCast_ne_top _), mul_one, div_eq_mul_inv]
      ring

/-! ## The revealed values -/

/-- **The revealed values** of the columns of the cells `cells` with the padding words `pad`, at `s`. -/
def revOf (cells : Array K) (pad : List K) (s : E) : List E :=
  revealedAt deployedIndex (colsOf cells pad.toArray).uC (colsOf cells pad.toArray).vC s

/-- The last two revealed values read no column. -/
theorem revealedAt_drop' (index : Index) (uC vC : Array K) (s : E) :
    (revealedAt index uC vC s).drop 3 = [novelEval index.sigmaU 0 1 (chain s (index.vars - 1)),
      novelEval index.sigmaV 0 1 (chain s (index.vars - 1))] := by
  simp [revealedAt]

theorem revealedAt_drop (index : Index) (uC vC uC' vC' : Array K) (s : E) :
    (revealedAt index uC vC s).drop 3 = (revealedAt index uC' vC' s).drop 3 := by
  rw [revealedAt_drop', revealedAt_drop']

theorem revOf_drop (cells : Array K) (pad : List K) (s : E) :
    (revOf cells pad s).drop 3 = (revOf #[] [] s).drop 3 :=
  revealedAt_drop _ _ _ _ _ _

/-- `∑ f ∘ g` over a finite type is its size times the average of `f` against `g`'s law under the uniform mass. -/
theorem tsum_comp_eq {α β : Type} [Fintype α] [Nonempty α] (g : α → β) (f : β → ℝ≥0∞) :
    ∑' a, f (g a) = (Fintype.card α : ℝ≥0∞) * ∑' b, PMF.map g (uniformPmf α) b * f b := by
  classical
  have h : ∑' b, PMF.map g (uniformPmf α) b * f b = ∑' a, (Fintype.card α : ℝ≥0∞)⁻¹ * f (g a) := by
    simp only [PMF.map_apply, uniformPmf_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun a ↦ ?_
    rw [tsum_eq_single (g a) fun b hb ↦ by simp [hb]]
    simp
  rw [h, ENNReal.tsum_mul_left, ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _), one_mul]

/-- The reveal step's hypotheses on the deployed index. -/
theorem reveal_hyps : deployedIndex.circuit.logRows + 1 ≤ basisSize ∧
    deployedIndex.circuit.usedRows ≤ 2 ^ deployedIndex.circuit.logRows ∧
    6 ≤ 2 ^ deployedIndex.circuit.logRows - deployedIndex.circuit.usedRows := by
  have h := paddingRows_ge
  refine ⟨?_, ?_, by omega⟩
  · rw [Membership.Completeness.deployedIndex_circuit, Membership.Completeness.deployed_logRows]
    decide
  · have : 0 < 2 ^ deployedIndex.circuit.logRows - deployedIndex.circuit.usedRows := by omega
    omega

/-- **Off `Bad` and for `s ∉ K`, two cells' revealed values give a continuation one average over `c, e`.** -/
theorem tsum_rev_eq {β : Type} (cells₁ cells₂ : Array K) {s : E} (hs : s ∉ Set.range (algebraMap K E))
    (F : List E → ProbComp β) (q : β → Prop) {x : PadX} (hx : x ∉ Bad (padPoint deployedIndex)) :
    ∑' ce : PadX × PadX, Pr{let y ← F (revOf cells₁ (padList (x, ce)) s)}[q y] =
      ∑' ce : PadX × PadX, Pr{let y ← F (revOf cells₂ (padList (x, ce)) s)}[q y] := by
  obtain ⟨hh, hused, hN⟩ := reveal_hyps
  have hsplit : ∀ (cells : Array K) (ce : PadX × PadX), revOf cells (padList (x, ce)) s =
      (revealedAt deployedIndex
        (coefficients (deployedIndex.vars - 1) 0 (columnsOf deployedIndex cells (paddingOf x ce.1 ce.2)).1)
        (coefficients (deployedIndex.vars - 1) 0 (columnsOf deployedIndex cells (paddingOf x ce.1 ce.2)).2)
        s).take 3 ++ (revOf #[] [] s).drop 3 := fun cells ce ↦ by
    rw [← revOf_drop cells (padList (x, ce)) s, ← List.take_append_drop 3 (revOf cells (padList (x, ce)) s)]
    simp [revOf, padList, colsOf]
  simp only [hsplit]
  rw [tsum_comp_eq (fun ce : PadX × PadX ↦ (revealedAt deployedIndex
      (coefficients (deployedIndex.vars - 1) 0 (columnsOf deployedIndex cells₁ (paddingOf x ce.1 ce.2)).1)
      (coefficients (deployedIndex.vars - 1) 0 (columnsOf deployedIndex cells₁ (paddingOf x ce.1 ce.2)).2)
      s).take 3) (fun v ↦ Pr{let y ← F (v ++ (revOf #[] [] s).drop 3)}[q y]),
    tsum_comp_eq (fun ce : PadX × PadX ↦ (revealedAt deployedIndex
      (coefficients (deployedIndex.vars - 1) 0 (columnsOf deployedIndex cells₂ (paddingOf x ce.1 ce.2)).1)
      (coefficients (deployedIndex.vars - 1) 0 (columnsOf deployedIndex cells₂ (paddingOf x ce.1 ce.2)).2)
      s).take 3) (fun v ↦ Pr{let y ← F (v ++ (revOf #[] [] s).drop 3)}[q y]),
    (revealed_uniform deployedIndex hh hused hN cells₁).2 s hs x hx,
    (revealed_uniform deployedIndex hh hused hN cells₂).2 s hs x hx]

/-- **`badX ≤ 2^-126`.** -/
theorem badX_le : badX ≤ ENNReal.ofReal ((1 / 2 ^ 126 : Rat) : ℝ) := by
  obtain ⟨hh, hused, hN⟩ := reveal_hyps
  refine ((revealed_uniform deployedIndex hh hused hN #[]).1).trans ?_
  have hK : (2 : ℝ≥0∞) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hn := paddingRows_ge
  generalize 2 ^ deployedIndex.circuit.logRows - deployedIndex.circuit.usedRows = n at hn ⊢
  have hK0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hKt : (Fintype.card K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsplit : (Fintype.card K : ℝ≥0∞) ^ n = (Fintype.card K : ℝ≥0∞) ^ 17 * (Fintype.card K : ℝ≥0∞) ^ (n - 17) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega : 17 ≤ n)]
  have hdiv : (Fintype.card K : ℝ≥0∞) ^ 17 / (Fintype.card K : ℝ≥0∞) ^ n =
      1 / (Fintype.card K : ℝ≥0∞) ^ (n - 17) := by
    rw [hsplit, ← ENNReal.mul_div_mul_left 1 ((Fintype.card K : ℝ≥0∞) ^ (n - 17)) (pow_ne_zero 17 hK0)
      (ENNReal.pow_ne_top hKt), mul_one]
  rw [hdiv, one_div]
  have h126 : ENNReal.ofReal ((1 / 2 ^ 126 : Rat) : ℝ) = ((2 : ℝ≥0∞) ^ 126)⁻¹ := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, one_div]
  rw [h126]
  refine ENNReal.inv_le_inv.mpr ?_
  calc (2 : ℝ≥0∞) ^ 126 ≤ 2 ^ (n - 17) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ (Fintype.card K : ℝ≥0∞) ^ (n - 17) := pow_le_pow_left₀ (by norm_num) hK _

/-! ## `gameLate` with the witness's cells and with none -/

section W

attribute [local instance] wZkLayout

/-- **The first phase, the index, `W`, `α`, `T` and `s`.** -/
noncomputable def preL (start : OracleComp ESpec GoodStart) :
    OracleComp LSpec (GoodStart × Option (Prover.Committed indexShapeD) × Mid) := do
  let g ← embedE start
  let index ← indexL
  let m ← midWith wCommitLazy g.1.1 index
  return (g, index, m)

theorem gameLate_eq (cellsOf : GoodStart → Array K) (start : OracleComp ESpec GoodStart) :
    gameLate cellsOf start = preL start >>= fun y ↦ contLate cellsOf y.1 y.2.1 y.2.2 := by
  simp only [gameLate, preL, bind_assoc, pure_bind]

/-- The end after the revealed values. -/
noncomputable def restL (g : GoodStart) (index : Option (Prover.Committed indexShapeD)) (m : Mid)
    (revealed : List E) : OracleComp LSpec Bool := do
  let r ← verifyL g.1.1 index m revealed
  contB wProveLazy ⟨g, index, colsOf #[] #[], m, revealed, r⟩

theorem contLate_eq (cellsOf : GoodStart → Array K) (g : GoodStart) (index : Option (Prover.Committed indexShapeD))
    (m : Mid) : contLate cellsOf g index m = padL >>= fun pad ↦ restL g index m (revOf (cellsOf g) pad m.s) := by
  unfold contLate restL revOf
  refine bind_congr fun pad ↦ bind_congr fun r ↦ ?_
  simp only [contB, endWith]

/-- The run of a sequence after the padding words: the words, then the rest. -/
theorem runR_padL_bind {β : Type} (k : List K → OracleComp LSpec β) (σ : RomSim) (c : RomCache) :
    runR (padL >>= k) σ c = padD >>= fun pad ↦ runR (k pad) σ c := by
  rw [runR_bind]
  have h : runR padL σ c = (fun a ↦ ((a, σ), c)) <$> padD := runS_liftCoins _ σ c
  rw [h, bind_map_left]

/-- **From every state, `gameLate`'s ends with two cells output `true` within `badX`**, where `s ∉ K` or the decision
is constant. -/
theorem contLate_le (cells₁ cells₂ : GoodStart → Array K) (g : GoodStart)
    (index : Option (Prover.Committed indexShapeD)) (m : Mid) (h : IsConst g ∨ m.s ∉ Set.range (algebraMap K E))
    (σ : RomSim) (c : RomCache) :
    Pr{let z ← runR (contLate cells₁ g index m) σ c}[z.1.1 = true] ≤
      Pr{let z ← runR (contLate cells₂ g index m) σ c}[z.1.1 = true] + badX := by
  rcases h with ⟨b, hb⟩ | hs
  · have hconst : ∀ cellsOf : GoodStart → Array K, Pr{let z ← runR (contLate cellsOf g index m) σ c}[z.1.1 = true] =
        if b = true then 1 else 0 := fun cellsOf ↦ by
      have e : contLate cellsOf g index m = (do
          let pad ← padL
          let r ← verifyL g.1.1 index m (revOf (cellsOf g) pad m.s)
          let x : Run := ⟨g, index, colsOf #[] #[], m, revOf (cellsOf g) pad m.s, r⟩
          let _ ← wProveLazy x.m.wC (wPointR x.r) (wValueR x.r)
          let _ ← embedE (indexOpenE x.index x.r)
          let _ ← @lazyProve tZkLayout _ _ lazyOps _ (@fakePick tZkLayout tDataVars) Spec.Frame.logInvRate x.m.tC
            (tPointR x.r) (tValueR x.r)
          pure ()) >>= fun _ ↦ pure b := by
        rw [contLate_eq]
        simp only [restL, contB, endWith, hb, embedE_pure', bind_assoc, pure_bind]
      rw [e, pr_then_const]
    rw [hconst, hconst]
    exact le_self_add
  · rw [contLate_eq, contLate_eq, runR_padL_bind, runR_padL_bind]
    exact pr_padD_le _ _ _ fun x hx ↦
      tsum_rev_eq (cells₁ g) (cells₂ g) hs (fun v ↦ runR (restL g index m v) σ c) (fun z ↦ z.1.1 = true) hx

/-- **An event after a common draw**: continuations within `ε` off a bad value differ by the bad value's probability
plus `ε`. -/
theorem pr_bind_le_add_bad_add {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β) (q : β → Prop)
    (B : α → Prop) (ε : ℝ≥0∞) (h : ∀ a, ¬ B a → Pr{let y ← f a}[q y] ≤ Pr{let y ← g a}[q y] + ε) :
    Pr{let y ← mx >>= f}[q y] ≤ Pr{let y ← mx >>= g}[q y] + Pr{let a ← mx}[B a] + ε := by
  classical
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, prEvent_eq_tsum_ite mx B]
  calc ∑' a, Pr{let z ← mx}[z = a] * Pr{let y ← f a}[q y]
      ≤ ∑' a, (Pr{let z ← mx}[z = a] * Pr{let y ← g a}[q y] + (if B a then Pr{let z ← mx}[z = a] else 0) +
          Pr{let z ← mx}[z = a] * ε) := tsum_le_tsum fun a ↦ by
        by_cases hB : B a
        · rw [ite_eq_left hB]
          calc Pr{let z ← mx}[z = a] * Pr{let y ← f a}[q y] ≤ Pr{let z ← mx}[z = a] * 1 := by
                gcongr; exact prEvent_le_one _
            _ ≤ _ := by rw [mul_one]; exact le_add_right le_add_self
        · rw [ite_eq_right hB, add_zero, ← mul_add]
          gcongr
          exact h a hB
    _ = _ := by
      rw [tsum_add, tsum_add, ENNReal.tsum_mul_right]
    _ ≤ _ := by
      gcongr
      calc (∑' a, Pr{let z ← mx}[z = a]) * ε ≤ 1 * ε := by gcongr; exact tsum_prEvent_le_one mx
        _ = ε := one_mul ε

/-- The bad event of the reveal step: the decision is not constant and `s ∈ K`. -/
def SInK (y : GoodStart × Option (Prover.Committed indexShapeD) × Mid) : Prop :=
  ¬ IsConst y.1 ∧ y.2.2.s ∈ Set.range (algebraMap K E)

/-- **`gameLate` with two cells**: within the probability of `SInK` plus `badX`. -/
theorem gameLate_le (cells₁ cells₂ : GoodStart → Array K) (start : OracleComp ESpec GoodStart) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (gameLate cells₁ start))}[b = true] ≤
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (gameLate cells₂ start))}[b = true] +
        Pr{let y ← runRom (simulateQ (lazyImpl plainBase) (preL start))}[SInK y] + badX := by
  rw [pr_runRom, pr_runRom, pr_runRom, gameLate_eq cells₁, gameLate_eq cells₂, runR_bind, runR_bind]
  refine pr_bind_le_add_bad_add (runR (preL start) (Common.SimState.init Common.KState320.zero) ∅)
    (fun z ↦ runR (contLate cells₁ z.1.1.1 z.1.1.2.1 z.1.1.2.2) z.1.2 z.2)
    (fun z ↦ runR (contLate cells₂ z.1.1.1 z.1.1.2.1 z.1.1.2.2) z.1.2 z.2) (fun z ↦ z.1.1 = true)
    (fun z ↦ SInK z.1.1) badX fun z hz ↦ ?_
  refine contLate_le cells₁ cells₂ _ _ _ ?_ _ _
  by_cases hc : IsConst z.1.1.1
  · exact Or.inl hc
  · exact Or.inr fun hs ↦ hz ⟨hc, hs⟩

end W

/-- info: 'Membership.Zk.Compose.gameLate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gameLate_le

/-- info: 'Membership.Zk.Compose.badX_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms badX_le

end Membership.Zk.Compose

end
