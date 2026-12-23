-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-G). `pcsWeightTable_toList`, `rot_lt` and `eqKernelA_getD_point` are copied
-- from this repository's `formal/EndToEnd/Completeness/E2ECompleteness/PcsOpening.lean` (`pcsWeightTable_eq`), which
-- adapts leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0) `toList_basisTableA`; mumbai's `toList_stackTableA`,
-- `toList_foldl_foldPairsA`, `roundC0A_eq`, `roundC2A_eq` (`LeanVM/Prover/WhirTables.lean`) are used.
import WhirView.Opening
import V5zCore.View
import LeanVM.Prover.WhirTables

/-!
# The opening through `V5zCore`'s `view`

`proveClaimWith_congr` states its conditions on the executable prover's arrays (`laneMsg`, `foldsW` of
`pcsWeightTable` and `stackTableA`). Here they are `V5zCore.view`'s: at coins `co` whose out-of-domain point, `λ`
and lane challenges are the path's, the arrays' round polynomials are `(view co P t).rounds` and their fold is
`(view co P t).f₁` (`laneMsg_eq_roundAt`, `foldsW_toList_eq`), so **two tables whose views agree in (V2) and in
`f₁` at the path's coins, with trees of one root that open alike where the path opens them, give the same opening
and the same path** (`proveClaimWith_congr_view`).
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient V5zCore
open LeanVM.Protocol.EndToEnd (boolPoint)
open LeanVM.Protocol.Whir.Complete (foldAll roundC0 roundC2 basisTable stackTable)

set_option autoImplicit false

/-! ## The weight table (copied from `E2ECompleteness.Pcs.pcsWeightTable_eq`) -/

theorem eqKernelA_getD_point (p : List E) {y : ℕ} (hy : y < 2 ^ p.length) :
    (eqKernelA p).getD y 0 = eqEval p (boolPoint p.length y) := by
  rw [Enc.eqKernelA_getD, Whir.Complete.getD_eqKernel _ _ hy, Whir.Complete.eqEval_comm]

theorem dot_powers_two (lam a b : E) : dot (powers lam 2) [a, b] = a + lam * b := by
  simp [powers, powersFrom, dot]

theorem rot_lt {n i : ℕ} (h6 : 6 ≤ n) (hi : i < 2 ^ n) :
    i / 2 ^ 6 + 2 ^ (n - 6) * (i % 2 ^ 6) < 2 ^ n := by
  have h := Whir.Complete.rotIndex_lt (k := 6) (n := n - 6) (i := i)
    (by rw [show 6 + (n - 6) = n by omega]; exact hi)
  rwa [show n - 6 + 6 = n by omega] at h

/-- **The PCS weight table is mumbai's `basisTable`** of the two stack claims with the scales `[1, λ]`. -/
theorem pcsWeightTable_toList {n : ℕ} (h6 : 6 ≤ n) (z point : List E) (sc : List StackClaim)
    (hsc : sc.map (·.1) = [fun x ↦ eqEval z x, fun x ↦ eqEval point x])
    (hz : z.length = n) (hp : point.length = n) (lam : E) :
    (pcsWeightTable n z point lam).toList = basisTable n (powers lam 2) sc := by
  obtain ⟨⟨w₁, v₁⟩, ⟨w₂, v₂⟩, rfl⟩ : ∃ a b, sc = [a, b] := by
    rcases sc with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at hsc
    exact ⟨a, b, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsc
  obtain ⟨rfl, rfl⟩ := hsc
  have hsz : (pcsWeightTable n z point lam).size = 2 ^ n := by simp [pcsWeightTable]
  refine Enc.list_ext_getD (by simp [hsz, Whir.Complete.basisTable]) fun i hi ↦ ?_
  have hi' : i < 2 ^ n := by simpa [hsz] using hi
  have hrot : (boolPoint n i).drop EndToEnd.laneBits ++ (boolPoint n i).take EndToEnd.laneBits =
      boolPoint n (i / 2 ^ 6 + 2 ^ (n - 6) * (i % 2 ^ 6)) := by
    have h := Whir.Complete.boolPoint_rotIndex 6 (n - 6) i
      (by rw [show 6 + (n - 6) = n by omega]; exact hi')
    rw [show 6 + (n - 6) = n by omega, show n - 6 + 6 = n by omega] at h
    exact h.symm
  have hpos := rot_lt h6 hi'
  rw [Enc.toList_getD_E, Whir.Complete.basisTable, Whir.Complete.getD_tableOf _ _ _ hi', hrot]
  simp only [pcsWeightTable, PcsQuotient.laneFold]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hi', dite_true, Option.getD_some]
  simp only [Whir.Complete.batchedBasis, List.map_cons, List.map_nil, dot_powers_two]
  rw [eqKernelA_getD_point z (by rw [hz]; exact hpos), eqKernelA_getD_point point (by rw [hp]; exact hpos), hz, hp]

/-! ## The arrays as the view's lists -/

theorem foldsW_toList (α : List E) (t : Array E) : (foldsW α t).toList = foldAll t.toList α :=
  Enc.toList_foldl_foldPairsA α t

theorem laneMsg_eq (α : List E) (W g : Array E) :
    laneMsg α W g = (roundC0 (foldAll W.toList α) (foldAll g.toList α), roundC2 (foldAll W.toList α) (foldAll g.toList α)) := by
  simp only [laneMsg, Enc.roundC0A_eq, Enc.roundC2A_eq, foldsW_toList]

/-- The stack table of a table's array is `V5zCore`'s `stack₀`. -/
theorem stack₀A_toList {n : ℕ} (t : Table n) : (stack₀A n t.toArray).toList = stack₀ t :=
  Enc.toList_stackTableA t.toColumn

/-- The two stack claims of the opening and `V5zCore`'s `stackClaims` have the same weights. -/
theorem weight₀A_toList (F : KeccakState → KeccakState) {n nq : ℕ} (c : Commitment) (claim : Claim)
    (hn : claim.point.length = n) (h6 : 6 ≤ n) (co : OpenCoins n 1 nq) (P : Fin n → E)
    (hP : List.ofFn P = claim.point) (hz : List.ofFn (co.z 0) = oodPoint F claim.point.length c) :
    (weight₀A F c claim co.lam).toList = weight₀ co P := by
  unfold weight₀A weight₀
  subst hn
  refine pcsWeightTable_toList h6 _ _ _ ?_ ?_ rfl co.lam
  · simp [V5zCore.stackClaims, hz, hP]
  · rw [← hz]; simp

/-- **The lane round of the arrays is the view's round** at coins whose `λ`, lane challenges and out-of-domain
point are the opening's. -/
theorem laneMsg_eq_roundAt (F : KeccakState → KeccakState) {n nq : ℕ} (c : Commitment) (claim : Claim)
    (hn : claim.point.length = n) (h6 : 6 ≤ n) (co : OpenCoins n 1 nq) (P : Fin n → E)
    (hP : List.ofFn P = claim.point) (hz : List.ofFn (co.z 0) = oodPoint F claim.point.length c)
    (t : Table n) (i : Fin 6) :
    laneMsg (foldsUpTo co i) (weight₀A F c claim co.lam) (stack₀A n t.toArray) = roundAt co P t i := by
  rw [laneMsg_eq, weight₀A_toList F c claim hn h6 co P hP hz, stack₀A_toList]
  rfl

/-- `V5zCore`'s first `i ≤ 6` lane challenges, at coins whose challenges are a path's. -/
theorem foldsUpTo_eq {n m nq : ℕ} (co : OpenCoins n m nq) {β : List E} (hα : List.ofFn co.α = β.take 6)
    (i : ℕ) (hi : i ≤ 6) : foldsUpTo co i = β.take i := by
  rw [foldsUpTo, hα, List.take_take, min_eq_left hi]

/-- **One opening through the view.** Tables `t₁`, `t₂` of `n` variables (`n` admissible), trees `tr₁`, `tr₂` of one
root, the same commitment and claim (its point `P`). Take any coins `co` whose out-of-domain point is the opening's,
and whose `λ` and lane challenges are those of the path of `(tr₁, t₁)`. If the views of `t₁` and `t₂` at `co` agree in
(V2) (`rounds`, `P₀ … P₅`) and in `f₁`, and the trees open alike at every position the path opens (V3, V5), then the
two openings are the same proof and have the same path. Nothing else of the tables is read: (V1) is the claim and
the commitment, the same on both sides; `P₆`, level 1's commitment and every later move are functions of `f₁`. -/
theorem proveClaimWith_congr_view (F : KeccakState → KeccakState) (fuel : ℕ) {n nq : ℕ} (tr₁ tr₂ : Tree)
    (t₁ t₂ : Table n) (c : Commitment) (claim : Claim) (hn : claim.point.length = n)
    (hadm : Whir.Admissible n logInvRate) (hroot : tr₁.root = tr₂.root) (co : OpenCoins n 1 nq) (P : Fin n → E)
    (hP : List.ofFn P = claim.point) (hz : List.ofFn (co.z 0) = oodPoint F claim.point.length c)
    (hlam : co.lam = openLam (openTrace F fuel tr₁ t₁.toArray c claim))
    (hα : List.ofFn co.α = (openAlpha (openTrace F fuel tr₁ t₁.toArray c claim)).take 6)
    (hrounds : (view co P t₁).rounds = (view co P t₂).rounds) (hf₁ : (view co P t₁).f₁ = (view co P t₂).f₁)
    (htree : ∀ ps ∈ queriesAt 0 (openTrace F fuel tr₁ t₁.toArray c claim), ps.map tr₁.opening = ps.map tr₂.opening) :
    proveClaimWith (m := Id) F fuel tr₁ t₁.toArray c claim = proveClaimWith (m := Id) F fuel tr₂ t₂.toArray c claim ∧
      openTrace F fuel tr₁ t₁.toArray c claim = openTrace F fuel tr₂ t₂.toArray c claim := by
  subst hn
  have h6 : 6 ≤ claim.point.length := by
    have := hadm.1; simp only [Whir.minLogStack] at this; omega
  generalize hτ : openTrace F fuel tr₁ t₁.toArray c claim = τ at *
  generalize hβ : openAlpha τ = β at *
  have hfoldL : ∀ t : Table claim.point.length,
      (foldsW (β.take 6) (stack₀A claim.point.length t.toArray)).toList = foldAll (stack₀ t) (List.ofFn co.α) := by
    intro t; rw [foldsW_toList, stack₀A_toList, hα]
  have hfold : foldsW (β.take 6) (stack₀A claim.point.length t₁.toArray) =
      foldsW (β.take 6) (stack₀A claim.point.length t₂.toArray) := by
    apply Array.ext'
    rw [hfoldL, hfoldL]
    have hlen : ∀ t : Table claim.point.length,
        (foldAll (stack₀ t) (List.ofFn co.α)).length = 2 ^ (claim.point.length - 6) := by
      intro t
      unfold stack₀
      rw [Whir.Complete.length_foldAll_f₀ (Whir.Complete.length_stackTable _ _) _ (by simpa using h6)]
      simp
    refine Enc.list_ext_getD (by rw [hlen, hlen]) fun i hi ↦ ?_
    rw [hlen] at hi
    exact congrFun hf₁ ⟨i, hi⟩
  have hmsg : ∀ i (hi : i < 6), laneMsg (β.take i) (weight₀A F c claim co.lam) (stack₀A claim.point.length t₁.toArray) =
      laneMsg (β.take i) (weight₀A F c claim co.lam) (stack₀A claim.point.length t₂.toArray) := by
    intro i hi
    rw [← foldsUpTo_eq co hα i hi.le, laneMsg_eq_roundAt F c claim rfl h6 co P hP hz t₁ ⟨i, hi⟩,
      laneMsg_eq_roundAt F c claim rfl h6 co P hP hz t₂ ⟨i, hi⟩]
    exact congrFun hrounds ⟨i, hi⟩
  rw [hlam] at hmsg
  rw [← hτ]
  refine proveClaimWith_congr F fuel tr₁ tr₂ t₁.toArray t₂.toArray c claim hadm hroot ?_ ?_ ?_
  · rw [hτ]; simpa using hmsg 0 (by omega)
  · rw [hτ, hβ]
    refine ⟨fun i hi ↦ ?_, hfold⟩
    rcases Nat.lt_or_ge (i + 1) 6 with h | h
    · exact hmsg (i + 1) h
    · have : i + 1 = 6 := by omega
      rw [this]
      simp only [laneMsg, stack₀A] at hfold ⊢
      rw [hfold]
  · rw [hτ]; exact htree

end WhirView
