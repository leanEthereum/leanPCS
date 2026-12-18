-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s last hybrid C2 ≈ C3, `PostSwap`): the chain answers' law (`ysDist` uniform on
-- `Ys N 3 KeccakState`), and the arrays of answers as `MerkleHide`'s `Ys`.
import ZK5End.AdaptCutYs
import ZK5End.PhaseGoodTree
import ZK5End.MaskUniform

/-!
# The chain answers' law: `tsum_ysP`

`simCommit`'s chain answers (`sampleYs N`: `N` leaves, four uniform Keccak states each) as an array of arrays,
against WP-H's `Ys N 3 KeccakState` (`ofYs`, `toYs`):

* **`tsum_ysP`**: `∑' ys, ysP N ys · G ys = ∑ y : Ys N 3 KeccakState, cY N · G (ofYs y)`, `cY N = c64^(100 N)`: the
  answers uniform on `Ys`;
* **`tsum_ysW`**: averaged over the answers with digests `d` (`ysW`), the answers `y` with
  `keccakChain.digests y = dgOf d`, `d` of size `N` (none otherwise);
* `toYs_ofYs`, `digestsOf_ofYs`; **`nLeaves_eq`**: `nLeaves L = 2 ^ height L.n` for `6 ≤ L.n`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (coinsOf cwDist c64 prEvent_cwDist prEvent_mapM_const)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

open MerkleHide MerkleHide.KeccakLeaf

/-! ### Expectations of lists of draws -/

section Lists

variable {α β : Type}

/-- **An expectation through a map.** -/
theorem tsum_map_mul (A : ProbComp α) (f : α → β) (G : β → ℝ≥0∞) :
    ∑' b, Pr{let x ← f <$> A}[x = b] * G b = ∑' a, Pr{let x ← A}[x = a] * G (f a) := by
  rw [map_eq_bind_pure_comp, tsum_bind_mul]
  exact tsum_congr fun a ↦ by rw [Function.comp_apply, tsum_pure_mul]

/-- **The expectation of `n` independent draws**, as a sum over `Fin n → α`. -/
theorem tsum_mapM_const (X : ProbComp α) (n : ℕ) (G : List α → ℝ≥0∞) :
    ∑' l, Pr{let x ← (List.range n).mapM fun _ ↦ X}[x = l] * G l =
      ∑' f : Fin n → α, (∏ i, Pr{let x ← X}[x = f i]) * G (List.ofFn f) := by
  classical
  have hsupp : Function.support (fun l ↦ Pr{let x ← (List.range n).mapM fun _ ↦ X}[x = l] * G l) ⊆
      Set.range (List.ofFn (n := n) (α := α)) := by
    intro l hl
    have hl0 : Pr{let x ← (List.range n).mapM fun _ ↦ X}[x = l] ≠ 0 := fun h ↦ hl (by simp [h])
    have hs : l ∈ support ((List.range n).mapM fun _ ↦ X) := by
      by_contra hns
      exact hl0 ((prEvent_eq_zero_iff _ _).2 fun x hx h ↦ hns (h ▸ hx))
    have hlen : l.length = n := by
      simpa using V5z.MaskUniform.length_of_mem_support_mapM X _ l hs
    refine ⟨fun i ↦ l[i.val]'(by omega), ?_⟩
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp
  rw [← (List.ofFn_injective (n := n) (α := α)).tsum_eq hsupp]
  refine tsum_congr fun f ↦ ?_
  rw [prEvent_mapM_const X _ _ (by simp), List.map_ofFn, List.prod_ofFn]
  rfl

end Lists

/-! ### A uniform Keccak state -/

theorem csDist_eq : V5z.csDist = (fun w : List UInt64 ↦ (Vector.ofFn fun i : Fin 25 ↦ w.getD i.val 0 :
    KeccakState)) <$> ((List.range 25).mapM fun _ ↦ cwDist) := by
  simp only [V5z.csDist, coinState, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure, map_eq_bind_pure_comp]
  rfl

/-- **A uniform state from the model's coins**: every state has mass `c64^25`. -/
theorem prEvent_csDist (s : KeccakState) : Pr{let x ← V5z.csDist}[x = s] = c64 ^ 25 := by
  classical
  rw [csDist_eq, prEvent_map, V5z.MaskUniform.prEvent_mapM_card _ c64 prEvent_cwDist]
  have h1 : (Finset.univ.filter fun f : Fin 25 → UInt64 ↦
      ((fun w : List UInt64 ↦ (Vector.ofFn fun i : Fin 25 ↦ w.getD i.val 0 : KeccakState)) ∘ id)
        (List.ofFn f) = s) = {fun j ↦ s[j]} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Function.comp_apply, id]
    have hg : ∀ j : Fin 25, (List.ofFn f).getD j.val 0 = f j := fun j ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [j.isLt]
    simp only [hg]
    constructor
    · rintro rfl
      funext j
      simp
    · rintro rfl
      ext i hi
      simp
  have h2 : (Finset.univ.filter fun f : Fin 25 → UInt64 ↦
      (Vector.ofFn fun i : Fin 25 ↦ (List.ofFn f).getD i.val 0 : KeccakState) = s) = {fun j ↦ s[j]} := by
    simpa using h1
  simp only [Function.comp_def, h2, Finset.card_singleton, Nat.cast_one, mul_one] at *

/-! ### The answers as `Ys` -/

/-- **The answers of `y` as an array of arrays**, as `sampleYs` returns them. -/
def ofYs {N : ℕ} (y : Ys N 3 KeccakState) : Array (Array KeccakState) :=
  ((List.ofFn fun i ↦ List.ofFn (y i)).map List.toArray).toArray

/-- **An array of answers as `Ys`**, leaf `i`'s answers `ysAt ys i`. -/
def toYs (N : ℕ) (ys : Array (Array KeccakState)) : Ys N 3 KeccakState := fun i k ↦ ysAt ys i.val k

theorem ysAt_ofYs {N : ℕ} (y : Ys N 3 KeccakState) (i : Fin N) (k : Fin 4) : ysAt (ofYs y) i.val k = y i k := by
  have hi : i.val < (ofYs y).size := by simp only [ofYs, List.size_toArray, List.length_map, List.length_ofFn,
    i.isLt]
  have h1 : (ofYs y).getD i.val #[] = (List.ofFn (y i)).toArray := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    simp only [ofYs, List.getElem_toArray, List.getElem_map, List.getElem_ofFn]
  have hk : k.val < (List.ofFn (y i)).toArray.size := by
    simp only [List.size_toArray, List.length_ofFn, k.isLt]
  unfold ysAt
  rw [h1, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
  simp only [List.getElem_toArray, List.getElem_ofFn]

theorem toYs_ofYs {N : ℕ} (y : Ys N 3 KeccakState) : toYs N (ofYs y) = y := by
  funext i k
  exact ysAt_ofYs y i k

/-- The digests as a function. -/
def dgOf (N : ℕ) (d : Array Digest) : Fin N → Digest := fun i ↦ d.getD i.val default

theorem digestsOf_ofYs {N : ℕ} (y : Ys N 3 KeccakState) (d : Array Digest) :
    digestsOf (ofYs y) = d ↔ d.size = N ∧ keccakChain.digests y = dgOf N d := by
  have hsz : (digestsOf (ofYs y)).size = N := by simp [digestsOf, ofYs]
  have hget : ∀ i : Fin N, (digestsOf (ofYs y)).getD i.val default = keccakChain.out (y i 3) := by
    intro i
    simp [digestsOf, ofYs, Array.getD_eq_getD_getElem?]
  constructor
  · rintro rfl
    refine ⟨hsz, funext fun i ↦ ?_⟩
    rw [dgOf, hget i]
    rfl
  · rintro ⟨hd, hdg⟩
    apply Array.ext (by rw [hsz, hd])
    intro j h1 h2
    have hj : j < N := by rwa [hsz] at h1
    have e1 := hget ⟨j, hj⟩
    have e2 := congrFun hdg ⟨j, hj⟩
    simp only [dgOf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
      Option.getD_some] at e1 e2
    rw [e1, ← e2]
    rfl

/-! ### The law -/

/-- The mass of one array of answers: `c64^(100 N)`. -/
def cY (N : ℕ) : ℝ≥0∞ := ((c64 ^ 25) ^ 4) ^ N

theorem ysDist_eq (N : ℕ) : ysDist N = (fun ys : List (List KeccakState) ↦ (ys.map List.toArray).toArray) <$>
    ((List.range N).mapM fun _ ↦ (List.range 4).mapM fun _ ↦ V5z.csDist) := by
  simp only [ysDist, sampleYs, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure, map_eq_bind_pure_comp,
    V5z.csDist]
  rfl

/-- **The chain answers are uniform on `Ys`**: an expectation over `ysDist N` is `cY N` times the sum over
`Ys N 3 KeccakState`. -/
theorem tsum_ysP [Fintype KeccakState] (N : ℕ) (G : Array (Array KeccakState) → ℝ≥0∞) :
    ∑' ys, ysP N ys * G ys = ∑ y : Ys N 3 KeccakState, cY N * G (ofYs y) := by
  classical
  set X4 := (List.range 4).mapM fun _ ↦ V5z.csDist
  have hX4 : ∀ l : List KeccakState, Pr{let x ← X4}[x = l] =
      if l.length = 4 then (c64 ^ 25) ^ 4 else 0 := by
    intro l
    split_ifs with hl
    · rw [prEvent_mapM_const _ _ _ (by simp [hl])]
      simp only [prEvent_csDist, List.map_const', List.prod_replicate, hl]
    · refine (prEvent_eq_zero_iff _ _).2 fun x hx h ↦ hl ?_
      subst h
      simpa using V5z.MaskUniform.length_of_mem_support_mapM V5z.csDist _ x hx
  calc ∑' ys, ysP N ys * G ys
      = ∑' l, Pr{let x ← (List.range N).mapM fun _ ↦ X4}[x = l] * G ((l.map List.toArray).toArray) := by
        unfold ysP
        rw [ysDist_eq, tsum_map_mul]
    _ = ∑' f : Fin N → List KeccakState, (∏ i, Pr{let x ← X4}[x = f i]) *
          G (((List.ofFn f).map List.toArray).toArray) := tsum_mapM_const X4 N _
    _ = ∑' y : Ys N 3 KeccakState, (∏ i, Pr{let x ← X4}[x = List.ofFn (y i)]) * G (ofYs y) := by
        have hinj : Function.Injective fun y : Ys N 3 KeccakState ↦ fun i ↦ List.ofFn (y i) := by
          intro y y' h
          funext i
          exact List.ofFn_injective (congrFun h i)
        rw [← hinj.tsum_eq]
        · rfl
        · intro f hf
          rw [Function.mem_support] at hf
          have hall : ∀ i, (f i).length = 4 := by
            intro i
            by_contra hi
            refine hf ?_
            rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hX4, if_neg hi]), zero_mul]
          refine ⟨fun i k ↦ (f i)[k.val]'(by rw [hall i]; exact k.isLt), funext fun i ↦ ?_⟩
          apply List.ext_getElem (by simp [hall i])
          intro j h1 h2
          rw [List.getElem_ofFn]
    _ = ∑ y : Ys N 3 KeccakState, cY N * G (ofYs y) := by
        rw [tsum_fintype]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        congr 1
        simp only [hX4, List.length_ofFn, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin, cY]

open Classical in
/-- **Averaged over the answers with digests `d`**: the answers `y` with `digests y = dgOf N d` when `d` has `N`
digests, none otherwise. -/
theorem tsum_ysW [Fintype KeccakState] (N : ℕ) (d : Array Digest) (G : Array (Array KeccakState) → ℝ≥0∞) :
    ∑' ys, ysW N d ys * G ys =
      if d.size = N then
        ∑ y ∈ Finset.univ.filter (fun y : Ys N 3 KeccakState ↦ keccakChain.digests y = dgOf N d), cY N * G (ofYs y)
      else 0 := by
  have h : ∑' ys, ysW N d ys * G ys = ∑' ys, ysP N ys * (if digestsOf ys = d then G ys else 0) := by
    refine tsum_congr fun ys ↦ ?_
    unfold ysW
    split_ifs <;> simp
  rw [h, tsum_ysP]
  simp_rw [digestsOf_ofYs]
  split_ifs with hd
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : keccakChain.digests y = dgOf N d <;> simp [hd, hy]
  · simp [hd]

/-! ### The leaves -/

/-- **Level 0 has `2 ^ height n` leaves.** -/
theorem nLeaves_eq (L : V5zCore.Layout) (h : 6 ≤ L.n) : PlainZkTable.nLeaves L = 2 ^ height L.n := by
  unfold PlainZkTable.nLeaves height
  congr 1
  rw [PcsQuotient.laneFold, PcsQuotient.logInvRate]
  omega

end

end V5z.StepWT

/-- info: 'V5z.StepWT.tsum_ysW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.tsum_ysW
