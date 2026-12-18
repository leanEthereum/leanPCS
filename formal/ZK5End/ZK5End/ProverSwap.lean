-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P): the law of the simulator's chain answers (`sampleYs`, `ZK5End.AdaptCutYs`), for
-- `RevOpenBirthday`.
import ZK5End.AdaptCutAll
import ZK5End.LeafProgOpen
import ZK5End.StepWTCost
import PlainZkTable.Numbers

/-!
# The chain answers' law

`ysDist N` (the simulated commitment's chain answers: `N` rows of four uniform Keccak-f states) is uniform on its
support (`ysDist_eq`, `prEvent_ysL`), and the arrays of the right shape are WP-H's `Ys N 3 KeccakState`
(`ofYsL`, `yOfL`, `ofYsL_injective`, `shaped_ofYsL`). `RevOpenBirthday` sums over them.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (coinsOf cwDist c64 prEvent_cwDist prEvent_mapM_const CloseF)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.ProverSwap

open MerkleHide MerkleHide.KeccakLeaf V5z.LeafProg V5z.StepWT

noncomputable section

/-! ### The chain answers' law -/

/-- A coin state's law. -/
def csDist : ProbComp KeccakState := simulateQ coinsOf coinState

theorem csDist_eq : csDist = (fun w : List UInt64 ↦ (Vector.ofFn fun i : Fin 25 ↦ w.getD i.val 0 : KeccakState)) <$>
    (List.range 25).mapM fun _ ↦ cwDist := by
  simp only [csDist, coinState, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure, map_eq_bind_pure_comp]
  rfl

/-- **A coin state is uniform.** -/
theorem prEvent_csDist (v : KeccakState) : Pr{let x ← csDist}[x = v] = c64 ^ 25 := by
  classical
  rw [csDist_eq, prEvent_map, V5z.MaskUniform.prEvent_mapM_card _ c64 prEvent_cwDist]
  convert mul_one (c64 ^ 25)
  rw [Nat.cast_eq_one, Finset.card_eq_one]
  refine ⟨fun i ↦ v[i], ?_⟩
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have hg : ∀ i : Fin 25, (List.ofFn f).getD i.val 0 = f i := fun i ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt]
    rfl
  simp only [hg]
  constructor
  · intro h
    funext i
    rw [← h]
    simp
  · intro h
    subst h
    ext i hi
    simp

/-- A leaf's four chain answers. -/
def rowDist : ProbComp (List KeccakState) := (List.range 4).mapM fun _ ↦ csDist

theorem prEvent_rowDist (r : List KeccakState) :
    Pr{let x ← rowDist}[x = r] = if r.length = 4 then (c64 ^ 25) ^ 4 else 0 := by
  split_ifs with h
  · rw [rowDist, prEvent_mapM_const csDist (List.range 4) r (by simp [h])]
    simp [prEvent_csDist, h]
    ring
  · refine (prEvent_eq_zero_iff _ _).2 fun x hx hxr ↦ h ?_
    have := V5z.MaskUniform.length_of_mem_support_mapM csDist (List.range 4) x hx
    rw [← hxr]
    simpa using this

/-- `N` leaves' chain answers, as lists. -/
def ysL (N : ℕ) : ProbComp (List (List KeccakState)) := (List.range N).mapM fun _ ↦ rowDist

theorem prod_map_ite {α : Type} (P : α → Prop) [DecidablePred P] (a : ℝ≥0∞) : ∀ l : List α,
    (l.map fun r ↦ if P r then a else 0).prod = if ∀ r ∈ l, P r then a ^ l.length else 0
  | [] => by simp
  | r :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_ite P a l]
    by_cases hr : P r <;> by_cases hl : ∀ r ∈ l, P r <;> simp [hr, hl, pow_succ, mul_comm]

/-- The uniform mass of `N` leaves' chain answers. -/
def cY (N : ℕ) : ℝ≥0∞ := ((c64 ^ 25) ^ 4) ^ N

theorem prEvent_ysL (N : ℕ) (l : List (List KeccakState)) :
    Pr{let x ← ysL N}[x = l] = if l.length = N ∧ ∀ r ∈ l, r.length = 4 then cY N else 0 := by
  classical
  by_cases hN : l.length = N
  · rw [ysL, prEvent_mapM_const rowDist (List.range N) l (by simp [hN])]
    simp only [prEvent_rowDist]
    rw [prod_map_ite (fun r : List KeccakState ↦ r.length = 4), hN]
    simp [hN, cY]
  · rw [if_neg (fun h ↦ hN h.1)]
    refine (prEvent_eq_zero_iff _ _).2 fun x hx hxl ↦ hN ?_
    have := V5z.MaskUniform.length_of_mem_support_mapM rowDist (List.range N) x hx
    rw [← hxl]
    simpa using this

/-- Lists of lists as arrays of arrays (`sampleYs`'s last step). -/
def toArr (l : List (List KeccakState)) : Array (Array KeccakState) := (l.map List.toArray).toArray

theorem ysDist_eq (N : ℕ) : ysDist N = toArr <$> ysL N := by
  simp only [ysDist, sampleYs, ysL, rowDist, csDist, toArr, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure,
    map_eq_bind_pure_comp]
  rfl

/-! ### The chain answers as WP-H's `Ys` -/

/-- `N` leaves' chain answers, four a leaf. -/
abbrev Y4 (N : ℕ) : Type := Ys N 3 KeccakState

/-- The chain answers of a list. -/
def yOfL (N : ℕ) (l : List (List KeccakState)) : Y4 N := fun i k ↦ (l.getD i.val []).getD k.val default

/-- The list of the chain answers. -/
def ofYsL {N : ℕ} (y : Y4 N) : List (List KeccakState) := List.ofFn fun i ↦ List.ofFn (y i)

theorem yOfL_ofYsL {N : ℕ} (y : Y4 N) : yOfL N (ofYsL y) = y := by
  funext i k
  simp only [yOfL, ofYsL]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some, List.getElem?_ofFn, dif_pos k.isLt, Option.getD_some]

theorem ofYsL_injective (N : ℕ) : Function.Injective (ofYsL (N := N)) := fun y y' h ↦ by
  rw [← yOfL_ofYsL y, h, yOfL_ofYsL]

theorem ofYsL_yOfL (N : ℕ) (l : List (List KeccakState)) (h : l.length = N ∧ ∀ r ∈ l, r.length = 4) :
    ofYsL (yOfL N l) = l := by
  apply List.ext_getElem (by simp [ofYsL, h.1])
  intro i h1 h2
  have hr : l[i].length = 4 := h.2 _ (List.getElem_mem h2)
  simp only [ofYsL, List.getElem_ofFn]
  apply List.ext_getElem (by simp [hr])
  intro k h3 h4
  rw [List.getElem_ofFn]
  simp only [yOfL]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem h2, Option.getD_some, List.getElem?_eq_getElem h4, Option.getD_some]

theorem shaped_ofYsL {N : ℕ} (y : Y4 N) : (ofYsL y).length = N ∧ ∀ r ∈ ofYsL y, r.length = 4 := by
  refine ⟨by simp [ofYsL], fun r hr ↦ ?_⟩
  simp only [ofYsL, List.mem_ofFn] at hr
  obtain ⟨i, rfl⟩ := hr
  simp

theorem ofFn_toArray_eq_iff {α : Type} [Inhabited α] {N : ℕ} (g : Fin N → α) (d : Array α) :
    (List.ofFn g).toArray = d ↔ d.size = N ∧ g = fun i ↦ d.getD i.val default := by
  constructor
  · rintro rfl
    refine ⟨by simp, funext fun i ↦ ?_⟩
    simp [Array.getD_eq_getD_getElem?]
  · rintro ⟨hs, rfl⟩
    apply Array.ext (by simp [hs])
    intro i h1 h2
    simp [Array.getD_eq_getD_getElem?, h2]

end

end V5z.ProverSwap
