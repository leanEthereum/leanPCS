-- New here: the Keccak-f block's rounds are Keccak-f[1600]'s.
module

public import Spec.Pi1.Prover.Flock.Block
public import Mathlib.Tactic.IntervalCases

/-!
# The Keccak-f block's rounds

`Spec.Pi1.FlockBlock.round` (`keccak.rs`' `round`: `π ρ θ`, then χ and ι) is the spec's round
(`LeanVM.Semantics.Keccak.round`) on the same lanes (`flockRound_eq`), so the block's 24 rounds are Keccak-f[1600]
(`flockRounds_eq`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace.Copies

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.FlockBlock
open LeanVM.Semantics (KeccakState keccakF1600)

/-- `rotl` is the spec's rotation below 64. -/
theorem rotl_eq_rot (x : UInt64) {r : ℕ} (hr : r < 64) : rotl x r = LeanVM.Semantics.Keccak.rot x r := by
  unfold rotl LeanVM.Semantics.Keccak.rot
  rw [Nat.mod_eq_of_lt hr]

/-- `SOURCE[π(s)] = (s, ρ_s)`. -/
theorem source_pi : ∀ s < 25, Spec.Pi1.Keccak.source[keccakPi s]! = (s, keccakRho.getD s 0) := by decide

/-- Every `rho` rotation is below `64`. -/
theorem rho_lt : ∀ s < 25, keccakRho.getD s 0 < 64 := by decide

theorem pi_lt : ∀ s < 25, keccakPi s < 25 := by decide

/-- `keccakPi` is onto the `25` lanes. -/
theorem pi_onto : ∀ i < 25, ∃ s < 25, keccakPi s = i := by decide

theorem pi_inj : ∀ s < 25, ∀ t < 25, keccakPi s = keccakPi t → s = t := by decide

/-- A write elsewhere leaves a lane. -/
theorem getD_setIfInBounds_ne {n : ℕ} (v : Vector UInt64 n) {i j : ℕ} (x : UInt64) (h : i ≠ j) :
    (v.setIfInBounds i x).toArray.getD j 0 = v.toArray.getD j 0 := by
  simp only [Vector.toArray_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne h]

/-- Writes at other indices leave a lane. -/
theorem foldl_set_other {n : ℕ} (f : ℕ → ℕ) (g : ℕ → UInt64) (j : ℕ) :
    ∀ (L : List ℕ) (v : Vector UInt64 n), (∀ i ∈ L, f i ≠ j) →
      (L.foldl (fun b i ↦ b.setIfInBounds (f i) (g i)) v).toArray.getD j 0 = v.toArray.getD j 0
  | [], _, _ => rfl
  | i :: L, v, h => by
    rw [List.foldl_cons, foldl_set_other f g j L _ (fun k hk ↦ h k (List.mem_cons_of_mem _ hk)),
      getD_setIfInBounds_ne _ _ (h i List.mem_cons_self)]

/-- The last write to an index is the one read, the writes injective. -/
theorem foldl_set_hit {n : ℕ} (f : ℕ → ℕ) (g : ℕ → UInt64) :
    ∀ (L : List ℕ) (v : Vector UInt64 n) (s : ℕ), s ∈ L → L.Nodup → (∀ i ∈ L, f i = f s → i = s) → f s < n →
      (L.foldl (fun b i ↦ b.setIfInBounds (f i) (g i)) v).toArray.getD (f s) 0 = g s
  | [], _, _, h, _, _, _ => absurd h List.not_mem_nil
  | i :: L, v, s, hs, hnd, hinj, hlt => by
    rw [List.foldl_cons]
    by_cases hsi : s = i
    · subst hsi
      rw [foldl_set_other f g (f s) L _ (fun k hk e ↦
          (List.nodup_cons.mp hnd).1 (hinj k (List.mem_cons_of_mem _ hk) e ▸ hk))]
      simp [Vector.toArray_setIfInBounds, Array.getD_eq_getD_getElem?, hlt]
    · have hs' : s ∈ L := (List.mem_cons.mp hs).resolve_left hsi
      exact foldl_set_hit f g L _ s hs' (List.nodup_cons.mp hnd).2
        (fun k hk e ↦ hinj k (List.mem_cons_of_mem _ hk) e) hlt

/-- Column `x`'s parity, as the block computes it. -/
def colF (a : Array UInt64) (x : ℕ) : UInt64 :=
  a[x]?.getD 0 ^^^ a[x + 5]?.getD 0 ^^^ a[x + 10]?.getD 0 ^^^ a[x + 15]?.getD 0 ^^^ a[x + 20]?.getD 0

/-- `θ`'s lane-`s` term, as the spec writes it. -/
def thetaS (a : Array UInt64) (s : ℕ) : UInt64 :=
  a[s]?.getD 0 ^^^ colF a ((s + 4) % 5) ^^^ LeanVM.Semantics.Keccak.rot (colF a ((s + 1) % 5)) 1

/-- `a[i]!` on lanes is the lane or zero. -/
theorem bang_eq (a : Array UInt64) (i : ℕ) : a[i]! = a[i]?.getD 0 := by
  by_cases h : i < a.size
  · simp [h, getElem!_pos]
  · simp [h, getElem!_neg]; rfl

/-- The spec's `θ` (the first half of `Keccak.linear`). -/
def thetaV (v : KeccakState) : KeccakState :=
  let c : Vector UInt64 5 := Vector.ofFn fun x ↦
    LeanVM.Semantics.Keccak.lane v x ^^^ LeanVM.Semantics.Keccak.lane v (x + 5) ^^^
      LeanVM.Semantics.Keccak.lane v (x + 10) ^^^ LeanVM.Semantics.Keccak.lane v (x + 15) ^^^
      LeanVM.Semantics.Keccak.lane v (x + 20)
  let cAt := fun x ↦ c.toArray.getD x 0
  Vector.ofFn fun i ↦
    LeanVM.Semantics.Keccak.lane v i ^^^ cAt ((i.val + 4) % 5) ^^^ LeanVM.Semantics.Keccak.rot (cAt ((i.val + 1) % 5)) 1

theorem linear_eq (v : KeccakState) : LeanVM.Semantics.Keccak.linear v = (List.range 25).foldl
    (fun b i ↦ b.setIfInBounds (keccakPi i)
      (LeanVM.Semantics.Keccak.rot (LeanVM.Semantics.Keccak.lane (thetaV v) i) (keccakRho.getD i 0)))
    (Vector.replicate 25 0) := rfl

theorem thetaV_lane (a : Array UInt64) (h : a.size = 25) (s : ℕ) (hs : s < 25) :
    (thetaV ⟨a, h⟩).toArray.getD s 0 = thetaS a s := by
  unfold thetaV
  have hm4 : (s + 4) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hm1 : (s + 1) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  simp [LeanVM.Semantics.Keccak.lane, Array.getD_eq_getD_getElem?, hs, hm4, hm1, thetaS, colF]

/-- **The spec's linear part** at lane `π(s)`. -/
theorem linear_pi (a : Array UInt64) (h : a.size = 25) (s : ℕ) (hs : s < 25) :
    LeanVM.Semantics.Keccak.lane (LeanVM.Semantics.Keccak.linear ⟨a, h⟩) (keccakPi s) =
      LeanVM.Semantics.Keccak.rot (thetaS a s) (keccakRho.getD s 0) := by
  rw [linear_eq]
  unfold LeanVM.Semantics.Keccak.lane
  rw [foldl_set_hit keccakPi _ (List.range 25) _ s (List.mem_range.mpr hs) (List.nodup_range)
    (fun i hi e ↦ pi_inj i (List.mem_range.mp hi) s hs e) (pi_lt s hs)]
  rw [thetaV_lane a h s hs]

/-- **The block's linear part** at lane `π(s)`. -/
theorem piRhoTheta_pi (a : Array UInt64) (s : ℕ) (hs : s < 25) :
    (piRhoTheta a)[keccakPi s]?.getD 0 = LeanVM.Semantics.Keccak.rot (thetaS a s) (keccakRho.getD s 0) := by
  have hp : keccakPi s < Spec.Pi1.Keccak.lanes := pi_lt s hs
  have hm4 : (s % 5 + 4) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hm1 : (s % 5 + 1) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hs5 : s % 5 < 5 := Nat.mod_lt _ (by norm_num)
  unfold piRhoTheta
  simp only [Array.getElem?_ofFn, hp, dite_true, Option.getD_some, source_pi s hs]
  rw [rotl_eq_rot _ (rho_lt s hs)]
  congr 1
  simp only [bang_eq, Array.getElem?_ofFn, hs5, hm4, hm1, dite_true, Option.getD_some]
  rw [rotl_eq_rot _ (by norm_num), show (s % 5 + 4) % 5 = (s + 4) % 5 by omega,
    show (s % 5 + 1) % 5 = (s + 1) % 5 by omega]
  simp only [thetaS, colF, UInt64.xor_assoc]

/-- The two linear parts agree lane by lane. -/
theorem piRhoTheta_lane (a : Array UInt64) (h : a.size = 25) (i : ℕ) (hi : i < 25) :
    (piRhoTheta a)[i]?.getD 0 = (LeanVM.Semantics.Keccak.linear ⟨a, h⟩).toArray.getD i 0 := by
  obtain ⟨s, hs, rfl⟩ := pi_onto i hi
  rw [piRhoTheta_pi a s hs]
  exact (linear_pi a h s hs).symm

theorem chi_idx1 (i : ℕ) : i - i % 5 + (i + 1) % 5 = (i % 5 + 1) % 5 + 5 * (i / 5) := by omega

theorem chi_idx2 (i : ℕ) : i - i % 5 + (i + 2) % 5 = (i % 5 + 2) % 5 + 5 * (i / 5) := by omega

/-- χ and ι on lanes `f`: lane `i`'s output, `RC` on lane `0`. -/
def chiLane (f : ℕ → UInt64) (rc : UInt64) (i : ℕ) : UInt64 :=
  (f i ^^^ (~~~ f ((i % 5 + 1) % 5 + 5 * (i / 5)) &&& f ((i % 5 + 2) % 5 + 5 * (i / 5)))) ^^^
    (if i = 0 then rc else 0)

theorem chiLane_congr {f f' : ℕ → UInt64} (h : ∀ k < 25, f k = f' k) (rc : UInt64) {i : ℕ} (hi : i < 25) :
    chiLane f rc i = chiLane f' rc i := by
  unfold chiLane
  rw [h i hi, h _ (by omega), h _ (by omega)]

theorem round_size (a : Array UInt64) (j : ℕ) : (round a j).2.2.size = 25 := by
  simp [round, Spec.Pi1.Keccak.lanes]

/-- The block's round, lane by lane. -/
theorem flock_lane (a : Array UInt64) (j : ℕ) (i : ℕ) (hi : i < 25) :
    (round a j).2.2[i]?.getD 0 = chiLane (fun k ↦ (piRhoTheta a)[k]?.getD 0) (Spec.Pi1.Keccak.rc j) i := by
  unfold round
  generalize piRhoTheta a = B
  have hi' : i < Spec.Pi1.Keccak.lanes := hi
  by_cases hi0 : i = 0
  · subst hi0
    simp [chiLane, bang_eq, Spec.Pi1.Keccak.lanes]
  · simp [chiLane, bang_eq, Spec.Pi1.Keccak.lanes, hi0, hi, Ne.symm hi0]

/-- The spec's round, lane by lane. -/
theorem spec_lane (v : KeccakState) (rc : UInt64) (i : ℕ) (hi : i < 25) :
    (LeanVM.Semantics.Keccak.round v rc).toArray[i]?.getD 0 =
      chiLane (fun k ↦ (LeanVM.Semantics.Keccak.linear v).toArray[k]?.getD 0) rc i := by
  unfold LeanVM.Semantics.Keccak.round
  generalize LeanVM.Semantics.Keccak.linear v = L
  obtain ⟨LA, hLA⟩ := L
  by_cases hi0 : i = 0
  · subst hi0
    simp [chiLane, LeanVM.Semantics.Keccak.lane, Array.getD_eq_getD_getElem?, Vector.toArray_setIfInBounds]
  · simp [chiLane, LeanVM.Semantics.Keccak.lane, Array.getD_eq_getD_getElem?, Vector.toArray_setIfInBounds, hi0, hi,
      Ne.symm hi0, chi_idx1, chi_idx2]

/-- **One round of the block is the spec's** (`keccak.rs`' `round`, Keccak-f[1600]'s round with `RC_j`). -/
theorem flockRound_eq (a : Array UInt64) (h : a.size = 25) (j : ℕ) :
    (round a j).2.2 = (LeanVM.Semantics.Keccak.round ⟨a, h⟩ (Spec.Pi1.Keccak.rc j)).toArray := by
  apply Array.ext_getElem?
  intro i
  by_cases hi : i < 25
  · have e1 := flock_lane a j i hi
    have e2 := spec_lane ⟨a, h⟩ (Spec.Pi1.Keccak.rc j) i hi
    have hs1 : i < (round a j).2.2.size := by rw [round_size]; exact hi
    have hs2 : i < (LeanVM.Semantics.Keccak.round ⟨a, h⟩ (Spec.Pi1.Keccak.rc j)).toArray.size := by simp [hi]
    rw [Array.getElem?_eq_getElem hs1, Option.getD_some] at e1
    rw [Array.getElem?_eq_getElem hs2, Option.getD_some] at e2
    rw [Array.getElem?_eq_getElem hs1, Array.getElem?_eq_getElem hs2, e1, e2]
    exact congrArg some (chiLane_congr (fun k hk ↦ by
      rw [piRhoTheta_lane a h k hk, Array.getD_eq_getD_getElem?]) _ hi)
  · rw [Array.getElem?_eq_none (by rw [round_size]; omega), Array.getElem?_eq_none (by simp; omega)]

/-- The round constants, by index. -/
theorem keccakRC_eq : keccakRC = (List.range Spec.Pi1.Keccak.rounds).map Spec.Pi1.Keccak.rc := by decide

/-- Rounds of the block from a state are the spec's rounds. -/
theorem foldl_round (L : List ℕ) : ∀ v : KeccakState,
    L.foldl (fun s j ↦ (round s j).2.2) v.toArray =
        (L.foldl (fun v j ↦ LeanVM.Semantics.Keccak.round v (Spec.Pi1.Keccak.rc j)) v).toArray := by
  induction L with
  | nil => intro v; rfl
  | cons j L ih =>
    intro v
    rw [List.foldl_cons, List.foldl_cons, flockRound_eq v.toArray v.2 j]
    exact ih _

/-- **The block's 24 rounds are Keccak-f[1600]**. -/
theorem flockRounds_eq (v : KeccakState) :
    (List.range Spec.Pi1.Keccak.rounds).foldl (fun s j ↦ (round s j).2.2) v.toArray = (keccakF1600 v).toArray := by
  rw [foldl_round, keccakF1600, keccakRC_eq, List.foldl_map]

end Pi1.Complete.Core.Trace.Copies

end
