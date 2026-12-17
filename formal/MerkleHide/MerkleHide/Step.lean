-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-H). `CloseF` is `ZK/PcsFresh.lean`'s.
import MerkleHide.Lookup

/-!
# One step of the ideal game against the hybrid

The ideal game and the hybrid answer a query alike unless it reaches an **unrevealed chain**: a forward call at an
input of a chain of a leaf the data oracle has not revealed (`hidIn`), an inverse call at an output of one
(`hidOut`), or a fresh answer that the ideal game, which avoids every chain's outputs (inputs), would not give
but the hybrid may. **`step_close`**: each step of the ideal game is within `hybCost` of the hybrid's: `1` at a
call reaching an unrevealed chain, plus the hybrid's chance of a fresh answer among the unrevealed chains' outputs
(inputs).
-/

open OracleComp OracleSpec Common
open scoped ENNReal

namespace MerkleHide

open PcsQuotient.EndToEnd (CloseF)

variable {S Ω DS DQ DA Row Dg : Type} {N L : ℕ}

/-- **`x` is an input of an unrevealed chain.** -/
def hidIn (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (R : Finset (Fin N)) (x : S) : Prop :=
  ∃ i ∉ R, ∃ k, c.inp (row i) (ys i) k = x

/-- **`z` is an output of an unrevealed chain.** -/
def hidOut (ys : Ys N L S) (R : Finset (Fin N)) (z : S) : Prop :=
  ∃ i ∉ R, ∃ k, ys i k = z

theorem CloseF.map {γ δ : Type} {A B : ProbComp γ} {ε : ℝ≥0∞} (h : CloseF A B ε) (f : γ → δ) :
    CloseF (f <$> A) (f <$> B) ε := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact h.bind_right _

variable [DecidableEq S] [Fintype S] [SampleableType S]

/-- **A fresh draw avoiding the revealed chains' states is close to one avoiding every chain's**, within the
chance that it gives an unrevealed chain's state. -/
theorem close_uniformAvoiding (lI lH : List S) (B : S → Prop) (hsub : ∀ z ∈ lH, z ∈ lI)
    (hdiff : ∀ z ∈ lI, z ∉ lH → B z) :
    CloseF (uniformAvoiding lI) (uniformAvoiding lH) (Pr{let z ← uniformAvoiding lH}[B z]) := by
  classical
  refine CloseF.of_dom (fun z ↦ ¬ B z) (fun z hz ↦ prEvent_uniformAvoiding_le lH lI B hsub hdiff z hz) ?_
  rw [prEvent_eq_tsum_ite]
  exact le_of_eq (tsum_congr fun z ↦ by by_cases h : B z <;> simp [h])

variable (X : Setup S Ω DS DQ DA Row Dg N L) (E₀ : PermutationEdges S)

open Classical in
/-- **The cost of a step** of the hybrid at the secret `ω` and the answers `ys`: at a forward call, `1` if it
reaches an unrevealed chain's input, plus the chance that the hybrid's fresh answer is an unrevealed chain's output;
at an inverse call the same with inputs and outputs exchanged; `0` at the coins and the data oracle. -/
noncomputable def hybCost (ω : Ω) (ys : Ys N L S) :
    (GSpec S DQ DA).Domain → PermutationEdges S × DS → ℝ≥0∞
  | .inl (.inr (.forward x)), s =>
      (if hidIn X.chain (X.row ω) ys (X.data.revealed s.2) x then 1 else 0) +
        Pr{let z ← uniformAvoiding
            ((s.1 ++ (X.chain.chains (X.row ω) ys (X.data.revealed s.2) ++ E₀)).map Prod.snd)}[
          hidOut ys (X.data.revealed s.2) z]
  | .inl (.inr (.inverse y)), s =>
      (if hidOut ys (X.data.revealed s.2) y then 1 else 0) +
        Pr{let z ← uniformAvoiding
            ((s.1 ++ (X.chain.chains (X.row ω) ys (X.data.revealed s.2) ++ E₀)).map Prod.fst)}[
          hidIn X.chain (X.row ω) ys (X.data.revealed s.2) z]
  | _, _ => 0

omit [DecidableEq S] [Fintype S] [SampleableType S] in
/-- The revealed chains' edges are among all chains'. -/
theorem mem_chains_mono (ω : Ω) (ys : Ys N L S) (R : Finset (Fin N)) (q : S × S)
    (hq : q ∈ X.chain.chains (X.row ω) ys R) : q ∈ X.chain.chains (X.row ω) ys Finset.univ := by
  obtain ⟨i, -, k, rfl⟩ := (X.chain.mem_chains _ _ _ _).1 hq
  exact (X.chain.mem_chains _ _ _ _).2 ⟨i, Finset.mem_univ _, k, rfl⟩

omit [DecidableEq S] [Fintype S] [SampleableType S] in
/-- A chain edge that is not a revealed one is an unrevealed one. -/
theorem chains_diff (ω : Ω) (ys : Ys N L S) (R : Finset (Fin N)) (q : S × S)
    (hq : q ∈ X.chain.chains (X.row ω) ys Finset.univ) (hq' : q ∉ X.chain.chains (X.row ω) ys R) :
    ∃ i ∉ R, ∃ k, q = (X.chain.inp (X.row ω i) (ys i) k, ys i k) := by
  obtain ⟨i, -, k, rfl⟩ := (X.chain.mem_chains _ _ _ _).1 hq
  refine ⟨i, fun hi ↦ hq' ((X.chain.mem_chains _ _ _ _).2 ⟨i, hi, k, rfl⟩), k, rfl⟩

/-- **One step of the ideal game is within `hybCost` of the hybrid's.** -/
theorem step_close (ω : Ω) (ys : Ys N L S) (t : (GSpec S DQ DA).Domain) (s : PermutationEdges S × DS) :
    CloseF ((idealImpl X E₀ ω ys t).run s) ((hybImpl X E₀ ω ys t).run s) (hybCost X E₀ ω ys t s) := by
  classical
  rcases t with (n | q) | d
  · exact (CloseF.refl _).mono zero_le
  · rcases q with x | y
    · by_cases hx : hidIn X.chain (X.row ω) ys (X.data.revealed s.2) x
      · refine CloseF.of_one_le ?_
        simp only [hybCost, hx, ite_true]
        exact le_self_add
      have hL : forwardLookup (s.1 ++ (X.chain.chains (X.row ω) ys (X.data.revealed s.2) ++ E₀)) x = forwardLookup (s.1 ++ (X.chain.chains (X.row ω) ys Finset.univ ++ E₀)) x :=
        forwardLookup_chains X.chain (X.row ω) ys (X.data.revealed s.2) s.1 E₀ x fun i hi k hk ↦ hx ⟨i, hi, k, hk⟩
      have eI : (idealImpl X E₀ ω ys (.inl (.inr (.forward x)))).run s =
          (fun p ↦ (p.1, (p.2, s.2))) <$> match forwardLookup (s.1 ++ (X.chain.chains (X.row ω) ys Finset.univ ++ E₀)) x with
            | some y => pure (y, s.1)
            | none => (fun y ↦ (y, (x, y) :: s.1)) <$> uniformAvoiding ((s.1 ++ (X.chain.chains (X.row ω) ys Finset.univ ++ E₀)).map Prod.snd) := rfl
      have eH : (hybImpl X E₀ ω ys (.inl (.inr (.forward x)))).run s =
          (fun p ↦ (p.1, (p.2, s.2))) <$> match forwardLookup (s.1 ++ (X.chain.chains (X.row ω) ys (X.data.revealed s.2) ++ E₀)) x with
            | some y => pure (y, s.1)
            | none => (fun y ↦ (y, (x, y) :: s.1)) <$> uniformAvoiding ((s.1 ++ (X.chain.chains (X.row ω) ys (X.data.revealed s.2) ++ E₀)).map Prod.snd) := rfl
      rw [eI, eH, hL]
      cases hf : forwardLookup (s.1 ++ (X.chain.chains (X.row ω) ys Finset.univ ++ E₀)) x with
      | some y => exact (CloseF.refl _).mono zero_le
      | none =>
        refine CloseF.mono (CloseF.map (CloseF.map (close_uniformAvoiding _ _ (hidOut ys (X.data.revealed s.2)) ?_ ?_) _) _) ?_
        · intro z hz
          simp only [List.mem_map, List.mem_append] at hz ⊢
          obtain ⟨q, hq, rfl⟩ := hz
          exact ⟨q, by rcases hq with hq | hq | hq
                       · exact Or.inl hq
                       · exact Or.inr (Or.inl (mem_chains_mono X ω ys (X.data.revealed s.2) q hq))
                       · exact Or.inr (Or.inr hq), rfl⟩
        · intro z hz hz'
          simp only [List.mem_map, List.mem_append] at hz hz'
          obtain ⟨q, hq, rfl⟩ := hz
          rcases hq with hq | hq | hq
          · exact absurd ⟨q, Or.inl hq, rfl⟩ hz'
          · by_cases hR : q ∈ X.chain.chains (X.row ω) ys (X.data.revealed s.2)
            · exact absurd ⟨q, Or.inr (Or.inl hR), rfl⟩ hz'
            · obtain ⟨i, hi, k, rfl⟩ := chains_diff X ω ys (X.data.revealed s.2) q hq hR
              exact ⟨i, hi, k, rfl⟩
          · exact absurd ⟨q, Or.inr (Or.inr hq), rfl⟩ hz'
        · simp only [hybCost, hx, ite_false, zero_add]
          exact le_rfl
    · by_cases hy : hidOut ys (X.data.revealed s.2) y
      · refine CloseF.of_one_le ?_
        simp only [hybCost, hy, ite_true]
        exact le_self_add
      have hL : inverseLookup (s.1 ++ (X.chain.chains (X.row ω) ys (X.data.revealed s.2) ++ E₀)) y = inverseLookup (s.1 ++ (X.chain.chains (X.row ω) ys Finset.univ ++ E₀)) y :=
        inverseLookup_chains X.chain (X.row ω) ys (X.data.revealed s.2) s.1 E₀ y fun i hi k hk ↦ hy ⟨i, hi, k, hk⟩
      have eI : (idealImpl X E₀ ω ys (.inl (.inr (.inverse y)))).run s =
          (fun p ↦ (p.1, (p.2, s.2))) <$> match inverseLookup (s.1 ++ (X.chain.chains (X.row ω) ys Finset.univ ++ E₀)) y with
            | some x => pure (x, s.1)
            | none => (fun x ↦ (x, (x, y) :: s.1)) <$> uniformAvoiding ((s.1 ++ (X.chain.chains (X.row ω) ys Finset.univ ++ E₀)).map Prod.fst) := rfl
      have eH : (hybImpl X E₀ ω ys (.inl (.inr (.inverse y)))).run s =
          (fun p ↦ (p.1, (p.2, s.2))) <$> match inverseLookup (s.1 ++ (X.chain.chains (X.row ω) ys (X.data.revealed s.2) ++ E₀)) y with
            | some x => pure (x, s.1)
            | none => (fun x ↦ (x, (x, y) :: s.1)) <$> uniformAvoiding ((s.1 ++ (X.chain.chains (X.row ω) ys (X.data.revealed s.2) ++ E₀)).map Prod.fst) := rfl
      rw [eI, eH, hL]
      cases hf : inverseLookup (s.1 ++ (X.chain.chains (X.row ω) ys Finset.univ ++ E₀)) y with
      | some x => exact (CloseF.refl _).mono zero_le
      | none =>
        refine CloseF.mono (CloseF.map (CloseF.map
          (close_uniformAvoiding _ _ (hidIn X.chain (X.row ω) ys (X.data.revealed s.2)) ?_ ?_) _) _) ?_
        · intro z hz
          simp only [List.mem_map, List.mem_append] at hz ⊢
          obtain ⟨q, hq, rfl⟩ := hz
          exact ⟨q, by rcases hq with hq | hq | hq
                       · exact Or.inl hq
                       · exact Or.inr (Or.inl (mem_chains_mono X ω ys (X.data.revealed s.2) q hq))
                       · exact Or.inr (Or.inr hq), rfl⟩
        · intro z hz hz'
          simp only [List.mem_map, List.mem_append] at hz hz'
          obtain ⟨q, hq, rfl⟩ := hz
          rcases hq with hq | hq | hq
          · exact absurd ⟨q, Or.inl hq, rfl⟩ hz'
          · by_cases hR : q ∈ X.chain.chains (X.row ω) ys (X.data.revealed s.2)
            · exact absurd ⟨q, Or.inr (Or.inl hR), rfl⟩ hz'
            · obtain ⟨i, hi, k, rfl⟩ := chains_diff X ω ys (X.data.revealed s.2) q hq hR
              exact ⟨i, hi, k, rfl⟩
          · exact absurd ⟨q, Or.inr (Or.inr hq), rfl⟩ hz'
        · simp only [hybCost, hy, ite_false, zero_add]
          exact le_rfl
  · exact (CloseF.refl _).mono zero_le

end MerkleHide
