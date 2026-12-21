-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: the coins from a start state `E₀`). The lazily
-- sampled permutation is leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `Statement/RandomPermutation.lean`).
import PlainZkTable.CoinsAltDrop4

/-!
# Collision-free edges above a start state

**`GoodB R e older`**: the answer of the edge `e` has a non-zero capacity, a digest no older answer has and not in
`R`, a capacity (lanes `17 … 24`) no older input has, and no older input is a parent block with its digest on the
left. **`NoCollB R B E`**: `E` is `N ++ B` with every edge of `N` good over the edges after it (`NCN`); the start
state `B` is unconstrained. A fresh answer keeps `NoCollB` but with probability `δB N R`
(`2 ((2N + |R|) 2^-256 + (N + 1) 2^-512)`), so along level 0's tree (`K0 n` calls) with probability `K0 n · δB`.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open scoped ENNReal

set_option autoImplicit false

noncomputable section

variable {A γ : Type}

/-- **A good answer above the older edges**. -/
def GoodB (R : List (List UInt8)) (e : KeccakState × KeccakState) (older : Edges) : Prop :=
  ¬ capZ e.2 ∧ (∀ o ∈ older, PcsQuotient.EndToEnd.digestOf o.2 ≠ PcsQuotient.EndToEnd.digestOf e.2) ∧
    (∀ b ∈ R, digestBytes (PcsQuotient.EndToEnd.digestOf e.2) ≠ b) ∧ (∀ o ∈ older, ¬ CapEq 17 e.2 o.1) ∧
    (∀ o ∈ older, ∀ b, o.1 ≠ parIn (PcsQuotient.EndToEnd.digestOf e.2) b)

/-- **Every edge of `N` good over the edges after it**, above `B`. -/
def NCN (R : List (List UInt8)) (B : Edges) : Edges → Prop
  | [] => True
  | e :: N => GoodB R e (N ++ B) ∧ NCN R B N

/-- **`E` is good edges above `B`.** -/
def NoCollB (R : List (List UInt8)) (B E : Edges) : Prop := ∃ N, E = N ++ B ∧ NCN R B N

variable {R : List (List UInt8)} {B : Edges}

theorem noCollB_base : NoCollB R B B := ⟨[], rfl, trivial⟩

theorem NCN.of_append : ∀ {M N : Edges}, NCN R B (M ++ N) → NCN R B N
  | [], _, h => h
  | _ :: M, _, h => NCN.of_append (M := M) h.2

/-- **An edge of `N` is good over some older edges containing `B`, within `N ++ B`.** -/
theorem NCN.good : ∀ {N : Edges}, NCN R B N → ∀ {e : KeccakState × KeccakState}, e ∈ N →
    ∃ older, GoodB R e older ∧ (∀ o ∈ B, o ∈ older) ∧ ∀ o ∈ older, o ∈ N ++ B
  | [], _, _, he => absurd he List.not_mem_nil
  | a :: N, h, e, he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨N ++ B, h.1, fun o ho ↦ List.mem_append_right _ ho, fun o ho ↦ List.mem_cons_of_mem _ ho⟩
    · obtain ⟨older, hg, hB, hsub⟩ := NCN.good h.2 he
      exact ⟨older, hg, hB, fun o ho ↦ List.mem_cons_of_mem _ (hsub o ho)⟩

/-- **`N`'s answers are collision-free** (`NoColl R N`). -/
theorem NCN.noColl : ∀ {N : Edges}, NCN R B N → NoColl R N
  | [], _ => noColl_nil R
  | a :: N, h => by
    have ih := NCN.noColl h.2
    refine ⟨fun e he ↦ ?_, fun e he e' he' hd ↦ ?_, fun e he b hb ↦ ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact h.1.1
      · exact ih.1 e he
    · rcases List.mem_cons.1 he with h1 | h1 <;> rcases List.mem_cons.1 he' with h2 | h2
      · rw [h1, h2]
      · subst h1; exact absurd hd.symm (h.1.2.1 e' (List.mem_append_left _ h2))
      · subst h2; exact absurd hd (h.1.2.1 e (List.mem_append_left _ h1))
      · exact ih.2.1 e h1 e' h2 hd
    · rcases List.mem_cons.1 he with rfl | he
      · exact h.1.2.2.1 b hb
      · exact ih.2.2 e he b hb

/-! ## One fresh answer -/

/-- The per-call bound at `N` edges. -/
def δB (N : ℕ) (R : List (List UInt8)) : ℝ≥0∞ :=
  2 * ((2 * N + R.length) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + (N + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹)

theorem prEvent_parIn_left (x : KeccakState) :
    Pr{let y ← uState}[∃ b, x = parIn (PcsQuotient.EndToEnd.digestOf y) b] ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  by_cases h : ∃ a b, x = parIn a b
  · obtain ⟨a, b, rfl⟩ := h
    rw [← prEvent_digestOf_eq a]
    exact prEvent_mono _ _ _ fun y ⟨b', hb'⟩ ↦ (parIn_inj hb').1.symm
  · push Not at h
    rw [(prEvent_eq_zero_iff _ _).2 fun y _ ⟨b, hb⟩ ↦ h _ _ hb]
    exact zero_le

theorem prEvent_not_goodB (x : KeccakState) (E : Edges) :
    Pr{let y ← uState}[¬ GoodB R (x, y) E] ≤
      (2 * E.length + R.length) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + (E.length + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
  classical
  have hev : ∀ y, ¬ GoodB R (x, y) E → ((capZ y ∨ ∃ o ∈ E, CapEq 17 y o.1) ∨
      ((∃ o ∈ E, PcsQuotient.EndToEnd.digestOf y = PcsQuotient.EndToEnd.digestOf o.2) ∨
        (∃ o ∈ E, ∃ b, o.1 = parIn (PcsQuotient.EndToEnd.digestOf y) b) ∨
        ∃ b ∈ R, digestBytes (PcsQuotient.EndToEnd.digestOf y) = b)) := fun y hy ↦ by
    unfold GoodB at hy
    by_contra hc
    push Not at hc
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hc
    exact hy ⟨h1, fun o ho ↦ (h3 o ho).symm, fun b hb ↦ h5 b hb, fun o ho ↦ h2 o ho, fun o ho b ↦ h4 o ho b⟩
  refine (prEvent_mono _ _ _ hev).trans ((prEvent_or_le _ _ _).trans ?_)
  have hA : Pr{let y ← uState}[capZ y ∨ ∃ o ∈ E, CapEq 17 y o.1] ≤ (E.length + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
    refine (prEvent_or_le _ _ _).trans ?_
    rw [prEvent_capZ, add_mul, one_mul, add_comm]
    gcongr
    exact prEvent_exists_mem_le' uState (fun y (o : KeccakState × KeccakState) ↦ CapEq 17 y o.1) _
      (fun o ↦ (prEvent_capEq17 _).le) E
  have hB : Pr{let y ← uState}[(∃ o ∈ E, PcsQuotient.EndToEnd.digestOf y = PcsQuotient.EndToEnd.digestOf o.2) ∨
      (∃ o ∈ E, ∃ b, o.1 = parIn (PcsQuotient.EndToEnd.digestOf y) b) ∨
        ∃ b ∈ R, digestBytes (PcsQuotient.EndToEnd.digestOf y) = b] ≤
      (2 * E.length + R.length) * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
    refine (prEvent_or_le _ _ _).trans (le_trans (add_le_add le_rfl (prEvent_or_le _ _ _)) ?_)
    have h1 := prEvent_exists_mem_le' uState (fun y (o : KeccakState × KeccakState) ↦
      PcsQuotient.EndToEnd.digestOf y = PcsQuotient.EndToEnd.digestOf o.2) _ (fun o ↦ (prEvent_digestOf_eq _).le) E
    have h2 := prEvent_exists_mem_le' uState (fun y (o : KeccakState × KeccakState) ↦
      ∃ b, o.1 = parIn (PcsQuotient.EndToEnd.digestOf y) b) _ (fun o ↦ prEvent_parIn_left o.1) E
    have h3 : Pr{let y ← uState}[∃ b ∈ R, digestBytes (PcsQuotient.EndToEnd.digestOf y) = b] ≤
        R.length * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
      refine prEvent_exists_mem_le' uState (fun y (b : List UInt8) ↦
        digestBytes (PcsQuotient.EndToEnd.digestOf y) = b) _ (fun b ↦ ?_) R
      by_cases hb : ∃ d, digestBytes d = b
      · obtain ⟨d, rfl⟩ := hb
        rw [← prEvent_digestOf_eq d]
        exact prEvent_mono _ _ _ fun y h ↦ digestBytes_injective h
      · push Not at hb
        rw [(prEvent_eq_zero_iff _ _).2 fun y _ h ↦ hb _ h]
        exact zero_le
    calc _ ≤ (E.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + ((E.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ +
          R.length * ((2 : ℝ≥0∞) ^ 256)⁻¹) := add_le_add h1 (add_le_add h2 h3)
      _ = _ := by ring
  calc _ ≤ (E.length + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹ + (2 * E.length + R.length) * ((2 : ℝ≥0∞) ^ 256)⁻¹ :=
        add_le_add hA hB
    _ = _ := add_comm _ _

theorem noCollB_cons {E : Edges} (h : NoCollB R B E) {e : KeccakState × KeccakState} (he : GoodB R e E) :
    NoCollB R B (e :: E) := by
  obtain ⟨N, rfl, hN⟩ := h
  exact ⟨e :: N, rfl, he, hN⟩

/-- **A fresh answer keeps `NoCollB`**, but with probability `δB N R`. -/
theorem prEvent_not_noCollB_edgePerm (E : Edges) (a : A) (hE : NoCollB R B E) (N : ℕ) (hN : E.length ≤ N)
    (hl : 2 * E.length ≤ Fintype.card KeccakState) (x : KeccakState) :
    Pr{let p ← (edgePerm x).run (E, a)}[¬ NoCollB R B p.2.1] ≤ δB N R := by
  classical
  rw [edgePerm_run]
  cases hx : forwardLookup E x with
  | some y =>
    rw [lazy_run_some hx, map_pure]
    refine le_trans (le_of_eq ((prEvent_eq_zero_iff _ _).2 fun p hp h ↦ ?_)) zero_le
    rw [support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact h hE
  | none =>
    rw [lazy_run_none hx, Functor.map_map, prEvent_map]
    have hlen : 2 * (E.map Prod.snd).length ≤ Fintype.card KeccakState := by simpa using hl
    refine (prEvent_mono _ _ (fun y ↦ ¬ GoodB R (x, y) E) fun y h hg ↦ h (noCollB_cons hE hg)).trans
      ((prEvent_uniformAvoiding_le_two _ hlen _).trans ?_)
    refine (mul_le_mul_right (prEvent_not_goodB x E) 2).trans ?_
    unfold δB
    have h1 : (2 * (E.length : ℝ≥0∞) + R.length) ≤ 2 * N + R.length := by
      gcongr
    have h2 : ((E.length : ℝ≥0∞) + 1) ≤ N + 1 := add_le_add ((Nat.cast_le (α := ℝ≥0∞)).2 hN) le_rfl
    gcongr

theorem nciB_edgePerm {N : ℕ} (hN : 2 * N ≤ Fintype.card KeccakState) (x : KeccakState) :
    NCI (A := A) (NoCollB R B) (δB N R) N (edgePerm x) 1 := by
  refine ⟨addsS_edgePerm x, fun s hs hl ↦ ?_⟩
  obtain ⟨E, a⟩ := s
  simp only at hs hl
  refine (prEvent_not_noCollB_edgePerm E a hs N (by omega) (by omega) x).trans ?_
  rw [Nat.cast_one, one_mul]

theorem nciB_absorbWith {N : ℕ} (hN : 2 * N ≤ Fintype.card KeccakState) :
    ∀ (b : ℕ) (st : KeccakState) (d : List UInt8),
      NCI (A := A) (NoCollB R B) (δB N R) N (absorbWith edgePerm b st d) (b + 1)
  | 0, _, _ => nciB_edgePerm hN _
  | b + 1, _, _ => ((nciB_edgePerm hN _).bind fun _ ↦ nciB_absorbWith hN b _ _).mono (by omega)

theorem nciB_keccak {N : ℕ} (hN : 2 * N ≤ Fintype.card KeccakState) (d : List UInt8) :
    NCI (A := A) (NoCollB R B) (δB N R) N (KeccakHash.keccak256With edgePerm d) (d.length / rate + 1) :=
  ((nciB_absorbWith hN _ _ _).bind fun _ ↦ nci_pure _).mono (by omega)

theorem nciB_parentsM {N : ℕ} (hN : 2 * N ≤ Fintype.card KeccakState) (lv : Array Digest) (k : ℕ) :
    NCI (A := A) (NoCollB R B) (δB N R) N (parentsM edgePerm lv k) k := by
  unfold parentsM
  refine (NCI.arrayMapM _ 1 (fun j ↦ (nciB_keccak hN _).mono ?_) _).mono (by simp)
  simp [digestBytes_len, rate]

theorem nciB_lowM {N : ℕ} (hN : 2 * N ≤ Fintype.card KeccakState) :
    ∀ (j : ℕ) (lv : Array Digest), NCI (A := A) (NoCollB R B) (δB N R) N (Coins.lowM edgePerm j lv) (2 ^ (j + 1))
  | 0, lv => (nci_pure _).mono (by omega)
  | j + 1, lv => by
    unfold Coins.lowM
    exact ((nciB_parentsM hN lv _).bind fun up ↦ (nciB_lowM hN j up).bind fun _ ↦ nci_pure _).mono
      (by rw [pow_succ]; omega)

theorem nciB_leafDigs {N : ℕ} (hN : 2 * N ≤ Fintype.card KeccakState) (n : ℕ) (t : Table n) :
    NCI (A := A) (NoCollB R B) (δB N R) N (Coins.leafDigs edgePerm n t) (2 ^ (n - 6 + 1) * 4) := by
  unfold Coins.leafDigs
  refine (NCI.arrayMapM _ 4 (fun i ↦ (nciB_keccak hN _).mono ?_) _).mono (by simp)
  rw [E2ECompleteness.Pcs.Cost.length_flatMap_kBytes]
  simp [Coins.rowsOf, rate]

/-- **Level 0's leaves and lower levels keep `NoCollB`**, but with probability `K0 n · δB`. -/
theorem nciB_level0 {N : ℕ} (hN : 2 * N ≤ Fintype.card KeccakState) (n : ℕ) (t : Table n) :
    NCI (A := A) (NoCollB R B) (δB N R) N
      (Coins.leafDigs edgePerm n t >>= fun dg ↦ Coins.lowM edgePerm (n - 6) dg) (K0 n) := by
  unfold K0
  exact (nciB_leafDigs hN n t).bind fun dg ↦ nciB_lowM hN _ dg

end

end V5zCore.PlainZkTable.CoinsAlt
