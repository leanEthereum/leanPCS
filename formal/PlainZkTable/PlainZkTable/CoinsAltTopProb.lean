-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `TopFresh0`). The lazily sampled permutation is
-- leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `Statement/RandomPermutation.lean`).
import PlainZkTable.CoinsAltCost

/-!
# Collision-free edges in the lazily sampled permutation

**`NoColl R E`**: the answers of the edges `E` have pairwise distinct digests (`digestOf`, lanes `0 … 3`), none has its
capacity lanes `17 … 24` all zero, and none's digest bytes is one of the byte strings `R`. A fresh answer is uniform
among the unused states, so it breaks `NoColl` with probability at most `2 ((|E| + |R|) 2^-256 + 2^-512)`
(`prEvent_not_noColl_edgePerm`); along a computation of at most `k` calls from a collision-free state of at most
`N - k` edges, at most `k` times that (`NC`, `NC.bind`, `NC.mapM`, `nc_keccak`).
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover PcsQuotient
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open scoped ENNReal

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

noncomputable section

variable {A γ δ : Type}

/-! ## Lanes -/

/-- The capacity lanes `17 … 24` are zero. -/
def capZ (y : KeccakState) : Prop := ∀ j : Fin 25, 17 ≤ j.val → y[j] = 0

/-- **Collision-free edges**: the answers' digests pairwise distinct, no answer with a zero capacity, no answer's
digest bytes in `R`. -/
def NoColl (R : List (List UInt8)) (E : Edges) : Prop :=
  (∀ e ∈ E, ¬ capZ e.2) ∧
    (∀ e ∈ E, ∀ e' ∈ E, PcsQuotient.EndToEnd.digestOf e.2 = PcsQuotient.EndToEnd.digestOf e'.2 → e = e') ∧
    (∀ e ∈ E, ∀ b ∈ R, digestBytes (PcsQuotient.EndToEnd.digestOf e.2) ≠ b)

theorem noColl_nil (R : List (List UInt8)) : NoColl R [] := by simp [NoColl]

/-- A uniform state with the lanes `P` fixed. -/
theorem prEvent_uState_fixed (P : ℕ → Prop) [DecidablePred P] (g : Fin 25 → UInt64) :
    Pr{let y ← uState}[∀ j : Fin 25, P j.val → y[j] = g j] =
      ((2 : ℝ≥0∞) ^ 64) ^ (Finset.univ.filter fun j : Fin 25 ↦ ¬ P j.val).card * nInv := by
  classical
  have h := prEvent_uState_lanes fun j ↦ if P j.val then {g j} else Finset.univ
  have hc : ∀ j : Fin 25, (((if P j.val then {g j} else Finset.univ : Finset UInt64).card : ℕ) : ℝ≥0∞) =
      if P j.val then 1 else (2 : ℝ≥0∞) ^ 64 := fun j ↦ by
    split_ifs
    · rw [Finset.card_singleton, Nat.cast_one]
    · exact card_univ_u64
  simp only [hc] at h
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const] at h
  rw [← h]
  refine prEvent_congr_of_support _ _ _ fun y _ ↦ ⟨fun h1 j ↦ ?_, fun h1 j hj ↦ ?_⟩
  · split_ifs with hj
    · exact Finset.mem_singleton.2 (h1 j hj)
    · exact Finset.mem_univ _
  · simpa [hj] using h1 j

theorem prEvent_digestOf_eq (d : Digest) :
    Pr{let y ← uState}[PcsQuotient.EndToEnd.digestOf y = d] = ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have h := prEvent_uState_fixed (fun i ↦ i < 4) fun j ↦ d.toList.getD j.val 0
  have hc : (Finset.univ.filter fun j : Fin 25 ↦ ¬ j.val < 4).card = 21 := by decide
  rw [hc, nInv_eq, ← pow_mul, show (1600 : ℕ) = 64 * 21 + 256 by norm_num, pow_add,
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul] at h
  rw [← h]
  refine prEvent_congr_of_support _ _ _ fun y _ ↦ ⟨fun h1 j hj ↦ ?_, fun h1 ↦ ?_⟩
  · subst h1
    obtain ⟨j, hj'⟩ := j
    simp only at hj
    interval_cases j <;> simp [PcsQuotient.EndToEnd.digestOf, LeanVM.Rpm.lane_eq_getElem]
  · apply Vector.ext
    intro i hi
    have := h1 ⟨i, by omega⟩ hi
    interval_cases i <;> simpa [PcsQuotient.EndToEnd.digestOf, LeanVM.Rpm.lane_eq_getElem] using this

theorem prEvent_capZ : Pr{let y ← uState}[capZ y] = ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
  have h := prEvent_uState_fixed (fun i ↦ 17 ≤ i) fun _ ↦ 0
  have hc : (Finset.univ.filter fun j : Fin 25 ↦ ¬ 17 ≤ j.val).card = 17 := by decide
  rw [hc, nInv_eq, ← pow_mul, show (1600 : ℕ) = 64 * 17 + 512 by norm_num, pow_add,
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul] at h
  exact h

/-! ## A fresh answer -/

theorem prEvent_exists_mem_le' {ι : Type} (D : ProbComp KeccakState) (P : KeccakState → ι → Prop) (p : ℝ≥0∞)
    (hP : ∀ e, Pr{let u ← D}[P u e] ≤ p) :
    ∀ l : List ι, Pr{let u ← D}[∃ e ∈ l, P u e] ≤ l.length * p
  | [] => by rw [(prEvent_eq_zero_iff _ _).2 fun _ _ ⟨e, he, _⟩ ↦ List.not_mem_nil he]; exact zero_le
  | a :: l => by
    calc Pr{let u ← D}[∃ e ∈ a :: l, P u e] ≤ Pr{let u ← D}[P u a ∨ ∃ e ∈ l, P u e] :=
          prEvent_mono _ _ _ fun u ⟨e, he, h⟩ ↦ by
            rcases List.mem_cons.1 he with rfl | he
            · exact Or.inl h
            · exact Or.inr ⟨e, he, h⟩
      _ ≤ p + l.length * p := (prEvent_or_le _ _ _).trans (add_le_add (hP a) (prEvent_exists_mem_le' D P p hP l))
      _ = (a :: l).length * p := by rw [List.length_cons, Nat.cast_succ]; ring


theorem card_avoid_ge (l : List KeccakState) :
    Fintype.card KeccakState ≤ Fintype.card {y // y ∉ l} + l.length := by
  have h1 := Fintype.card_subtype_compl (fun y : KeccakState ↦ y ∈ l)
  have h2 : Fintype.card {y // y ∈ l} ≤ l.length := by
    rw [Fintype.card_subtype]
    refine (Finset.card_le_card fun y hy ↦ ?_).trans (List.toFinset_card_le l)
    simp only [Finset.mem_filter] at hy
    exact List.mem_toFinset.2 hy.2
  have h3 : Fintype.card {y // y ∈ l} ≤ Fintype.card KeccakState := Fintype.card_subtype_le _
  omega

theorem inv_le_two_inv {c N : ℝ≥0∞} (h : N ≤ 2 * c) : c⁻¹ ≤ 2 * N⁻¹ := by
  calc c⁻¹ = 2 * (2 * c)⁻¹ := by
        rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * N⁻¹ := mul_le_mul_right (ENNReal.inv_le_inv.2 h) 2

/-- **A draw avoiding few states is at most twice as likely as a uniform one**, on every event. -/
theorem prEvent_uniformAvoiding_le_two (l : List KeccakState) (hl : 2 * l.length ≤ Fintype.card KeccakState)
    (P : KeccakState → Prop) :
    Pr{let y ← uniformAvoiding (l)}[P y] ≤ 2 * Pr{let y ← uState}[P y] := by
  have := Classical.decPred P
  have hN : 0 < Fintype.card KeccakState := Fintype.card_pos
  have hex : ∃ y, y ∉ l := by
    by_contra h
    push Not at h
    have := card_avoid_ge l
    have h0 : Fintype.card {y // y ∉ l} = 0 := Fintype.card_eq_zero_iff.2 ⟨fun y ↦ y.2 (h y.1)⟩
    omega
  rw [prEvent_eq_tsum_ite, prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z ↦ ?_
  split_ifs with hz
  · by_cases hzl : z ∈ l
    · rw [MerkleHide.prEvent_uniformAvoiding_of_mem l z hzl hex]; exact zero_le
    · rw [MerkleHide.prEvent_uniformAvoiding_of_not_mem l z hzl, prEvent_uState]
      have hc := card_avoid_ge l
      refine inv_le_two_inv ?_
      rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
      rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card] at hc
      rw [Fintype.card_eq_nat_card] at hl
      exact_mod_cast (by omega : Nat.card KeccakState ≤ 2 * Nat.card {y // y ∉ l})
  · simp

/-- **A fresh answer keeps the edges collision-free**, but with probability `2 ((|E| + |R|) 2^-256 + 2^-512)`. -/
theorem prEvent_not_noColl_edgePerm (R : List (List UInt8)) (E : Edges) (a : A) (hE : NoColl R E)
    (hl : 2 * E.length ≤ Fintype.card KeccakState) (x : KeccakState) :
    Pr{let p ← (edgePerm x).run (E, a)}[¬ NoColl R p.2.1] ≤
      2 * ((E.length + R.length) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + ((2 : ℝ≥0∞) ^ 512)⁻¹) := by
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
    have hev : ∀ y, ¬ NoColl R ((x, y) :: E) → capZ y ∨
        (∃ e ∈ E, PcsQuotient.EndToEnd.digestOf y = PcsQuotient.EndToEnd.digestOf e.2) ∨
        ∃ b ∈ R, digestBytes (PcsQuotient.EndToEnd.digestOf y) = b := by
      intro y hy
      by_contra hc
      push Not at hc
      obtain ⟨h1, h2, h3⟩ := hc
      apply hy
      refine ⟨fun e he ↦ ?_, fun e he e' he' hd ↦ ?_, fun e he b hb ↦ ?_⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact h1
        · exact hE.1 e he
      · rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
        · rfl
        · exact absurd hd (h2 e' he')
        · exact absurd hd.symm (h2 e he)
        · exact hE.2.1 e he e' he' hd
      · rcases List.mem_cons.1 he with rfl | he
        · exact h3 b hb
        · exact hE.2.2 e he b hb
    have hlen : 2 * (E.map Prod.snd).length ≤ Fintype.card KeccakState := by simpa using hl
    refine (prEvent_mono _ _ _ fun y h ↦ hev y h).trans ((prEvent_uniformAvoiding_le_two _ hlen _).trans ?_)
    gcongr
    refine (prEvent_or_le _ _ _).trans ?_
    rw [prEvent_capZ, add_comm]
    gcongr
    refine (prEvent_or_le _ _ _).trans ?_
    rw [add_mul]
    gcongr
    · exact prEvent_exists_mem_le' uState (fun y (e : KeccakState × KeccakState) ↦
        PcsQuotient.EndToEnd.digestOf y = PcsQuotient.EndToEnd.digestOf e.2) _ (fun e ↦ (prEvent_digestOf_eq _).le) E
    · refine prEvent_exists_mem_le' uState (fun y (b : List UInt8) ↦
        digestBytes (PcsQuotient.EndToEnd.digestOf y) = b) _ (fun b ↦ ?_) R
      by_cases hb : ∃ d, digestBytes d = b
      · obtain ⟨d, rfl⟩ := hb
        rw [← prEvent_digestOf_eq d]
        exact prEvent_mono _ _ _ fun y h ↦ digestBytes_injective h
      · push Not at hb
        rw [(prEvent_eq_zero_iff _ _).2 fun y _ h ↦ hb _ h]
        exact zero_le

/-! ## Along a computation -/

theorem prEvent_le_one' {γ : Type} {X : ProbComp γ} {P : γ → Prop} : Pr{let y ← X}[P y] ≤ 1 := by
  classical
  rw [prEvent_eq_tsum_ite]
  exact (ENNReal.tsum_le_tsum fun a ↦ by split_ifs <;> simp).trans (tsum_prEvent_eq_one X).le

/-- The per-call collision bound at `N` edges. -/
def δN (R : List (List UInt8)) (N : ℕ) : ℝ≥0∞ :=
  2 * ((N + R.length) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + ((2 : ℝ≥0∞) ^ 512)⁻¹)

/-- **`m` makes at most `k` calls and breaks collision-freeness with probability at most `k δN`**, from any
collision-free state of at most `N - k` edges. -/
def NC (R : List (List UInt8)) (N : ℕ) (m : StateT (Edges × A) ProbComp γ) (k : ℕ) : Prop :=
  AddsS m k ∧ ∀ s : Edges × A, NoColl R s.1 → s.1.length + k ≤ N →
    Pr{let p ← m.run s}[¬ NoColl R p.2.1] ≤ k * δN R N

variable {R : List (List UInt8)} {N : ℕ}

theorem NC.mono {m : StateT (Edges × A) ProbComp γ} {k k' : ℕ} (h : NC R N m k) (hk : k ≤ k') : NC R N m k' :=
  ⟨h.1.mono hk, fun s hs hl ↦ (h.2 s hs (by omega)).trans (by gcongr)⟩

theorem nc_pure (b : γ) : NC (A := A) R N (pure b) 0 := by
  refine ⟨addsS_pure b, fun s hs _ ↦ ?_⟩
  simp [hs]

theorem nc_edgePerm (hN : 2 * N ≤ Fintype.card KeccakState) (x : KeccakState) :
    NC (A := A) R N (edgePerm x) 1 := by
  refine ⟨addsS_edgePerm x, fun s hs hl ↦ ?_⟩
  obtain ⟨E, a⟩ := s
  refine (prEvent_not_noColl_edgePerm R E a hs (by simp at hl; omega) x).trans ?_
  rw [Nat.cast_one, one_mul, δN]
  gcongr
  simp at hl
  exact_mod_cast (by omega : E.length ≤ N)

theorem NC.bind {m : StateT (Edges × A) ProbComp γ} {k : γ → StateT (Edges × A) ProbComp δ} {a c : ℕ}
    (hm : NC R N m a) (hk : ∀ b, NC R N (k b) c) : NC R N (m >>= k) (a + c) := by
  classical
  refine ⟨hm.1.bind fun b ↦ (hk b).1, fun s hs hl ↦ ?_⟩
  rw [StateT.run_bind, prEvent_bind_eq_tsum]
  calc ∑' q, Pr{let y ← m.run s}[y = q] * Pr{let p ← (k q.1).run q.2}[¬ NoColl R p.2.1]
      ≤ ∑' q, Pr{let y ← m.run s}[y = q] * ((if NoColl R q.2.1 then 0 else 1) + c * δN R N) := by
        refine tsum_le_of_support _ _ _ fun q hq ↦ ?_
        split_ifs with hq'
        · rw [zero_add]
          exact (hk q.1).2 q.2 hq' (by have := hm.1 s q hq; omega)
        · exact le_add_right prEvent_le_one'
    _ = Pr{let q ← m.run s}[¬ NoColl R q.2.1] + c * δN R N := by
        rw [tsum_add_const]
        congr 1
        rw [prEvent_eq_tsum_ite]
        exact tsum_congr fun q ↦ by split_ifs <;> simp_all
    _ ≤ a * δN R N + c * δN R N := add_le_add (hm.2 s hs (by omega)) le_rfl
    _ = ((a + c : ℕ) : ℝ≥0∞) * δN R N := by push_cast; ring

theorem NC.map {m : StateT (Edges × A) ProbComp γ} {a : ℕ} (hm : NC R N m a) (f : γ → δ) :
    NC R N (f <$> m) a := by
  rw [map_eq_bind_pure_comp]
  exact (hm.bind fun _ ↦ nc_pure _).mono (by omega)

theorem NC.listMapM {ε : Type} (f : ε → StateT (Edges × A) ProbComp γ) (a : ℕ) (hf : ∀ b, NC R N (f b) a) :
    ∀ l : List ε, NC R N (l.mapM f) (l.length * a)
  | [] => by simpa using nc_pure (A := A) (R := R) (N := N) []
  | b :: l => by
    rw [List.mapM_cons]
    exact ((hf b).bind fun _ ↦ (NC.listMapM f a hf l).bind fun _ ↦ nc_pure _).mono
      (by simp; ring_nf; omega)

theorem NC.arrayMapM {ε : Type} (f : ε → StateT (Edges × A) ProbComp γ) (a : ℕ) (hf : ∀ b, NC R N (f b) a)
    (l : Array ε) : NC R N (l.mapM f) (l.size * a) := by
  rw [Array.mapM_eq_mapM_toList]
  exact ((NC.listMapM f a hf l.toList).map _).mono (by simp)

theorem nc_absorbWith (hN : 2 * N ≤ Fintype.card KeccakState) :
    ∀ (b : ℕ) (st : KeccakState) (d : List UInt8), NC (A := A) R N (absorbWith edgePerm b st d) (b + 1)
  | 0, _, _ => nc_edgePerm hN _
  | b + 1, _, _ => ((nc_edgePerm hN _).bind fun _ ↦ nc_absorbWith hN b _ _).mono (by omega)

theorem nc_keccak (hN : 2 * N ≤ Fintype.card KeccakState) (d : List UInt8) :
    NC (A := A) R N (KeccakHash.keccak256With edgePerm d) (d.length / rate + 1) :=
  ((nc_absorbWith hN _ _ _).bind fun _ ↦ nc_pure _).mono (by omega)

theorem nc_parentsM (hN : 2 * N ≤ Fintype.card KeccakState) (lv : Array Digest) (k : ℕ) :
    NC (A := A) R N (parentsM edgePerm lv k) k := by
  unfold parentsM
  refine (NC.arrayMapM _ 1 (fun j ↦ (nc_keccak hN _).mono ?_) _).mono (by simp)
  simp [digestBytes_len, rate]

theorem nc_lowM (hN : 2 * N ≤ Fintype.card KeccakState) :
    ∀ (j : ℕ) (lv : Array Digest), NC (A := A) R N (Coins.lowM edgePerm j lv) (2 ^ (j + 1))
  | 0, lv => (nc_pure _).mono (by omega)
  | j + 1, lv => by
    unfold Coins.lowM
    exact ((nc_parentsM hN lv _).bind fun up ↦ (nc_lowM hN j up).bind fun _ ↦ nc_pure _).mono
      (by rw [pow_succ]; omega)

theorem nc_leafDigs (hN : 2 * N ≤ Fintype.card KeccakState) (n : ℕ) (t : Table n) :
    NC (A := A) R N (Coins.leafDigs edgePerm n t) (2 ^ (n - 6 + 1) * 4) := by
  unfold Coins.leafDigs
  refine (NC.arrayMapM _ 4 (fun i ↦ (nc_keccak hN _).mono ?_) _).mono (by simp)
  rw [E2ECompleteness.Pcs.Cost.length_flatMap_kBytes]
  simp [Coins.rowsOf, rate]

end

end V5zCore.PlainZkTable.CoinsAlt
