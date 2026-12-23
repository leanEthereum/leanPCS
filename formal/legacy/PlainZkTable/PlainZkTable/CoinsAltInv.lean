-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: level 1's top call left untracked). The lazily
-- sampled permutation is leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `Statement/RandomPermutation.lean`).
import PlainZkTable.CoinsAltTop1Ideal

/-!
# Fresh capacities above a base

**`Good e older`**: the answer of the edge `e` has a non-zero capacity (lanes `17 … 24`), a capacity (lanes
`17 … 24`) no older answer has, and a capacity (lanes `16 … 24`) that neither its own input nor an older input has.
**`InvFrom B E`**: `E` is `N ++ B` with every edge of `N` good over the edges after it (`InvN`); the base `B` is
unconstrained (any start state).

* **`InvN.unique`**: above the base, an answer's capacity (lanes `17 … 24`) is carried by its edge alone.
* A fresh answer (`edgePerm`) or an ideal answer (`idealPerm`) keeps `InvFrom B` but with probability `δI N`
  (`2 ((N + 1) 2^-512 + (N + 1) 2^-576)`) at most `N` edges; along a computation of at most `k` calls, `k δI N`
  (`NCI`, after `NC`).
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

variable {A γ δ' : Type}

/-! ## Good edges -/

/-- Two states agree on the lanes `k … 24`. -/
def CapEq (k : ℕ) (a b : KeccakState) : Prop := ∀ j : Fin 25, k ≤ j.val → a[j] = b[j]

theorem CapEq.symm {k : ℕ} {a b : KeccakState} (h : CapEq k a b) : CapEq k b a := fun j hj ↦ (h j hj).symm

theorem CapEq.trans {k : ℕ} {a b c : KeccakState} (h : CapEq k a b) (h' : CapEq k b c) : CapEq k a c :=
  fun j hj ↦ (h j hj).trans (h' j hj)

theorem CapEq.mono {k k' : ℕ} {a b : KeccakState} (h : CapEq k a b) (hk : k ≤ k') : CapEq k' a b :=
  fun j hj ↦ h j (by omega)

/-- **A good edge over the older edges**. -/
def Good (e : KeccakState × KeccakState) (older : Edges) : Prop :=
  ¬ capZ e.2 ∧ (∀ o ∈ older, ¬ CapEq 17 e.2 o.2) ∧ ¬ CapEq 16 e.2 e.1 ∧ (∀ o ∈ older, ¬ CapEq 16 e.2 o.1)

/-- **Every edge of `N` good over the edges after it**, above the base `B`. -/
def InvN : Edges → Edges → Prop
  | [], _ => True
  | e :: N, B => Good e (N ++ B) ∧ InvN N B

/-- **`E` is good edges above the base `B`.** -/
def InvFrom (B E : Edges) : Prop := ∃ N, E = N ++ B ∧ InvN N B

theorem invFrom_base (B : Edges) : InvFrom B B := ⟨[], rfl, trivial⟩

theorem InvN.append_cons : ∀ {M : Edges} {e : KeccakState × KeccakState} {C B : Edges}, InvN (M ++ e :: C) B →
    Good e (C ++ B) ∧ InvN C B
  | [], _, _, _, h => h
  | _ :: M, _, _, _, h => InvN.append_cons (M := M) h.2

theorem capZ_of_capEq {a b : KeccakState} (h : CapEq 17 a b) (hb : capZ b) : capZ a :=
  fun j hj ↦ (h j hj).trans (hb j hj)

/-- **Above the base, a capacity is carried by one edge**: an edge of `N` and any edge with the same answer
capacity (lanes `17 … 24`) are equal. -/
theorem InvN.unique : ∀ {N B : Edges}, InvN N B → ∀ {e' e : KeccakState × KeccakState}, e' ∈ N → e ∈ N ++ B →
    CapEq 17 e.2 e'.2 → e = e'
  | [], _, _, _, _, he', _, _ => absurd he' (List.not_mem_nil)
  | a :: N, B, h, e', e, he', he, hc => by
    rcases List.mem_cons.1 he' with h1 | h1
    · subst h1
      rcases List.mem_cons.1 he with h2 | h2
      · exact h2
      · exact absurd hc.symm (h.1.2.1 e h2)
    · rcases List.mem_cons.1 he with h2 | h2
      · subst h2
        exact absurd hc (h.1.2.1 e' (List.mem_append_left _ h1))
      · exact InvN.unique h.2 h1 h2 hc

/-! ## One answer -/

/-- The per-call bound at `N` edges. -/
def δI (N : ℕ) : ℝ≥0∞ := 2 * ((N + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹ + (N + 1) * pcap)

theorem prEvent_capEq17 (g : KeccakState) :
    Pr{let y ← uState}[CapEq 17 y g] = ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
  have h := prEvent_uState_fixed (fun i ↦ 17 ≤ i) fun j ↦ g[j]
  have hc : (Finset.univ.filter fun j : Fin 25 ↦ ¬ 17 ≤ j.val).card = 17 := by decide
  rw [hc, nInv_eq, ← pow_mul, show (1600 : ℕ) = 64 * 17 + 512 by norm_num, pow_add,
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul] at h
  exact h

theorem prEvent_capEq16 (g : KeccakState) : Pr{let y ← uState}[CapEq 16 y g] = pcap := prEvent_cap g

/-- **A uniform answer is good** but with probability `(|E| + 1) 2^-512 + (|E| + 1) 2^-576`. -/
theorem prEvent_not_good (x : KeccakState) (E : Edges) :
    Pr{let y ← uState}[¬ Good (x, y) E] ≤ (E.length + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹ + (E.length + 1) * pcap := by
  classical
  have hev : ∀ y, ¬ Good (x, y) E → ((capZ y ∨ ∃ o ∈ E, CapEq 17 y o.2) ∨ (CapEq 16 y x ∨ ∃ o ∈ E, CapEq 16 y o.1)) :=
    fun y hy ↦ by
      unfold Good at hy
      by_contra hc
      push Not at hc
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc
      exact hy ⟨h1, fun o ho ↦ h2 o ho, h3, fun o ho ↦ h4 o ho⟩
  refine (prEvent_mono _ _ _ hev).trans ((prEvent_or_le _ _ _).trans (add_le_add ?_ ?_))
  · refine (prEvent_or_le _ _ _).trans ?_
    rw [prEvent_capZ, add_mul, one_mul, add_comm]
    gcongr
    exact prEvent_exists_mem_le' uState (fun y (o : KeccakState × KeccakState) ↦ CapEq 17 y o.2) _
      (fun o ↦ (prEvent_capEq17 _).le) E
  · refine (prEvent_or_le _ _ _).trans ?_
    rw [prEvent_capEq16, add_mul, one_mul, add_comm]
    gcongr
    exact prEvent_exists_mem_le' uState (fun y (o : KeccakState × KeccakState) ↦ CapEq 16 y o.1) _
      (fun o ↦ (prEvent_capEq16 _).le) E

theorem invFrom_cons {B E : Edges} (h : InvFrom B E) {e : KeccakState × KeccakState} (he : Good e E) :
    InvFrom B (e :: E) := by
  obtain ⟨N, rfl, hN⟩ := h
  exact ⟨e :: N, rfl, he, hN⟩

theorem le_δI {N : ℕ} {E : Edges} (hE : E.length ≤ N) :
    (E.length + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹ + (E.length + 1) * pcap ≤ δI N := by
  have : ((E.length : ℝ≥0∞) + 1) ≤ N + 1 := add_le_add ((Nat.cast_le (α := ℝ≥0∞)).2 hE) le_rfl
  unfold δI
  calc _ ≤ ((N : ℝ≥0∞) + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹ + (N + 1) * pcap := by gcongr
    _ ≤ _ := by rw [two_mul]; exact le_add_self

/-- **A fresh answer keeps `InvFrom B`**, but with probability `δI N`. -/
theorem prEvent_not_invFrom_edgePerm (B E : Edges) (a : A) (hE : InvFrom B E) (N : ℕ) (hN : E.length ≤ N)
    (hl : 2 * E.length ≤ Fintype.card KeccakState) (x : KeccakState) :
    Pr{let p ← (edgePerm x).run (E, a)}[¬ InvFrom B p.2.1] ≤ δI N := by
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
    refine (prEvent_mono _ _ (fun y ↦ ¬ Good (x, y) E) fun y h hg ↦ h (invFrom_cons hE hg)).trans
      ((prEvent_uniformAvoiding_le_two _ hlen _).trans ?_)
    refine (mul_le_mul_right (prEvent_not_good x E) 2).trans ?_
    have := le_δI (N := N) hN
    unfold δI at this ⊢
    calc 2 * ((E.length + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹ + (E.length + 1) * pcap)
        ≤ 2 * (((N : ℝ≥0∞) + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹ + (N + 1) * pcap) := by
          have h' : ((E.length : ℝ≥0∞) + 1) ≤ N + 1 := add_le_add ((Nat.cast_le (α := ℝ≥0∞)).2 hN) le_rfl
          gcongr
      _ = _ := rfl

/-- **An ideal answer keeps `InvFrom B`**, but with probability `δI N / 2`. -/
theorem prEvent_not_invFrom_idealPerm (B E : Edges) (a : A) (hE : InvFrom B E) (N : ℕ) (hN : E.length ≤ N)
    (x : KeccakState) :
    Pr{let p ← (idealPerm x).run (E, a)}[¬ InvFrom B p.2.1] ≤ δI N := by
  classical
  rw [idealPerm_run', prEvent_map]
  refine (prEvent_mono _ _ (fun y ↦ ¬ Good (x, y) E) fun y h hg ↦ h (invFrom_cons hE hg)).trans
    ((prEvent_not_good x E).trans ((le_δI hN).trans ?_))
  unfold δI
  rw [two_mul]

/-! ## Along a computation -/

/-- **`m` makes at most `k` calls and breaks `I` with probability at most `k δ`**, from any state with `I` of at
most `N - k` edges. -/
def NCI (I : Edges → Prop) (δ : ℝ≥0∞) (N : ℕ) (m : StateT (Edges × A) ProbComp γ) (k : ℕ) : Prop :=
  AddsS m k ∧ ∀ s : Edges × A, I s.1 → s.1.length + k ≤ N → Pr{let p ← m.run s}[¬ I p.2.1] ≤ k * δ

variable {I : Edges → Prop} {δ : ℝ≥0∞} {N : ℕ}

theorem NCI.mono {m : StateT (Edges × A) ProbComp γ} {k k' : ℕ} (h : NCI I δ N m k) (hk : k ≤ k') :
    NCI I δ N m k' :=
  ⟨h.1.mono hk, fun s hs hl ↦ (h.2 s hs (by omega)).trans (by gcongr)⟩

theorem nci_pure (b : γ) : NCI (A := A) I δ N (pure b) 0 := by
  refine ⟨addsS_pure b, fun s hs _ ↦ ?_⟩
  simp [hs]

theorem NCI.bind {m : StateT (Edges × A) ProbComp γ} {k : γ → StateT (Edges × A) ProbComp δ'} {a c : ℕ}
    (hm : NCI I δ N m a) (hk : ∀ b, NCI I δ N (k b) c) : NCI I δ N (m >>= k) (a + c) := by
  classical
  refine ⟨hm.1.bind fun b ↦ (hk b).1, fun s hs hl ↦ ?_⟩
  rw [StateT.run_bind, prEvent_bind_eq_tsum]
  calc ∑' q, Pr{let y ← m.run s}[y = q] * Pr{let p ← (k q.1).run q.2}[¬ I p.2.1]
      ≤ ∑' q, Pr{let y ← m.run s}[y = q] * ((if I q.2.1 then 0 else 1) + c * δ) := by
        refine tsum_le_of_support _ _ _ fun q hq ↦ ?_
        split_ifs with hq'
        · rw [zero_add]
          exact (hk q.1).2 q.2 hq' (by have := hm.1 s q hq; omega)
        · exact le_add_right prEvent_le_one'
    _ = Pr{let q ← m.run s}[¬ I q.2.1] + c * δ := by
        rw [tsum_add_const]
        congr 1
        rw [prEvent_eq_tsum_ite]
        exact tsum_congr fun q ↦ by split_ifs <;> simp_all
    _ ≤ a * δ + c * δ := add_le_add (hm.2 s hs (by omega)) le_rfl
    _ = ((a + c : ℕ) : ℝ≥0∞) * δ := by push_cast; ring

theorem NCI.map {m : StateT (Edges × A) ProbComp γ} {a : ℕ} (hm : NCI I δ N m a) (f : γ → δ') :
    NCI I δ N (f <$> m) a := by
  rw [map_eq_bind_pure_comp]
  exact (hm.bind fun _ ↦ nci_pure _).mono (by omega)

theorem NCI.listMapM {ε : Type} (f : ε → StateT (Edges × A) ProbComp γ) (a : ℕ) (hf : ∀ b, NCI I δ N (f b) a) :
    ∀ l : List ε, NCI I δ N (l.mapM f) (l.length * a)
  | [] => by simpa using nci_pure (A := A) (I := I) (δ := δ) (N := N) []
  | b :: l => by
    rw [List.mapM_cons]
    exact ((hf b).bind fun _ ↦ (NCI.listMapM f a hf l).bind fun _ ↦ nci_pure _).mono
      (by simp; ring_nf; omega)

theorem NCI.arrayMapM {ε : Type} (f : ε → StateT (Edges × A) ProbComp γ) (a : ℕ) (hf : ∀ b, NCI I δ N (f b) a)
    (l : Array ε) : NCI I δ N (l.mapM f) (l.size * a) := by
  rw [Array.mapM_eq_mapM_toList]
  exact ((NCI.listMapM f a hf l.toList).map _).mono (by simp)

/-! ## `InvFrom B` along the permutation's calls -/

variable {B : Edges}

theorem nci_edgePerm (hN : 2 * N ≤ Fintype.card KeccakState) (x : KeccakState) :
    NCI (A := A) (InvFrom B) (δI N) N (edgePerm x) 1 := by
  refine ⟨addsS_edgePerm x, fun s hs hl ↦ ?_⟩
  obtain ⟨E, a⟩ := s
  simp only at hs hl
  refine (prEvent_not_invFrom_edgePerm B E a hs N (by omega) (by omega) x).trans ?_
  rw [Nat.cast_one, one_mul]

theorem nci_idealPerm (x : KeccakState) : NCI (A := A) (InvFrom B) (δI N) N (idealPerm x) 1 := by
  refine ⟨addsS_idealPerm x, fun s hs hl ↦ ?_⟩
  obtain ⟨E, a⟩ := s
  simp only at hs hl
  refine (prEvent_not_invFrom_idealPerm B E a hs N (by omega) x).trans ?_
  rw [Nat.cast_one, one_mul]

theorem nci_absorbWith (hN : 2 * N ≤ Fintype.card KeccakState) :
    ∀ (b : ℕ) (st : KeccakState) (d : List UInt8),
      NCI (A := A) (InvFrom B) (δI N) N (absorbWith edgePerm b st d) (b + 1)
  | 0, _, _ => nci_edgePerm hN _
  | b + 1, _, _ => ((nci_edgePerm hN _).bind fun _ ↦ nci_absorbWith hN b _ _).mono (by omega)

theorem nci_keccak (hN : 2 * N ≤ Fintype.card KeccakState) (d : List UInt8) :
    NCI (A := A) (InvFrom B) (δI N) N (KeccakHash.keccak256With edgePerm d) (d.length / rate + 1) :=
  ((nci_absorbWith hN _ _ _).bind fun _ ↦ nci_pure _).mono (by omega)

theorem nci_parentsM (hN : 2 * N ≤ Fintype.card KeccakState) (lv : Array Digest) (k : ℕ) :
    NCI (A := A) (InvFrom B) (δI N) N (parentsM edgePerm lv k) k := by
  unfold parentsM
  refine (NCI.arrayMapM _ 1 (fun j ↦ (nci_keccak hN _).mono ?_) _).mono (by simp)
  simp [digestBytes_len, rate]

theorem nci_lowM (hN : 2 * N ≤ Fintype.card KeccakState) :
    ∀ (j : ℕ) (lv : Array Digest), NCI (A := A) (InvFrom B) (δI N) N (Coins.lowM edgePerm j lv) (2 ^ (j + 1))
  | 0, lv => (nci_pure _).mono (by omega)
  | j + 1, lv => by
    unfold Coins.lowM
    exact ((nci_parentsM hN lv _).bind fun up ↦ (nci_lowM hN j up).bind fun _ ↦ nci_pure _).mono
      (by rw [pow_succ]; omega)

/-- **Level 1's leaf digests**: rows of at most `48` words, three calls each. -/
theorem nci_leafDigestsM (hN : 2 * N ≤ Fintype.card KeccakState) (h : ℕ) (w : Word) (hw : ∀ i, (w i).length ≤ 48) :
    NCI (A := A) (InvFrom B) (δI N) N (leafDigestsM edgePerm h w) (2 ^ h * 3) := by
  unfold leafDigestsM
  refine (NCI.arrayMapM _ 3 (fun i ↦ (nci_keccak hN _).mono ?_) _).mono (by simp)
  rw [E2ECompleteness.Pcs.Cost.length_flatMap_kBytes]
  have := hw i
  simp only [rate]
  omega

end

end V5zCore.PlainZkTable.CoinsAlt
