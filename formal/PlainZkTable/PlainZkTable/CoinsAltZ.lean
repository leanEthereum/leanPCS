-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsCore`). `badB_listF_ood'` follows
-- `formal/EndToEnd/ZK/PcsBadOod.lean`'s `badB_listF_ood`.
import PlainZkTable.CoinsAltFront

/-!
# The out-of-domain point and the claim's first block, after level 0's top answer

Level 0's root is the digest of its top call's answer (`tree0_root`). The out-of-domain point's inputs are injective
in the root (`oodX_inj_root`); the claim's first block determines the root (`root_of_firstBlock`) and is never an
out-of-domain input (`firstBlock_ne_oodX`: its first byte is the version, `1`, theirs `l`). So, averaged over the
top answer, both are fresh among the edges before it except with mass `2^-192` an edge.
-/

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open FProg CProg
open scoped ENNReal

set_option autoImplicit false

noncomputable section

variable {A α β : Type}

/-! ## The root -/

theorem tree0_root (n : ℕ) (t : Array K) (r0 : List (Array Digest) × Array Digest) (yT : KeccakState)
    (hr0 : r0.1.length = n - 6) : (tree0 n t r0 yT).root = PcsQuotient.EndToEnd.digestOf yT := by
  unfold tree0 Tree.root
  rw [show n - 6 + 1 = r0.1.length + 1 by omega]
  simp [Array.getD, List.getElem_append_right]

/-! ## The claim's first block -/

theorem claimBytes_long (c : Commitment) (claim : Claim) (h : 3 ≤ claim.point.length) :
    136 ≤ (pcsClaimBytes c claim).length := by
  simp only [pcsClaimBytes, List.length_append, List.length_cons, List.length_nil, digestBytes_len]
  have he : ∀ x : E, (elementBytes x).length = 24 := fun x ↦ by
    simp [elementBytes, Transcript.beBytes, LeanVM.Rpm.wordBytes_len]
  rw [he, he, List.length_flatMap]
  simp only [he, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

theorem firstBlock_long {d : List UInt8} (h : 136 ≤ d.length) :
    Zk5FS.firstBlock d = blockIn zeroSt (d.take rate) := by
  unfold Zk5FS.firstBlock
  split_ifs with h0
  · simp [rate] at h0; omega
  · rfl

theorem firstBlock_ne_oodX (n : ℕ) (r : Digest) (j : ℕ) (c : Commitment) (claim : Claim)
    (h : 136 ≤ (pcsClaimBytes c claim).length) : Zk5FS.firstBlock (pcsClaimBytes c claim) ≠ oodX n r j := by
  intro he
  rw [firstBlock_long h, oodX] at he
  have hb := blockIn_zero_bytes he 0 (by norm_num)
  rw [padBlock_getD _ 0 (by rw [oodInput_len]; norm_num) (by rw [oodInput_len]; norm_num)] at hb
  have hO : oodTag.getD 0 0 = 108 := by decide +kernel
  have hL : 0 < oodTag.length := by decide +kernel
  have h1 : (oodInput n r j).getD 0 0 = 108 := by
    rw [← hO]; unfold oodInput
    simp only [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left hL]
  rw [h1] at hb
  simp [pcsClaimBytes, pcsVersion, rate] at hb

theorem root_of_firstBlock {c c' : Commitment} {claim claim' : Claim} (h : 136 ≤ (pcsClaimBytes c claim).length)
    (h' : 136 ≤ (pcsClaimBytes c' claim').length)
    (he : Zk5FS.firstBlock (pcsClaimBytes c claim) = Zk5FS.firstBlock (pcsClaimBytes c' claim')) :
    c.root = c'.root := by
  rw [firstBlock_long h, firstBlock_long h'] at he
  apply digestBytes_injective
  refine list_ext_getD (by rw [digestBytes_len, digestBytes_len]) fun k hk ↦ ?_
  rw [digestBytes_len] at hk
  have hb := blockIn_zero_bytes he (k + 2) (by omega)
  have hk' : k + 2 < rate := by simp [rate]; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk', ite_true] at hb
  simpa [pcsClaimBytes, List.getElem?_append_right, List.getElem?_append_left, digestBytes_len, hk,
    List.getD_eq_getElem?_getD] using hb

/-! ## Masses in the top answer -/

theorem prEvent_exists_mem_le {γ : Type} (D : ProbComp γ) (P : γ → KeccakState → Prop) (p : ℝ≥0∞)
    (hP : ∀ e, Pr{let u ← D}[P u e] ≤ p) :
    ∀ l : List KeccakState, Pr{let u ← D}[∃ e ∈ l, P u e] ≤ l.length * p
  | [] => by rw [(prEvent_eq_zero_iff _ _).2 fun _ _ ⟨e, he, _⟩ ↦ List.not_mem_nil he]; exact zero_le
  | a :: l => by
    calc Pr{let u ← D}[∃ e ∈ a :: l, P u e] ≤ Pr{let u ← D}[P u a ∨ ∃ e ∈ l, P u e] :=
          prEvent_mono _ _ _ fun u ⟨e, he, h⟩ ↦ by
            rcases List.mem_cons.1 he with rfl | he
            · exact Or.inl h
            · exact Or.inr ⟨e, he, h⟩
      _ ≤ p + l.length * p := (prEvent_or_le _ _ _).trans (add_le_add (hP a) (prEvent_exists_mem_le D P p hP l))
      _ = (a :: l).length * p := by rw [List.length_cons, Nat.cast_succ]; ring

theorem prEvent_digestOf (d : Digest) : Pr{let y ← uState}[PcsQuotient.EndToEnd.digestOf y = d] ≤ pmax := by
  have h := prEvent_uState_digest (fun d ↦ oodX 0 d 0) (oodX_inj_root 0 0) (oodX 0 d 0)
  refine le_trans (prEvent_mono _ _ (fun y ↦ oodX 0 (PcsQuotient.EndToEnd.digestOf y) 0 = oodX 0 d 0)
    fun y hy ↦ ?_) h
  rw [hy]

open Classical in
/-- **The claim's first block, any out-of-domain answer, is fresh** after the top answer `y`, but for `2^-192` an
edge. -/
theorem prEvent_firstBlock_inDom (x : KeccakState) (s : Edges × A) (claim : Claim)
    (hc : ∀ a r, 136 ≤ (pcsClaimBytes ⟨r, a⟩ claim).length) :
    Pr{let y ← uState}[∃ a, inDom ((x, y) :: s.1, s.2)
      (Zk5FS.firstBlock (pcsClaimBytes ⟨PcsQuotient.EndToEnd.digestOf y, a⟩ claim))] ≤
      (s.1.length + 1) * pmax := by
  have key : ∀ z : KeccakState, Pr{let y ← uState}[∃ a,
      Zk5FS.firstBlock (pcsClaimBytes ⟨PcsQuotient.EndToEnd.digestOf y, a⟩ claim) = z] ≤ pmax := by
    intro z
    by_cases hz : ∃ r a, Zk5FS.firstBlock (pcsClaimBytes ⟨r, a⟩ claim) = z
    · obtain ⟨r, a, hra⟩ := hz
      refine le_trans (prEvent_mono _ _ _ fun y hy ↦ ?_) (prEvent_digestOf r)
      obtain ⟨a', ha'⟩ := hy
      exact root_of_firstBlock (c := ⟨_, a'⟩) (c' := ⟨r, a⟩) (hc _ _) (hc _ _) (ha'.trans hra.symm)
    · push Not at hz
      rw [(prEvent_eq_zero_iff _ _).2 fun y _ ⟨a, ha⟩ ↦ hz _ a ha]
      exact zero_le
  calc Pr{let y ← uState}[∃ a, inDom ((x, y) :: s.1, s.2)
        (Zk5FS.firstBlock (pcsClaimBytes ⟨PcsQuotient.EndToEnd.digestOf y, a⟩ claim))]
      ≤ Pr{let y ← uState}[(∃ a, Zk5FS.firstBlock (pcsClaimBytes ⟨PcsQuotient.EndToEnd.digestOf y, a⟩ claim) = x) ∨
          ∃ e ∈ s.1.map Prod.fst, ∃ a,
            Zk5FS.firstBlock (pcsClaimBytes ⟨PcsQuotient.EndToEnd.digestOf y, a⟩ claim) = e] := by
        refine prEvent_mono _ _ _ fun y ⟨a, ha⟩ ↦ ?_
        rcases (inDom_cons _ _ _ _ _).1 ha with h | h
        · exact Or.inl ⟨a, h.symm⟩
        · exact Or.inr ⟨_, mem_of_inDom h, a, rfl⟩
    _ ≤ pmax + (s.1.length : ℝ≥0∞) * pmax := by
        refine (prEvent_or_le _ _ _).trans (add_le_add (key x) ?_)
        have := prEvent_exists_mem_le uState (fun y e ↦ ∃ a,
          Zk5FS.firstBlock (pcsClaimBytes ⟨PcsQuotient.EndToEnd.digestOf y, a⟩ claim) = e) pmax key
          (s.1.map Prod.fst)
        simpa using this
    _ = (s.1.length + 1) * pmax := by ring

end

end V5zCore.PlainZkTable.CoinsAlt
