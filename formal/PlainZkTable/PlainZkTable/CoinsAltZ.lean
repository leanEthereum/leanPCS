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

end

end V5zCore.PlainZkTable.CoinsAlt
