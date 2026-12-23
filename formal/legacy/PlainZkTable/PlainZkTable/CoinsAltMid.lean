-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsCore`).
import PlainZkTable.CoinsAltZ
import PlainZkTable.CoinsAltChain

/-!
# The middle's cost, averaged over level 0's top answer

**`badB_midC`**: after level 0's top call (input `x`, answer `yT` uniform), `midC` (the out-of-domain point, the
claim's sponge, `λ`, the six lane rounds, level 1's leaves and lower levels) costs at most
`(n + 1) (|s| + 1) 2^-192 + (n + 1) L 2^-1600 + (blocks + 7) δq L` in expectation over `yT`: the out-of-domain
inputs and the claim's first block are fresh in the root (`digestOf yT`), every later sponge call in the previous
answer.
-/

set_option linter.concreteInstances false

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

theorem pcsClaimBytes_length (c : Commitment) (claim : Claim) :
    (pcsClaimBytes c claim).length = 82 + 24 * claim.point.length := by
  simp only [pcsClaimBytes, List.length_append, List.length_cons, List.length_nil, digestBytes_len]
  have he : ∀ x : E, (elementBytes x).length = 24 := fun x ↦ by
    simp [elementBytes, Transcript.beBytes, LeanVM.Rpm.wordBytes_len]
  rw [he, he, List.length_flatMap]
  simp only [he, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

open Classical in
/-- `midC` for one top answer: the out-of-domain coordinates' costs, the claim's first block, the rest. -/
theorem badB_midC_pt (n L : ℕ) (hn' : n ≤ 256) (t : Array K) (point : List E)
    (hpt : 3 ≤ point.length) (r0 : List (Array Digest) × Array Digest) (hr0 : r0.1.length = n - 6)
    (x yT : KeccakState) (s : Edges × A)
    (hs : s.1.length + 1 + n + (82 + 24 * point.length) / rate + 10 ≤ L) :
    badB (midC (A := A) n t point r0 yT).erase ((x, yT) :: s.1, s.2) ≤
      ((List.range n).map fun j ↦ if inDom ((x, yT) :: s.1, s.2)
        (oodX n (PcsQuotient.EndToEnd.digestOf yT) j) then (1 : ℝ≥0∞) else 0).sum + n * (L * nInv) +
      ((if ∃ a, inDom ((x, yT) :: s.1, s.2) (Zk5FS.firstBlock (pcsClaimBytes
          ⟨PcsQuotient.EndToEnd.digestOf yT, a⟩ ⟨point, tableEval t point⟩)) then 1 else 0) + L * nInv +
        (((82 + 24 * point.length) / rate + 1 : ℕ) * δq L + (7 * δq L + 0))) := by
  have hroot := tree0_root n t r0 yT hr0
  have he0 := Nat.zero_le ((82 + 24 * point.length) / rate)
  unfold midC
  rw [erase_oodC_bind]
  refine le_trans (badB_listF_ood' (A := A) L n hn' (tree0 n t r0 yT).root ((x, yT) :: s.1, s.2)
    (((if ∃ a, inDom ((x, yT) :: s.1, s.2) (Zk5FS.firstBlock (pcsClaimBytes
          ⟨PcsQuotient.EndToEnd.digestOf yT, a⟩ ⟨point, tableEval t point⟩)) then 1 else 0) + L * nInv +
        (((82 + 24 * point.length) / rate + 1 : ℕ) * δq L + (7 * δq L + 0))))
    (List.range n) _ _ (fun j hj ↦ List.mem_range.1 hj) List.nodup_range (fun z hz ↦ Or.inl hz)
    (by simp only [List.length_cons, List.length_range]; omega) ?_) (le_of_eq (by rw [hroot]; simp))
  intro cs s' hd hs'
  have hs'' : s'.1.length = s.1.length + 1 + n := by simpa using hs'
  refine (badB_spongeMid L _ _ _ _ _ _ 0 (fun r1 r3 s'' ↦ le_of_eq (badB_steps_ret _ _ _ _)) s'
    (by rw [pcsClaimBytes_length]; simp only; omega)).trans ?_
  rw [pcsClaimBytes_length]
  have hx : εq s' (Zk5FS.firstBlock (pcsClaimBytes ⟨(tree0 n t r0 yT).root, tableEval t cs⟩
      ⟨point, tableEval t point⟩)) ≤
      (if ∃ a, inDom ((x, yT) :: s.1, s.2) (Zk5FS.firstBlock (pcsClaimBytes
          ⟨PcsQuotient.EndToEnd.digestOf yT, a⟩ ⟨point, tableEval t point⟩)) then 1 else 0) + L * nInv := by
    refine (εq_le _ _).trans (add_le_add ?_ ?_)
    · split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        rcases hd _ h1 with h | ⟨j, hj, hz⟩
        · exact h2 ⟨tableEval t cs, by rw [hroot] at h; exact h⟩
        · exact firstBlock_ne_oodX n _ j _ _ (claimBytes_long _ _ hpt) hz
      · exact zero_le
      · exact le_rfl
    · gcongr; exact_mod_cast (by omega : s'.1.length ≤ L)
  calc _ ≤ ((if ∃ a, inDom ((x, yT) :: s.1, s.2) (Zk5FS.firstBlock (pcsClaimBytes
          ⟨PcsQuotient.EndToEnd.digestOf yT, a⟩ ⟨point, tableEval t point⟩)) then 1 else 0) + L * nInv) +
        (((82 + 24 * point.length) / rate + 1 : ℕ) * δq L) + (7 * δq L + 0) :=
        add_le_add (add_le_add hx le_rfl) le_rfl
    _ = _ := by ring

open Classical in
theorem prEvent_oodX_inDom (n j : ℕ) (x : KeccakState) (s : Edges × A) :
    Pr{let y ← uState}[inDom ((x, y) :: s.1, s.2) (oodX n (PcsQuotient.EndToEnd.digestOf y) j)] ≤
      (s.1.length + 1) * pmax := by
  have hG : ∀ z, Pr{let y ← uState}[oodX n (PcsQuotient.EndToEnd.digestOf y) j = z] ≤ pmax :=
    fun z ↦ prEvent_uState_digest (fun d ↦ oodX n d j) (oodX_inj_root n j) z
  calc Pr{let y ← uState}[inDom ((x, y) :: s.1, s.2) (oodX n (PcsQuotient.EndToEnd.digestOf y) j)]
      ≤ Pr{let y ← uState}[oodX n (PcsQuotient.EndToEnd.digestOf y) j = x] +
          Pr{let y ← uState}[inDom s (oodX n (PcsQuotient.EndToEnd.digestOf y) j)] :=
        (prEvent_mono _ _ (fun y ↦ oodX n (PcsQuotient.EndToEnd.digestOf y) j = x ∨
          inDom s (oodX n (PcsQuotient.EndToEnd.digestOf y) j)) fun y h ↦ by
          rcases (inDom_cons _ _ _ _ _).1 h with h | h
          · exact Or.inl h.symm
          · exact Or.inr h).trans (prEvent_or_le _ _ _)
    _ ≤ pmax + s.1.length * pmax := add_le_add (hG x) (prEvent_inDom_le _ _ hG s)
    _ = (s.1.length + 1) * pmax := by ring

open Classical in
/-- **The middle's cost, averaged over level 0's top answer.** -/
theorem badB_midC (n L : ℕ) (hn' : n ≤ 256) (t : Array K) (point : List E)
    (hpt : 3 ≤ point.length) (r0 : List (Array Digest) × Array Digest) (hr0 : r0.1.length = n - 6)
    (x : KeccakState) (s : Edges × A)
    (hs : s.1.length + 1 + n + (82 + 24 * point.length) / rate + 10 ≤ L) :
    ∑' yT, Pr{let z ← uState}[z = yT] * badB (midC (A := A) n t point r0 yT).erase ((x, yT) :: s.1, s.2) ≤
      n * ((s.1.length + 1) * pmax) + n * (L * nInv) +
        ((s.1.length + 1) * pmax + L * nInv + (((82 + 24 * point.length) / rate + 1 : ℕ) * δq L + 7 * δq L)) := by
  refine (ENNReal.tsum_le_tsum fun yT ↦ mul_le_mul_right
    (badB_midC_pt n L hn' t point hpt r0 hr0 x yT s hs) _).trans ?_
  simp only [add_zero]
  rw [tsum_add_le, tsum_add_le, tsum_list_sum, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
  rw [tsum_add_le, tsum_add_le, tsum_ind, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul,
    ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
  refine add_le_add (add_le_add ?_ le_rfl) (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  · calc ((List.range n).map fun j ↦ ∑' y, Pr{let z ← uState}[z = y] *
          (if inDom ((x, y) :: s.1, s.2) (oodX n (PcsQuotient.EndToEnd.digestOf y) j) then (1 : ℝ≥0∞) else 0)).sum
        ≤ ((List.range n).map fun _ ↦ (s.1.length + 1) * pmax).sum := by
          refine List.sum_le_sum fun j _ ↦ ?_
          rw [tsum_ind]
          exact prEvent_oodX_inDom n j x s
      _ = n * ((s.1.length + 1) * pmax) := by simp
  · exact prEvent_firstBlock_inDom x s _ fun a r ↦ claimBytes_long _ _ hpt

end

end V5zCore.PlainZkTable.CoinsAlt
