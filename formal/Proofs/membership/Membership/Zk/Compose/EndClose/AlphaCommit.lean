-- New here: `W`'s commitment plants a root whose challenge inputs are new and avoid the label's answered inputs.
module

public import Membership.Zk.Compose.EndClose.Label
public import Membership.Zk.Compose.EndClose.FreshSRun

/-!
# `α` after `W`'s commitment

`FreshS.lean`'s commitment lemma (`commit_readyG_le`) for `α`'s family of inputs (`alphaFamily`, the chain's state any
40 bytes, a `RootFamily`), with the list of the label's inputs the edges answer (`labelIns`): the planted root's family
avoids it, and the commitment keeps the edges, so after it the list is the same, still outside the family.

* **`commit_alpha_le`**: the commitment, the label's hash and the challenge: a uniform coordinate's probability, but
  for `commitBoundG`, the label's `(blocks) (N + 2^33 + 1) / 2^512` and `(N + 2^33 + blocks + 1) / 2^512`.
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol
  LeanVM.Protocol.KeccakHash
  LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanPcs.Protocol.Rpm
  LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- `α`'s inputs after a root are a family of the root. -/
theorem alphaFamily_rootFamily : RootFamily alphaFamily where
  cap := alphaFamily_cap
  root _ _ _ h h' := alphaFamily_root h h'

/-- **`α` after a commitment and the label's hash**: from states of size at most `N`, `α` falls in a
set as a uniform coordinate does, but for `commitBoundG`, `(blocks) (N + 2^33 + 1) / 2^512` and
`(N + 2^33 + blocks + 1) / 2^512`. -/
theorem commit_alpha_le {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c) (hok : SimOk s c)
    {n logInvRate : Nat} (hv : L.Valid n logInvRate) (pick : Pick n) (m : Vector K (2 ^ (n + 2)))
    (lbl : Spec.Bytes) (Bad : E → Prop) {δ : ℝ≥0∞}
    (hB : Pr{let y ← $ᵗ Common.KState320}[Bad (shakeCoord (state320Equiv.symm y))] ≤ δ) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate m >>= fun made ↦
        Spec.Membership.Chain.initWith lazyOps.perm lbl >>= fun ch ↦
          (ch.absorb (Spec.LeanPcs.digestBytes (made.getD (LazyCommitted.none n)).commitment.root)).sampleWith
            lazyOps.perm) s c}[Bad w.1.1.1] ≤
      commitBoundG (n - 4 + logInvRate) N (Calls.blocks lbl.length) +
        ((Calls.blocks lbl.length : ℕ) : ℝ≥0∞) * (((N + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) +
        (((N + 2 ^ 33 + Calls.blocks lbl.length + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 + δ) := by
  rw [runS_bind, add_assoc]
  refine (prEvent_bind_le_prEvent_add _ _
    (fun w ↦ ¬ ((∃ C, w.1.1 = some C ∧ ReadyF w.1.2 w.2 (alphaFamily C.commitment.root) ∧
      ∀ p ∈ labelIns w.1.2.edges lbl, ¬ alphaFamily C.commitment.root p) ∧ SimOk w.1.2 w.2 ∧
        Sized (N + 2 ^ 33) w.1.2 w.2)) _
    (ε := ((Calls.blocks lbl.length : ℕ) : ℝ≥0∞) * (((N + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) +
      (((N + 2 ^ 33 + Calls.blocks lbl.length + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 + δ))
    fun w hw ↦ ?_).trans (add_le_add ?_ le_rfl)
  · obtain ⟨⟨C, hC, hr, hpre⟩, hok', hsz⟩ := not_not.mp hw
    rw [hC, Option.getD_some]
    refine (alpha_chal_le hok' hsz lbl C.commitment.root hr hpre Bad hB).trans ?_
    gcongr
    · exact le_rfl
    · exact hsz.1
    · exact le_rfl
  · refine (prEvent_le_of_support _ _ _ fun w hws hn ↦ ?_).trans
      (commit_readyG_le h hv pick m alphaFamily_rootFamily (fun s ↦ labelIns s.edges lbl)
        (fun s ↦ length_preIns_le _ _ _ _))
    by_contra hg
    refine hn ⟨?_, simOk_of_mem_support_runS _ hok w hws,
      sized_of_mem_support_runS _ (Membership.Zk.Compose.lazyCommit_cost_le hv pick m) h w hws⟩
    rcases hC : w.1.1 with _ | C
    · exact absurd (Or.inl hC) hg
    · refine ⟨C, rfl, ?_⟩
      by_contra hn'
      exact hg (Or.inr ⟨C, hC, hn'⟩)

end LeanPcs.Zk.Masked

end
