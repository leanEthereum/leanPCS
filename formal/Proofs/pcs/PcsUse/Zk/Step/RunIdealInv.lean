module

public import PcsUse.Zk.Step.RunIdealDefs
public import LeanVM.Pcs.Zk.Step.RunIdealInv

/-!
# The run against the ideal opening: the invariant of the simulator is kept

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/RunIdealInv.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

Every computation keeps the invariant of the simulator (`SimInv`) but for a coincidence of a
fresh answer (`simInv_kept_proved`), a call at a time.

* **The bytes of a state**: a squeeze-like state has a zero digest, a seed-like state a zero
  capacity, and two states of one last rate lane have the same last byte of the rate.
* **The coincidences** of a uniform state: its challenge, its digest, its capacity in a list.
* **The invariant after a new edge**: of an input of `π` whose answer has a capacity that no
  rooted state and no answer has (`simInv_forward`); of an answer of `π⁻¹` that is neither
  squeeze-like nor seed-like (`simInv_inverse`).
* **A step of the simulator** loses the invariant with probability at most `2^-192` and one more
  than its rooted states and edges over `2^512` (`simStep_inv_le`), and adds at most one rooted
  state (`simStep_chains`).
* **A call** (`query_inv`), and the sum over the calls (`stepErr_le`).
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`, `[ZkLayoutFacts]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The bytes of a state -/

/-! ## The coincidences of a uniform state -/

/-! ## The invariant after a new edge -/

/-! ## A step of the simulator -/

omit [ZkLayoutFacts] in
/-- **An inverse call keeps the invariant** but for a fresh answer with a zero digest or a zero
capacity, `1 / 2^192 + 1 / 2^512` at most. -/
theorem simStep_inverse_inv_le (y : Common.KState320) {s : RomSim} {c : RomCache}
    (hinv : SimInv s c) :
    Pr{let w ← simStep (.inverse y) s c}[¬SimInv w.1.2 w.2] ≤
      1 / 2 ^ 192 + (((capsOf s).length + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) := by
  rcases hy : Common.inverseLookup s.edges y with _ | x
  · rw [simStep_inverse_new c hy]
    simp only [bind_pure_comp]
    rw [prEvent_map]
    refine (prEvent_mono _ _ (fun x : Common.KState320 ↦
      x.1.1 = Vector.replicate 40 0 ∨ x.2 = Vector.replicate 64 0) fun x hx ↦ ?_).trans ?_
    · by_contra hn
      rw [not_or] at hn
      exact hx (simInv_inverse hinv rfl rfl (fun h ↦ hn.1 (digest_of_squeezeLike h))
        fun h ↦ hn.2 (cap_of_seedLike h))
    · refine (prEvent_or_le _ _ _).trans (add_le_add (prEvent_digest_eq _)
        ((prEvent_cap_eq _).trans ?_))
      exact le_mul_of_one_le_left zero_le
        (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (capsOf s).length))
  · rw [simStep_inverse_hit c hy]
    refine prEvent_not_le_of_support _ _ (fun w hw ↦ ?_) _
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact hinv

omit [ZkLayoutFacts] in
/-- **A forward call that completes a padded message keeps the invariant** but for an answer
whose capacity is that of a rooted state or an answer. -/
theorem simStep_absorbed_inv_le {x : Common.KState320} {s : RomSim} {c : RomCache}
    (hinv : SimInv s c) (hx : Common.forwardLookup s.edges x = none) (hc0 : c (.inr x) = none)
    {r : Common.KState320} {β : List (Common.DigestBytes320 × Common.KRest320)} {m : Bytes}
    (hch : Common.chainOf s.chains x = some (r, β))
    (hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) = some m) :
    Pr{let w ← simStep (.forward x) s c}[¬SimInv w.1.2 w.2] ≤
      1 / 2 ^ 192 + (((capsOf s).length + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) := by
  rw [simStep_of_unpad_some c hx hch hm]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun w hw ↦ ?_
  simp only [bind_pure_comp]
  rw [prEvent_map]
  refine (prEvent_mono _ _ (fun ec : Common.KRest320 × Common.KCap ↦ ec.2 ∈ capsOf s)
    fun ec hy ↦ ?_).trans ((prEvent_snd_mem _).trans
      ((mul_le_mul' (Nat.cast_le.mpr (Nat.le_succ _)) le_rfl).trans le_add_self))
  by_contra hn
  have hw' := (Common.roStep_support _ c hw).2.2
  have hch' : s.chains.find? (fun p ↦ decide (p.1.2 = x.2)) = some (r, β) := hch
  have hp := List.find?_some hch'
  refine hy (simInv_forward hinv rfl (Or.inr ⟨_, rfl⟩)
    (fun x' _ ↦ hw' _ Sum.inr_ne_inl)
    (Or.inr ⟨(hw' _ Sum.inr_ne_inl).trans hc0, fun _ ↦
      ⟨(r, β), List.mem_of_find?_eq_some hch', of_decide_eq_true hp,
        fun hl ↦ ?_⟩⟩) hn)
  exact Common.not_keccakNF320_of_pad m β _ ((Common.Padding.unpad_eq_some_iff _ _ _).mp hm)
    (Common.keccakNF320_blockTo r x (lastByte_of_lastRate hl))

/-! ## A call -/

/-! ## The sum over the calls -/

/-! ## Every computation -/

end LeanPcs.Zk.Masked

end
