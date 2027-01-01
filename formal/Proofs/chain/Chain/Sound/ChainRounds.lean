module

public import Chain.Sound.ChainDefs
public import Pi2.Sound.ChainRounds

/-!
# π2's bad sets on a target read the circuit only

This file generalizes `badHit_instOf` of `Pi2.Sound.ChainRounds` to a target. The bad sets do not read π2's setup
commitment.
-/

@[expose] public section

namespace Chain.Target

open Spec LeanVM.Parameters Spec.Pi2 Pi2.Sound
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Security.Recursion (Setup)

variable {T : Target}

theorem facts_instOf {st : Setup} (h : Facts (T.instanceAt st)) : Facts (T.instOf st.fixed) :=
  (facts_iff_circuit (T.instOf st.fixed)).2 ((facts_iff_circuit (T.instanceAt st)).1 h)

/-- The bad sets do not read π2's setup commitment. -/
theorem badHit_instOf {fold : Fold} {st : Setup} {statement : List E} {s : Bytes} {sts : List Bytes}
    {W : WWords (T.instanceAt st)} {Q : QWords (T.instanceAt st)}
    (h : badHit fold badSets (T.instanceAt st) statement s sts W Q) :
    badHit fold badSets (T.instOf st.fixed) statement s sts W Q := by
  cases fold with
  | values =>
    simp only [badHit, viewValues_eq, badSets] at h ⊢
    rcases h with ⟨hf, h⟩ | ⟨hf, h⟩ | ⟨hf, h⟩ | ⟨hf, h⟩
    · exact Or.inl ⟨facts_instOf hf, h⟩
    · exact Or.inr (Or.inl ⟨facts_instOf hf, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨facts_instOf hf, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨facts_instOf hf, h⟩))
  | block =>
    simp only [badHit, viewBlock_eq, badSets] at h ⊢
    rcases h with ⟨hf, h⟩ | ⟨hf, h⟩ | ⟨hf, h⟩ | ⟨hf, h⟩ | ⟨hf, h⟩
    · exact Or.inl ⟨facts_instOf hf, h⟩
    · exact Or.inr (Or.inl ⟨facts_instOf hf, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨facts_instOf hf, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨facts_instOf hf, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨facts_instOf hf, h⟩)))

end Chain.Target

end
