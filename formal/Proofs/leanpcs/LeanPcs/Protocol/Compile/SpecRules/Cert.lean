/-
  LeanPcs.Protocol.Compile.SpecRules.Cert

  The doom certificate of a whole verifier program from a specification of it.
-/

module

public import LeanPcs.Protocol.Compile.SpecRules.Bind
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# From a specification to a doom certificate

A specification `S : Spec P (fun _ ↦ False) (fun b _ ↦ b = false) εmax L 0` of a whole verifier
program `P : VerifierProgram Bool` (no follower; the postcondition is rejection; the precondition is
discharged at the start by hand) is a doom certificate `S.toCert` with doom `S.D []` and the
escape bound of the group at `h` the potential `S.V [] h` (where `h` is a reachable boundary in
doom, `0` elsewhere). The certificate's escape bounds, discounted by the proof of work before
each group, are at most `εmax` (`Spec.toCert_bound`), given the start group's bound.
`Spec.toCertOfLead` takes instead a specification from the empty history with lead at most
`εmax`.

The core is `Spec.esc_le`: from a reachable history, the probability that the group escapes doom
is at most the potential, because the potential is a supermartingale over the challenges, does
not grow at openings, and is `1` wherever the group ends outside doom (`moveEnd`, `retEnd`); a
rejection, a `false` verdict, and an opening of a missing commitment escape nothing.
-/

namespace LeanPcs.Protocol.Compile

open _root_.Spec.Field VerifierProgram

@[expose] public section

namespace Spec

variable {P : VerifierProgram Bool} {εmax L : ENNReal}

/-- The escape probability of a group is at most the potential, whatever the postcondition. -/
theorem esc_le {Q : Bool → List Ev → Prop} (S : Spec P (fun _ ↦ False) Q εmax L 0) :
    ∀ (q : VerifierProgram Bool) {l : List Ev}, P.Reachable l → P.after l = some q →
      esc (S.D []) l q ≤ S.V [] l
  | .ret true, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.retEnd (reach_nil_iff.2 hl) ha hD
  | .ret false, l, _, _ => by simp [esc]
  | .fail, l, _, _ => by simp [esc]
  | .read k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .grind b k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .commit ht w _ k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .sample k, l, hl, ha => by
    simp only [esc]
    calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, esc (S.D []) (l ++ [Ev.sample c]) (k c)
        ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, S.V [] (l ++ [Ev.sample c]) := by
          gcongr with c
          exact esc_le S (k c) (.sample c hl ha) (by rw [after_append_single _ ha]; simp [after])
      _ ≤ S.V [] l := S.sample (reach_nil_iff.2 hl) ha
  | .query i ps k, l, hl, ha => by
    simp only [esc]
    split
    · rename_i rows hans
      exact (esc_le S (k rows) (.query hl ha hans) (by rw [after_append_single _ ha]; simp [after])).trans
        (S.query (reach_nil_iff.2 hl) ha (by simpa using hans))
    · exact zero_le

open Classical in
/-- The escape bound of the certificate: the potential at a reachable boundary in doom. -/
noncomputable def certε {Q : Bool → List Ev → Prop} (S : Spec P (fun _ ↦ False) Q εmax L 0)
    (h : List Ev) : ENNReal :=
  if P.Reachable h ∧ Boundary h ∧ S.D [] h then S.V [] h else 0

/-! ## With an acceptance predicate -/

section G

variable {G : List Ev → Prop}

/-- **The doom certificate of a specification whose returns in doom reject or satisfy `G`**. -/
noncomputable def toCertG (S : Spec P (fun _ ↦ False) (fun b h ↦ b = false ∨ G h) εmax L 0) :
    CertG P G where
  D := S.D []
  ε := certε S
  read x hl ha hD := S.read x (reach_nil_iff.2 hl) ha hD
  grind hl ha hD := S.grind (reach_nil_iff.2 hl) ha hD
  commit word hl ha hw hD := S.commit word (reach_nil_iff.2 hl) ha hw hD
  group {h p} hl hb ha _ hD := by
    have hc : P.Reachable h ∧ Boundary h ∧ S.D [] h := ⟨hl, hb, hD⟩
    simp only [certε, hc]
    exact esc_le S p hl ha
  final hl ha hD := by simpa using S.post (reach_nil_iff.2 hl) ha hD

/-- **The certificate's bound** of `toCertG`, given the bound of the start group. -/
theorem toCertG_bound (S : Spec P (fun _ ↦ False) (fun b h ↦ b = false ∨ G h) εmax L 0)
    (hstart : S.D [] [] → S.V [] [] ≤ εmax) (h : List Ev) :
    (2 : ENNReal)⁻¹ ^ grindBits h * S.toCertG.ε h ≤ εmax := by
  change (2 : ENNReal)⁻¹ ^ grindBits h * certε S h ≤ εmax
  unfold certε
  split_ifs with hc
  · obtain ⟨hl, hb, hD⟩ := hc
    rcases eq_or_ne h [] with rfl | hne
    · simpa [grindBits] using hstart hD
    · exact S.bound (reach_nil_iff.2 hl) hne ((endsMove_iff_boundary hne).2 hb) hD
  · simp

end G

/-! ## Without an acceptance predicate -/

end Spec

end
end LeanPcs.Protocol.Compile
