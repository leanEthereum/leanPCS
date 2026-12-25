-- New here: the deployed prover's reports, off the second report, show in the masked prover's flags.
module

public import Membership.Zk.Compose.Real.Causes

/-!
# The reports in the masked prover's flags

At functions for the oracles (a permutation fixed from the start, SHAKE256-320 over it), the second reporting prover
on uniform tables (`proveCellsHFG2` with `unifWTbl`, `unifTTbl`) and the masked prover's flagged run (`maskedFl`) are
coupled so that a report is the second report or a flag (**`unifFlags_at`**), step by step as `unifCoupling_at`:

* `W`'s out-of-domain point in `K`: the masked prover's first attempt is refused (`maskedCommitHF_first_bad`), `w1`;
* `T`'s data missing: the second report;
* `T`'s out-of-domain point in `K`: `t1`;
* an opening's point that does not hide the data: the verifier's `t` is `1` (the second report, `tOneOf`) or its `s`,
  the prover's (`verifyWith_spec`), is in `sNear` (`hides_of_claimsAt`), `sn`;
* an opening at a point that hides the data, with a fold challenge in `K` or no fold values: the stopped opening
  gives none (`zkProveStopH_none_of_bad`), `ws` or `ts`.
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Keccak
  Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked Spec.LeanPcs.Prover LeanPcs.Prover Spec.Membership
open Spec.Prover (grindTries)
open Membership.Zk.W (wZkLayout wHides)
open Membership.Zk.T (tZkLayout)

/-! ## `maskedCommitHF` at functions -/

section Pure

variable {m : Type → Type} [Monad m] [LawfulMonad m] (h : List UInt8 → Digest320) (p : KeccakState → KeccakState)

/-- With pure oracles, `maskedCommitHF` is the value of its run in `Id`. -/
theorem maskedCommitHF_pure {L : ZkLayout} {n : Nat} (logInvRate : Nat) (data : Vector K (L.dataLen n))
    (masks : List (Vector K (2 ^ (n + 2)))) :
    maskedCommitHF L (M := m) (fun x ↦ pure (h x)) (fun x ↦ pure (p x)) logInvRate data masks =
      pure (maskedCommitHF L (M := Id) h p logInvRate data masks).run :=
  (maskedCommitHF_natural (m := Id) (n := m) (fun x ↦ pure x.run) (fun _ ↦ rfl)
    (fun x f ↦ idPure_bind x f) h p logInvRate data masks).symm

end Pure

section First

variable {L : ZkLayout} (h : List UInt8 → Id Digest320) (π : KeccakState → Id KeccakState)

/-- **The first attempt kept**: made, with no out-of-domain coordinate in `K`. -/
theorem maskedCommitHF_first_ok {n logInvRate : Nat} (hv : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (m0 : Vector K (2 ^ (n + 2))) (rest : List (Vector K (2 ^ (n + 2))))
    {c : Committed ⟨n + 2, logInvRate⟩} (hc : commitH h π ⟨n + 2, logInvRate⟩ (L.table data m0) = some c)
    (hall : (oodPointWith (M := Id) π ⟨n + 2, logInvRate⟩ c.commitment.root).all (fun x ↦ !inK x) = true) :
    maskedCommitHF L (M := Id) h π logInvRate data (m0 :: rest) = (some c, false) := by
  have hmin : ¬ n + 2 < Spec.LeanPcs.Zk.minVariables := not_lt.2 hv.zk.2
  simp only [maskedCommitHF, hmin, ↓reduceIte]
  rw [show (commitH h π ⟨n + 2, logInvRate⟩ (L.table data m0) : Option _) = some c from hc]
  simp only [bind, pure, hall, ↓reduceIte]

/-- **The first attempt refused**: made, with an out-of-domain coordinate in `K`. -/
theorem maskedCommitHF_first_bad {n logInvRate : Nat} (hv : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (m0 : Vector K (2 ^ (n + 2))) (rest : List (Vector K (2 ^ (n + 2))))
    {c : Committed ⟨n + 2, logInvRate⟩} (hc : commitH h π ⟨n + 2, logInvRate⟩ (L.table data m0) = some c)
    (hbad : (oodPointWith (M := Id) π ⟨n + 2, logInvRate⟩ c.commitment.root).all (fun x ↦ !inK x) = false) :
    (maskedCommitHF L (M := Id) h π logInvRate data (m0 :: rest)).run.2 = true := by
  have hmin : ¬ n + 2 < Spec.LeanPcs.Zk.minVariables := not_lt.2 hv.zk.2
  simp only [maskedCommitHF, hmin, ↓reduceIte]
  rw [show (commitH h π ⟨n + 2, logInvRate⟩ (L.table data m0) : Option _) = some c from hc]
  simp only [bind, hbad, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **The stopped opening gives none** where the honest opening's report holds at a point that hides the data. -/
theorem zkProveStopH_none_of_bad {n l : Nat} (hv : L.Valid n l) (c : Committed ⟨n + 2, l⟩) (q : Vector E n)
    (fuel : Nat) {proof : Spec.Bytes} (hh : L.hides q = wHides q)
    (hp : (proveH h π c (L.point q) fuel).run = some proof)
    (hb : (openBad h π c (L.point q) q proof).run = true) (hw : wHides q = true) :
    (zkProveStopH L h π c q fuel).run = none := by
  rw [Id.run, ← zkProveH_eq_stop h π hv c q fuel]
  have hb' : (!wHides q || match (verifyFoldsH h π ⟨n + 2, l⟩ c.commitment (c.claimAt (L.point q)) proof :
      Option (List E)) with
    | none => true
    | some folds => !((folds.take Spec.Verifier.Whir.initialFold).all fun x ↦ !inK x)) = true := hb
  rw [hw] at hb'
  unfold maskedProveH
  rw [hh, hw]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [show (proveH h π c (L.point q) fuel : Option Spec.Bytes) = some proof from hp]
  simp only [bind, pure]
  cases hf : (verifyFoldsH h π ⟨n + 2, l⟩ c.commitment (c.claimAt (L.point q)) proof : Option (List E)) with
  | none => rfl
  | some folds =>
    rw [hf] at hb'
    simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hb'
    simp [hb']

end First

/-! ## Couplings with a flag -/

section Rel

variable {α β : Type}

/-- **Anything is coupled with anything** when the relation holds of every pair of outputs. -/
theorem relTriple_all {x : ProbComp α} {y : ProbComp β} {R : α → β → Prop} (h : ∀ a b, R a b) : RelTriple x y R :=
  relTriple_post_mono (relTriple_true x y) fun a b _ ↦ h a b

/-- The relation of the flags' coupling. -/
def FlagRel (pb : (Option Proof × Bool) × Bool) (fl : KFlags) : Prop := pb.1.2 = true → fl.any = true ∨ pb.2 = true

/-- A raised flag answers every report. -/
theorem flagRel_of_any {pb : (Option Proof × Bool) × Bool} {fl : KFlags} (h : fl.any = true) : FlagRel pb fl :=
  fun _ ↦ Or.inl h

/-- A second report answers every report. -/
theorem flagRel_of_snd {pb : (Option Proof × Bool) × Bool} {fl : KFlags} (h : pb.2 = true) : FlagRel pb fl :=
  fun _ ↦ Or.inr h

/-- No report needs no answer. -/
theorem flagRel_of_not {pb : (Option Proof × Bool) × Bool} {fl : KFlags} (h : pb.1.2 = false) : FlagRel pb fl :=
  fun h' ↦ by rw [h] at h'; cases h'

end Rel

end Membership.Zk.Compose

end
