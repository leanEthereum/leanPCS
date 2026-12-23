-- New here: what the honest run's degenerate stops leave in the transcript.
module

public import Membership.Completeness.Games
public import Membership.Completeness.Chain

/-!
# The honest run's degenerate stops in the transcript

Recorded, the guarded experiment's log holds, as Keccak-256 runs (`Membership.Soundness.KRun`), the chains whose
challenges stopped it (**`always_hit`**): `T`'s data missing at the prover's `α`, which for a choice in scope puts
`α` in `alphaBad` (`ConsistentHonest`), a hit `HitA`; the verifier refusing the prover's stream, a hit `HitV` (the
prover's chain and the verifier's on the same messages, `next_u, next_v` the prover's `σ_u(s), σ_v(s)`); the frame
check's `α` in `alphaBad`, a hit `HitA`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Membership.Completeness

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Spec Spec.Membership
open PcsUse (Always)
open Security.Frame (recorded)
open LeanVM (PermutationTranscript)
open LeanPcs (Digest320)
open Membership.Soundness (KRun stateOf chalOf pend)

/-! ## Records of staged computations -/

section AlwaysR

variable {ε α β : Type}

/-- **Every recorded path of a staged computation ends in `P`** of its result and its log's transcript. -/
def AlwaysR (x : ExceptT ε Rpm.Comp α) (P : Except ε α → PermutationTranscript → Prop) : Prop :=
  Always (recorded x.run) fun p ↦ P p.1 (LeanPcs.commitQueries p.2)

theorem AlwaysR.mono {x : ExceptT ε Rpm.Comp α} {P Q : Except ε α → PermutationTranscript → Prop}
    (h : AlwaysR x P) (hPQ : ∀ r T, P r T → Q r T) : AlwaysR x Q :=
  Always.mono (fun _ hp ↦ hPQ _ _ hp) h

theorem alwaysR_bind {x : ExceptT ε Rpm.Comp α} {f : α → ExceptT ε Rpm.Comp β}
    {P : Except ε α → PermutationTranscript → Prop} {Q : Except ε β → PermutationTranscript → Prop}
    (hx : AlwaysR x P) (herr : ∀ e T, P (.error e) T → Q (.error e) T)
    (hf : ∀ a T, P (.ok a) T → AlwaysR (f a) fun r T' ↦ Q r (T ++ T')) : AlwaysR (x >>= f) Q := by
  unfold AlwaysR
  rw [ExceptT.run_bind]
  refine PcsUse.always_recorded_bind hx fun p hp ↦ ?_
  obtain ⟨r, L⟩ := p
  rcases r with e | a
  · show Q (.error e) (LeanPcs.commitQueries (L ++ []))
    rw [List.append_nil]
    exact herr e _ hp
  · show Always (recorded (f a).run) fun p' ↦ Q p'.1 (LeanPcs.commitQueries (L ++ p'.2))
    refine Always.mono (fun p' hp' ↦ ?_) (hf a _ hp)
    rw [PcsUse.commitQueries_append]
    exact hp'

theorem alwaysR_lift (c : Rpm.Comp α) {P : Except ε α → PermutationTranscript → Prop}
    (h : Always (recorded c) fun p ↦ P (.ok p.1) (LeanPcs.commitQueries p.2)) :
    AlwaysR (monadLift c : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysR
  rw [run_lift, PcsUse.recorded_map]
  exact PcsUse.always_map h

/-- A lifted computation, then a staged one. -/
theorem alwaysR_lift_bind (c : Rpm.Comp α) {f : α → ExceptT ε Rpm.Comp β} {R : α → PermutationTranscript → Prop}
    {Q : Except ε β → PermutationTranscript → Prop}
    (h : Always (recorded c) fun p ↦ R p.1 (LeanPcs.commitQueries p.2))
    (hf : ∀ a T, R a T → AlwaysR (f a) fun r T' ↦ Q r (T ++ T')) :
    AlwaysR ((monadLift c : ExceptT ε Rpm.Comp α) >>= f) Q :=
  alwaysR_bind (P := fun r T ↦ ∃ a, r = .ok a ∧ R a T)
    (alwaysR_lift c (h.mono fun p hp ↦ ⟨p.1, rfl, hp⟩)) (fun _ _ ⟨_, h, _⟩ ↦ by cases h)
    fun a T ⟨a', ha, hR⟩ ↦ (by cases ha; exact hf a T hR)

theorem alwaysR_pure (a : α) {P : Except ε α → PermutationTranscript → Prop} (h : P (.ok a) []) :
    AlwaysR (pure a : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysR
  rw [ExceptT.run_pure]
  exact h

theorem alwaysR_throw (e : ε) {P : Except ε α → PermutationTranscript → Prop} (h : P (.error e) []) :
    AlwaysR (throw e : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysR
  rw [ExceptT.run_throw]
  exact h

theorem alwaysR_true (x : ExceptT ε Rpm.Comp α) : AlwaysR x fun _ _ ↦ True :=
  (Membership.Soundness.always_true _).mono fun _ _ ↦ trivial

end AlwaysR

/-- A transcript's part is in the transcript. -/
theorem sub_left (T T' : PermutationTranscript) : ∀ e ∈ T, e ∈ T ++ T' := fun _ h ↦ List.mem_append_left _ h

theorem sub_right (T T' : PermutationTranscript) : ∀ e ∈ T', e ∈ T ++ T' := fun _ h ↦ List.mem_append_right _ h

/-! ## The chain's draws -/

theorem always_recorded_initWith (lab : Bytes) :
    Always (recorded (Chain.initWith Rpm.queryPermutation lab)) fun p ↦
      ∃ d, KRun (LeanPcs.commitQueries p.2) lab d ∧ p.1 = ⟨stateOf d, []⟩ := by
  rw [initWith_eq, PcsUse.recorded_map]
  exact PcsUse.always_map ((Membership.Soundness.always_recorded_keccak lab).mono fun p ⟨d, hd, he⟩ ↦
    ⟨d, hd, by rw [he]; rfl⟩)

theorem always_recorded_sampleWith (st : Bytes) (xs : List E) :
    Always (recorded (((⟨st, []⟩ : Chain).absorbAll xs).sampleWith Rpm.queryPermutation)) fun p ↦
      ∃ d, KRun (LeanPcs.commitQueries p.2) (st ++ pend xs) d ∧ p.1 = (chalOf d, ⟨stateOf d, []⟩) := by
  rw [absorbAll_eq, sampleWith_eq, PcsUse.recorded_map]
  exact PcsUse.always_map ((Membership.Soundness.always_recorded_keccak _).mono fun p ⟨d, hd, he⟩ ↦
    ⟨d, by simpa using hd, by rw [he]; rfl⟩)

/-! ## `α` and `T`'s data -/

/-- **What `stageA` leaves**: the label's and the first draw's runs; `α` their challenge; the chain after them; at a
stop, `T`'s data missing at `α`. -/
theorem alwaysR_stageA {ε : Type} (err : Fail → ε) (index : Index) (st : Statement) (cells : Array K)
    (icom : LeanPcs.Commitment) (padding : List K) (wcom : LeanPcs.Commitment) :
    AlwaysR (stageA Rpm.queryPermutation Security.Membership.uniformDraw err index st cells icom padding wcom)
      fun r T ↦ ∃ d0 dα, KRun T (label icom st) d0 ∧ KRun T (stateOf d0 ++ pend (sentOf wcom)) dα ∧
        (∀ e, r = .error e → tdAt index st cells padding (chalOf dα) = none) ∧
        (∀ a, r = .ok a → a.1 = ⟨stateOf dα, []⟩) := by
  unfold stageA
  refine alwaysR_lift_bind (R := fun ch T ↦ ∃ d, KRun T (label icom st) d ∧ ch = ⟨stateOf d, []⟩) _
    (always_recorded_initWith _) fun chain T hc ↦ ?_
  obtain ⟨d0, h0, hch⟩ := hc
  cases hch
  refine alwaysR_lift_bind (R := fun p T ↦ ∃ d, KRun T (stateOf d0 ++ pend (sentOf wcom)) d ∧
    p = (chalOf d, ⟨stateOf d, []⟩)) _ (always_recorded_sampleWith _ _) fun p T' hp ↦ ?_
  obtain ⟨dα, hα, hp⟩ := hp
  cases hp
  dsimp only
  rcases hd : tdAt index st cells padding (chalOf dα) with _ | data
  · refine alwaysR_throw _ ⟨d0, dα, h0.mono fun e he ↦ by simp [he], hα.mono fun e he ↦ by simp [he],
      fun _ _ ↦ hd, fun _ h ↦ (by cases h)⟩
  · refine alwaysR_lift_bind (R := fun _ _ ↦ True) _ ((Membership.Soundness.always_true _).mono fun _ _ ↦ trivial)
      fun tm T'' _ ↦ alwaysR_pure _ ?_
    refine ⟨d0, dα, h0.mono fun e he ↦ by simp [he], hα.mono fun e he ↦ by simp [he], fun _ h ↦ (by cases h),
      fun a ha ↦ (by cases ha; rfl)⟩

end Membership.Completeness

end
