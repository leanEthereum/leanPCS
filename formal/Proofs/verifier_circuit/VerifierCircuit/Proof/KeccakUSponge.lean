module

public import VerifierCircuit.Proof.WalkOffsets
public import VerifierCircuit.Proof.WalkRunU
public import VerifierCircuit.Proof.Switch
public import Spec.VerifierCircuit.Universal.Transcript
import Batteries.Control.Lemmas

/-! # The sponge at the start of a switched sumcheck

A switched step selects the whole sponge, so it starts from a sponge with no pending value. A sample from a sponge with
no retained challenge leaves no pending value (`sample_pending`), and a build step keeps the transcript. `SpongeRuns`
carries such a fact along a walk. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Each run of `f` from a sponge with `P` ends at a sponge with `Q`. -/
structure SpongeRuns {α : Type} (f : Walk α) (P Q : Sponge → Prop) : Prop where
  run : ∀ {s b : Builder} {t u : Transcript} {a : α}, (f.run t).run s = some ((a,u),b) → P t.sponge → Q u.sponge

theorem SpongeRuns.pure {α : Type} (a : α) (P : Sponge → Prop) : SpongeRuns (Pure.pure a : Walk α) P P :=
  ⟨fun run h => by cases run; exact h⟩

theorem SpongeRuns.bind {α β : Type} {f : Walk α} {g : α → Walk β} {P Q R : Sponge → Prop} (hf : SpongeRuns f P Q)
    (hg : ∀ a, SpongeRuns (g a) Q R) : SpongeRuns (f >>= g) P R := by
  constructor
  intro s b t u y run h
  change ((f.run t).run s).bind _ = _ at run
  obtain ⟨⟨⟨a,v⟩,c⟩,first,last⟩ := Option.bind_eq_some_iff.mp run
  exact (hg a).run last (hf.run first h)

theorem SpongeRuns.lift {α : Type} (f : Build α) (P : Sponge → Prop) : SpongeRuns (liftM f : Walk α) P P := by
  constructor
  intro s b t u a run h
  obtain ⟨⟨x,d⟩,-,eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  exact h

theorem SpongeRuns.any {α : Type} (f : Walk α) (P : Sponge → Prop) : SpongeRuns f P (fun _ => True) :=
  ⟨fun _ _ => trivial⟩

private theorem duplex_pending (p : Sponge) :
    BuildReturns p.duplex (fun q => q.pending = [] ∧ q.ground = p.ground) := by
  unfold Sponge.duplex
  exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => BuildReturns.pure ⟨rfl,rfl⟩

/-- A sample from a sponge with no retained challenge leaves no pending value and none retained. -/
theorem sample_pending : SpongeRuns Transcript.sample (·.ground = none)
    (fun p => p.pending = [] ∧ p.ground = none) := by
  constructor
  intro s b t u x run ground
  simp only [Transcript.sample,StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_monadLift,StateT.run_pure,
    bind_assoc,pure_bind] at run
  obtain ⟨⟨q,d⟩,sampled,run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  simp only [Sponge.sample,ground] at sampled
  obtain ⟨⟨p,e⟩,duplexed,sampled⟩ := Option.bind_eq_some_iff.mp sampled
  obtain ⟨⟨c,f⟩,-,eq⟩ := Option.bind_eq_some_iff.mp sampled
  cases eq
  obtain ⟨pending,kept⟩ := (duplex_pending _).run duplexed
  exact ⟨pending,kept.trans ground⟩

private theorem absorb_ground (p : Sponge) (v : Val) (tag : UInt64) :
    BuildReturns (p.absorb v tag) (fun q => q.ground = none) := by
  unfold Sponge.absorb
  by_cases g : p.ground.isNone
  · have none : p.ground = none := Option.isNone_iff_eq_none.mp g
    simp only [g,guard_true,pure_bind]
    split
    · exact (duplex_pending p).bind fun q hq => BuildReturns.pure (hq.2.trans none)
    · exact BuildReturns.pure none
  · constructor
    intro s b x run
    simp only [_root_.guard,g,Bool.false_eq_true,↓reduceIte,failure_bind,StateT.run_failure,
      Option.failure_eq_none] at run
    cases run

theorem observe_ground (v : Val) (P : Sponge → Prop) : SpongeRuns (Transcript.observe v) P (·.ground = none) := by
  constructor
  intro s b t u a run _
  simp only [Transcript.observe,StateT.run_bind,StateT.run_get,StateT.run_monadLift,StateT.run_set,pure_bind,
    bind_assoc] at run
  obtain ⟨⟨q,d⟩,absorbed,eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  exact (absorb_ground _ _ _).run absorbed

/-- A read scalar is absorbed, which needs a sponge with no retained challenge and keeps it so. -/
theorem nextScalar_ground (P : Sponge → Prop) : SpongeRuns Transcript.nextScalar P (·.ground = none) := by
  unfold Transcript.nextScalar
  exact (SpongeRuns.any _ P).bind fun v => (observe_ground v _).bind fun _ => SpongeRuns.pure _ _

/-- A sponge with nothing pending and no retained challenge. A sample gives it, and a switched step may start there. -/
def Clear (p : Sponge) : Prop := p.pending = [] ∧ p.ground = none

theorem SpongeRuns.imp {α : Type} {f : Walk α} {P P' Q Q' : Sponge → Prop} (h : SpongeRuns f P Q)
    (pre : ∀ p, P' p → P p) (post : ∀ p, Q p → Q' p) : SpongeRuns f P' Q' :=
  ⟨fun run hp => post _ (h.run run (pre _ hp))⟩

theorem SpongeRuns.guard (p : Prop) [Decidable p] (P : Sponge → Prop) : SpongeRuns (guard p : Walk Unit) P P := by
  constructor
  intro s b t u a run h
  unfold _root_.guard at run
  split at run
  · cases run
    exact h
  · simp [Option.failure_eq_none] at run

theorem SpongeRuns.mapM {α β : Type} {f : α → Walk β} {P : Sponge → Prop} (h : ∀ a, SpongeRuns (f a) P P) :
    ∀ xs : List α, SpongeRuns (xs.mapM f) P P
  | [] => SpongeRuns.pure _ _
  | x :: xs => by
    rw [List.mapM_cons]
    exact (h x).bind fun _ => (SpongeRuns.mapM h xs).bind fun _ => SpongeRuns.pure _ _

theorem SpongeRuns.forIn {α β : Type} {f : α → β → Walk (ForInStep β)} {P : Sponge → Prop}
    (h : ∀ a b, SpongeRuns (f a b) P P) : ∀ (xs : List α) (b : β), SpongeRuns (forIn xs b f) P P
  | [], _ => SpongeRuns.pure _ _
  | x :: xs, b => by
    rw [List.forIn_cons]
    refine (h x b).bind fun step => ?_
    cases step with
    | done => exact SpongeRuns.pure _ _
    | yield c => exact SpongeRuns.forIn h xs c

theorem nextScalars_ground (n : Nat) : SpongeRuns (Transcript.nextScalars n) (·.ground = none) (·.ground = none) :=
  SpongeRuns.mapM (fun _ => nextScalar_ground _) _

theorem SpongeRuns.foldlM {α β : Type} {f : β → α → Walk β} {P : Sponge → Prop} (h : ∀ b a, SpongeRuns (f b a) P P) :
    ∀ (xs : List α) (b : β), SpongeRuns (xs.foldlM f b) P P
  | [], _ => SpongeRuns.pure _ _
  | x :: xs, b => by
    rw [List.foldlM_cons]
    exact (h b x).bind fun c => SpongeRuns.foldlM h xs c

theorem samples_ground (n : Nat) : SpongeRuns (Transcript.samples n) (·.ground = none) (·.ground = none) :=
  SpongeRuns.mapM (fun _ => sample_pending.imp (fun _ h => h) fun _ h => h.2) _

theorem sumcheckRoundPoly_ground (count : Nat) (claim : Val) (eq : Option Val) :
    SpongeRuns (Transcript.sumcheckRoundPoly count claim eq) (·.ground = none) (·.ground = none) := by
  unfold Transcript.sumcheckRoundPoly
  split
  · exact (nextScalar_ground _).bind fun _ => (nextScalars_ground _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ =>
      (SpongeRuns.lift _ _).bind fun _ => SpongeRuns.pure _ _
  · exact (nextScalars_ground _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ => (SpongeRuns.lift _ _).bind
      fun _ => (SpongeRuns.lift _ _).bind fun _ => SpongeRuns.pure _ _

/-- A round of a sumcheck from a sponge with no retained challenge ends with a clear sponge. -/
theorem round_clear (count : Nat) (claim : Val) (eq : Option Val) :
    SpongeRuns (do
      let cs ← Transcript.sumcheckRoundPoly count claim eq
      let r ← Transcript.sample
      return (r, ← polyEval cs r)) (·.ground = none) Clear :=
  (sumcheckRoundPoly_ground count claim eq).bind fun _ => sample_pending.bind fun _ =>
    (SpongeRuns.lift _ _).bind fun _ => SpongeRuns.pure _ _

theorem sumcheck_ground (claim : Val) (count : Nat) (eqs : List (Option Val)) :
    SpongeRuns (sumcheck claim count eqs) (·.ground = none) (·.ground = none) := by
  unfold sumcheck
  exact (SpongeRuns.forIn (fun _ _ => (sumcheckRoundPoly_ground _ _ _).bind fun _ =>
    (sample_pending.imp (fun _ h => h) fun _ h => h.2).bind fun _ => (SpongeRuns.lift _ _).bind fun _ =>
      SpongeRuns.pure _ _) _ _).bind fun _ => SpongeRuns.pure _ _

/-- A switched step from a clear sponge ends with a clear sponge, where its step does. -/
theorem switched_clear {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α} (h : SpongeRuns step Clear Clear) :
    SpongeRuns (Transcript.switched sel keep step) Clear Clear := by
  by_cases one : sel = .constant 1
  · subst one; simpa using h
  by_cases zero : sel = .constant 0
  · subst zero; simpa using SpongeRuns.pure keep Clear
  constructor
  intro s b t u x run clear
  obtain ⟨y,v,c,sp,d,hr,hs,-,rfl⟩ := switched_run one zero run
  obtain ⟨-,pending,ground⟩ := Mux.sponge_run hs
  exact ⟨pending clear.1,ground clear.2⟩

/-- The switched sumcheck from a clear sponge ends with a clear sponge. -/
theorem switchedSumcheck_clear (claim : Val) (count : Nat) (rounds : List (Val × Option Val)) :
    SpongeRuns (Universal.switchedSumcheck claim count rounds) Clear Clear := by
  unfold Universal.switchedSumcheck
  refine (SpongeRuns.forIn (fun r b => ?_) _ _).bind fun _ => SpongeRuns.pure _ _
  exact (switched_clear _ _ ((round_clear _ _ _).imp (fun _ h => h.2) fun _ h => h)).bind fun _ => SpongeRuns.pure _ _

end VerifierCircuit.Proof
