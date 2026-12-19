-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. π2v8's verifier is `formal/RecStatement`'s
-- (`RecStatement/Verifier8.lean`: `reduceWith8`, `runWith8`, `run8`); `Pi2Run7.lean` ported.
import RecCompose.Pi2Run
import RecStatement.Verifier8

/-!
# π2v8's run: its public data and its success do not depend on the hashes

`Pi2Run7.lean` for `RecStatement.runWith8` (the stream: `pi2Bytes8` bytes, the public reads, `W`'s and `Q`'s roots and
out-of-domain answers, the `2^r` fold values and `σ'` only; the verifier computes `κ(t)`). Originally: over any lawful monad and any permutation `F`, at any IV, it succeeds
exactly when the stream has `pi2Bytes8 s.spec7.spec` bytes (the same layout as π2v4's: the public reads, `W`'s and `Q`'s roots
and out-of-domain answers, the `2^r` fold values, then `κ'` and `σ'`; only two challenges `α, γ` are sampled before
`Q`'s commitment, none read), and then its public scalars are `pi2Pubs s.spec7.spec input frameAt stream` and its pair points
theirs (`runWith8_post`).
-/

set_option linter.unusedSectionVars false

namespace RecCompose

open UniStatement LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- **The bytes π2v8's verifier reads**: the public reads, `W`'s and `Q`'s roots, the `2^r` fold values and `σ'`. -/
def pi2Bytes8 (s : RecStatement.Spec) : ℕ :=
  (s.reads.map RecStatement.Read.bytes).sum + (32 + (24 + (32 + (24 + (24 * 2 ^ s.logRow + 24)))))

section Generic

variable {m : Type → Type} [Monad m] [LawfulMonad m]

theorem reads_reduceWith8 (F : KeccakState → m KeccakState) (s : RecStatement.Spec8) (stmt : List E)
    (frameAt : ℕ → List UInt8) :
    Reads (RecStatement.reduceWith8 F s stmt frameAt) (pi2Bytes8 s.spec7.spec) fun d cur r ↦
      r.scalars = foldReads RecStatement.Read.bytes (pubsStep frameAt) d cur s.spec7.spec.reads stmt ∧
        r.pairPoints = r.scalars.map RecStatement.pairPoint := by
  unfold RecStatement.reduceWith8
  refine reads_mono (reads_bind (reads_forIn RecStatement.Read.bytes (pubsStep frameAt) _ (fun rd b ↦ ?_) s.spec7.spec.reads stmt)
    fun pubs _ ↦
      reads_bind reads_nextRoot fun wRoot _ ↦
      reads_bind reads_nextScalar fun wOod _ ↦
      reads_bind (reads_sample F) fun α _ ↦
      reads_bind (reads_sample F) fun γ _ ↦
      reads_bind reads_nextRoot fun qRoot _ ↦
      reads_bind reads_nextScalar fun qOod _ ↦
      reads_bind (reads_sample F) fun t _ ↦
      reads_bind (reads_nextScalars _) fun a _ ↦
      reads_bind reads_nextScalar fun σ' _ ↦
      reads_bind (reads_sample F) fun ρ _ ↦ reads_pure _) (by unfold pi2Bytes8; omega) ?_
  · cases rd with
    | integer bytes =>
      refine reads_mono (reads_bind (reads_nextInteger bytes) fun x _ ↦ reads_pure _) rfl ?_
      rintro d cur st ⟨x, hx, hst⟩
      subst hx hst
      rfl
    | root =>
      refine reads_mono (reads_bind reads_nextRoot fun x _ ↦ reads_pure _) rfl ?_
      rintro d cur st ⟨x, hx, hst⟩
      subst hx hst
      rfl
    | scalar =>
      refine reads_mono (reads_bind reads_nextScalar fun x _ ↦ reads_pure _) rfl ?_
      rintro d cur st ⟨x, hx, hst⟩
      subst hx hst
      rfl
    | narrow =>
      refine reads_mono (reads_bind reads_nextNarrow fun x _ ↦ reads_pure _) rfl ?_
      rintro d cur st ⟨x, hx, hst⟩
      subst hx hst
      rfl
    | frame p =>
      refine reads_mono (reads_pure _) rfl ?_
      rintro d cur st hst
      subst hst
      rfl
  · rintro d cur r ⟨pubs, hpubs, w, -, wo, -, α, -, γ, -, q, -, qo, -, t, -, a, -, sv, -, ρ, -, hr⟩
    subst hr
    exact ⟨hpubs, rfl⟩

/-- **π2's run, over any permutation, at any IV**: it succeeds exactly when the stream has `pi2Bytes8 s.spec7.spec` bytes, and then
its public scalars are `pi2Pubs` and its pair points theirs. -/
theorem runWith8_post (F : KeccakState → m KeccakState) (s : RecStatement.Spec8) (iv input : List UInt8)
    (frameAt : ℕ → List UInt8) (stream : Array UInt8) :
    Holds (RecStatement.runWith8 F s iv input frameAt stream) fun o ↦
      (∀ r, o.result = .ok r → stream.size = pi2Bytes8 s.spec7.spec ∧ r.scalars = pi2Pubs s.spec7.spec input frameAt stream ∧
        r.pairPoints = r.scalars.map RecStatement.pairPoint) ∧
      (stream.size = pi2Bytes8 s.spec7.spec → ∃ r, o.result = .ok r) := by
  unfold RecStatement.runWith8
  refine holds_bind (holds_true _) fun seed _ ↦ holds_bind (Q := fun p ↦
    (∀ r, p.1 = .ok r → stream.size = pi2Bytes8 s.spec7.spec ∧ r.scalars = pi2Pubs s.spec7.spec input frameAt stream ∧
        r.pairPoints = r.scalars.map RecStatement.pairPoint) ∧
      (stream.size = pi2Bytes8 s.spec7.spec → ∃ r, p.1 = .ok r)) ?_ fun p hp ↦ ?_
  · rw [ExceptT.run_bind, StateT.run_bind]
    refine holds_bind (reads_reduceWith8 F s (publicWordsOf input) frameAt (Chan.start seed stream)) ?_
    rintro ⟨e, c'⟩ ⟨hd, hok, hfit⟩
    simp only [Chan.start] at hd hok hfit
    cases e with
    | error err =>
      simp only [StateT.run_pure]
      refine holds_pure ⟨fun r hr ↦ absurd hr (by simp), fun hsz ↦ ?_⟩
      obtain ⟨a, ha⟩ := hfit (by omega)
      exact absurd ha (by simp)
    | ok r =>
      simp only
      obtain ⟨hcur, hsc, hpp⟩ := hok r rfl
      rw [ExceptT.run_bind, StateT.run_bind, finish_run]
      simp only [pure_bind]
      split_ifs with hf
      · simp only
        refine holds_pure ⟨fun r' hr' ↦ ?_, fun _ ↦ ⟨r, rfl⟩⟩
        simp only [Except.ok.injEq] at hr'
        subst hr'
        refine ⟨by rw [← hd, ← hf, hcur]; omega, hsc, hpp⟩
      · simp only [StateT.run_pure]
        refine holds_pure ⟨fun r' hr' ↦ absurd hr' (by simp), fun hsz ↦ absurd ?_ hf⟩
        rw [hcur, hd, hsz]; omega
  · obtain ⟨result, chan⟩ := p
    exact holds_pure hp

end Generic

/-- **The run over the permutation and the run over Keccak-f[1600] agree on the public data** (π2v8). -/
theorem run8_ok_of_runWith8 {m : Type → Type} [Monad m] [LawfulMonad m] (s : RecStatement.Spec8)
    (input : List UInt8) (frameAt : ℕ → List UInt8) (stream : Array UInt8) (iv' : List UInt8)
    (r : RecStatement.Reduced7) (hsz : stream.size = pi2Bytes8 s.spec7.spec)
    (hsc : r.scalars = pi2Pubs s.spec7.spec input frameAt stream)
    (hpp : r.pairPoints = r.scalars.map RecStatement.pairPoint) :
    ∃ r', (RecStatement.run8 s iv' input frameAt stream).result = .ok r' ∧ r'.scalars = r.scalars ∧
      r'.pairPoints = r.pairPoints := by
  have h := holds_id (runWith8_post (m := Id) (fun x ↦ pure (keccakF1600 x)) s iv' input frameAt stream)
  obtain ⟨r', hr'⟩ := h.2 hsz
  obtain ⟨-, hsc', hpp'⟩ := h.1 r' hr'
  exact ⟨r', hr', by rw [hsc', hsc], by rw [hpp', hpp, hsc', hsc]⟩

end RecCompose

/-- info: 'RecCompose.runWith8_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.runWith8_post

/-- info: 'RecCompose.run8_ok_of_runWith8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.run8_ok_of_runWith8
