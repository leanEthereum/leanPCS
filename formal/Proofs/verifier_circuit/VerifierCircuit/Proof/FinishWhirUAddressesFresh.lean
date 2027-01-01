module

public import VerifierCircuit.Proof.FinishUPortsTranscript
public import VerifierCircuit.Proof.FinishInputSources
public import VerifierCircuit.Proof.FinishFrontCoverage
import Batteries.Control.Lemmas

/-! # The front words that a walk reads are new source words

`FreshFront f` says that each run of `f` from a forest extends the recording, and that each front word that the run
adds is a new source word, a cell that `Word.free` allocates in the run and that no gate defines. Each transcript step
of the walk of a range has it (`FreshFront.rules`), and so has a switched step of any step that has it
(`FreshFront.switched`). With it a step that joins no class gives its front words classes of their own
(`FrontClasses.walkQuiet`). A grind covers the nonce words that it reads (`grind_covers`, `grindCheckIf_covers`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

/-- Each run from a forest extends the recording, and each front word that it adds is a new source word. -/
def FreshFront {α : Type} (f : Walk α) : Prop :=
  ∀ {s b : Builder} {tr u : Transcript} {x : α}, ForestReady s → (f.run tr).run s = some ((x, u), b) →
    RecordingGrowth s b ∧ ∀ j ∈ u.front, j ∈ tr.front ∨ s.values.size ≤ j ∧ SourceWord b j

namespace FreshFront

theorem pure {α : Type} (x : α) : FreshFront (Pure.pure x : Walk α) := fun _ run => by
  cases run; exact ⟨growthInvariant.refl _, fun _ hj => .inl hj⟩

theorem bind {α β : Type} {f : Walk α} {g : α → Walk β} (first : FreshFront f) (next : ∀ x, FreshFront (g x)) :
    FreshFront (f >>= g) := by
  intro s b tr u y hs run
  change ((f.run tr).run s).bind _ = _ at run
  obtain ⟨⟨⟨x, v⟩, c⟩, one, two⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨g₁, fr₁⟩ := first hs one
  obtain ⟨g₂, fr₂⟩ := next x (g₁.forest hs) two
  refine ⟨growthInvariant.trans g₁ g₂, fun j hj => ?_⟩
  rcases fr₂ j hj with old | ⟨lo, src⟩
  · exact (fr₁ j old).imp_right fun ⟨lo, src⟩ => ⟨lo, g₂.sourceWord src⟩
  · exact .inr ⟨g₁.size.trans lo, src⟩

/-- The walks whose front words are new source words, as port actions, for the list and loop rules of
`FinishPortActions`. -/
@[instance_reducible] def actions : PortActions Walk where
  keeps := FreshFront
  pure := pure
  bind := bind

/-- A walk that extends the recording and keeps the front words has new front words only. -/
theorem of_front {α : Type} {f : Walk α} (keep : PortsKept f)
    (front : ∀ {s b : Builder} {tr u : Transcript} {x : α}, (f.run tr).run s = some ((x, u), b) → u.front = tr.front) :
    FreshFront f :=
  fun _ run => ⟨(keep _).eq run, fun _ hj => .inl (front run ▸ hj)⟩

theorem lift {α : Type} {f : Build α} (keep : KeepsPorts f) : FreshFront (liftM f : Walk α) :=
  of_front (keepPorts_lift keep) fun run => by
    change (f.run _).bind _ = _ at run
    obtain ⟨⟨_, _⟩, _, last⟩ := Option.bind_eq_some_iff.mp run
    cases last; rfl

theorem word : FreshFront Transcript.word := by
  intro s b tr u w hs run
  have g := (word_ports tr).eq run
  cases run
  refine ⟨g, fun j hj => ?_⟩
  rcases Array.mem_push.mp hj with old | rfl
  · exact .inl old
  · exact .inr ⟨Nat.le_refl _, free_source_word hs rfl⟩

theorem next : FreshFront Transcript.next := by
  unfold Transcript.next
  exact bind word fun _ => bind word fun _ => bind word fun _ => pure _

theorem observe (v : Val) : FreshFront (Transcript.observe v) := of_front (observe_ports v) fun run => by
  simp only [Transcript.observe, StateT.run_bind, StateT.run_get, StateT.run_monadLift, StateT.run_set, pure_bind,
    bind_assoc] at run
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp run
  cases h; rfl

theorem scalar : FreshFront Transcript.nextScalar := by
  unfold Transcript.nextScalar
  exact bind next fun v => bind (observe v) fun _ => pure v

theorem digest : FreshFront Transcript.nextDigest := by
  unfold Transcript.nextDigest
  exact bind word fun _ => bind word fun _ => bind word fun _ => bind word fun _ => bind (observe _) fun _ =>
    bind (observe _) fun _ => pure _

theorem sample : FreshFront Transcript.sample := of_front sample_ports fun run => by
  simp only [Transcript.sample, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    StateT.run_monadLift, pure_bind, bind_assoc] at run
  obtain ⟨⟨⟨_, _⟩, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp run
  cases h; rfl

theorem grind (n : Nat) : FreshFront (Transcript.grindCheck n) := by
  unfold Transcript.grindCheck
  split
  · exact pure _
  refine bind next fun nonce => of_front ?_ fun run => ?_
  · have discardBits (w : Word) : PortsKept (discard (liftM (bits w n) : Walk (List Val))) :=
      keepPorts_map _ (keepPorts_lift (keepPorts_bits w n))
    repeat first | with_reducible apply nonce_ports | apply discardBits | port_step
  · simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, pure_bind, bind_assoc] at run
    obtain ⟨⟨⟨w, q⟩, a⟩, _, done⟩ := Option.bind_eq_some_iff.mp run
    change ((((fun _ : List Val => ()) <$> (liftM (bits w n) : Walk _)).run _).run a) = _ at done
    simp only [StateT.run_map, StateT.run_monadLift, StateT.run_bind, StateT.run_pure] at done
    cases bs : (bits w n).run a with
    | none => simp [bs] at done
    | some pair => simp [bs] at done; obtain ⟨rfl, rfl⟩ := done; rfl

/-- A cell that `Word.free` allocates, pushed to the front words. -/
private theorem freePush (v : UInt64) : FreshFront (do
    let w ← (liftM (Word.free v) : Walk Word)
    modify fun t => { t with front := t.front.push w }
    return w) := by
  have keep : PortsKept (m := Walk) (do
      let w ← (liftM (Word.free v) : Walk Word)
      modify fun t => { t with front := t.front.push w }
      return w) := by
    repeat port_step
  intro s b tr u w hs run
  have g := (keep tr).eq run
  cases run
  refine ⟨g, fun j hj => ?_⟩
  rcases Array.mem_push.mp hj with old | rfl
  · exact .inl old
  · exact .inr ⟨Nat.le_refl _, free_source_word hs rfl⟩

theorem scalarOr (padding : E) : FreshFront (Transcript.nextScalarOr padding) := by
  unfold Transcript.nextScalarOr
  simp only [words, mapM_vector_three]
  refine bind (of_front keepPorts_get fun run => by cases run; rfl) fun t => ?_
  split
  · exact bind next fun v => bind (observe v) fun _ => pure v
  · exact bind (bind (freePush _) fun _ => bind (freePush _) fun _ => bind (freePush _) fun _ => pure _) fun _ =>
      bind (pure _) fun v => bind (observe v) fun _ => pure v

/-- A switched step adds the front words of its step. -/
theorem switched {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α} (h : FreshFront step)
    (each : ∀ a, KeepsPorts (Mux.mux a sel keep)) : FreshFront (Transcript.switched sel keep step) := by
  intro s b tr u x hs run
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact h hs run
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; exact pure _ hs run
  obtain ⟨y, v, c, sp, d, hr, hs', ho, rfl⟩ := switched_run one zero run
  obtain ⟨tr', v', r, -, front, -, front'⟩ := readIf_step hr
  obtain ⟨g, fr⟩ := h hs r
  have g' : RecordingGrowth c b :=
    growthInvariant.trans ((Mux.sponge_ports _ _ _).eq hs') ((each y).eq ho)
  refine ⟨growthInvariant.trans g g', fun j hj => ?_⟩
  rcases fr j (front' ▸ hj) with old | ⟨lo, src⟩
  · exact .inl (front ▸ old)
  · exact .inr ⟨lo, g'.sourceWord src⟩

/-- Each transcript step of the walk of a range adds new source words as front words. -/
instance rules : TranscriptRulesU growthInvariant actions where
  liftBuild := lift
  scalar := scalar
  digest := digest
  sample := sample
  grind := grind
  fail := fun _ run => by simp [Option.failure_eq_none] at run
  guardWalk p _ := by
    show FreshFront (guard p)
    unfold guard
    split
    · exact pure ()
    · exact fun _ run => by simp [Option.failure_eq_none] at run
  switched sel keep := fun _ h each => switched sel keep h each
  nextScalarOr := scalarOr
  reject := of_front (keepPorts_modify _) fun run => by cases run; rfl

end FreshFront

theorem seq_run {α β : Type} {f : Walk α} {g : α → Walk β} {s b : Builder} {t u : Transcript} {v : β}
    (run : ((f >>= g).run t).run s = some ((v, u), b)) :
    ∃ a p c, (f.run t).run s = some ((a, p), c) ∧ ((g a).run p).run c = some ((v, u), b) := by
  change ((f.run t).run s).bind _ = _ at run
  obtain ⟨⟨⟨a, p⟩, c⟩, h, k⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨a, p, c, h, k⟩

private theorem next_parts {s b : Builder} {tr u : Transcript} {v : Val}
    (run : (Transcript.next.run tr).run s = some ((v, u), b)) :
    ∃ d : Ext, v = .fromLimbs d ∧ u.sponge = tr.sponge ∧ u.front.toList = tr.front.toList ++ d.toList ∧
      ∀ i ∈ d.toList, i < b.values.size := by
  cases run
  refine ⟨_, rfl, rfl, by simp [List.append_assoc], ?_⟩
  simp +arith only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Array.size_push]
  and_intros <;> simp

/-- A grind covers its nonce words, so each front word that it adds is an allocated word of the circuit at its end. -/
theorem grind_covers (n : Nat) {s b : Builder} {tr u : Transcript} (queue : QueueReady tr.sponge)
    (run : ((Transcript.grindCheck n).run tr).run s = some (((), u), b)) :
    ∀ j ∈ u.front, j ∈ tr.front ∨ CoveredWord b j ∧ j < b.values.size := by
  by_cases zero : n = 0
  · simp [Transcript.grindCheck, zero] at run
    obtain ⟨rfl, rfl⟩ := run
    exact fun j hj => .inl hj
  simp only [Transcript.grindCheck, zero, ite_false] at run
  obtain ⟨y, p, c, read, rest⟩ := seq_run (f := Transcript.next) run
  obtain ⟨d, rfl, sp, fr, bound⟩ := next_parts read
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, pure_bind, bind_assoc] at rest
  obtain ⟨⟨⟨w, q⟩, a⟩, nonce, done⟩ := Option.bind_eq_some_iff.mp rest
  change ((((fun _ : List Val => ()) <$> (liftM (bits w n) : Walk _)).run {p with sponge := q}).run a) = _ at done
  simp only [StateT.run_map, StateT.run_monadLift, StateT.run_bind, StateT.run_pure] at done
  cases bs : (bits w n).run a with
  | none => simp [bs] at done
  | some pair =>
    simp [bs] at done
    obtain ⟨rfl, rfl⟩ := done
    obtain ⟨-, cover⟩ := nonce_flushes (sp ▸ queue) nonce
    have g := growthInvariant.trans ((nonce_ports _ _).eq nonce) ((bits_ports w n).eq bs)
    intro i hi
    have mem : i ∈ tr.front.toList ++ d.toList := fr ▸ Array.mem_toList_iff.mpr hi
    exact (List.mem_append.mp mem).imp Array.mem_toList_iff.mp fun m =>
      ⟨((bits_ports w n).eq bs).covered (cover i (.inr m)), (bound i m).trans_le g.size⟩

/-- A guarded grind covers its nonce words, so each front word that it adds is an allocated word of the circuit at
its end. -/
theorem grindCheckIf_covers (sel : Val) (n : Nat) {s b : Builder} {tr u : Transcript} (queue : QueueReady tr.sponge)
    (run : ((Transcript.grindCheckIf sel n).run tr).run s = some (((), u), b)) :
    ∀ j ∈ u.front, j ∈ tr.front ∨ CoveredWord b j ∧ j < b.values.size := by
  by_cases whole : sel = .constant 1 ∨ n = 0
  · simp only [Transcript.grindCheckIf, whole, ↓reduceIte] at run
    exact grind_covers n queue (by simpa using run)
  by_cases hn : n ≤ 64
  swap
  · simp [Transcript.grindCheckIf, whole, guard, hn, StateT.run_failure, Option.failure_eq_none] at run
  simp only [Transcript.grindCheckIf, whole, guard, hn, ↓reduceIte, pure_bind] at run
  obtain ⟨y, p, c, read, rest⟩ := seq_run (f := Transcript.next) run
  obtain ⟨d, rfl, sp, fr, bound⟩ := next_parts read
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, pure_bind, bind_assoc] at rest
  obtain ⟨⟨⟨w, q⟩, a⟩, nonce, done⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨-, cover⟩ := nonce_flushes (sp ▸ queue) nonce
  have g₂ := (nonce_ports _ _).eq nonce
  obtain ⟨⟨bs, a'⟩, bitsRun, done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨⟨_, u'⟩, b'⟩, loop, done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  have g₃ := (keepPorts_bits (inv := growthInvariant) _ _).eq bitsRun
  let Q := fun (b : Builder) (t : Transcript) => ∀ i ∈ t.front, i ∈ tr.front ∨ CoveredWord b i ∧ i < b.values.size
  let _ : PortActions Walk := preserving Q
  refine (?tail : WalkPost Q Q _).run ?start loop
  case tail =>
    exact keepPorts_for (m := Walk) _ _ fun _ _ => PortActions.bind (WalkPost.liftBuild fun h r i hi =>
      (h i hi).imp_right fun ⟨c, lt⟩ => ⟨((assertEqIf_ports _ _ _).eq r).covered c,
        lt.trans_le ((assertEqIf_ports _ _ _).eq r).size⟩) fun _ => PortActions.pure _
  case start =>
    intro i hi
    have mem : i ∈ tr.front.toList ++ d.toList := fr ▸ Array.mem_toList_iff.mpr hi
    exact (List.mem_append.mp mem).imp Array.mem_toList_iff.mp fun m =>
      ⟨g₃.covered (cover i (.inr m)), (bound i m).trans_le (growthInvariant.trans g₂ g₃).size⟩

end VerifierCircuit.Proof
