module

public import VerifierCircuit.Proof.FinishUAddresses
public import VerifierCircuit.Proof.FinishMerkleDependencies
import VerifierCircuit.Proof.FinishFrontCoverage
import VerifierCircuit.Proof.WalkGateWires
import Batteries.Control.Lemmas

/-! # Front words that reach the circuit through gates

A switched step that does not flush the sponge, such as a residual block of the last WHIR level, replaces each pending
value by a selection gate output, so its front words are never Keccak inputs and `FrontBacked` fails after it. Each
front word still reaches a backed word through the gates of the builder (`FrontReaches`): a front word of the block is
an operand of the selection, whose output is a pending value that a later duplex covers. Each transcript step of the
walk of a range keeps this (`reachesRulesU`), a switched step from any queue where its step extends the recording
(`switched_reaches`), and the guarded grind (`grindCheckIf_reaches`). At an empty queue each front word is a raw
dependency (`FrontReaches.raw`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof
open Spec.Field Spec.VerifierCircuit
attribute [local instance] growthInvariant

/-- A word reaches a word of `P` through the gates of the builder: it is in `P`, or it is in the slots of a gate whose
first output limb reaches one. -/
inductive Reaches (b : Builder) (P : Word → Prop) : Word → Prop
  | here {i} (h : P i) : Reaches b P i
  | gate {g : Gate} {i} (emitted : g ∈ b.circuit.gates) (out : Reaches b P g.d[0]) (word : i ∈ gateSlots g) :
    Reaches b P i

/-- Reaching moves to a builder with more gates, where each word of `P` reaches a word of `Q`. -/
theorem Reaches.move {s b : Builder} {P Q : Word → Prop} (gates : ∀ g ∈ s.circuit.gates, g ∈ b.circuit.gates)
    (h : ∀ i, P i → Reaches b Q i) {i : Word} (r : Reaches s P i) : Reaches b Q i := by
  induction r with
  | here hp => exact h _ hp
  | gate hg _ word out => exact .gate (gates _ hg) out word

/-- A word that reaches a word of the circuit is a raw dependency. -/
theorem Reaches.raw {b : Builder} {i : Word} (r : Reaches b (CoveredWord b) i) : RawDependency b i := by
  induction r with
  | here h => exact .covered h
  | gate hg _ word out => exact .gate hg out word

/-- Each pending value is a value of three cells of the builder. -/
def PendingCells (b : Builder) (pending : List (Val × UInt64)) : Prop :=
  ∀ x ∈ pending, ∃ d, x.1 = Val.fromLimbs d ∧ Bounded d b

/-- The duplex queue is ready, its values are cells of the builder, and each front word reaches a word that the sponge
backs through the gates of the builder. -/
structure FrontReaches (b : Builder) (t : Transcript) : Prop where
  queue : QueueReady t.sponge
  pending : PendingCells b t.sponge.pending
  words : ∀ i ∈ t.front, Reaches b (Backed b t.sponge) i

/-- A step that extends the recording, moves each backed word to a backed word and backs each new front word keeps
the front words reaching. -/
theorem FrontReaches.step {s b : Builder} {t u : Transcript} (h : FrontReaches s t) (g : RecordingGrowth s b)
    (queue : QueueReady u.sponge) (pending : PendingCells b u.sponge.pending)
    (back : ∀ j, Backed s t.sponge j → Backed b u.sponge j)
    (front : ∀ i ∈ u.front, i ∈ t.front ∨ Backed b u.sponge i) : FrontReaches b u :=
  ⟨queue, pending, fun i hi => (front i hi).elim (fun old => (h.words i old).move g.gates fun j hj => .here (back j hj))
    .here⟩

/-- Backed front words reach backed words. -/
theorem FrontBacked.reaches {b : Builder} {t : Transcript} (h : FrontBacked b t)
    (pending : PendingCells b t.sponge.pending) :
    FrontReaches b t := ⟨h.queue, pending, fun i hi => .here (h.words i hi)⟩


/-- The pending values stay cells of a larger builder. -/
theorem PendingCells.grow {s b : Builder} {p : List (Val × UInt64)} (h : PendingCells s p)
    (g : s.values.size ≤ b.values.size) : PendingCells b p := fun x m =>
  let ⟨d, e, hd⟩ := h x m; ⟨d, e, fun w m => (hd w m).trans_le g⟩

/-- The front words keep reaching backed words where the recording extends. -/
theorem FrontReaches.grow {s b : Builder} {t : Transcript} (h : FrontReaches s t) (g : RecordingGrowth s b) :
    FrontReaches b t :=
  h.step g h.queue (h.pending.grow g.size) (fun _ => Or.imp_left g.covered) fun _ hi => .inl hi

private theorem next_run {s b : Builder} {t u : Transcript} {v : Val}
    (run : (Transcript.next.run t).run s = some ((v, u), b)) :
    ∃ d, v = Val.fromLimbs d ∧ u.sponge = t.sponge ∧ u.front.toList = t.front.toList ++ d.toList ∧
      Bounded d b ∧ RecordingGrowth s b := by
  have g := (next_ports t).eq run
  cases run
  refine ⟨_, rfl, rfl, by simp [List.append_assoc], ?_, g⟩
  simp +arith only [Bounded, Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Array.size_push]
  and_intros <;> simp

private theorem absorb_pending {p q : Sponge} {v : Val} {k : UInt64} {s c : Builder}
    (run : (p.absorb v k).run s = some (q, c)) : ∀ x ∈ q.pending, x ∈ p.pending ∨ x = (v, k) := by
  cases ground : p.ground with
  | some _ => simp [Sponge.absorb, ground, Option.failure_eq_none] at run
  | none =>
    by_cases full : p.pending.length = 4
    · simp only [Sponge.absorb, ground, Option.isNone_none, guard_true, pure_bind, full, ite_true,
        StateT.run_bind] at run
      obtain ⟨⟨sp, _⟩, duplex, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      simp only [Sponge.duplex, StateT.run_bind] at duplex
      obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp duplex
      obtain ⟨⟨_, _⟩, _, done⟩ := Option.bind_eq_some_iff.mp h
      cases done
      intro x m; exact .inr (by simpa using m)
    · simp [Sponge.absorb, ground, full] at run
      obtain ⟨rfl, rfl⟩ := run
      intro x m
      rcases List.mem_append.mp m with m | m
      · exact .inl m
      · exact .inr (List.mem_singleton.mp m)

/-- Observing a value of bounded cells keeps the queue ready and the pending values cells, backs the cells of the
value and keeps each backed word backed. -/
private theorem observe_moves {s b : Builder} {t u : Transcript} {d : Ext} (queue : QueueReady t.sponge)
    (pending : PendingCells s t.sponge.pending) (hd : Bounded d s)
    (run : ((Transcript.observe (.fromLimbs d)).run t).run s = some (((), u), b)) :
    RecordingGrowth s b ∧ QueueReady u.sponge ∧ PendingCells b u.sponge.pending ∧ u.front = t.front ∧
      ∀ j, Backed s t.sponge j ∨ j ∈ d.toList → Backed b u.sponge j := by
  have g := (observe_ports _ t).eq run
  simp only [Transcript.observe, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    StateT.run_monadLift, pure_bind, bind_assoc] at run
  obtain ⟨⟨p, c⟩, absorb, h⟩ := Option.bind_eq_some_iff.mp run
  cases h
  obtain ⟨q, back⟩ := absorb_backs queue absorb
  refine ⟨g, q, ?_, rfl, back⟩
  have shape := absorb_pending absorb
  intro x m
  rcases shape x m with m | rfl
  · exact (pending.grow g.size) x m
  · exact ⟨d, rfl, fun w m => (hd w m).trans_le g.size⟩


private theorem four_run {s b : Builder} {t u : Transcript} {d : Digest}
    (run : (readFour.run t).run s = some ((d, u), b)) : Bounded d b := by
  cases run
  simp +arith only [Bounded, Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Array.size_push]
  and_intros <;> simp

/-- A scalar read keeps the front words reaching backed words. -/
theorem scalar_reaches : WalkPost FrontReaches FrontReaches Transcript.nextScalar := by
  constructor; intro s b t u v h run
  obtain ⟨x, p, c, read, rest⟩ := seqWalk (f := Transcript.next) run
  obtain ⟨d, rfl, sp, fr, hd, g⟩ := next_run read
  obtain ⟨⟨⟩, p', c', obs, done⟩ := seqWalk (f := Transcript.observe _) rest
  cases done
  obtain ⟨g', queue, pending, front, back⟩ := observe_moves (sp ▸ h.queue) (sp ▸ h.pending.grow g.size) hd obs
  refine h.step (growthInvariant.trans g g') queue pending
    (fun j hj => back j (.inl (sp ▸ Or.imp_left g.covered hj))) fun i hi => ?_
  have mem : i ∈ t.front.toList ++ d.toList := fr ▸ Array.mem_toList_iff.mpr (front ▸ hi)
  exact (List.mem_append.mp mem).imp Array.mem_toList_iff.mp fun m => back i (.inr m)

/-- A digest read keeps the front words reaching backed words. -/
theorem digest_reaches : WalkPost FrontReaches FrontReaches Transcript.nextDigest := by
  constructor; intro s b t u d h run
  have form : Transcript.nextDigest = (do
      let r ← readFour
      Transcript.observe (.fromLimbs #v[r[0], r[1], 0])
      Transcript.observe (.fromLimbs #v[r[2], r[3], 0])
      pure r) := by simp only [readFour, Transcript.nextDigest, bind_assoc, pure_bind]
  rw [form] at run
  obtain ⟨r, p, c, read, rest⟩ := seqWalk (f := readFour) run
  obtain ⟨⟨⟩, x, a, obs, rest⟩ := seqWalk (f := Transcript.observe _) rest
  obtain ⟨⟨⟩, y, e, obs', last⟩ := seqWalk (f := Transcript.observe _) rest
  cases last
  obtain ⟨sp, fr⟩ := four_cells read
  have g := four_growth read
  have hr := four_run read
  have half (i j : Fin 4) : Bounded (#v[d[i], d[j], 0] : Ext) c := by
    intro w m
    simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at m
    have hi : d[i] < c.values.size := hr _ (by simp)
    rcases m with rfl | rfl | rfl
    · exact hi
    · exact hr _ (by simp)
    · exact Nat.zero_lt_of_lt hi
  obtain ⟨g₁, queue, pending, front, back⟩ :=
    observe_moves (sp ▸ h.queue) (sp ▸ h.pending.grow g.size) (half 0 1) obs
  obtain ⟨g₂, queue', pending', front', back'⟩ :=
    observe_moves queue pending (fun w m => (half 2 3 w m).trans_le g₁.size) obs'
  refine h.step (growthInvariant.trans g (growthInvariant.trans g₁ g₂)) queue' pending'
    (fun j hj => back' j (.inl (back j (.inl (sp ▸ Or.imp_left g.covered hj))))) fun i hi => ?_
  have mem : i ∈ t.front.toList ++ d.toList := fr ▸ Array.mem_toList_iff.mpr ((front'.trans front) ▸ hi)
  rcases List.mem_append.mp mem with old | new
  · exact .inl (Array.mem_toList_iff.mp old)
  · exact .inr ((digest_parts d i new).elim (fun m => back' i (.inl (back i (.inr m)))) (fun m => back' i (.inr m)))

/-- A sample flushes the sponge, so each backed word is a word of the circuit after it. -/
theorem sample_reaches : WalkPost FrontReaches FrontReaches Transcript.sample := by
  constructor; intro s b t u v h run
  have g := (sample_ports t).eq run
  simp only [Transcript.sample, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    StateT.run_monadLift, pure_bind, bind_assoc] at run
  obtain ⟨⟨⟨c, p⟩, a⟩, sample, done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  obtain ⟨empty, covered⟩ := sample_flushes h.queue sample
  exact h.step g ⟨by simp [empty], fun _ => empty⟩ (fun x m => by simp [empty] at m)
    (fun j hj => .inl (covered j hj)) fun i hi => .inl hi

/-- A grind flushes the sponge with its nonce. -/
theorem grind_reaches (n : Nat) : WalkPost FrontReaches FrontReaches (Transcript.grindCheck n) := by
  constructor; intro s b t u x h run
  have g := (grind_ports n t).eq run
  by_cases zero : n = 0
  · simp [Transcript.grindCheck, zero] at run
    obtain ⟨rfl, rfl⟩ := run
    exact h
  simp only [Transcript.grindCheck, zero, ite_false] at run
  obtain ⟨y, p, c, read, rest⟩ := seqWalk (f := Transcript.next) run
  obtain ⟨d, rfl, sp, fr, -, g₁⟩ := next_run read
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, pure_bind, bind_assoc] at rest
  obtain ⟨⟨⟨j, q⟩, a⟩, nonce, done⟩ := Option.bind_eq_some_iff.mp rest
  change ((((fun _ : List Val => ()) <$> (liftM (bits j n) : Walk _)).run {p with sponge := q}).run a) = _ at done
  simp only [StateT.run_map, StateT.run_monadLift, StateT.run_bind, StateT.run_pure] at done
  cases bs : (bits j n).run a with
  | none => simp [bs] at done
  | some pair =>
    obtain ⟨xs, e⟩ := pair
    simp [bs] at done
    obtain ⟨rfl, rfl⟩ := done
    obtain ⟨empty, cover⟩ := nonce_flushes (sp ▸ h.queue) nonce
    have last := (bits_ports j n).eq bs
    refine h.step g ⟨by simp [empty], fun _ => empty⟩ (fun x m => by simp [empty] at m)
      (fun i hi => .inl (last.covered (cover i (.inl (sp ▸ Or.imp_left g₁.covered hi))))) fun i hi => ?_
    have mem : i ∈ t.front.toList ++ d.toList := fr ▸ Array.mem_toList_iff.mpr hi
    exact (List.mem_append.mp mem).imp Array.mem_toList_iff.mp fun m => .inl (last.covered (cover i (.inr m)))


/-- A scalar read with padding keeps the front words reaching backed words on both branches. -/
theorem scalarOr_reaches (padding : E) :
    WalkPost FrontReaches FrontReaches (Transcript.nextScalarOr padding) := by
  constructor; intro s b t u v h run
  obtain ⟨d, c, p, rfl, g, fresh, absorb, sponge, front⟩ := scalarOr_parts padding run
  have g' := (absorb_ports _ _ 1).eq absorb
  have obs : ((Transcript.observe (.fromLimbs d)).run t).run c = some (((), {t with sponge := p}), b) := by
    simp [Transcript.observe, StateT.run_bind, StateT.run_get, StateT.run_set, absorb]
  obtain ⟨-, queue, pending, -, back⟩ := observe_moves h.queue (h.pending.grow g.size) fresh obs
  refine h.step (growthInvariant.trans g g') (sponge ▸ queue) (sponge ▸ pending)
    (fun j hj => sponge ▸ back j (.inl (Or.imp_left g.covered hj))) fun i hi => ?_
  rcases List.mem_append.mp (front ▸ Array.mem_toList_iff.mpr hi) with old | new
  · exact .inl (Array.mem_toList_iff.mp old)
  · exact .inr (sponge ▸ back i (.inr new))

theorem gate_bounded {s t : Builder} {a b c d : Ext} (run : (gate a b c).run s = some (d, t)) :
    Bounded d t := by
  simp only [gate, StateT.run_bind, StateT.run_get, pure_bind] at run
  split at run
  · cases run; intro w m; simp at m; rcases m with rfl | rfl | rfl <;> simp
  · obtain ⟨⟨out, c⟩, read, rest⟩ := Option.bind_eq_some_iff.mp run
    cases rest
    exact fun w m => (free_vector_range read w m).2

theorem gate_out {s t : Builder} {a b c d : Ext} (run : (gate a b c).run s = some (d, t)) :
    s.values.size ≤ d[0] ∧ Bounded d t ∧ (⟨a, b, c, d⟩ : Gate) ∈ t.circuit.gates :=
  ⟨(gate_first run).ge, gate_bounded run, emitted_raw_gate run⟩

/-- The product of a selector that is not a constant 0 or 1 with a value of cells has new cells, the output of a gate
that reads the cells. -/
theorem mul_fresh {s t : Builder} {sel p : Val} {T : Ext} (one : sel ≠ .constant 1) (zero : sel ≠ .constant 0)
    (run : (sel.mul (.fromLimbs T)).run s = some (p, t)) :
    ∃ P, p = .fromLimbs P ∧ s.values.size ≤ P[0] ∧ Bounded P t ∧
      ∃ g ∈ t.circuit.gates, g.d = P ∧ ∀ i ∈ T.toList, i ∈ gateSlots g := by
  obtain ⟨cs, k⟩ := sel
  cases cs with
  | none =>
    have k0 : k ≠ 0 := fun h => zero (by rw [h]; rfl)
    have k1 : k ≠ 1 := fun h => one (by rw [h]; rfl)
    simp only [Val.mul, Val.fromLimbs, Val.scale, k0, k1, ↓reduceIte, StateT.run_bind] at run
    obtain ⟨⟨K, s₁⟩, consts, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
    simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    obtain ⟨fresh, bound, emitted⟩ := gate_out g
    exact ⟨P, by simp [Val.fromLimbs], ((KeepsPorts.eq (inv := growthInvariant) (limbs_ports _) consts).size.trans
      fresh), bound, _, emitted, rfl, fun i m => by simp [gateSlots, m]⟩
  | some x =>
    by_cases k1 : k = 1
    · subst k1
      simp only [Val.mul, Val.fromLimbs, one_ne_zero, zero_ne_one, decide_false, decide_true, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at done
      obtain ⟨rfl, rfl⟩ := done
      obtain ⟨fresh, bound, emitted⟩ := gate_out g
      exact ⟨P, rfl, fresh, bound, _, emitted, rfl, fun i m => by simp [gateSlots, m]⟩
    · simp only [Val.mul, Val.fromLimbs, k1, zero_ne_one, decide_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte] at run
      obtain ⟨⟨X, s₁⟩, lim, run⟩ := Option.bind_eq_some_iff.mp run
      simp only [Val.limbs, ↓reduceIte] at run
      obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      obtain ⟨fresh, bound, emitted⟩ := gate_out g
      exact ⟨P, rfl, (KeepsPorts.eq (inv := growthInvariant) (limbs_ports _) lim).size.trans fresh, bound, _, emitted,
        rfl, fun i m => by simp [gateSlots, m]⟩

theorem add_gate {d e : Ext} (same : d ≠ e) :
    (Val.fromLimbs d).add (.fromLimbs e) = Val.fromLimbs <$> gate d oneExt e := by
  simp [Val.add, Val.fromLimbs, same, bind_pure_comp]; rfl

/-- The selection of a pending value of cells against a pending value of older cells gives a value of new cells, and
each word of the first value reaches a word of the output through the gates of the selection. -/
private theorem mux_pending {s t : Builder} {sel : Val} {d e : Ext} {v : Val} (one : sel ≠ .constant 1)
    (zero : sel ≠ .constant 0) (he : Bounded e s)
    (run : (mux sel (.fromLimbs d) (.fromLimbs e)).run s = some (v, t)) :
    ∃ o, v = .fromLimbs o ∧ Bounded o t ∧ ∀ i ∈ d.toList, Reaches t (· ∈ o.toList) i := by
  simp only [mux, one, zero, ↓reduceIte, StateT.run_bind] at run
  obtain ⟨⟨sum, s₁⟩, add, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨p, s₂⟩, mul, last⟩ := Option.bind_eq_some_iff.mp rest
  by_cases same : d = e
  · subst same
    simp [Val.add, Val.fromLimbs] at add
    obtain ⟨rfl, rfl⟩ := add
    have hp : p = .constant 0 ∧ s₂ = s := by
      obtain ⟨cs, k⟩ := sel
      cases cs <;> simp [Val.mul, Val.scale, Val.constant] at mul <;> exact ⟨mul.1.symm, mul.2.symm⟩
    obtain ⟨rfl, rfl⟩ := hp
    simp [Val.add, Val.fromLimbs] at last
    obtain ⟨rfl, rfl⟩ := last
    exact ⟨d, by simp [Val.fromLimbs, Val.constant], he, fun i m => .here m⟩
  rw [add_gate same] at add
  change ((gate d oneExt e).run s).bind _ = _ at add
  obtain ⟨⟨T, a⟩, g₁, done⟩ := Option.bind_eq_some_iff.mp add
  cases done
  have z₁ := (KeepsPorts.eq (inv := growthInvariant) (KeepsPorts.gate _ _ _) g₁)
  obtain ⟨P, rfl, fresh, -, G, hG, hGd, slots⟩ := mul_fresh one zero mul
  have z₂ := (KeepsPorts.eq (inv := growthInvariant) (KeepsPorts.mul _ _) mul)
  have ne : P ≠ e := fun h => by
    have low := he e[0] (by simp)
    rw [← h] at low
    exact absurd (z₁.size.trans fresh) (Nat.not_le.mpr low)
  rw [add_gate ne] at last
  change ((gate P oneExt e).run s₂).bind _ = _ at last
  obtain ⟨⟨O, b⟩, g₃, done⟩ := Option.bind_eq_some_iff.mp last
  cases done
  have z₃ := (KeepsPorts.eq (inv := growthInvariant) (KeepsPorts.gate _ _ _) g₃)
  obtain ⟨-, bound, emitted⟩ := gate_out g₃
  refine ⟨O, rfl, bound, fun i m => .gate (z₃.gates _ (z₂.gates _ (emitted_raw_gate g₁))) ?_ (by simp [gateSlots, m])⟩
  refine .gate (z₃.gates _ hG) ?_ (slots _ (by simp))
  rw [hGd]
  exact .gate emitted (.here (by simp)) (by simp [gateSlots])


/-- The selection of the pending values: each output entry is a value of bounded cells, and each word of a value of
the first list reaches a word of an output value through the gates of the selections. -/
private theorem pending_mux {sel : Val} (one : sel ≠ .constant 1) (zero : sel ≠ .constant 0) :
    ∀ (xs ys : List (Val × UInt64)) {s t : Builder} {zs : List (Val × UInt64)},
      xs.length = ys.length → PendingCells s xs → PendingCells s ys →
      ((xs.zip ys).mapM (fun (x : (Val × UInt64) × (Val × UInt64)) => do
        let v ← mux sel x.1.1 x.2.1
        pure (v, x.1.2))).run s = some (zs, t) →
      RecordingGrowth s t ∧ PendingCells t zs ∧ zs.length = xs.length ∧
        ∀ j, (∃ d k, (Val.fromLimbs d, k) ∈ xs ∧ j ∈ d.toList) →
        Reaches t (fun w => ∃ o k, (Val.fromLimbs o, k) ∈ zs ∧ w ∈ o.toList) j
  | [], _, s, t, zs, _, _, _, run => by
    cases run
    exact ⟨growthInvariant.refl _, (fun _ m => by simp at m), by simp, (fun _ ⟨_, _, m, _⟩ => by simp at m)⟩
  | _ :: _, [], _, _, _, len, _, _, _ => by simp at len
  | (a, tag) :: xs, (b, tag') :: ys, s, t, zs, len, hx, hy, run => by
    rw [List.zip_cons_cons, List.mapM_cons] at run
    simp only [StateT.run_bind] at run
    obtain ⟨⟨z, c⟩, head, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨zs', e⟩, tail, done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨⟨v, c'⟩, m, done⟩ := Option.bind_eq_some_iff.mp head
    cases done
    obtain ⟨d, rfl, hd⟩ := hx _ List.mem_cons_self
    obtain ⟨e', rfl, he⟩ := hy _ List.mem_cons_self
    obtain ⟨o, rfl, ho, reach⟩ := mux_pending one zero he m
    have g := KeepsPorts.eq (inv := growthInvariant) (mux_ports _ _ _) m
    obtain ⟨g', hz, hl, back⟩ := pending_mux one zero xs ys (by simpa using len)
      (fun x m => (hx x (.tail _ m)).imp fun _ ⟨q, b⟩ => ⟨q, fun w n => (b w n).trans_le g.size⟩)
      (fun x m => (hy x (.tail _ m)).imp fun _ ⟨q, b⟩ => ⟨q, fun w n => (b w n).trans_le g.size⟩) tail
    refine ⟨growthInvariant.trans g g', fun x m => ?_, by simp [hl], fun j ⟨d', k, mem, hj⟩ => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨o, rfl, fun w n => (ho w n).trans_le g'.size⟩
      · exact hz x m
    · rcases List.mem_cons.mp mem with e | mem
      · obtain ⟨hd', -⟩ := Prod.mk.inj e
        cases hd'
        exact (reach j hj).move g'.gates fun w hw => .here ⟨o, tag, List.mem_cons_self, hw⟩
      · exact (back j ⟨d', k, mem, hj⟩).move (fun _ => id) fun w ⟨o', k', m', hw⟩ =>
          .here ⟨o', k', .tail _ m', hw⟩


private theorem guard_run {p : Prop} [Decidable p] {s t : Builder} {x : Unit}
    (run : (guard p : Build Unit).run s = some (x, t)) : t = s ∧ p := by
  by_cases h : p
  · simp [h] at run; exact ⟨run.symm, h⟩
  · simp [h, StateT.run_failure, Option.failure_eq_none] at run

/-- The selection of two sponges with pending values of cells extends the recording, gives pending values of cells,
one for each pending value of the first, a retained challenge only where the first has one, and each word that the
first backs reaches a word that the output backs. -/
private theorem sponge_moves {s t : Builder} {sel : Val} {on keep sp : Sponge} (one : sel ≠ .constant 1)
    (zero : sel ≠ .constant 0) (hon : PendingCells s on.pending) (hkeep : PendingCells s keep.pending)
    (run : (Mux.mux on sel keep).run s = some (sp, t)) :
    RecordingGrowth s t ∧ PendingCells t sp.pending ∧ sp.pending.length = on.pending.length ∧
      (sp.ground ≠ none → on.ground ≠ none) ∧ ∀ j, Backed s on j → Reaches t (Backed t sp) j := by
  have g := KeepsPorts.eq (inv := growthInvariant) (Mux.sponge_ports _ _ _) run
  simp only [Mux.mux, StateT.run_bind] at run
  obtain ⟨⟨_, s₁⟩, g₁, r₁⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_, s₂⟩, g₂, r₂⟩ := Option.bind_eq_some_iff.mp r₁
  obtain ⟨⟨ps, s₃⟩, hp, r₃⟩ := Option.bind_eq_some_iff.mp r₂
  obtain ⟨⟨_, s₄⟩, hv, r₄⟩ := Option.bind_eq_some_iff.mp r₃
  obtain ⟨rfl, tags⟩ := guard_run g₁
  obtain ⟨rfl, -⟩ := guard_run g₂
  have len : on.pending.length = keep.pending.length := by simpa using congrArg List.length tags
  have last : sp.pending = ps ∧ (sp.ground ≠ none → on.ground ≠ none) ∧ RecordingGrowth s₃ t := by
    have gv := KeepsPorts.eq (inv := growthInvariant) (Mux.vector_ports _ _ _) hv
    split at r₄
    · rename_i a b ha hb
      obtain ⟨⟨_, s₅⟩, hm, r₅⟩ := Option.bind_eq_some_iff.mp r₄
      cases r₅
      change StateT.run (some <$> mux sel a b) s₄ = _ at hm
      rw [StateT.run_map] at hm
      cases h : (mux sel a b).run s₄ with
      | none => simp [h] at hm
      | some p =>
        simp only [h, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
        rw [← hm.2]
        exact ⟨rfl, fun _ => by simp [ha],
          growthInvariant.trans gv (KeepsPorts.eq (inv := growthInvariant) (mux_ports _ _ _) h)⟩
    · cases r₄
      exact ⟨rfl, fun h => absurd rfl h, gv⟩
  obtain ⟨hps, ground, g₃⟩ := last
  obtain ⟨-, hz, hl, back⟩ := pending_mux one zero _ _ len hon hkeep hp
  refine ⟨g, hps ▸ hz.grow g₃.size, by simp [hps, hl, len], ground, fun j hj => ?_⟩
  rcases hj with cover | ⟨d, k, mem, hj⟩
  · exact .here (.inl (g.covered cover))
  · exact (back j ⟨d, k, mem, hj⟩).move g₃.gates fun w ⟨o, k', m', hw⟩ => .here (.inr ⟨o, k', hps ▸ m', hw⟩)


/-- A switched step keeps the front words reaching backed words where its step does and flushes the sponge. Then the
queue at its start is empty, and each front word reaches a word of the circuit. -/
theorem switched_flush_reaches {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α} (flush : Flushes step)
    (h : WalkPost FrontReaches FrontReaches step) (each : ∀ a, @KeepsPorts growthInvariant _ (Mux.mux a sel keep)) :
    WalkPost FrontReaches FrontReaches (Transcript.switched sel keep step) := by
  constructor; intro s b tr u x hq run
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact h.run hq run
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact hq
  obtain ⟨y, v, c, sp, d, hr, hs, ho, rfl⟩ := switched_run one zero run
  obtain ⟨tr', v', r, sponge, front, sponge', front'⟩ := readIf_step hr
  have hc : FrontReaches c v' :=
    h.run ⟨sponge ▸ hq.queue, sponge ▸ hq.pending, fun i hi => sponge ▸ hq.words i (front ▸ hi)⟩ r
  have done : v'.sponge.pending = [] := flush.run (sponge ▸ ⟨hq.queue.rate, hq.queue.ground⟩) r
  have empty : tr.sponge.pending = [] := by
    have tags := (Mux.sponge_run hs).1
    rw [sponge', done] at tags
    simpa using tags.symm
  obtain ⟨-, pending, -⟩ := Mux.sponge_run hs
  have g : RecordingGrowth c b := growthInvariant.trans
    (KeepsPorts.eq (inv := growthInvariant) (Mux.sponge_ports _ _ _) hs)
    (KeepsPorts.eq (inv := growthInvariant) (each y) ho)
  refine ⟨⟨by simp [pending empty], fun _ => pending empty⟩, fun x m => by simp [pending empty] at m,
    fun i hi => ?_⟩
  refine (hc.words i (front' ▸ hi)).move g.gates fun j hj => .here (.inl (g.covered ?_))
  rcases hj with cover | ⟨_, _, m, -⟩
  · exact cover
  · rw [done] at m; cases m

/-- A switched step keeps the front words reaching backed words where its step does and extends the recording, from
any queue. The selection of the sponge replaces each pending value of the step by a gate output that its words reach.
-/
theorem switched_reaches {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α}
    (grows : @PortsKept _ _ (instPortActionsWalk (inv := growthInvariant)) _ step)
    (h : WalkPost FrontReaches FrontReaches step) (each : ∀ a, @KeepsPorts growthInvariant _ (Mux.mux a sel keep)) :
    WalkPost FrontReaches FrontReaches (Transcript.switched sel keep step) := by
  constructor; intro s b tr u x hq run
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact h.run hq run
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact hq
  obtain ⟨y, v, c, sp, d, hr, hs, ho, rfl⟩ := switched_run one zero run
  obtain ⟨tr', v', r, sponge, front, sponge', front'⟩ := readIf_step hr
  have hc : FrontReaches c v' :=
    h.run ⟨sponge ▸ hq.queue, sponge ▸ hq.pending, fun i hi => sponge ▸ hq.words i (front ▸ hi)⟩ r
  have gr := KeepsPorts.eq (inv := growthInvariant) (readIf_ports (inv := growthInvariant) sel grows tr) hr
  rw [sponge'] at hs
  obtain ⟨g, pending, len, ground, back⟩ :=
    sponge_moves one zero hc.pending (hq.pending.grow gr.size) hs
  have g' := KeepsPorts.eq (inv := growthInvariant) (each y) ho
  refine ⟨⟨by rw [len]; exact hc.queue.rate, fun hg => ?_⟩, pending.grow g'.size, fun i hi => ?_⟩
  · have empty := hc.queue.ground (ground hg)
    exact List.eq_nil_of_length_eq_zero (by rw [len, empty]; rfl)
  · refine ((hc.words i (front' ▸ hi)).move g.gates back).move g'.gates fun j hj => .here ?_
    exact hj.imp_left g'.covered

/-- Each transcript step of the walk of a range keeps the front words reaching backed words. -/
instance reachesRulesU : TranscriptRulesU growthInvariant (preserving FrontReaches) where
  liftBuild h := WalkPost.liftBuild fun ht r => ht.grow (h.eq r)
  scalar := scalar_reaches
  digest := digest_reaches
  sample := sample_reaches
  grind := grind_reaches
  fail := ⟨fun _ run => by simp [Option.failure_eq_none] at run⟩
  guardWalk := post_guard FrontReaches
  switched sel keep := switched_flush_reaches sel keep
  nextScalarOr := scalarOr_reaches
  reject := reject_kept (P := FrontReaches) fun h => ⟨h.queue, h.pending, h.words⟩



/-- The guarded grind keeps the front words reaching backed words: its nonce flushes the sponge, so each front word
and the nonce reach words of the circuit. -/
theorem grindCheckIf_reaches (sel : Val) (n : Nat) :
    WalkPost FrontReaches FrontReaches (Transcript.grindCheckIf sel n) := by
  by_cases whole : sel = .constant 1 ∨ n = 0
  · simp only [Transcript.grindCheckIf, whole, ↓reduceIte]; exact grind_reaches n
  constructor; intro s b t u x h run
  by_cases hn : n ≤ 64
  swap
  · simp [Transcript.grindCheckIf, whole, guard, hn, StateT.run_failure, Option.failure_eq_none] at run
  simp only [Transcript.grindCheckIf, whole, guard, hn, ↓reduceIte, pure_bind] at run
  obtain ⟨y, p, c, read, rest⟩ := seqWalk (f := Transcript.next) run
  obtain ⟨d, rfl, sp, fr, -, g₁⟩ := next_run read
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, pure_bind, bind_assoc] at rest
  obtain ⟨⟨⟨j, q⟩, a⟩, nonce, done⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨empty, cover⟩ := nonce_flushes (sp ▸ h.queue) nonce
  have g₂ := (nonce_ports _ _).eq nonce
  have start : FrontReaches a {p with sponge := q} := by
    refine ⟨⟨by simp [empty], fun _ => empty⟩, fun x m => by simp [empty] at m, fun i hi => ?_⟩
    have mem : i ∈ t.front.toList ++ d.toList := fr ▸ Array.mem_toList_iff.mpr hi
    rcases List.mem_append.mp mem with old | new
    · refine (h.words i (Array.mem_toList_iff.mp old)).move (growthInvariant.trans g₁ g₂).gates
        fun w hw => .here (.inl (cover w (.inl ?_)))
      exact sp ▸ Or.imp_left g₁.covered hw
    · exact .here (.inl (cover i (.inr new)))
  obtain ⟨⟨bs, a'⟩, bitsRun, done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨⟨_, u'⟩, b'⟩, loop, done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  have g₃ := (keepPorts_bits (inv := growthInvariant) _ _).eq bitsRun
  let _ : PortActions Walk := preserving FrontReaches
  refine (?tail : WalkPost FrontReaches FrontReaches _).run (start.grow g₃) loop
  case tail =>
    exact keepPorts_for (m := Walk) _ _ fun _ _ =>
      PortActions.bind (reachesRulesU.liftBuild (assertEqIf_ports _ _ _)) fun _ => PortActions.pure _

end VerifierCircuit.Proof
