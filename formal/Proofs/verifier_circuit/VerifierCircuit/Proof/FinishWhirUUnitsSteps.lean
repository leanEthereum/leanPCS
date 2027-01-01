module

public import VerifierCircuit.Proof.FinishWhirUUnitsSponge
public import VerifierCircuit.Proof.WalkRunU
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishWhirUAddressesFresh

/-! # The transcript steps of the unit selectors

Each transcript step that is not switched keeps the units and moves each held word to a held word, so it keeps
`UnitsAt` (`units_quiet`, `scalar_units`, `scalarOr_units`, `reject_units`, `digest_units`, `sample_units`,
`grind_units`, `grindCheckIf_units`). A read or a sample ends with no retained challenge. A sample from no retained
challenge duplexes, so lanes 18 and 21 are past the size of the builder before it (the second part of
`sample_units`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] unitsInvariant
variable {W : Word → Prop}

private theorem next_run {s b : Builder} {t u : Transcript} {v : Val}
    (run : (Transcript.next.run t).run s = some ((v, u), b)) : ∃ d, v = Val.fromLimbs d ∧ Bounded d b := by
  cases run
  refine ⟨_, rfl, ?_⟩
  simp +arith only [Bounded, Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Array.size_push]
  and_intros <;> simp

/-- A step that extends the recording and keeps the sponge and the units keeps `UnitsAt` and `UnitsCalm`. -/
theorem units_quiet {α : Type} (m : Nat) {f : Walk α} (ports : PortsKept f) (keeps : KeepsUnits f)
    (sponge : ∀ {s b t u a}, (f.run t).run s = some ((a, u), b) → u.sponge = t.sponge) :
    WalkPost (UnitsAt W m) (UnitsAt W m) f ∧ WalkPost (UnitsCalm W m) (UnitsCalm W m) f := by
  have step {s b t u a} (h : UnitsAt W m s t) (run : (f.run t).run s = some ((a, u), b)) : UnitsAt W m b u := by
    have g : UnitsGrowth s b := KeepsPorts.eq (inv := unitsInvariant) (ports t) run
    have sp := sponge run
    refine h.move g (sp ▸ h.1.queue) (sp ▸ h.1.pending.grow g.1.size) (fun _ _ => .inl (by rw [sp]))
      (fun x hx => (keeps.run run).1 ▸ hx) fun j hj => .here (sp ▸ hj.grow g.1)
  exact ⟨⟨step⟩, ⟨fun h run => ⟨step h.1 run, (sponge run).symm ▸ h.2⟩⟩⟩

private theorem next_units (m : Nat) : WalkPost (UnitsAt W m) (UnitsAt W m) Transcript.next :=
  (units_quiet m next_ports KeepsUnits.next fun run => by cases run; rfl).1

private theorem observe_units {m : Nat} {s b : Builder} {t u : Transcript} {d : Ext} (h : UnitsAt W m s t)
    (hd : Bounded d s) (run : ((Transcript.observe (.fromLimbs d)).run t).run s = some (((), u), b)) :
    UnitsCalm W m b u ∧ (u.sponge.pending.length = t.sponge.pending.length + 1 ∨
      LanesAbove s.values.size u.sponge) := by
  simp only [Transcript.observe, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    StateT.run_monadLift, pure_bind, bind_assoc] at run
  obtain ⟨⟨p, c⟩, absorb, done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  obtain ⟨g, queue, -, grd, shape, held, lane, count⟩ :=
    absorb_units absorb h.1.forest h.1.queue h.1.lanes
  refine ⟨⟨h.move g queue (fun x mem => ?_) lane (fun _ => id) fun j hj => .here (held j (.inl hj)), grd⟩, count⟩
  rcases shape x mem with old | rfl
  · exact (h.1.pending.grow g.1.size) x old
  · exact ⟨d, rfl, fun w m => (hd w m).trans_le g.1.size⟩

private theorem scalar_step {m : Nat} {s b : Builder} {t u : Transcript} {v : Val} (h : UnitsAt W m s t)
    (run : (Transcript.nextScalar.run t).run s = some ((v, u), b)) :
    UnitsCalm W m b u ∧ (u.sponge.pending.length = t.sponge.pending.length + 1 ∨
      LanesAbove s.values.size u.sponge) ∧ s.values.size ≤ b.values.size := by
  obtain ⟨x, p, c, read, rest⟩ := seq_run (f := Transcript.next) run
  obtain ⟨⟨⟩, p', c', obs, done⟩ := seq_run (f := Transcript.observe _) rest
  cases done
  obtain ⟨d, rfl, hd⟩ := next_run read
  have g₁ : UnitsGrowth s c := KeepsPorts.eq (inv := unitsInvariant) (next_ports t) read
  have g₂ : UnitsGrowth c b := KeepsPorts.eq (inv := unitsInvariant) (observe_ports _ p) obs
  have same : p.sponge = t.sponge := by cases read; rfl
  obtain ⟨calm, count⟩ := observe_units ((next_units m).run h read) hd obs
  exact ⟨calm, by rw [← same]; exact count.imp_right fun a => a.mono g₁.1.size, g₁.1.size.trans g₂.1.size⟩

/-- A scalar read keeps `UnitsAt` and ends with no retained challenge. -/
theorem scalar_units (m : Nat) : WalkPost (UnitsAt W m) (UnitsCalm W m) Transcript.nextScalar :=
  ⟨fun h run => (scalar_step h run).1⟩

/-- A scalar read from a builder of at least the size `n` duplexes, so lanes 18 and 21 are at least `n`, or appends a
pending value. -/
theorem scalar_renews (n j : Nat) :
    WalkPost (fun b t => UnitsCalm W 0 b t ∧ n ≤ b.values.size ∧ t.sponge.pending.length = j)
      (fun b u => UnitsCalm W n b u ∨ UnitsCalm W 0 b u ∧ n ≤ b.values.size ∧ u.sponge.pending.length = j + 1)
      Transcript.nextScalar :=
  ⟨fun ⟨h, size, len⟩ run =>
    let ⟨calm, count, grow⟩ := scalar_step h.1 run
    count.elim (fun l => .inr ⟨calm, size.trans grow, len ▸ l⟩) fun fresh =>
      .inl ⟨⟨calm.1.1, fresh.mono size⟩, calm.2⟩⟩

/-- Scalar reads keep `UnitsCalm`. -/
theorem scalars_units (m n : Nat) : WalkPost (UnitsCalm W m) (UnitsCalm W m) (Transcript.nextScalars n) :=
  let _ : PortActions Walk := preserving (UnitsCalm W m)
  keepPorts_list (m := Walk) _ fun _ => ⟨fun h run => (scalar_units m).run h.1 run⟩

/-- A digest read keeps `UnitsAt` and ends with no retained challenge. -/
theorem digest_units (m : Nat) : WalkPost (UnitsAt W m) (UnitsCalm W m) Transcript.nextDigest := by
  constructor; intro s b t u d h run
  have form : Transcript.nextDigest = (do
      let r ← readFour
      Transcript.observe (.fromLimbs #v[r[0], r[1], 0])
      Transcript.observe (.fromLimbs #v[r[2], r[3], 0])
      pure r) := by simp only [readFour, Transcript.nextDigest, bind_assoc, pure_bind]
  rw [form] at run
  obtain ⟨r, p, c, read, rest⟩ := seq_run (f := readFour) run
  obtain ⟨⟨⟩, x, a, obs, rest⟩ := seq_run (f := Transcript.observe _) rest
  obtain ⟨⟨⟩, y, e, obs', last⟩ := seq_run (f := Transcript.observe _) rest
  cases last
  have quiet := (units_quiet (W := W) m (f := readFour)
    (by unfold readFour; repeat first | exact word_ports | port_step)
    (by unfold readFour; exact KeepsUnits.word.bind fun _ => KeepsUnits.word.bind fun _ =>
      KeepsUnits.word.bind fun _ => KeepsUnits.word.bind fun _ => KeepsUnits.pure _)
    fun run => by cases run; rfl).1
  have hc := quiet.run h read
  have bound : Bounded d c := by
    cases read
    simp +arith only [Bounded, Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Array.size_push]
    and_intros <;> simp
  have half (i j : Fin 4) : Bounded (#v[d[i], d[j], 0] : Ext) c := by
    intro w m
    simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at m
    have hi : d[i] < c.values.size := bound _ (by simp)
    rcases m with rfl | rfl | rfl
    · exact hi
    · exact bound _ (by simp)
    · exact Nat.zero_lt_of_lt hi
  have ha := (observe_units hc (half 0 1) obs).1
  exact (observe_units ha.1 (fun w m => (half 2 3 w m).trans_le
    (KeepsPorts.eq (inv := unitsInvariant) (observe_ports _ p) obs).1.size) obs').1

private theorem sample_step {m : Nat} {s b : Builder} {t u : Transcript} {v : Val} (h : UnitsAt W m s t)
    (run : (Transcript.sample.run t).run s = some ((v, u), b)) :
    UnitsCalm W m b u ∧ (t.sponge.ground = none → LanesAbove s.values.size u.sponge) := by
  simp only [Transcript.sample, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    StateT.run_monadLift, pure_bind, bind_assoc] at run
  obtain ⟨⟨⟨c, p⟩, a⟩, sample, done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  obtain ⟨g, empty, grd, held, lane, fresh⟩ :=
    spongeSample_units sample h.1.forest h.1.queue h.1.lanes
  exact ⟨⟨h.move g ⟨by simp [empty], fun _ => empty⟩ (by simp [PendingCells, empty]) lane (fun _ => id)
    fun j hj => .here (held j hj), grd⟩, fresh⟩

/-- A sample keeps `UnitsAt` and ends with no retained challenge. From no retained challenge it duplexes, so lanes 18
and 21 are past the size of the builder before it. -/
theorem sample_units (m : Nat) : WalkPost (UnitsAt W m) (UnitsCalm W m) Transcript.sample ∧
    WalkPost (fun b t => UnitsCalm W 0 b t ∧ m ≤ b.values.size) (UnitsCalm W m) Transcript.sample :=
  ⟨⟨fun h run => (sample_step h run).1⟩, ⟨fun h run =>
    let ⟨calm, fresh⟩ := sample_step h.1.1 run
    ⟨⟨calm.1.1, (fresh h.1.2).mono h.2⟩, calm.2⟩⟩⟩

private theorem grind_step {m n : Nat} {s b : Builder} {t u : Transcript} {x : Unit} (h : UnitsAt W m s t)
    (run : ((Transcript.grindCheck n).run t).run s = some ((x, u), b)) :
    UnitsAt W m b u ∧ (n ≠ 0 → LanesAbove s.values.size u.sponge) := by
  by_cases zero : n = 0
  · simp [Transcript.grindCheck, zero] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨h, fun h => absurd zero h⟩
  simp only [Transcript.grindCheck, zero, ite_false] at run
  obtain ⟨y, p, c, read, rest⟩ := seq_run (f := Transcript.next) run
  obtain ⟨d, rfl, -⟩ := next_run read
  have hc := (next_units m).run h read
  have g₁ : UnitsGrowth s c := KeepsPorts.eq (inv := unitsInvariant) (next_ports t) read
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
    obtain ⟨g, empty, -, covered, fresh, alloc⟩ := nonce_units nonce hc.1.forest hc.1.queue hc.1.lanes
    have g' : UnitsGrowth a e := KeepsPorts.eq (inv := unitsInvariant) (bits_ports j n) bs
    exact ⟨hc.move (g.trans g') ⟨by simp [empty], fun _ => empty⟩ (by simp [PendingCells, empty])
      (.fresh fresh (alloc.grow g')) (fun _ => id)
      fun i hi => .here (.inl (.inl (g'.1.covered (covered i (.inl hi))))), fun _ => fresh.mono g₁.1.size⟩

private theorem grindCheckIf_step {m n : Nat} {sel : Val} {s b : Builder} {t u : Transcript} {x : Unit}
    (h : UnitsAt W m s t) (run : ((Transcript.grindCheckIf sel n).run t).run s = some ((x, u), b)) :
    UnitsAt W m b u ∧ (n ≠ 0 → LanesAbove s.values.size u.sponge) := by
  by_cases whole : sel = .constant 1 ∨ n = 0
  · simp only [Transcript.grindCheckIf, whole, ↓reduceIte] at run; exact grind_step h run
  by_cases hn : n ≤ 64
  swap
  · simp [Transcript.grindCheckIf, whole, guard, hn, StateT.run_failure, Option.failure_eq_none] at run
  simp only [Transcript.grindCheckIf, whole, guard, hn, ↓reduceIte, pure_bind] at run
  obtain ⟨y, p, c, read, rest⟩ := seq_run (f := Transcript.next) run
  obtain ⟨d, rfl, -⟩ := next_run read
  have hc := (next_units m).run h read
  have g₁ : UnitsGrowth s c := KeepsPorts.eq (inv := unitsInvariant) (next_ports t) read
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, pure_bind, bind_assoc] at rest
  obtain ⟨⟨⟨j, q⟩, a⟩, nonce, done⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨g, empty, -, covered, fresh, alloc⟩ := nonce_units nonce hc.1.forest hc.1.queue hc.1.lanes
  have start : UnitsAt W s.values.size a {p with sponge := q} :=
    ⟨(hc.move (u := {p with sponge := q}) g ⟨by simp [empty], fun _ => empty⟩ (by simp [PendingCells, empty])
      (.fresh fresh alloc)
      (fun _ => id) fun i hi => .here (.inl (.inl (covered i (.inl hi))))).1, fresh.mono g₁.1.size⟩
  obtain ⟨⟨bs, a'⟩, bitsRun, done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨⟨_, u'⟩, b'⟩, loop, done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  have g' : UnitsGrowth a a' := KeepsPorts.eq (inv := unitsInvariant) (keepPorts_bits _ _) bitsRun
  let _ : PortActions Walk := preserving (UnitsAt W s.values.size)
  have last := (?tail : WalkPost (UnitsAt W s.values.size) (UnitsAt W s.values.size) _).run (start.move g'
    start.1.queue (start.1.pending.grow g'.1.size) (fun _ _ => .inl rfl) (fun _ => id)
    fun _ hj => .here (hj.grow g'.1)) loop
  case tail =>
    exact keepPorts_for (m := Walk) _ _ fun _ _ =>
      PortActions.bind (units_liftBuild (assertEqIf_ports _ _ _)).1 fun _ => PortActions.pure _
  exact ⟨⟨last.1, last.2.mono h.bound⟩, fun _ => last.2⟩

/-- The guarded grind keeps `UnitsAt`. With at least one bit it duplexes, so lanes 18 and 21 are past the size of the
builder before it. -/
theorem grindCheckIf_units (m : Nat) (sel : Val) (n : Nat) :
    WalkPost (UnitsAt W m) (UnitsAt W m) (Transcript.grindCheckIf sel n) ∧
      (n ≠ 0 → WalkPost (fun b t => UnitsAt W 0 b t ∧ m ≤ b.values.size) (UnitsAt W m)
        (Transcript.grindCheckIf sel n)) :=
  ⟨⟨fun h run => (grindCheckIf_step h run).1⟩, fun pos => ⟨fun h run =>
    let ⟨done, fresh⟩ := grindCheckIf_step h.1 run
    ⟨done.1, (fresh pos).mono h.2⟩⟩⟩

private theorem push_units {m : Nat} {s b : Builder} {t u : Transcript} {v : UInt64} {w : Word}
    (h : UnitsAt W m s t)
    (run : ((do
      let w ← (liftM (Word.free v) : Walk Word)
      modify fun t => { t with front := t.front.push w }
      return w : Walk Word).run t).run s = some ((w, u), b)) :
    UnitsAt W m b u ∧ w < b.values.size ∧ s.values.size ≤ b.values.size := by
  have ports : PortsKept (m := Walk) (do
      let w ← (liftM (Word.free v) : Walk Word)
      modify fun t => { t with front := t.front.push w }
      return w) := by
    repeat port_step
  refine ⟨(units_quiet m ports ⟨fun run => by cases run; exact ⟨rfl, rfl, by simp⟩⟩
    fun run => by cases run; rfl).1.run h run, ?_⟩
  cases run
  simp

/-- A scalar read with padding keeps `UnitsAt` and ends with no retained challenge. -/
theorem scalarOr_units (m : Nat) (padding : E) :
    WalkPost (UnitsAt W m) (UnitsCalm W m) (Transcript.nextScalarOr padding) := by
  constructor
  intro s b t u v h run
  unfold Transcript.nextScalarOr at run
  obtain ⟨t', p, c, read, rest⟩ := seq_run run
  cases read
  split at rest
  · exact (scalar_units m).run h rest
  · simp only [words, mapM_vector_three] at rest
    obtain ⟨x, p, c, free, rest⟩ := seq_run rest
    rw [pure_bind] at rest
    obtain ⟨⟨⟩, p', c', obs, done⟩ := seq_run rest
    cases done
    obtain ⟨w₀, p₀, c₀, r₀, free⟩ := seq_run free
    obtain ⟨w₁, p₁, c₁, r₁, free⟩ := seq_run free
    obtain ⟨w₂, p₂, c₂, r₂, free⟩ := seq_run free
    cases free
    obtain ⟨h₀, l₀, g₀⟩ := push_units h r₀
    obtain ⟨h₁, l₁, g₁⟩ := push_units h₀ r₁
    obtain ⟨h₂, l₂, g₂⟩ := push_units h₁ r₂
    refine (observe_units h₂ (fun w hw => ?_) obs).1
    simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [l₀.trans_le (g₁.trans g₂), l₁.trans_le g₂, l₂]

/-- A reject keeps `UnitsAt` and `UnitsCalm`. -/
theorem reject_units (m : Nat) : WalkPost (UnitsAt W m) (UnitsAt W m) Transcript.reject ∧
    WalkPost (UnitsCalm W m) (UnitsCalm W m) Transcript.reject :=
  units_quiet m (keepPorts_modify _) ⟨fun run => by cases run; exact ⟨rfl, rfl, List.prefix_refl _⟩⟩
    fun run => by cases run; rfl

end VerifierCircuit.Proof
