module

public import VerifierCircuit.Proof.SwitchTopology
public import VerifierCircuit.Proof.WalkRunU
public import LeanPCS.Spec.VerifierCircuit.Universal.Transcript
import Batteries.Control.Lemmas

/-! # Topology of the walk of a range

`SameTranscriptU` relates two transcripts with the same sponge, front words and units. The cursor and the reads flag
can differ, since a switched step runs its step from the proof on one side and from the empty proof on the other side.
`WalkPairU` compares two successful walks from such transcripts: the builders keep their topology, the results are
related and the transcripts stay related. A guard on a hint value can fail on one side only, so the family states
facts of both runs. The guarded read, the switched step, the scalar read with padding and the rejection keep it.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit

/-- The sponge, the front words and the units agree. The cursor and the reads flag can differ. -/
def SameTranscriptU (a b : Transcript) : Prop := SameTranscript a b ∧ a.units = b.units

/-- Two successful runs of state programs from states related by `S` keep the topology, relate their results by `R`
and end in states related by `S`. -/
structure StatePair {σ α β : Type} (S : σ → σ → Prop) (f : StateT σ Build α) (g : StateT σ Build β)
    (R : α → β → Prop) : Prop where
  run {x y : σ} : S x y → SameRuns (f.run x) (g.run y) (fun a b => R a.1 b.1 ∧ S a.2 b.2)

/-- Two successful walks from transcripts with the same sponge, front words and units keep the topology, relate their
results by `R` and end with the same sponge, front words and units. -/
abbrev WalkPairU {α β : Type} (f : Walk α) (g : Walk β) (R : α → β → Prop) : Prop := StatePair SameTranscriptU f g R

namespace StatePair

variable {σ : Type} {S : σ → σ → Prop}

theorem pure {α β : Type} {a : α} {b : β} {R : α → β → Prop} (h : R a b) : StatePair S (pure a) (pure b) R := by
  constructor; intro _ _ st; apply Mirrors.sameRuns; exact .pure ⟨h, st⟩

theorem bind {α β γ δ : Type} {f : StateT σ Build α} {g : StateT σ Build β} {k : α → StateT σ Build γ}
    {j : β → StateT σ Build δ} {R : α → β → Prop} {Q : γ → δ → Prop} (h : StatePair S f g R)
    (cont : ∀ a b, R a b → StatePair S (k a) (j b) Q) : StatePair S (f >>= k) (g >>= j) Q := by
  constructor; intro x y st; simp only [StateT.run_bind]
  apply SameRuns.bind (h.run st)
  rintro ⟨a, t⟩ ⟨b, u⟩ ⟨r, tu⟩; exact (cont a b r).run tu

theorem bindEq {α β : Type} {f g : StateT σ Build α} {k j : α → StateT σ Build β} {Q : β → β → Prop}
    (h : StatePair S f g Eq) (step : ∀ x, StatePair S (k x) (j x) Q) : StatePair S (f >>= k) (g >>= j) Q :=
  h.bind fun a _ eq => eq ▸ step a

theorem imp {α β : Type} {f : StateT σ Build α} {g : StateT σ Build β} {R Q : α → β → Prop}
    (h : StatePair S f g R) (weaker : ∀ a b, R a b → Q a b) : StatePair S f g Q :=
  ⟨fun st _ _ _ _ _ _ top left right =>
    let ⟨top', r, tr⟩ := h.run st top left right
    ⟨top', weaker _ _ r, tr⟩⟩

theorem lift {α β : Type} {f : Build α} {g : Build β} {R : α → β → Prop} (h : SameRuns f g R) :
    StatePair S (liftM f) (liftM g) R := by
  constructor; intro x y st
  change SameRuns (f >>= fun a => Pure.pure (a, x)) (g >>= fun a => Pure.pure (a, y)) _
  apply SameRuns.bind h; intro _ _ ab
  apply Mirrors.sameRuns; exact .pure ⟨ab, st⟩

theorem failure {α β : Type} {g : StateT σ Build β} {R : α → β → Prop} :
    StatePair S (failure : StateT σ Build α) g R :=
  ⟨fun _ _ _ _ _ _ _ _ left _ => by simp [Option.failure_eq_none] at left⟩

theorem mapM {α β γ δ : Type} {X : α → β → Prop} {Q : γ → δ → Prop} {f : α → StateT σ Build γ}
    {g : β → StateT σ Build δ} (step : ∀ x y, X x y → StatePair S (f x) (g y) Q) {xs : List α} {ys : List β}
    (rel : List.Forall₂ X xs ys) : StatePair S (xs.mapM f) (ys.mapM g) (List.Forall₂ Q) := by
  induction rel with
  | nil => exact .pure .nil
  | cons r _ ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact (step _ _ r).bind fun _ _ head => ih.bind fun _ _ tail => .pure (.cons head tail)

theorem mapEq {α β γ : Type} {X : α → β → Prop} {f : α → StateT σ Build γ} {g : β → StateT σ Build γ}
    (step : ∀ x y, X x y → StatePair S (f x) (g y) Eq) {xs : List α} {ys : List β} (rel : List.Forall₂ X xs ys) :
    StatePair S (xs.mapM f) (ys.mapM g) Eq :=
  (mapM step rel).imp fun _ _ r => List.forall₂_eq_eq_eq ▸ r

theorem loop {α β γ δ : Type} {X : α → β → Prop} {P : γ → δ → Prop} {xs : List α} {ys : List β}
    (rel : List.Forall₂ X xs ys) {f : α → γ → StateT σ Build (ForInStep γ)} {g : β → δ → StateT σ Build (ForInStep δ)}
    {a : γ} {b : δ} (init : P a b) (step : ∀ x y, X x y → ∀ c d, P c d → StatePair S (f x c) (g y d) (StepPair P)) :
    StatePair S (forIn xs a f) (forIn ys b g) P := by
  induction rel generalizing a b with
  | nil => exact .pure init
  | cons r _ ih =>
    rw [List.forIn_cons, List.forIn_cons]
    apply (step _ _ r a b init).bind; intro k j h
    cases h with
    | yield ok => exact ih ok
    | done ok => exact .pure ok

theorem fold {α β γ δ : Type} {X : α → β → Prop} {P : γ → δ → Prop} {xs : List α} {ys : List β}
    (rel : List.Forall₂ X xs ys) {f : γ → α → StateT σ Build γ} {g : δ → β → StateT σ Build δ} {a : γ} {b : δ}
    (init : P a b) (step : ∀ c d, P c d → ∀ x y, X x y → StatePair S (f c x) (g d y) P) :
    StatePair S (xs.foldlM f a) (ys.foldlM g b) P := by
  induction rel generalizing a b with
  | nil => exact .pure init
  | cons r _ ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    exact (step a b init _ _ r).bind fun _ _ next => ih next

theorem get : StatePair S (get : StateT σ Build σ) get S := by
  constructor; intro _ _ st; apply Mirrors.sameRuns; exact .pure ⟨st, st⟩

theorem modify {F G : σ → σ} (h : ∀ x y, S x y → S (F x) (G y)) :
    StatePair S (modify F : StateT σ Build PUnit) (modify G) (fun _ _ => True) := by
  constructor; intro x y st; apply Mirrors.sameRuns; exact .pure ⟨trivial, h x y st⟩

end StatePair

/-- A present pair of walks that keep the units on both sides. -/
theorem WalkPair.toU {α β : Type} {f : Walk α} {g : Walk β} {R : α → β → Prop} (h : WalkPair f g R)
    (keepsLeft : KeepsUnits f) (keepsRight : KeepsUnits g) : WalkPairU f g R := by
  constructor; intro x y st s t u v a b top left right
  obtain ⟨a, x'⟩ := a
  obtain ⟨b, y'⟩ := b
  obtain ⟨top', rel, tr⟩ := h.run st.1 top left right
  exact ⟨top', rel, tr, (keepsLeft.run left).1.trans (st.2.trans (keepsRight.run right).1.symm)⟩

/-- A present fixed walk that keeps the units. -/
theorem FixedWalk.toU {α : Type} {f : Walk α} (h : FixedWalk f) (keeps : KeepsUnits f) : WalkPairU f f Eq :=
  WalkPair.toU ⟨fun st => (h.run st).sameRuns⟩ keeps keeps

/-- The seed of the transcript has no unit on either side. -/
theorem transcriptU_new_topology (left right : List UInt8) (iv : Spec.Keccak.Digest256) (input : Digest) :
    SameRuns (Transcript.new left iv input) (Transcript.new right iv input) SameTranscriptU := by
  apply SameRuns.bind (sponge_new_topology iv input).sameRuns
  rintro x _ rfl
  apply Mirrors.sameRuns; exact .pure ⟨⟨rfl, rfl⟩, rfl⟩

/-- A rejection on one side only keeps the relation of the transcripts. -/
theorem reject_left {α β : Type} {f : Walk α} {g : Walk β} {R : α → β → Prop} (h : WalkPairU f g R) :
    WalkPairU (do Transcript.reject; f) g R := by
  constructor; intro x y st
  simp only [Transcript.reject, StateT.run_bind, StateT.run_modify, pure_bind]
  apply h.run; exact ⟨⟨st.1.1, st.1.2⟩, st.2⟩

/-- `reject_left` on the other side. -/
theorem reject_right {α β : Type} {f : Walk α} {g : Walk β} {R : α → β → Prop} (h : WalkPairU f g R) :
    WalkPairU f (do Transcript.reject; g) R := by
  constructor; intro x y st
  simp only [Transcript.reject, StateT.run_bind, StateT.run_modify, pure_bind]
  apply h.run; exact ⟨⟨st.1.1, st.1.2⟩, st.2⟩

/-- The run of `readIf` is the run of its step from the transcript with some cursor and reads flag. The result has
the sponge and the front words of the step's result and one more unit. -/
private theorem readIf_cursor {α : Type} (sel : Val) (step : Walk α) (t : Transcript) (s : Builder) :
    ∃ (cursor : Cursor) (reads : Bool) (back : Transcript → Transcript),
      (∀ u, SameTranscript (back u) u ∧ (back u).units = u.units.push (t.front.size, u.front.size, sel)) ∧
      ((Transcript.readIf sel step).run t).run s =
        ((step.run { t with cursor, reads }).run s).map fun r => ((r.1.1, back r.1.2), r.2) := by
  rw [readIf_run]
  split
  · exact ⟨t.cursor, t.reads, fun u => { u with units := u.units.push (t.front.size, u.front.size, sel) },
      fun _ => ⟨⟨rfl, rfl⟩, rfl⟩, by cases (step.run t).run s <;> rfl⟩
  · let back (u : Transcript) : Transcript :=
      { u with cursor := t.cursor, reads := t.reads, units := u.units.push (t.front.size, u.front.size, sel) }
    refine ⟨{ proof := [] }, false, back, fun _ => ⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
    cases (step.run { t with cursor := { proof := [] }, reads := false }).run s <;> rfl

/-- A guarded read keeps the relation of its steps, also where the hints take them from two different cursors. -/
theorem readIf_pairU {α β : Type} {R : α → β → Prop} (sel : Val) {f : Walk α} {g : Walk β} (h : WalkPairU f g R) :
    WalkPairU (Transcript.readIf sel f) (Transcript.readIf sel g) R := by
  constructor; intro x y st s t u v a b top left right
  obtain ⟨c, r, back, same, el⟩ := readIf_cursor sel f x s
  obtain ⟨d, r', back', same', er⟩ := readIf_cursor sel g y t
  rw [el] at left; rw [er] at right
  obtain ⟨⟨⟨o, p⟩, w⟩, leftStep, e⟩ := Option.map_eq_some_iff.mp left
  cases e
  obtain ⟨⟨⟨o', p'⟩, w'⟩, rightStep, e⟩ := Option.map_eq_some_iff.mp right
  cases e
  obtain ⟨top', rel, tr⟩ := h.run (x := { x with cursor := c, reads := r }) (y := { y with cursor := d, reads := r' })
    ⟨⟨st.1.1, st.1.2⟩, st.2⟩ top leftStep rightStep
  refine ⟨top', rel, ⟨(same p).1.1.trans (tr.1.1.trans (same' p').1.1.symm),
    (same p).1.2.trans (tr.1.2.trans (same' p').1.2.symm)⟩, ?_⟩
  rw [(same p).2, (same' p').2, tr.2, tr.1.2, st.1.2]

private theorem frees_eq {n : Nat} (x y : Vector UInt64 n) : Mirrors (x.mapM Word.free) (y.mapM Word.free) Eq := by
  have rel : List.Forall₂ (fun _ _ => True) x.toList y.toList := List.forall₂_iff_get.mpr ⟨by simp, by simp⟩
  have both := Mirrors.vector (fun a b _ => free_topology a b) rel
  exact ⟨fun h run => by
    obtain ⟨a, b, e, s, eq⟩ := both.run h run
    exact ⟨a, b, e, s, Vector.toList_inj.mp (by simpa only [List.forall₂_eq_eq_eq] using eq)⟩⟩

/-- A run that records three free words, pushes them to the front words and moves the cursor. -/
private def Three (f : Walk Val) : Prop :=
  ∀ t, ∃ (vs : Vector UInt64 3) (cursor : Cursor), ∀ s, (f.run t).run s =
    ((vs.mapM Word.free).run s).map fun (ws, b) =>
      ((Val.fromLimbs ws, { t with cursor, front := t.front ++ ws.toArray }), b)

private theorem three_pair {f g : Walk Val} (hf : Three f) (hg : Three g) : WalkPairU f g Eq := by
  constructor; intro x y st s t u v a b top left right
  obtain ⟨vs, c, ef⟩ := hf x
  obtain ⟨vs', c', eg⟩ := hg y
  rw [ef] at left; rw [eg] at right
  obtain ⟨⟨ws, p⟩, lw, e⟩ := Option.map_eq_some_iff.mp left
  cases e
  obtain ⟨⟨ws', p'⟩, rw, e⟩ := Option.map_eq_some_iff.mp right
  cases e
  obtain ⟨top', same⟩ := (frees_eq vs vs').sameRuns top lw rw
  subst same
  exact ⟨top', rfl, ⟨st.1.1, by simp only [st.1.2]⟩, st.2⟩

private theorem mapM_three {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → m β) (a b c : α) :
    #v[a, b, c].mapM f = do return #v[← f a, ← f b, ← f c] := by
  apply Vector.map_toArray_inj.mp
  simp

private theorem next_three : Three Transcript.next := by
  intro t
  let r₁ := t.cursor.read .front 8
  let r₂ := r₁.2.read .front 8
  let r₃ := r₂.2.read .front 8
  refine ⟨#v[Spec.Keccak.littleEndianLane r₁.1 0, Spec.Keccak.littleEndianLane r₂.1 0,
    Spec.Keccak.littleEndianLane r₃.1 0], r₃.2, fun s => ?_⟩
  simp [Transcript.next, Transcript.word, Transcript.read, Word.free, mapM_three, StateT.run_bind, r₁, r₂, r₃,
    ← Array.append_singleton, Array.append_assoc]

/-- The read inside an inactive switched step. -/
private def pad (padding : E) : Walk Val := do
  let ws ← (words padding).mapM fun limb => do
    let w ← Word.free limb
    modify fun t => { t with front := t.front.push w }
    return w
  Pure.pure (Val.fromLimbs ws)

private theorem pad_three (padding : E) : Three (pad padding) := by
  intro t
  refine ⟨words padding, t.cursor, fun s => ?_⟩
  simp [pad, words, mapM_three, Word.free, StateT.run_bind, ← Array.append_singleton, Array.append_assoc]

private theorem nextScalarOr_eq (padding : E) : Transcript.nextScalarOr padding = do
    let t ← get
    let v ← (if t.reads then Transcript.next else pad padding)
    Transcript.observe v
    return v := by
  unfold Transcript.nextScalarOr pad
  congr 1
  funext t
  split <;> simp only [bind_assoc, pure_bind]

private theorem get_pair : WalkPairU (get : Walk Transcript) get SameTranscriptU := by
  constructor; intro _ _ st; apply Mirrors.sameRuns; exact .pure ⟨st, st⟩

/-- The scalar read with padding has a fixed topology for any two paddings and reads flags. Both branches record three
free words and push them to the front words. -/
theorem nextScalarOr_pairU (p q : E) : WalkPairU (Transcript.nextScalarOr p) (Transcript.nextScalarOr q) Eq := by
  rw [nextScalarOr_eq, nextScalarOr_eq]
  apply get_pair.bind; intro x y _
  have branch (t : Transcript) (e : E) : Three (if t.reads then Transcript.next else pad e) := by
    split
    · exact next_three
    · exact pad_three e
  apply (three_pair (branch x p) (branch y q)).bindEq; intro v
  exact (FixedWalk.toU (observe_topology v) (KeepsUnits.observe v)).bindEq fun _ => StatePair.pure rfl

/-- A switched step keeps the relation of its steps, given the topology of the selection of its output. -/
theorem switched_pairU {α : Type} [Mux α] (sel : Val) (keep : α) {f g : Walk α} (h : WalkPairU f g Eq)
    (out : ∀ a, Mirrors (Mux.mux a sel keep) (Mux.mux a sel keep) Eq) :
    WalkPairU (Transcript.switched sel keep f) (Transcript.switched sel keep g) Eq := by
  by_cases one : sel = .constant 1
  · subst one; simpa using h
  by_cases zero : sel = .constant 0
  · subst zero; simpa using StatePair.pure (R := Eq) (rfl : keep = keep)
  constructor; intro x y st
  rw [switched_of_ne one zero, switched_of_ne one zero]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_monadLift, StateT.run_set, bind_assoc,
    monadLift_self]
  apply SameRuns.bind ((readIf_pairU sel h).run st)
  rintro ⟨o, u⟩ ⟨_, v⟩ ⟨rfl, uv⟩
  dsimp only
  rw [uv.1.1, st.1.1]
  apply SameRuns.bind (Mux.sponge_topology ..).sameRuns; rintro p _ rfl
  apply SameRuns.bind (out o).sameRuns; rintro b _ rfl
  apply Mirrors.sameRuns; exact .pure ⟨rfl, ⟨rfl, uv.1.2⟩, uv.2⟩

end VerifierCircuit.Proof
