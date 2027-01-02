module

public import VerifierCircuit.Proof.BusRowSizes

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A structural recording may install a new copy constraint. It preserves the given invariant and cursor readiness. -/
def RecordingFor (I : Builder → Prop) {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (P : α → Builder → Prop) :=
  ∃ a u b, (f.run t).run s=some ((a,u),b) ∧ I b ∧ s.values.size≤b.values.size ∧ Ready u b ∧ P a b

/-- Compose two recordings that preserve the same invariant. -/
theorem RecordingFor.bind {I : Builder → Prop} {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (h : RecordingFor I s t f P)
    (k : ∀ a u b, I b → s.values.size≤b.values.size → Ready u b → P a b → RecordingFor I b u (g a) Q) :
    RecordingFor I s t (f >>= g) Q := by
  obtain ⟨a,u,b,raw,hb,sb,hu,hp⟩ := h
  obtain ⟨z,v,d,last,hd,bd,hv,hq⟩ := k a u b hb sb hu hp
  exact ⟨z,v,d,Option.bind_eq_some_iff.mpr ⟨_,raw,last⟩,hd,sb.trans bd,hv,hq⟩

/-- Run a builder replay before a recording. -/
theorem RecordingFor.lift {I : Builder → Prop} {α β : Type} {s : Builder} {t : Transcript}
    {f : Build α} {g : α → Walk β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (ht : Ready t s) (hf : ReplayFor I s f P)
    (k : ∀ a b, I b → s.values.size≤b.values.size → Ready t b → P a b → RecordingFor I b t (g a) Q) :
    RecordingFor I s t (liftM f >>= g) Q := by
  obtain ⟨a,b,run,hb,e,hp⟩ := hf
  obtain ⟨z,v,d,last,hd,bd,hv,hq⟩ := k a b hb e.size (ht.lift e) hp
  exact ⟨z,v,d,Option.bind_eq_some_iff.mpr ⟨_,Option.bind_eq_some_iff.mpr ⟨_,run,rfl⟩,last⟩,hd,e.size.trans bd,hv,hq⟩

/-- Use a fact of the recorded run to strengthen its postcondition. -/
theorem RecordingFor.strengthen {I : Builder → Prop} {α : Type} {s : Builder} {t : Transcript}
    {f : Walk α} {P Q : α → Builder → Prop}
    (h : RecordingFor I s t f P) (law : ∀ a u b, (f.run t).run s=some ((a,u),b) → P a b → Q a b) :
    RecordingFor I s t f Q := by
  obtain ⟨a,u,b,raw,hb,sb,hu,hp⟩ := h
  exact ⟨a,u,b,raw,hb,sb,hu,law a u b raw hp⟩

/-- A structural recording may install a new copy constraint. It preserves allocation and cursor readiness. -/
def RecordingStage {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (P : α → Builder → Prop) :=
  RecordingFor Allocated s t f P

theorem Stage.recording {α : Type} {s : Builder} {t : Transcript} {f : Walk α} {P : α → Builder → Prop}
    (h : Stage s t f P) : RecordingStage s t f P := by
  obtain ⟨⟨a,u⟩,b,raw,hb,sb,ht,hp⟩ := h
  exact ⟨a,u,b,raw,hb,sb.size,ht,hp⟩

theorem RecordingStage.bind {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (h : RecordingStage s t f P)
    (k : ∀ a u b, Allocated b → s.values.size≤b.values.size → Ready u b → P a b → RecordingStage b u (g a) Q) :
    RecordingStage s t (f >>= g) Q :=
  RecordingFor.bind (I := Allocated) h k

/-- A build step, then a walk from the same transcript. -/
theorem RecordingStage.lift {α β : Type} {s : Builder} {t : Transcript} {f : Build α} {g : α → Walk β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (ht : Ready t s) (hf : Replay s f P)
    (k : ∀ a b, Allocated b → s.values.size≤b.values.size → Ready t b → P a b → RecordingStage b t (g a) Q) :
    RecordingStage s t (liftM f >>= g) Q :=
  RecordingFor.lift (I := Allocated) ht hf k

theorem RecordingStage.strengthen {α : Type} {s : Builder} {t : Transcript} {f : Walk α} {P Q : α → Builder → Prop}
    (h : RecordingStage s t f P) (law : ∀ a u b, (f.run t).run s=some ((a,u),b) → P a b → Q a b) :
    RecordingStage s t f Q :=
  RecordingFor.strengthen (I := Allocated) h law

private theorem checkAt {s : Builder} {t : Transcript} {a b : Val} (hs : Allocated s) (ht : Ready t s)
    (ha : ValBound a s) (hb : ValBound b s)
    (law : ∃ w, eval w a=eval w b) : RecordingStage s t (liftM (a.assertEq b)) (fun _ _ => True) := by
  cases raw : (a.assertEq b).run s with
  | none =>
    have no := assertEq_spec hs a b ha hb
    rw [raw] at no
    obtain ⟨w,yes⟩ := law
    exact False.elim (no w yes)
  | some p =>
    obtain ⟨⟨⟩,d⟩ := p
    have post := assertEq_spec hs a b ha hb
    rw [raw] at post
    exact ⟨(),t,d,by exact Option.bind_eq_some_iff.mpr ⟨_,raw,rfl⟩,
      post.allocated,post.size,ht.grow post.size,trivial⟩

theorem assertEq_same_offset_records {s : Builder} {t : Transcript} {a b : Val} (hs : Allocated s) (ht : Ready t s)
    (ha : ValBound a s) (hb : ValBound b s) (off : a.offset=b.offset) :
    RecordingStage s t (liftM (a.assertEq b)) (fun _ _ => True) := by
  apply checkAt hs ht ha hb
  refine ⟨fun _ => 0,?_⟩
  have zero (v : Val) : eval (fun _ => 0) v = v.offset := by
    obtain ⟨c,k⟩ := v
    cases c <;> simp [eval,readExt,show E.ofLimbs ⟨0⟩ ⟨0⟩ ⟨0⟩=0 from rfl]
  simpa only [zero] using off

/-- A copied limb vector can be joined even when the current hints disagree. -/
theorem assertEq_cells_records {s : Builder} {t : Transcript} {a b : Val} (hs : Allocated s) (ht : Ready t s)
    (ha : ValBound a s) (hb : ValBound b s) (wires : a.cells.isSome ∨ b.cells.isSome) :
    RecordingStage s t (liftM (a.assertEq b)) (fun _ _ => True) := by
  suffices ex : ∃ d, (a.assertEq b).run s=some ((),d) by
    obtain ⟨d,raw⟩ := ex
    have post := assertEq_spec hs a b ha hb
    rw [raw] at post
    exact ⟨(),t,d,Option.bind_eq_some_iff.mpr ⟨_,raw,rfl⟩,post.allocated,post.size,ht.grow post.size,trivial⟩
  obtain ⟨bc,l⟩ := b
  cases bc with
  | some y =>
    obtain ⟨d,raw,_⟩ := assertEq_cells hs ha (hb y rfl) l
    exact ⟨d,raw⟩
  | none =>
    obtain ⟨ac,k⟩ := a
    cases ac with
    | none => simp at wires
    | some x =>
      obtain ⟨d,raw,_⟩ := assertEq_cells hs hb (ha x rfl) k
      exact ⟨d,by simpa only [Val.assertEq,add_comm l k] using raw⟩

end VerifierCircuit.Proof
