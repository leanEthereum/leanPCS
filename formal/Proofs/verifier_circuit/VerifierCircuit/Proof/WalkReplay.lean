module

public import VerifierCircuit.Proof.WalkAllocation

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

def Ready (t : Transcript) (s : Builder) := SpongeBound t.sponge s ∧ t.sponge.ground = none

theorem Ready.lift {t : Transcript} {s u : Builder} (h : Ready t s) (e : Extends s u) :
    Ready t u := ⟨h.1.lift e,h.2⟩

def Stage {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (P : α → Builder → Prop) :=
  Replay s (f.run t) (fun (a,u) b => Ready u b ∧ P a b)

theorem Stage.bind {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (hf : Stage s t f P)
    (hg : ∀ a u b, Allocated b → Extends s b → Ready u b → P a b → Stage b u (g a) Q) :
    Stage s t (f >>= g) Q := by
  unfold Stage at *
  rw [StateT.run_bind]
  exact hf.bind (fun ⟨a,u⟩ b hb e h => hg a u b hb e h.1 h.2)

theorem Stage.pure {α : Type} {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    {a : α} {P : α → Builder → Prop} (ha : P a s) : Stage s t (pure a) P := Replay.pure hs ⟨ht,ha⟩

theorem Stage.liftBuild {α : Type} {s : Builder} {t : Transcript} {f : Build α}
    {P : α → Builder → Prop} (ht : Ready t s) (hf : Replay s f P) : Stage s t (liftM f) P := by
  unfold Stage
  change Replay s (f >>= fun a => Pure.pure (a,t)) _
  exact hf.bind fun a _ hu e ha => Replay.pure hu ⟨ht.lift e,ha⟩

theorem word_replay {s : Builder} (hs : Allocated s) (t : Transcript) :
    Replay s (Transcript.word.run t) (fun (i,u) b =>
      i < b.values.size ∧ u.sponge = t.sponge ∧ u.front = t.front.push i ∧
      let read := t.cursor.read .front 8
      u.cursor = read.2 ∧ Names (littleEndianLane read.1 0) i b) := by
  let read := t.cursor.read .front 8
  obtain ⟨i,b,he,hb,e,hi,hn⟩ := free_replay hs (littleEndianLane read.1 0)
  refine ⟨(i,{ t with cursor := read.2, front := t.front.push i }),b,?_,hb,e,hi,rfl,rfl,rfl,hn⟩
  simp [Transcript.word,Transcript.read,StateT.run_monadLift,read] at he ⊢
  exact he

private theorem word_value {s : Builder} (hs : Allocated s) (t : Transcript) :
    Replay s (Transcript.word.run t) (fun (i,u) b =>
      i < b.values.size ∧ t.sponge = u.sponge ∧
      ∀ k rest, takeWord t.cursor.proof = some (k,rest) →
        u.cursor = ⟨rest,t.cursor.exhausted⟩ ∧ Names k.lane i b) := by
  apply (word_replay hs t).imp
  rintro ⟨i,u⟩ b _ _ ⟨hi,hs,_,hc,hn⟩
  refine ⟨hi,hs.symm,?_⟩
  intro k rest he
  cases hb : takeBytes 8 t.cursor.proof with
  | none => simp [takeWord,hb] at he
  | some x =>
    obtain ⟨bytes,bs⟩ := x
    simp [takeWord,hb] at he
    obtain ⟨rfl,rfl⟩ := he
    simp [Cursor.read,Side.take,hb] at hc hn
    exact ⟨hc,hn⟩

theorem next_replay {s : Builder} (hs : Allocated s) (t : Transcript) :
    Replay s (Transcript.next.run t) (fun (v,u) b =>
      ValBound v b ∧ u.sponge = t.sponge ∧
      ∀ x rest, takeScalar t.cursor.proof = some (x,rest) →
        u.cursor = ⟨rest,t.cursor.exhausted⟩ ∧ ∀ w, Agrees w b → eval w v = x) := by
  unfold Transcript.next
  simp only [StateT.run_bind,StateT.run_pure]
  apply (word_value hs t).bind
  rintro ⟨i,ti⟩ bi hbi _ ⟨hi,hsi,hvi⟩
  apply (word_value hbi ti).bind
  rintro ⟨j,tj⟩ bj hbj eij ⟨hj,hsj,hvj⟩
  apply (word_value hbj tj).bind
  rintro ⟨k,tk⟩ bk hbk ejk ⟨hk,hsk,hvk⟩
  apply Replay.pure hbk
  refine ⟨?_,(hsi.trans (hsj.trans hsk)).symm,?_⟩
  · rintro _ ⟨⟩
    simp [Bounded]
    exact ⟨Nat.lt_of_lt_of_le hi (eij.size.trans ejk.size),Nat.lt_of_lt_of_le hj ejk.size,hk⟩
  · intro x rest he
    simp only [takeScalar,bind,Option.bind_eq_some_iff] at he
    obtain ⟨⟨a,as⟩,ha,⟨b,bs⟩,hb,⟨c,cs⟩,hc,hx⟩ := he
    change some (_,_) = some (_,_) at hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hx)
    obtain ⟨hci,hni⟩ := hvi a as ha
    obtain ⟨hcj,hnj⟩ := hvj b bs (by simpa [hci] using hb)
    obtain ⟨hck,hnk⟩ := hvk c cs (by simpa [hcj] using hc)
    refine ⟨by simpa [hci,hcj] using hck,?_⟩
    intro w hw
    simp only [eval,Val.fromLimbs,Option.elim_some,add_zero,readExt]
    change E.ofLimbs ⟨w i⟩ ⟨w j⟩ ⟨w k⟩ = E.ofLimbs a b c
    rw [show w i = a.lane from hni w (eij.agrees (ejk.agrees hw)),
      show w j = b.lane from hnj w (ejk.agrees hw),show w k = c.lane from hnk w hw]

theorem nextScalar_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) :
    Stage s t Transcript.nextScalar ValBound := by
  unfold Stage Transcript.nextScalar
  rw [StateT.run_bind]
  apply (next_replay hs t).bind
  rintro ⟨v,u⟩ b hb e ⟨hv,hp,_⟩
  simp only [Transcript.observe,StateT.run_bind,StateT.run_get,StateT.run_monadLift,StateT.run_set,
    StateT.run_pure,pure_bind,bind_assoc]
  apply (absorb_replay hb (by rw [hp]; exact ht.1.lift e) hv 1 (by rw [hp]; exact ht.2)).bind
  intro p q hq eq h
  exact Replay.pure hq ⟨h,hv.lift eq⟩

theorem sample_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : SpongeBound t.sponge s) :
    Stage s t Transcript.sample ValBound := by
  unfold Stage
  simp only [Transcript.sample,StateT.run_bind,StateT.run_pure,StateT.run_get,StateT.run_set,
    StateT.run_monadLift,bind_assoc,pure_bind]
  apply (squeeze_replay hs ht).bind
  rintro ⟨v,p⟩ b hb _ ⟨hv,hp,hg⟩
  exact Replay.pure hb ⟨⟨hp,hg⟩,hv⟩

end VerifierCircuit.Proof
