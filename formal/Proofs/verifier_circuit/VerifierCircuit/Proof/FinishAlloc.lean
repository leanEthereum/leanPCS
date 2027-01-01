module

public import VerifierCircuit.Proof.FinishJoin
import Std.Data.TreeMap.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Allocation reserves zero and one and maintains a table of allocated constant words. -/
structure Allocated (b : Builder) : Prop where
  size : b.parent.size = b.values.size
  base : 1 < b.values.size
  zero : b.values[0]! = 0
  one : b.values[1]! = 1
  pin : ∀ k i, b.constants[k]? = some i → i < b.values.size ∧ b.values[i]! = k

theorem initial_allocated : Allocated ({} : Builder) := by
  refine ⟨rfl, by decide, rfl, rfl, ?_⟩
  intro k i h
  by_cases h1 : (1 : UInt64) = k
  · subst k; simp at h; subst i; decide
  by_cases h0 : (0 : UInt64) = k
  · subst k; simp at h; subst i; decide
  simp [h0, h1] at h

def Agrees (w : Word → UInt64) (b : Builder) := ∀ i < b.values.size, w i = b.values[i]!

/-- Appending honest internal cells preserves all earlier values and all copy equalities.
    Every assignment extending those hints satisfies the new raw constraints. -/
structure Extends (s t : Builder) : Prop where
  size : s.values.size ≤ t.values.size
  values : ∀ i < s.values.size, t.values[i]! = s.values[i]!
  copies : ∀ w, Copies t.parent w ↔ Copies s.parent w
  raw : ∀ w, Agrees w t → Raw w s → Raw w t

theorem Extends.agrees {s t : Builder} (h : Extends s t) {w : Word → UInt64} (hw : Agrees w t) :
    Agrees w s := fun i hi => (hw i (Nat.lt_of_lt_of_le hi h.size)).trans (h.values i hi)

private theorem Extends.refl (s : Builder) : Extends s s :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ => Iff.rfl, fun _ _ => id⟩

theorem Extends.trans {r s t : Builder} (f : Extends r s) (g : Extends s t) : Extends r t :=
  ⟨Nat.le_trans f.size g.size, fun i hi => (g.values i (Nat.lt_of_lt_of_le hi f.size)).trans (f.values i hi),
   fun w => (g.copies w).trans (f.copies w), fun w hw hr => g.raw w hw (f.raw w (g.agrees hw) hr)⟩

/-- A total successful recorder step, with a chosen invariant on the resulting builder. -/
def ReplayFor (I : Builder → Prop) {α : Type} (s : Builder) (f : Build α) (P : α → Builder → Prop) : Prop :=
  ∃ x t, f.run s = some (x,t) ∧ I t ∧ Extends s t ∧ P x t

/-- Returning a value keeps the invariant. -/
theorem ReplayFor.pure {I : Builder → Prop} {α : Type} {s : Builder} (hs : I s) {x : α} {P : α → Builder → Prop}
    (hp : P x s) : ReplayFor I s (pure x) P := ⟨x,s,rfl,hs,.refl _,hp⟩

/-- Compose two replays at the same builder invariant. -/
theorem ReplayFor.bind {I : Builder → Prop} {α β : Type} {s : Builder} {f : Build α} {g : α → Build β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (hf : ReplayFor I s f P)
    (hg : ∀ a t, I t → Extends s t → P a t → ReplayFor I t (g a) Q) : ReplayFor I s (f >>= g) Q := by
  obtain ⟨a,t,he,ht,st,hp⟩ := hf
  obtain ⟨b,u,hg,hu,tu,hq⟩ := hg a t ht st hp
  exact ⟨b,u,by simp [he,hg],hu,st.trans tu,hq⟩

/-- A total successful recorder step, with its allocated values and constraints. -/
def Replay {α : Type} (s : Builder) (f : Build α) (P : α → Builder → Prop) : Prop :=
  ReplayFor Allocated s f P

theorem Replay.pure {α : Type} {s : Builder} (hs : Allocated s) {x : α} {P : α → Builder → Prop}
    (hp : P x s) : Replay s (pure x) P :=
  ReplayFor.pure (I := Allocated) hs hp

theorem Replay.bind {α β : Type} {s : Builder} {f : Build α} {g : α → Build β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (hf : Replay s f P)
    (hg : ∀ a t, Allocated t → Extends s t → P a t → Replay t (g a) Q) : Replay s (f >>= g) Q :=
  ReplayFor.bind (I := Allocated) hf hg

theorem Replay.imp {α : Type} {s : Builder} {f : Build α} {P Q : α → Builder → Prop}
    (h : Replay s f P) (imp : ∀ x t, Allocated t → Extends s t → P x t → Q x t) : Replay s f Q := by
  obtain ⟨x,t,e,a,g,p⟩ := h
  exact ⟨x,t,e,a,g,imp x t a g p⟩

def Names (v : UInt64) (i : Word) (s : Builder) := ∀ w, Agrees w s → w i = v

theorem free_replay {s : Builder} (hs : Allocated s) (v : UInt64) :
    Replay s (Word.free v) (fun i t => i < t.values.size ∧ Names v i t) := by
  let n := s.values.size
  let t : Builder := {s with values := s.values.push v, parent := s.parent.push n}
  have old (i : Word) (hi : i < s.values.size) : t.values[i]! = s.values[i]! := by
    simp [t, getElem!_pos, hi, Nat.lt_succ_of_lt hi, Array.getElem_push_lt]
  have atEnd : t.values[n]! = v := by simp [t,n]
  have base : 1 < t.values.size := by simpa [t] using Nat.lt_succ_of_lt hs.base
  have ht : Allocated t := ⟨by simp [t,n,hs.size],base,(old 0 (Nat.lt_trans Nat.zero_lt_one hs.base)).trans hs.zero,
      (old 1 hs.base).trans hs.one, fun k i e => by
        obtain ⟨hi,hv⟩ := hs.pin k i e
        exact ⟨by simpa [t] using Nat.lt_succ_of_lt hi,(old i hi).trans hv⟩⟩
  have bound : n < t.values.size := by simp [t,n]
  exact ⟨n,t,rfl,ht,⟨by simp [t],old,fun w => by simpa only [t,n,← hs.size] using (copies_push (p := s.parent) w),
    fun _ _ => id⟩,bound,fun w a => (a n bound).trans atEnd⟩

theorem constant_replay {s : Builder} (hs : Allocated s) (v : UInt64) :
    Replay s (Word.constant v) (fun i t => i < t.values.size ∧ Names v i t) := by
  cases hc : s.constants[v]? with
  | some i =>
    obtain ⟨hi,hv⟩ := hs.pin _ _ hc
    exact ⟨i,s,by simp [Word.constant,hc],hs,.refl _,hi,fun w h => (h i hi).trans hv⟩
  | none =>
    obtain ⟨i,t,he,ht,st,hi,hv⟩ := free_replay hs v
    let u := {t with constants := t.constants.insert v i}
    have run : (Word.constant v).run s = some (i,u) := by simp [Word.constant,hc,he,u]
    have hu : Allocated u := by
      refine {ht with pin := ?_}
      intro k j e
      by_cases eq : v = k
      · subst k; simp [u] at e; subst j; exact ⟨hi,hv _ (fun _ _ => rfl)⟩
      · exact ht.pin _ _ (by simpa [u, Std.TreeMap.getElem?_insert, eq] using e)
    exact ⟨i,u,run,hu,{st with raw := fun w hw base => (const_emits w v run).mpr ⟨base,hv w hw⟩},hi,hv⟩

def Named {n : Nat} (xs : Vector UInt64 n) (ys : Vector Word n) (t : Builder) : Prop :=
  (∀ i ∈ ys.toList, i < t.values.size) ∧ ∀ w, Agrees w t → ys.map w = xs

theorem replay_list {α β : Type} {f : α → Build β} {p : α → β → Builder → Prop}
    (step : ∀ a s, Allocated s → Replay s (f a) (p a))
    (lift : ∀ {a b s t}, Extends s t → p a b s → p a b t) (xs : List α) {s : Builder} (hs : Allocated s) :
    Replay s (xs.mapM f) (fun ys t => List.Forall₂ (fun a b => p a b t) xs ys) := by
  induction xs generalizing s with
  | nil => exact Replay.pure hs .nil
  | cons a xs ih =>
    rw [List.mapM_cons]
    apply (step a s hs).bind
    intro b t ht _ hb
    apply (ih ht).bind
    intro ys u hu tu he
    exact Replay.pure hu (.cons (lift tu hb) he)

private theorem replay_words {f : UInt64 → Build Word}
    (step : ∀ a s, Allocated s → Replay s (f a) (fun i t => i < t.values.size ∧ Names a i t))
    {n : Nat} (xs : Vector UInt64 n) {s : Builder} (hs : Allocated s) : Replay s (xs.mapM f) (Named xs) := by
  have hl := replay_list (p := fun a i t => i < t.values.size ∧ Names a i t) step
    (fun h he => ⟨Nat.lt_of_lt_of_le he.1 h.size, fun w hw => he.2 w (h.agrees hw)⟩) xs.toList hs
  obtain ⟨ys,t,he,ht,st,hy⟩ := hl
  have eq : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM, Array.toList_mapM]
    rfl
  rw [← eq] at he
  simp only [StateT.run_map] at he
  cases run : (xs.mapM f).run s with
  | none => simp [run] at he
  | some z =>
    obtain ⟨d,u⟩ := z
    simp [run] at he
    obtain ⟨rfl,rfl⟩ := he
    change List.Forall₂ _ xs.toList d.toList at hy
    refine ⟨d,u,run,ht,st,?_,?_⟩
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
      exact (hy.get (hy.length_eq.symm ▸ hj) hj).1
    · intro w hw
      have hh := hy.imp (S := fun a i => a = w i) (fun _ _ h => (h.2 w hw).symm)
      rwa [← List.forall₂_map_right_iff (R := Eq) (f := w), List.forall₂_eq_eq_eq,
        ← Vector.toList_map, Vector.toList_inj, eq_comm] at hh

theorem frees_replay {n : Nat} (xs : Vector UInt64 n) {s : Builder} (hs : Allocated s) :
    Replay s (xs.mapM Word.free) (Named xs) := replay_words (fun a _ h => free_replay h a) xs hs

theorem constants_replay {n : Nat} (xs : Vector UInt64 n) {s : Builder} (hs : Allocated s) :
    Replay s (xs.mapM Word.constant) (Named xs) := replay_words (fun a _ h => constant_replay h a) xs hs

end VerifierCircuit.Proof
