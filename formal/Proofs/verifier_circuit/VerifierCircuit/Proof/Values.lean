module

public import VerifierCircuit.Proof.Arithmetic
import Mathlib.Tactic.Ring

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Reading a successful recording backwards carries the raw constraints to the input state. -/
structure Reads {α : Type} (w : Word → UInt64) (f : Build α) (P : α → Prop) : Prop where
  read : ∀ {s x t}, f.run s = some (x,t) → Raw w t → Raw w s ∧ P x

theorem Emits.reads {α : Type} {w : Word → UInt64} {f : Build α} {P : α → Prop}
    (h : Emits w f P) : Reads w f P := ⟨fun e => (h e).mp⟩

theorem Reads.pure {α : Type} (w : Word → UInt64) (x : α) {P : α → Prop} (hx : P x) :
    Reads w (pure x) P := by
  constructor
  intro s a t h
  change some _ = some _ at h
  cases h
  exact (⟨·,hx⟩)

theorem Reads.bind {α β : Type} {w : Word → UInt64} {f : Build α} {g : α → Build β}
    {P : α → Prop} {Q : α → β → Prop} {R : β → Prop}
    (hf : Reads w f P) (hg : ∀ x, Reads w (g x) (Q x))
    (post : ∀ x y, P x → Q x y → R y) : Reads w (f >>= g) R := by
  constructor
  intro s y t h ht
  simp only [StateT.run_bind] at h
  cases e : f.run s with
  | none => simp [e] at h
  | some v =>
    obtain ⟨x,u⟩ := v
    simp [e] at h
    obtain ⟨hu,hy⟩ := (hg x).read h ht
    obtain ⟨hs,hx⟩ := hf.read e hu
    exact ⟨hs,post x y hx hy⟩

theorem Reads.imp {α : Type} {w : Word → UInt64} {f : Build α} {P Q : α → Prop}
    (hf : Reads w f P) (h : ∀ x, P x → Q x) : Reads w f Q :=
  ⟨fun {_ x _} e ht => let ⟨hs,hx⟩ := hf.read e ht; ⟨hs,h x hx⟩⟩

theorem Reads.map {α β : Type} {w : Word → UInt64} {f : Build α} {P : α → Prop} {Q : β → Prop}
    (hf : Reads w f P) (g : α → β) (h : ∀ x, P x → Q (g x)) : Reads w (g <$> f) Q := by
  rw [← bind_pure_comp]
  exact hf.bind (fun x => Reads.pure w (g x) (P := (· = g x)) rfl)
    (fun x y hx hy => hy ▸ h x hx)

theorem Reads.mapList {α β γ : Type} {w : Word → UInt64} {f : α → Build β}
    (input : α → γ) (output : β → γ) (hf : ∀ x, Reads w (f x) (fun b => output b = input x))
    (xs : List α) : Reads w (xs.mapM f) (fun ys => ys.map output = xs.map input) := by
  induction xs with
  | nil => exact Reads.pure w [] rfl
  | cons a xs ih =>
    rw [List.mapM_cons]
    apply (hf a).bind (Q := fun b ys => ys.map output = output b :: xs.map input)
    · intro b
      apply ih.map (b :: ·)
      intro ys hy
      simp [hy]
    · intro b ys hb he
      simpa [hb] using he

private theorem read_words {w : Word → UInt64} {d : Ext} {a : E} (h : d.map w = words a) :
    readExt w d = a := by
  apply E.ext_c
  · apply congrArg K.ofLane
    simpa [words] using congrArg (fun (v : Vector UInt64 3) => v[0]) h
  · apply congrArg K.ofLane
    simpa [words] using congrArg (fun (v : Vector UInt64 3) => v[1]) h
  · apply congrArg K.ofLane
    simpa [words] using congrArg (fun (v : Vector UInt64 3) => v[2]) h

theorem limbs_reads (w : Word → UInt64) (ho : readExt w oneExt = 1) (v : Val) :
    Reads w v.limbs (fun d => readExt w d = eval w v) := by
  obtain ⟨cells,k⟩ := v
  cases cells with
  | none =>
    apply (Emits.reads (constants_emits w (words k))).imp
    intro d hd
    simpa [eval] using read_words hd
  | some x =>
    by_cases hk : k = 0
    · subst k
      simpa [Val.limbs, eval] using Reads.pure w x (P := fun d => readExt w d = readExt w x) rfl
    · simp only [Val.limbs, ite_eq_right hk]
      apply (Emits.reads (constants_emits w (words k))).bind (fun d => (Emits.reads (gate_emits w x oneExt d)))
      intro d out hd he
      simpa [eval, ho, read_words hd] using he

theorem scale_reads (w : Word → UInt64) (ho : readExt w oneExt = 1) (hz : readExt w zeroExt = 0)
    (x : Ext) (k l : E) : Reads w (Val.scale x k l) (fun v => eval w v = (readExt w x + k) * l) := by
  by_cases hl : l = 0
  · subst l
    apply Reads.pure
    simp [eval, Val.constant]
  by_cases hl1 : l = 1
  · subst l
    simp [Val.scale]
    apply Reads.pure
    simp [eval]
  simp only [Val.scale, ite_eq_right hl, ite_eq_right hl1]
  apply (limbs_reads w ho (.constant l)).bind
    (Q := fun d v => eval w v = readExt w x * readExt w d + k*l)
  · intro d
    apply Reads.bind (Emits.reads (gate_emits w x d zeroExt)) (fun g =>
        Reads.pure w _ (P := (· = Val.mk (some g) (k*l))) rfl)
    intro g v hg hv
    subst v
    simp [eval, hg, hz]
  · intro d v hd hv
    simp [eval, Val.constant] at hd
    simpa [hd, add_mul] using hv

private theorem fromGate (w : Word → UInt64) (a b c : Ext) :
    Reads w (do return Val.fromLimbs (← gate a b c))
      (fun v => eval w v = readExt w a * readExt w b + readExt w c) := by
  apply Reads.bind (Emits.reads (gate_emits w a b c))
    (fun g => Reads.pure w _ (P := (· = Val.fromLimbs g)) rfl)
  rintro g v hg rfl
  simpa [eval, Val.fromLimbs] using hg

private theorem mul_both (w : Word → UInt64) (ho : readExt w oneExt = 1) (hz : readExt w zeroExt = 0)
    (x y : Ext) (k l : E) : Reads w ((Val.mk (some x) k).mul ⟨some y,l⟩)
      (fun v => eval w v = (readExt w x + k) * (readExt w y + l)) := by
  simp only [Val.mul, Bool.and_eq_true, decide_eq_true_eq]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    apply (fromGate w x y x).imp
    intro v hv
    simpa [mul_add] using hv
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    apply (fromGate w x y y).imp
    intro v hv
    simpa [add_mul] using hv
  apply (limbs_reads w ho ⟨some x,k⟩).bind
    (Q := fun a v => eval w v = readExt w a * (readExt w y + l))
  · intro a
    split
    · rename_i h
      apply (fromGate w a y a).imp
      intro v hv
      simpa [h, mul_add] using hv
    · apply (limbs_reads w ho ⟨some y,l⟩).bind (fun b => fromGate w a b zeroExt)
      intro b v hb hv
      simpa [eval, hz, hb] using hv
  · intro a v ha hv
    simpa [eval, ha] using hv

theorem mul_reads (w : Word → UInt64) (ho : readExt w oneExt = 1) (hz : readExt w zeroExt = 0)
    (a b : Val) : Reads w (a.mul b) (fun v => eval w v = eval w a * eval w b) := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases ac <;> cases bc
  · apply Reads.pure
    simp [eval, Val.constant]
  · rename_i y
    simpa [Val.mul, eval, mul_comm k] using scale_reads w ho hz y l k
  · rename_i x
    simpa [Val.mul, eval] using scale_reads w ho hz x k l
  · apply mul_both w ho hz

end VerifierCircuit.Proof
