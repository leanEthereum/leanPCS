module

import Batteries.Control.Lemmas
import Mathlib.Data.Option.Basic
public import VerifierCircuit.Proof.WalkChecks

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit

theorem Replay.listMap {α β : Type} (xs : List α) {f : α → Build β} {P : β → Builder → Prop}
    {s : Builder} (hs : Allocated s)
    (liftP : ∀ {a b c}, P a b → Extends b c → P a c)
    (step : ∀ a ∈ xs, ∀ b, Allocated b → s.values.size ≤ b.values.size → Replay b (f a) P) :
    Replay s (xs.mapM f) (fun ys c => ∀ y ∈ ys, P y c) := by
  induction xs generalizing s with
  | nil => exact Replay.pure hs (by intro _ hy; contradiction)
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply (step x (by simp) s hs (by rfl)).bind
    intro y b hb sb hy
    apply (ih hb (fun a ha c hc bc => step a (by simp [ha]) c hc (sb.size.trans bc))).bind
    intro ys c hc bc hys
    exact Replay.pure hc (fun z hz => (List.mem_cons.mp hz).elim (fun eq => eq ▸ liftP hy bc) (hys z))

theorem Replay.listFold {α β : Type} (xs : List α) (a : β) {f : β → α → Build β} {P : β → Builder → Prop}
    {s : Builder} (hs : Allocated s) (ha : P a s)
    (step : ∀ x ∈ xs, ∀ b, Allocated b → s.values.size ≤ b.values.size → ∀ y, P y b → Replay b (f y x) P) :
    Replay s (xs.foldlM f a) P := by
  induction xs generalizing s a with
  | nil => exact Replay.pure hs ha
  | cons x xs ih =>
    apply (step x (by simp) s hs (by rfl) a ha).bind
    intro y b hb sb hy
    exact ih y hb hy (fun z hz c hc bc => step z (by simp [hz]) c hc (sb.size.trans bc))

theorem eqKernel_replay {s : Builder} (hs : Allocated s) (pt : List Val) (hp : ListBound pt s) :
    Replay s (eqKernel pt) ListBound := by
  unfold eqKernel
  apply Replay.listFold pt [Val.constant 1] (P :=
      ListBound) hs (by intro z hz; obtain rfl := List.mem_singleton.mp hz; intro _ e; cases e)
  intro r hr b hb sb xs hx
  apply (Replay.listMap xs hb (P := fun (p : Val × Val) d => ValBound p.1 d ∧ ValBound p.2 d)
    (fun ⟨ha,hb⟩ bc => ⟨ha.lift bc,hb.lift bc⟩) ?_).bind
  · intro ps d hd _ hps
    apply Replay.pure hd
    intro v hv
    rcases List.mem_append.mp hv with ha | ha
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha; exact (hps p hp).1
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha; exact (hps p hp).2
  · intro x hm c hc bc
    have xx := valBound_grow (hx x hm) bc
    apply (mul_replay hc x r xx (valBound_grow (hp r hr) (sb.trans bc))).bind
    intro hi d hd cd hhi
    apply (add_replay hd x hi (xx.lift cd) hhi).bind
    intro lo e he de hlo
    exact Replay.pure he ⟨hlo,hhi.lift de⟩

theorem dot_replay {s : Builder} (hs : Allocated s) (xs ys : List Val) (hx : ListBound xs s)
    (hy : ListBound ys s) (len : xs.length = ys.length) : Replay s (dot xs ys) ValBound := by
  simp only [dot,len,guard_true,pure_bind]
  apply Replay.listFold (xs.zip ys) (Val.constant 0) (P := ValBound) hs (fun _ e => by cases e)
  intro p hm b hb sb v hv
  obtain ⟨px,py⟩ := List.of_mem_zip hm
  apply (mul_replay hb p.1 p.2 (valBound_grow (hx _ px) sb) (valBound_grow (hy _ py) sb)).bind
  intro z c hc bc hz
  exact add_replay hc v z (hv.lift bc) hz

theorem dot_checked {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (xs ys : List Val) (hx : ListBound xs s) (hy : ListBound ys s) :
    CheckedWalk s t (liftM (dot xs ys)) (fun w => pure (Spec.Verifier.dot (xs.map (eval w)) (ys.map (eval w))))
      eval ValBound := by
  by_cases len : xs.length = ys.length
  · exact CheckedWalk.liftValue ht (dot_replay hs xs ys hx hy len) (fun w h => dot_reads w h xs ys)
  · constructor
    intro _ _ _ run
    simp [dot,len,Option.failure_eq_none] at run

end VerifierCircuit.Proof
