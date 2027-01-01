module

public import VerifierCircuit.Proof.Builder
public import Common.FieldLaws
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def eval (w : Word → UInt64) (v : Val) : E := v.cells.elim 0 (readExt w) + v.offset

private theorem gate_push (s : Builder) (g : Gate) (w : Word → UInt64) :
    Raw w {s with circuit.gates := s.circuit.gates.push g} ↔ Raw w s ∧ g.Holds w := by
  constructor
  · rintro ⟨⟨gs,ps,ss⟩,hp⟩
    exact ⟨⟨⟨fun i h => gs i (Array.mem_push.mpr (.inl h)),ps,ss⟩,hp⟩,gs g (Array.mem_push.mpr (.inr rfl))⟩
  · rintro ⟨⟨⟨gs,ps,ss⟩,hp⟩,he⟩
    refine ⟨⟨fun i h => ?_,ps,ss⟩,hp⟩
    rcases Array.mem_push.mp h with h | rfl
    · exact gs i h
    · exact he

theorem gate_emits (w : Word → UInt64) (a b c : Ext) :
    Emits w (gate a b c) (fun d => readExt w d = readExt w a * readExt w b + readExt w c) := by
  intro s d t h
  let hint := readExt (fun i : Word => s.values[i]!) a * readExt (fun i : Word => s.values[i]!) b +
    readExt (fun i : Word => s.values[i]!) c
  by_cases hk : (inK a && inK b && inK c) = true
  · simp only [gate, StateT.run_bind, StateT.run_get, pure_bind, ite_eq_left hk] at h
    change some _ = some _ at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact gate_push {s with values := s.values.push hint.c0.lane, parent := s.parent.push s.values.size} _ w
  · simp only [gate, StateT.run_bind, StateT.run_get, pure_bind, ite_eq_right hk] at h
    cases ha : ((words hint).mapM Word.free).run s with
    | none => simp [hint] at ha; simp [ha] at h
    | some output =>
      obtain ⟨out,u⟩ := output
      simp only [hint] at ha
      simp [ha] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [gate_push, frees_emits w _ ha, and_true]
      rfl

private theorem add_both (w : Word → UInt64) (ho : readExt w oneExt = 1) (x y : Ext) (k l : E) : Emits w
    ((Val.mk (some x) k).add ⟨some y,l⟩)
    (fun v => eval w v = eval w ⟨some x,k⟩ + eval w ⟨some y,l⟩) := by
  intro s v t h
  by_cases he : x = y
  · subst y
    simp [Val.add] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [eval]
    rw [show readExt w x + k + (readExt w x + l) = (readExt w x + readExt w x) + (k + l) by ring]
    simp [show readExt w x + readExt w x = 0 from neg_add_cancel _]
  · simp [Val.add, he] at h
    cases hg : (gate x oneExt y).run s with
    | none => simp [hg] at h
    | some q =>
      obtain ⟨d,u⟩ := q
      simp [hg] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [gate_emits w x oneExt y hg, ho, mul_one]
      apply and_congr_right
      intro _
      simp only [eval, Option.elim_some]
      rw [show readExt w x + k + (readExt w y + l) = (readExt w x + readExt w y) + (k + l) by ring]
      exact (add_left_inj _).symm

theorem add_emits (w : Word → UInt64) (ho : readExt w oneExt = 1) (a b : Val) :
    Emits w (a.add b) (fun v => eval w v = eval w a + eval w b) := by
  intro s v t h
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases ac with
  | none =>
    cases bc <;> change some _ = some _ at h <;> cases h <;>
      simp [eval, add_left_comm]
  | some x =>
    cases bc with
    | none =>
      change some _ = some _ at h
      cases h
      simp [eval, add_assoc]
    | some y => exact add_both w ho x y k l h

end VerifierCircuit.Proof
