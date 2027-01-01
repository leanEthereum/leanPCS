module

public import VerifierCircuit.Proof.FinishReachable
public import VerifierCircuit.Proof.WalkAllocation

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

private def KeepsReady {α : Type} (f : Build α) := ∀ {s t x}, FinishReady s → f.run s = some (x,t) → FinishReady t

private theorem keep_pure {α : Type} (x : α) : KeepsReady (pure x) := by rintro s _ _ hs ⟨⟩; exact hs

private theorem split {α β : Type} {f : Build α} {g : α → Build β} {s t b}
    (run : (f >>= g).run s = some (b,t)) : ∃ x u, f.run s = some (x,u) ∧ (g x).run u = some (b,t) := by
  cases he : f.run s with
  | none => simp [he] at run
  | some z => obtain ⟨a,u⟩ := z; exact ⟨a,u,rfl,by simpa [he] using run⟩

private theorem keep_bind {α β : Type} {f : Build α} {g : α → Build β} (h : KeepsReady f) (k : ∀ x, KeepsReady (g x)) :
    KeepsReady (f >>= g) := by
  intro s t x hs run
  obtain ⟨a,u,ra,rb⟩ := split run
  exact k a (h hs ra) rb

private theorem keep_list {α β : Type} {f : α → Build β} (h : ∀ x, KeepsReady (f x)) (xs : List α) :
    KeepsReady (xs.mapM f) := by
  induction xs with
  | nil => exact keep_pure _
  | cons a xs ih =>
    rw [List.mapM_cons]
    exact keep_bind (h a) (fun _ => keep_bind ih (fun _ => keep_pure _))

private theorem keep_vec {α β : Type} {f : α → Build β} (h : ∀ x, KeepsReady (f x)) {n : Nat} (xs : Vector α n) :
    KeepsReady (xs.mapM f) := by
  intro s t v rs run
  have list : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  have eq : (xs.toList.mapM f).run s = some (v.toList,t) := by
    rw [← list]
    simp only [StateT.run_map,run]; rfl
  exact keep_list h xs.toList rs eq

private theorem keep_free (v : UInt64) : KeepsReady (Word.free v) := fun _ h => (free_ready ‹_› h).1
private theorem keep_constant (v : UInt64) : KeepsReady (Word.constant v) := fun _ h => (constant_ready ‹_› h).1

theorem gate_ready {s t : Builder} (hs : FinishReady s) {a b c d : Ext} (ha : Bounded a s) (hb : Bounded b s)
    (hc : Bounded c s) (run : (gate a b c).run s = some (d,t)) : FinishReady t ∧ Bounded d t := by
  obtain ⟨d',t',eq,_,grow,bounds,_⟩ := gate_replay hs.allocated a b c ha hb hc
  rw [run] at eq; cases eq
  let v := readExt (hints s) a * readExt (hints s) b + readExt (hints s) c
  let alloc : Build Ext := if inK a && inK b && inK c then do pure #v[← Word.free v.c0.lane,0,0]
    else (words v).mapM Word.free
  let push (out : Ext) (u : Builder) : Builder := {u with circuit.gates := u.circuit.gates.push ⟨a,b,c,out⟩}
  have form : (gate a b c).run s = (do let (out,u) ← alloc.run s; pure (out,push out u)) := by
    simp only [gate,StateT.run_bind,StateT.run_get,pure_bind]
    unfold alloc
    split
    · rfl
    · cases eq : ((words v).mapM Word.free).run s with
      | none => dsimp only [v,hints] at eq; simp [eq]
      | some z => obtain ⟨out,u⟩ := z; dsimp only [v,hints] at eq; simp [eq,push]
  rw [form] at run
  cases ra : alloc.run s with
  | none => simp [ra] at run
  | some pair =>
    obtain ⟨out,u⟩ := pair
    simp [ra] at run
    obtain ⟨rfl,rfl⟩ := run
    have allocKeeps : KeepsReady alloc := by
      unfold alloc
      split
      · exact keep_bind (keep_free _) (fun _ => keep_pure _)
      · exact keep_vec keep_free _
    have qu := allocKeeps hs ra
    exact ⟨push_gate_ready qu _ _ _ _ (fun i h => Nat.lt_of_lt_of_le (ha i h) grow.size)
        (fun i h => Nat.lt_of_lt_of_le (hb i h) grow.size)
      (fun i h => Nat.lt_of_lt_of_le (hc i h) grow.size) bounds,bounds⟩

theorem keccak_ready {s t : Builder} (hs : FinishReady s) {a b : Lanes} (ha : Bounded a s)
    (run : (keccak_f a).run s = some (b,t)) : FinishReady t ∧ Bounded b t := by
  obtain ⟨b',t',eq,_,grow,bounds,_⟩ := keccak_replay hs.allocated a ha
  rw [run] at eq; cases eq
  let v := keccakF1600 (a.map (hints s))
  let push (out : Lanes) (u : Builder) : Builder := {u with circuit.permutations := u.circuit.permutations.push ⟨a,out⟩}
  have form : (keccak_f a).run s =
      if a.toList.all (fun i => s.constants[s.values[i]!]? == some i) then (v.mapM Word.constant).run s
      else (do let (out,u) ← (v.mapM Word.free).run s; pure (out,push out u)) := by
    simp only [keccak_f,StateT.run_bind,StateT.run_get,pure_bind]
    split <;> rfl
  rw [form] at run
  split at run
  · exact ⟨keep_vec keep_constant _ hs run,bounds⟩
  · cases ra : (v.mapM Word.free).run s with
    | none => simp [ra] at run
    | some pair =>
      obtain ⟨out,u⟩ := pair
      simp [ra] at run
      obtain ⟨rfl,rfl⟩ := run
      exact ⟨push_permutation_ready (keep_vec keep_free _ hs ra) _ _ (fun i h => Nat.lt_of_lt_of_le (ha i h) grow.size)
          bounds,bounds⟩

end VerifierCircuit.Proof
