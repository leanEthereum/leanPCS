module

public import VerifierCircuit.Proof.MerkleRun
public import VerifierCircuit.Proof.WalkFoldAllocation
public import Spec.VerifierCircuit.Whir
import VerifierCircuit.Proof.FinishBits
import VerifierCircuit.Proof.MerkleGadgets
import Batteries.Control.Lemmas
import Mathlib.Data.Option.Basic

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- The fold of a row of a level at the equality table `eq`: the lanes of a level-0 row, or the triples of words of a
later row. -/
def rowFold (k : Nat) (eq : List Val) (row : List Word) : Build Val :=
  if k = 0 then do
    let lanes ← pure (List.map Val.ofWord row)
    dot eq lanes
  else do
    let lanes ← List.mapM (fun g => match g with
      | [a, b, c] => pure (Val.fromLimbs #v[a, b, c])
      | _ => failure) (groupsOfThree row)
    dot eq lanes

/-- The lanes of an opened row as the stock fold reads them. -/
def rowLanes (i : Nat) (row : List UInt64) : List E :=
  if i = 0 then row.map (ofK ∘ K.ofLane) else LeanVM.Protocol.Verifier.extRow (row.map K.ofLane)

theorem dotValue_checked {s : Builder} (hs : Allocated s) (xs ys : List Val) (hx : ListBound xs s)
    (hy : ListBound ys s) :
    Checked s (dot xs ys) ValBound
      (fun w v => eval w v = LeanVM.Protocol.Verifier.dot (xs.map (eval w)) (ys.map (eval w))) := by
  by_cases len : xs.length = ys.length
  · exact Checked.ofReplay (dot_replay hs xs ys hx hy len) (fun w base => dot_reads w base xs ys)
  · constructor
    intro _ _ run
    simp [dot,len,Option.failure_eq_none] at run

/-- A group of three words and the value of its limbs. -/
private def IsTriple (g : List Word) (v : Val) : Prop :=
  ∃ a b c, g = [a,b,c] ∧ v = Val.fromLimbs #v[a,b,c]

private theorem triples_eval (w : Word → UInt64) : ∀ (ws : List Word) (vals : List Val),
    List.Forall₂ IsTriple (groupsOfThree ws) vals →
    vals.map (eval w) = LeanVM.Protocol.Verifier.extRow ((ws.map w).map K.ofLane)
  | [], _, h => by simp_all [groupsOfThree, LeanVM.Protocol.Verifier.extRow]
  | [_], _, h | [_, _], _, h => by simp [groupsOfThree, IsTriple, List.forall₂_cons_left_iff] at h
  | a :: b :: c :: rest, _, h => by
    simp only [groupsOfThree, List.forall₂_cons_left_iff] at h
    obtain ⟨_, vals, ⟨_, _, _, e, rfl⟩, h, rfl⟩ := h
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, -⟩ := e
    simp [triples_eval w rest vals h, LeanVM.Protocol.Verifier.extRow, eval, Val.fromLimbs, readExt]

theorem rowFold_checked {s : Builder} (hs : Allocated s) (i : Nat) (eq : List Val) (heq : ListBound eq s)
    (ws : List Word) (hws : ∀ x ∈ ws, x < s.values.size) :
    Checked s (rowFold i eq ws) ValBound
      (fun w v => eval w v = LeanVM.Protocol.Verifier.dot (eq.map (eval w)) (rowLanes i (ws.map w))) := by
  unfold rowFold
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte, pure_bind]
    refine (dotValue_checked hs eq _ heq fun v hv => ?_).imp (fun _ _ _ _ h => h) fun w v base h => ?_
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact ofWord_bound hs (hws x hx)
    · simp [h, rowLanes, ofWord_eval w base.zero, Function.comp_def]
  · simp only [hi, ↓reduceIte]
    refine (Checked.mapM _ ValBound (fun _ => IsTriple) (fun _ _ _ h st => valBound_grow h st) _ hs
      fun g hg t ht st => ?_).seq fun vals t ht st ⟨_, hb⟩ => ?_
    · split
      · next a b c =>
        refine Checked.pure ht (fun _ e j hj => ?_) fun _ _ => ⟨a, b, c, rfl, rfl⟩
        cases e
        have hj : j ∈ [a, b, c] := by simpa using hj
        exact (hws j ((groupsOfThree_spec ws).1 ▸ List.mem_flatten.mpr ⟨_, hg, hj⟩)).trans_le st
      · constructor
        intro _ _ he
        simp [Option.failure_eq_none] at he
    · exact (dotValue_checked ht eq vals (fun v hv => valBound_grow (heq v hv) st) hb).imp
        (fun _ _ _ _ h => h) fun w v _ h p => by simp [h, rowLanes, hi, triples_eval w ws vals p]

end VerifierCircuit.Proof
