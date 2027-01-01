module

public import VerifierCircuit.Proof.WhirLast
public import VerifierCircuit.Proof.WalkForwardDigest
public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
public import VerifierCircuit.Proof.MerkleHonestSteps

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

private theorem dot_named {s : Builder} (hs : Allocated s) (xs ys : List Val) (hx : ListBound xs s)
    (hy : ListBound ys s) (len : xs.length = ys.length) :
    Replay s (dot xs ys) (fun v t => ValBound v t ∧
      ∀ w, Agrees w t → eval w v = LeanVM.Protocol.Verifier.dot (xs.map (eval w)) (ys.map (eval w))) := by
  simp only [Spec.VerifierCircuit.dot, len, guard_true, pure_bind]
  suffices h : ∀ (ps : List (Val × Val)) (a : Val) (s : Builder), Allocated s → ValBound a s →
      (∀ p ∈ ps, ValBound p.1 s ∧ ValBound p.2 s) →
      Replay s (ps.foldlM (fun acc (x, y) => do acc.add (← x.mul y)) a) (fun v t => ValBound v t ∧
        ∀ w, Agrees w t → eval w v = ps.foldl (fun e p => e + eval w p.1 * eval w p.2) (eval w a)) by
    refine (h _ _ s hs (constant_bound 0 s) fun p hp =>
      ⟨hx _ (List.of_mem_zip hp).1, hy _ (List.of_mem_zip hp).2⟩).imp fun v t _ _ h => ⟨h.1, fun w hw => ?_⟩
    rw [h.2 w hw, LeanVM.Protocol.Verifier.dot, List.zipWith_map, ← List.map_uncurry_zip_eq_zipWith, List.foldl_map]
    simp [Function.uncurry_def]
  intro ps
  induction ps with
  | nil => intro a s hs ha _; exact Replay.pure hs ⟨ha, fun _ _ => rfl⟩
  | cons p ps ih =>
    intro a s hs ha hp
    obtain ⟨x, y⟩ := p
    obtain ⟨hx, hy⟩ := hp (x, y) (by simp)
    simp only [List.foldlM_cons, bind_assoc]
    apply (mul_value hs x y hx hy).bind
    intro m t ht st hm
    apply (add_value ht a m (ha.lift st) hm.1).bind
    intro v u hu tu hv
    refine (ih v u hu hv.1 fun p' hp' => ?_).imp fun r d _ ud h => ⟨h.1, fun w hw => ?_⟩
    · obtain ⟨h₁, h₂⟩ := hp p' (by simp [hp'])
      exact ⟨(h₁.lift st).lift tu, (h₂.lift st).lift tu⟩
    · rw [h.2 w hw, List.foldl_cons, hv.2 w (ud.agrees hw), hm.2 w (tu.agrees (ud.agrees hw))]

private theorem triples_named {q : Builder} (hq : Allocated q) : ∀ ws : List Word, (∀ x ∈ ws, x < q.values.size) →
    3 ∣ ws.length → Replay q (List.mapM (fun g => match g with
          | [a, b, c] => pure (Val.fromLimbs #v[a, b, c])
          | _ => failure) (groupsOfThree ws))
      (fun vals t => ListBound vals t ∧ vals.length = ws.length / 3 ∧
        ∀ w, vals.map (eval w) = LeanVM.Protocol.Verifier.extRow ((ws.map w).map K.ofLane))
  | [], _, _ => Replay.pure hq ⟨by simp [ListBound], rfl, fun _ => by simp [LeanVM.Protocol.Verifier.extRow]⟩
  | [_], _, h | [_, _], _, h => by simp at h
  | a :: b :: c :: rest, hws, h => by
    simp only [groupsOfThree, List.mapM_cons, pure_bind]
    refine (triples_named hq rest (fun x hx => hws x (by simp [hx])) (by simp at h; omega)).bind
      fun vs t ht qt hv => Replay.pure ht ⟨fun v hv' => ?_, by simp [hv.2.1]; omega, fun w => ?_⟩
    · rcases List.mem_cons.mp hv' with rfl | hv'
      · rintro _ ⟨⟩ j hj
        simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> exact (hws _ (by simp)).trans_le qt.size
      · exact hv.1 v hv'
    · simp [hv.2.2 w, LeanVM.Protocol.Verifier.extRow, eval, Val.fromLimbs, readExt]

theorem rowFold_named {q : Builder} (hq : Allocated q) (i : Nat) (eq : List Val) (heq : ListBound eq q)
    (ws : List Word) (hws : ∀ x ∈ ws, x < q.values.size)
    (hlen : if i = 0 then eq.length = ws.length else 3 * eq.length = ws.length) :
    Replay q (if i = 0 then do
        let vals ← pure (List.map Val.ofWord ws.reverse)
        dot eq vals
      else do
        let vals ← List.mapM (fun g => match g with
          | [a, b, c] => pure (Val.fromLimbs #v[a, b, c])
          | _ => failure) (groupsOfThree ws)
        dot eq vals)
      (fun v t => ValBound v t ∧
        ∀ w, Agrees w t → eval w v = LeanVM.Protocol.Verifier.dot (eq.map (eval w)) (rowLanes i (ws.map w))) := by
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte, pure_bind] at hlen ⊢
    refine (dot_named hq eq _ heq (fun v hv => ?_) (by simpa using hlen)).imp fun v t ht _ h => ⟨h.1, fun w hw => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact ofWord_bound hq (hws x (List.mem_reverse.mp hx))
    · rw [h.2 w hw]
      simp [rowLanes, List.map_reverse, ofWord_eval w (baseWords_of ht hw).zero, Function.comp_def]
  · simp only [hi, ↓reduceIte] at hlen ⊢
    refine (triples_named hq ws hws ⟨eq.length, by omega⟩).bind fun vals t ht qt hv => ?_
    refine (dot_named ht eq vals (listBound_grow heq qt.size) hv.1 (by omega)).imp
      fun v d _ _ h => ⟨h.1, fun w hw => ?_⟩
    rw [h.2 w hw, hv.2.2 w]
    simp [rowLanes, hi]

end VerifierCircuit.Proof
