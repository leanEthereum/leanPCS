module

public import VerifierCircuit.Proof.WhirLast
public import VerifierCircuit.Proof.WalkForwardDigest
public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
public import VerifierCircuit.Proof.MerkleHonestSteps

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier Spec.Verifier.Compile

theorem baseOf {t : Builder} (ht : Allocated t) {w : Word → UInt64} (hw : Agrees w t) : BaseWords w :=
  ⟨(base_reads ht hw).2, (base_reads ht hw).1⟩

private theorem gate_named {s : Builder} (hs : Allocated s) {a b c : Ext} (ha : Bounded a s) (hb : Bounded b s)
    (hc : Bounded c s) : Replay s (gate a b c) (fun d t => Bounded d t ∧
      ∀ w, Agrees w t → readExt w d = readExt w a * readExt w b + readExt w c) :=
  (gate_replay hs a b c ha hb hc).imp fun _ _ _ st h => ⟨h.1, fun w hw => by
    rw [named_read h hw, read_agrees (st.agrees hw) ha, read_agrees (st.agrees hw) hb,
      read_agrees (st.agrees hw) hc]⟩

private theorem scale_named {s : Builder} (hs : Allocated s) {d : Ext} (hd : Bounded d s) (k l : E) :
    Replay s (Val.scale d k l) (fun v t => ValBound v t ∧ ∀ w, Agrees w t → eval w v = (readExt w d + k) * l) := by
  unfold Val.scale
  split
  · rename_i h
    subst h
    exact Replay.pure hs ⟨constant_bound _ _, fun w _ => by simp [eval, Val.constant]⟩
  split
  · rename_i h
    subst h
    exact Replay.pure hs ⟨cells_value hd _, fun w _ => by simp [eval]⟩
  apply (limbs_value hs (.constant l) (constant_bound l s)).bind
  intro c t ht st hc
  apply (gate_named ht (hd.lift st) hc.1 (base_bounds ht).2).bind
  intro e u hu tu he
  refine Replay.pure hu ⟨cells_value he.1 _, fun w hw => ?_⟩
  simp only [eval, Option.elim_some, he.2 w hw, hc.2 w (tu.agrees hw), (baseOf hu hw).zeroExt, Val.constant,
    Option.elim_none]
  ring

private theorem mul_named {s : Builder} (hs : Allocated s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    Replay s (a.mul b) (fun v t => ValBound v t ∧ ∀ w, Agrees w t → eval w v = eval w a * eval w b) := by
  obtain ⟨a, k⟩ := a
  obtain ⟨b, l⟩ := b
  cases a <;> cases b
  · exact Replay.pure hs ⟨constant_bound _ _, fun w _ => by simp [eval, Val.constant]⟩
  · rename_i y
    exact (scale_named hs (hb y rfl) l k).imp fun _ _ _ _ h => ⟨h.1, fun w hw => by rw [h.2 w hw]; simp [eval]; ring⟩
  · rename_i x
    exact (scale_named hs (ha x rfl) k l).imp fun _ _ _ _ h => ⟨h.1, fun w hw => by rw [h.2 w hw]; simp [eval]⟩
  · rename_i x y
    have ax := ha x rfl
    have bx := hb y rfl
    simp only [Val.mul]
    split
    · rename_i h
      obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 1 := by simpa using h
      exact (from_gate_value hs ax bx ax).imp fun _ _ _ _ h => ⟨h.1, fun w hw => by rw [h.2 w hw]; simp [eval]; ring⟩
    split
    · rename_i h
      obtain ⟨rfl, rfl⟩ : k = 1 ∧ l = 0 := by simpa using h
      exact (from_gate_value hs ax bx bx).imp fun _ _ _ _ h => ⟨h.1, fun w hw => by rw [h.2 w hw]; simp [eval]; ring⟩
    apply (limbs_value hs _ ha).bind
    intro x' t ht st hx
    split
    · rename_i h
      subst h
      exact (from_gate_value ht hx.1 (bx.lift st) hx.1).imp fun _ _ _ tu h => ⟨h.1, fun w hw => by
        rw [h.2 w hw, hx.2 w (tu.agrees hw)]; simp [eval]; ring⟩
    apply (limbs_value ht _ (hb.lift st)).bind
    intro y' u hu tu hy
    exact (from_gate_value hu (hx.1.lift tu) hy.1 (base_bounds hu).2).imp fun _ _ _ ud h => ⟨h.1, fun w hw => by
      rw [h.2 w hw, hx.2 w (tu.agrees (ud.agrees hw)), hy.2 w (ud.agrees hw), (baseOf hu (ud.agrees hw)).zeroExt,
        add_zero]⟩

private theorem add_named {s : Builder} (hs : Allocated s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    Replay s (a.add b) (fun v t => ValBound v t ∧ ∀ w, Agrees w t → eval w v = eval w a + eval w b) := by
  obtain ⟨a, k⟩ := a
  obtain ⟨b, l⟩ := b
  cases a <;> cases b
  · exact Replay.pure hs ⟨constant_bound _ _, fun w _ => by simp [eval]⟩
  · rename_i y
    exact Replay.pure hs ⟨cells_value (hb y rfl) _, fun w _ => by simp [eval]; ring⟩
  · rename_i x
    exact Replay.pure hs ⟨cells_value (ha x rfl) _, fun w _ => by simp [eval]; ring⟩
  · rename_i x y
    by_cases eq : x = y
    · subst y
      simp only [Val.add, beq_self_eq_true, ↓reduceIte]
      refine Replay.pure hs ⟨constant_bound _ _, fun w _ => ?_⟩
      simp only [eval, Option.elim_some, Option.elim_none]
      rw [show readExt w x + k + (readExt w x + l) = (readExt w x + readExt w x) + (k + l) by ring,
        show readExt w x + readExt w x = 0 from neg_add_cancel _, zero_add]
    · simp only [Val.add, beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, ite_false]
      rw [← bind_pure_comp, bind_assoc]
      apply (gate_named hs (ha x rfl) (base_bounds hs).1 (hb y rfl)).bind
      intro d t ht _ hd
      exact Replay.pure ht ⟨cells_value hd.1 _, fun w hw => by
        simp only [eval, Option.elim_some, hd.2 w hw, (baseOf ht hw).oneExt]; ring⟩

private theorem dot_named {s : Builder} (hs : Allocated s) (xs ys : List Val) (hx : ListBound xs s)
    (hy : ListBound ys s) (len : xs.length = ys.length) :
    Replay s (dot xs ys) (fun v t => ValBound v t ∧
      ∀ w, Agrees w t → eval w v = Spec.Verifier.dot (xs.map (eval w)) (ys.map (eval w))) := by
  simp only [Spec.VerifierCircuit.dot, len, guard_true, pure_bind]
  suffices h : ∀ (ps : List (Val × Val)) (a : Val) (s : Builder), Allocated s → ValBound a s →
      (∀ p ∈ ps, ValBound p.1 s ∧ ValBound p.2 s) →
      Replay s (ps.foldlM (fun acc (x, y) => do acc.add (← x.mul y)) a) (fun v t => ValBound v t ∧
        ∀ w, Agrees w t → eval w v = ps.foldl (fun e p => e + eval w p.1 * eval w p.2) (eval w a)) by
    refine (h _ _ s hs (constant_bound 0 s) fun p hp =>
      ⟨hx _ (List.of_mem_zip hp).1, hy _ (List.of_mem_zip hp).2⟩).imp fun v t _ _ h => ⟨h.1, fun w hw => ?_⟩
    rw [h.2 w hw, Spec.Verifier.dot, List.zipWith_map, ← List.map_uncurry_zip_eq_zipWith, List.foldl_map]
    simp [Function.uncurry_def]
  intro ps
  induction ps with
  | nil => intro a s hs ha _; exact Replay.pure hs ⟨ha, fun _ _ => rfl⟩
  | cons p ps ih =>
    intro a s hs ha hp
    obtain ⟨x, y⟩ := p
    obtain ⟨hx, hy⟩ := hp (x, y) (by simp)
    simp only [List.foldlM_cons, bind_assoc]
    apply (mul_named hs x y hx hy).bind
    intro m t ht st hm
    apply (add_named ht a m (ha.lift st) hm.1).bind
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
        ∀ w, vals.map (eval w) = Spec.Verifier.extRow ((ws.map w).map K.ofLane))
  | [], _, _ => Replay.pure hq ⟨by simp [ListBound], rfl, fun _ => by simp [Spec.Verifier.extRow]⟩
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
    · simp [hv.2.2 w, Spec.Verifier.extRow, eval, Val.fromLimbs, readExt]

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
        ∀ w, Agrees w t → eval w v = Spec.Verifier.dot (eq.map (eval w)) (rowLanes i (ws.map w))) := by
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte, pure_bind] at hlen ⊢
    refine (dot_named hq eq _ heq (fun v hv => ?_) (by simpa using hlen)).imp fun v t ht _ h => ⟨h.1, fun w hw => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact ofWord_bound hq (hws x (List.mem_reverse.mp hx))
    · rw [h.2 w hw]
      simp [rowLanes, List.map_reverse, ofWord_eval w (baseOf ht hw).zero, Function.comp_def]
  · simp only [hi, ↓reduceIte] at hlen ⊢
    refine (triples_named hq ws hws ⟨eq.length, by omega⟩).bind fun vals t ht qt hv => ?_
    refine (dot_named ht eq vals (listBound_grow heq qt.size) hv.1 (by omega)).imp
      fun v d _ _ h => ⟨h.1, fun w hw => ?_⟩
    rw [h.2 w hw, hv.2.2 w]
    simp [rowLanes, hi]

end VerifierCircuit.Proof
