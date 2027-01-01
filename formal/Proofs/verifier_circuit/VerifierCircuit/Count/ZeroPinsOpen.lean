module

public import VerifierCircuit.Count.ZeroPinsKeeps
import Batteries.Control.Lemmas

/-! # The class of word 0 in a Merkle opening

The leaf guards check distinct new words. The repeat checks have cancelling offsets, and the shuffle supplies
three plain words for each query check.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit Proof Proof.Pins Proof.Pins.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem leaf_words (vs : List K) (j k : Nat) {ws : List Word} {s t : Builder}
    (run : ((vs.zipIdx j).mapM fun x => if x.2 < k then Word.constant 0 else Word.free x.1.lane).run s = some (ws,t))
    (st : PinState s) : Quiet s t ∧ (ws.drop (k - j)).Nodup ∧
      ∀ w ∈ ws.drop (k - j), s.parent.size ≤ w ∧ Alone t w := by
  induction vs generalizing j s ws with
  | nil => cases run; exact ⟨Quiet.refl _, by simp⟩
  | cons v vs ih =>
    rw [List.zipIdx_cons, List.mapM_cons] at run
    obtain ⟨w, u, hw, run⟩ := Front.build_bind run
    obtain ⟨tail, _, ht, done⟩ := Front.build_bind run
    cases done
    by_cases h : j < k
    · rw [ite_eq_left h] at hw
      have q := Word.constant_quiet _ hw st.size
      obtain ⟨qt, nd, al⟩ := ih (j + 1) ht (q.state st)
      rw [show k - j = k - (j + 1) + 1 by omega, List.drop_succ_cons]
      exact ⟨q.trans qt, nd, fun a m => ⟨q.size.trans (al a m).1, (al a m).2⟩⟩
    rw [ite_eq_right h] at hw
    have q := Word.free_quiet _ hw st.size
    have fresh : w = s.parent.size ∧ u.parent.size = w + 1 ∧ u.constants = s.constants := by
      simp [Word.free] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact ⟨st.size.symm, by simp [st.size]⟩
    obtain ⟨qt, nd, al⟩ := ih (j + 1) ht (q.state st)
    simp only [Nat.sub_eq_zero_of_le (show k ≤ j + 1 by omega), List.drop_zero] at nd al
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h), List.drop_zero, List.nodup_cons]
    have aw := alone_new q st fresh.1.symm.le (by rw [fresh.2.1]; exact Nat.lt_succ_self _) fun a hit => by
      rw [fresh.2.2] at hit
      exact (Nat.not_le_of_lt (st.cached a w hit)) fresh.1.symm.le
    refine ⟨q.trans qt, ⟨fun m => ?_, nd⟩, fun a m => ?_⟩
    · exact Nat.not_le_of_lt aw.bound (al w m).1
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨fresh.1.symm.le, aw.quiet qt⟩
    · exact ⟨q.size.trans (al a m).1, (al a m).2⟩

private theorem lane_check {sel : Val} {w : Word} {s t : Builder}
    (run : (assertEqIf sel (.ofWord w) (.constant 0)).run s = some ((),t))
    (st : PinState s) (z : ZeroPins s) (al : Alone s w) : Reach [w] s t ∧ ZeroPins t := by
  have off : (Val.ofWord w).offset + (Val.constant 0).offset = 0 := add_zero 0
  by_cases one : sel = .constant 1
  · rw [one, assertEqIf_one] at run
    have r := Reach.refl (old := [w]) st
    refine ⟨assertEq_frame run r (.inr (.inr (.inr ⟨.inr rfl,off⟩)))
      (cells_ofWord.mpr ⟨fun _ => List.mem_singleton_self _, (reach_closed r).zero⟩) (cells_none rfl),
      ZeroPins.assertEq_base run z st ?_ ?_ ?_ (.inl ⟨_,rfl,al.bound,al.plain⟩)⟩
    · rintro _ ⟨⟩; exact ⟨rfl,rfl⟩
    · intro y h; cases h
    · intro _; rw [off]; exact ⟨words_zero 1,words_zero 2⟩
  exact ⟨assertEqIf_guarded one _ _ run st, assertEqIf_zero one off run st z⟩

private theorem leaf_keeps (path : LeanVM.Protocol.Compile.Opening) (rowWords : OneHot) :
    Keeps (Universal.Merkle.leaf path rowWords) := by
  unfold Universal.Merkle.leaf
  refine Keeps.bind (Quietly.keeps (Quietly.guard _)) fun _ =>
    Keeps.bind (Quietly.keeps (OneHot.mask_quiet _)) fun kept => ?_
  intro s row t run st z
  obtain ⟨ws, u, hw, run⟩ := Front.build_bind run
  obtain ⟨_, _, loop, done⟩ := Front.build_bind run
  cases done
  let k := leafWords - rowWords.high
  obtain ⟨q, nd, al⟩ := leaf_words path.leaf 0 k hw st
  have fresh : ∀ w ∈ row.drop k, Alone u w := fun w m => (al w m).2
  simp only [Nat.sub_zero] at nd
  rw [← List.zipIdx_map_fst 0 row, ← List.map_drop] at nd fresh
  have stu := q.state st
  have zu := z.quiet st q
  clear hw q al run
  generalize row.zipIdx.drop k = lanes at loop nd fresh
  induction lanes generalizing u with
  | nil => cases loop; exact ⟨stu,zu⟩
  | cons x xs ih =>
    obtain ⟨w,j⟩ := x
    obtain ⟨nw, nd⟩ := List.nodup_cons.mp nd
    rw [List.forIn_cons] at loop
    obtain ⟨step, _, hs, rest⟩ := Front.build_bind loop
    dsimp only at hs
    split at hs
    · obtain ⟨sel, _, hadd, hs⟩ := Front.build_bind hs
      obtain ⟨_, _, check, done⟩ := Front.build_bind hs
      cases done
      have qa := Val.add_quiet _ _ hadd stu.size
      obtain ⟨r, z'⟩ := lane_check check (qa.state stu) (zu.quiet stu qa)
        ((fresh w List.mem_cons_self).quiet qa)
      refine ih _ r.state z' rest nd (fun v m => r.alone v ((fresh v (List.mem_cons_of_mem _ m)).quiet qa) ?_)
      intro e
      exact nw (List.mem_singleton.mp e ▸ m)
    · simp [StateT.run_failure] at hs

private theorem check_queries (n i len : Nat) (queries : List Val) {s : Builder} {hi : Nat}
    (st : PinState s) (z : ZeroPins s) (ap : Pool.Apart s (n + 6 * i) hi)
    (room : n + 6 * (i + len) ≤ hi) (le : hi ≤ s.parent.size) :
    Ends s ((((List.range' i len).map (slot n)).zip queries).mapM fun ((index, value), query) => do
      index.assertEq query
      return value) fun _ t => PinState t ∧ ZeroPins t := by
  induction len generalizing i queries s with
  | zero => exact Ends.pure ⟨st,z⟩
  | succ len ih =>
    cases queries with
    | nil => exact Ends.pure ⟨st,z⟩
    | cons query queries =>
      rw [List.range'_succ, List.map_cons, List.zip_cons_cons, List.mapM_cons]
      refine ⟨fun run => ?_⟩
      obtain ⟨_, _, head, rest⟩ := Front.build_bind run
      obtain ⟨_, _, check, done⟩ := Front.build_bind head
      cases done
      obtain ⟨_, _, tail, done⟩ := Front.build_bind rest
      cases done
      have fit : n + 6 * i + 3 ≤ hi := by omega
      have stu := assertEq_safe check st (.inl (Pool.apart_fresh ap fit le))
      have zu := ZeroPins.assertEq_plain check z st (.inl ⟨_,rfl,plainCells_of_apart ap fit le⟩)
      exact (ih (i + 1) queries stu zu ((Pool.assertEq_apart check st ap le).mono (by omega))
        (by omega) (le.trans (assertEq_size check st))).run tail

private theorem Keeps.returns {α : Type} {s : Builder} {f : Build α} {P : α → Prop}
    (h : Keeps f) (out : BuildReturns f P) (st : PinState s) (z : ZeroPins s) :
    Ends s f fun x t => P x ∧ PinState t ∧ ZeroPins t :=
  ⟨fun run => ⟨out.run run, h run st z⟩⟩

/-- A Merkle opening with a quiet row fold preserves pin separation and the class of word 0. -/
theorem open_keeps (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree) (queries : List Val)
    (rowWords : OneHot) (fold : List Word → Build Val) (hfold : ∀ row, Quietly (fold row)) :
    WalkKeeps (Universal.Merkle.open pool tree queries rowWords fold) := by
  unfold Universal.Merkle.open
  refine WalkKeeps.bind (WalkQuietly.keeps (entries_quiet _ _ _ _ _)) fun ⟨entries,p⟩ => WalkKeeps.lift ?_
  unfold Universal.Merkle.opening
  refine Keeps.bind (Quietly.keeps (Quietly.guard _)) fun _ =>
    Keeps.bind (Quietly.keeps (Quietly.option _)) fun levels =>
    Keeps.bind (Quietly.keeps (OneHot.select_quiet _ _)) fun sel =>
    Keeps.bind (Quietly.keeps (Val.mul_quiet _ _)) fun leafLevel => ?_
  intro s x t run st z
  obtain ⟨repeats, u, hb, run⟩ := Front.build_bind run
  obtain ⟨rb, bits⟩ := booleans_reach (old := []) hb st
  refine Ends.run (P := fun _ t => PinState t ∧ ZeroPins t) ?_ run
  refine Ends.bind (Ends.foldlM _ _ _ (fun b q => b.2.1.1.offset = 0 ∧ PinState q ∧ ZeroPins q)
    ⟨rfl, rb.state, booleans_zero hb st z⟩ ?step) fun ⟨p,_,rows,cells⟩ q ⟨_,stq,zq⟩ => ?_
  case step =>
    rintro ⟨flag,entry⟩ m ⟨p,before,rows,cells⟩ q ⟨off,stq,zq⟩
    have one : flag ≠ .constant 1 := by
      rcases List.mem_cons.mp (List.of_mem_zip m).1 with e | mem
      · rw [e]; exact constant_one_ne_zero
      obtain ⟨_,rfl,-⟩ := bits flag mem
      simp [Val.ofWord, Val.fromLimbs, Val.constant]
    dsimp only at off ⊢
    refine Keeps.returns ?_ ?_ stq zq
    · refine Keeps.bind (Quietly.keeps (Word.free_quiet _)) fun index =>
        Keeps.bind (leaf_keeps _ _) fun row =>
        Keeps.bind (assertEqIf_keeps one (by rw [off]; exact add_zero 0)) fun _ => ?_
      exact Quietly.keeps (Quietly.bind (hfold _) fun _ => by repeat quiet_step)
    · repeat refine BuildReturns.skip _ fun _ => ?_
      exact BuildReturns.pure rfl
  dsimp only
  refine ⟨fun run => (Keeps.bind (Quietly.keeps (Quietly.option _)) fun top =>
    Keeps.bind (Quietly.keeps (Val.mul_quiet _ _)) fun level =>
    Keeps.bind (Quietly.keeps (Pool.take_quiet _ _)) fun pool => ?_) run stq zq⟩
  intro b x t run stb zb
  obtain ⟨moved, v, hs, run⟩ := Front.build_bind run
  obtain ⟨_, _, hc, done⟩ := Front.build_bind run
  cases done
  obtain ⟨qq, rfl, size, al⟩ := shuffle_fresh hs stb
  rw [List.range_eq_range'] at hc
  exact (check_queries _ 0 rows.length queries (qq.state stb) (zb.quiet stb qq)
    ((Pool.apart_alone al).mono (by simp)) (by simp) size).run hc

end VerifierCircuit.Count
