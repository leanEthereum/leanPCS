module

public import VerifierCircuit.Count.ZeroPinsKeeps
import Batteries.Control.Lemmas

/-! # The class of word 0 in a Merkle opening

The leaf allocates free words for the longest row. Its hash plan and the selected hash leave the pins alone.
The repeat checks have cancelling offsets, and the shuffle supplies three plain words for each query check.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit Proof Proof.Pins Proof.Pins.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem leaf_keeps (path : LeanVM.Protocol.Compile.Opening) (rowWords : OneHot) :
    Keeps (Universal.Merkle.leaf path rowWords) :=
  Quietly.keeps (Quietly.list _ fun _ => Word.free_quiet _)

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
  refine WalkKeeps.bind (WalkQuietly.keeps (entries_quiet _ _ _ _)) fun ⟨entries,p⟩ => WalkKeeps.lift ?_
  unfold Universal.Merkle.opening
  refine Keeps.bind (Quietly.keeps (Quietly.guard _)) fun _ =>
    Keeps.bind (Quietly.keeps (Quietly.option _)) fun levels =>
    Keeps.bind (Quietly.keeps (OneHot.select_quiet _ _)) fun sel =>
    Keeps.bind (Quietly.keeps (Val.mul_quiet _ _)) fun leafLevel => ?_
  intro s x t run st z
  obtain ⟨repeats, u, hb, run⟩ := Front.build_bind run
  obtain ⟨rb, bits⟩ := booleans_reach (old := []) hb st
  refine Ends.run (P := fun _ t => PinState t ∧ ZeroPins t) ?_ run
  have plan : Quietly (Universal.Merkle.prepare rowWords) := by
    unfold Universal.Merkle.prepare Universal.Merkle.buildPlan Universal.Merkle.planBlock OneHot.mask
    repeat quiet_step
  refine Ends.bind (Ends.quiet plan rb.state.size fun _ _ h => h) fun hashPlan _ qplan => ?_
  have hash (row : List Word) : Quietly (Universal.Merkle.hashPrefix hashPlan row) := by
    cases hashPlan with
    | none => exact Merkle.hash_quiet row
    | some p =>
      unfold Universal.Merkle.hashPrefix Universal.Merkle.hashSelected Universal.Merkle.round
        Universal.Merkle.inputAt Universal.Merkle.fixEnd laneGate
        Spec.VerifierCircuit.Merkle.digest Spec.VerifierCircuit.Merkle.absorbBlock Spec.VerifierCircuit.Merkle.mix
      repeat quiet_step
  refine Ends.bind (Ends.foldlM _ _ _ (fun b q => b.2.1.1.offset = 0 ∧ PinState q ∧ ZeroPins q)
    ⟨rfl, qplan.state rb.state, (booleans_zero hb st z).quiet rb.state qplan⟩ ?step)
      fun ⟨p,_,rows,cells⟩ q ⟨_,stq,zq⟩ => ?_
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
      exact Quietly.keeps (Quietly.bind (hfold _) fun _ => Quietly.bind (mux_quiet _ _ _) fun _ =>
        Quietly.bind (hash _) fun _ => by repeat quiet_step)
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
