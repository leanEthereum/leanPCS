module

public import VerifierCircuit.Proof.WalkChecks
public import Spec.VerifierCircuit.Transport

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The exact front bytes consumed by a sequence of stock scalar reads. -/
inductive ScalarPrefix : List E → Bytes → Bytes → Prop where
  | nil (b : Bytes) : ScalarPrefix [] b b
  | cons {x xs b mid stop} (first : takeScalar b = some (x,mid)) (rest : ScalarPrefix xs mid stop) :
      ScalarPrefix (x :: xs) b stop

private theorem interpretation_bind {α β : Type} (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)
    (p : VerifierProgram α) (k : α → VerifierProgram β)
    (s : VerifierProgramState) : LeanVM.Protocol.Compile.run π (p >>= k) s =
      (LeanVM.Protocol.Compile.run π p s).bind (fun (a,u) => LeanVM.Protocol.Compile.run π (k a) u) := by
  change LeanVM.Protocol.Compile.run π (p.bind k) s = _
  induction p generalizing s with
  | ret => rfl
  | fail => rfl
  | read f ih =>
    simp only [VerifierProgram.bind, run]
    split <;> first | exact ih _ _ | rfl
  | sample f ih => exact ih _ _
  | grind n p ih =>
    simp only [VerifierProgram.bind, run]
    split
    · simp only [bind]
      split <;> first | exact ih _ | rfl
    · rfl
  | commit h w p ih =>
    simp only [VerifierProgram.bind, run]
    split <;> first | exact ih _ | rfl
  | query i ps f ih =>
    simp only [VerifierProgram.bind, run]
    split
    · simp only [bind]
      split <;> first | exact ih _ _ | rfl
    · rfl

private theorem parsed_prefix (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState) {n : Nat}
    {s t : VerifierProgramState} {xs : List E}
    (run : LeanVM.Protocol.Compile.run π (VerifierProgram.readScalars n) s = some (xs,t)) :
    xs.length = n ∧ ScalarPrefix xs s.proof t.proof := by
  induction n generalizing s t xs with
  | zero =>
    change some ([],s) = some (xs,t) at run; cases run
    exact ⟨rfl,.nil _⟩
  | succ n ih =>
    rw [VerifierProgram.readScalars,interpretation_bind] at run
    cases step : LeanVM.Protocol.Compile.run π VerifierProgram.readScalar s with
    | none => simp [step] at run
    | some pair =>
      obtain ⟨x,mid⟩ := pair
      rw [step] at run
      change LeanVM.Protocol.Compile.run π (_ >>= _) mid = _ at run
      rw [interpretation_bind] at run
      cases tail : LeanVM.Protocol.Compile.run π (VerifierProgram.readScalars n) mid with
      | none => simp [tail] at run
      | some pair =>
        obtain ⟨ys,z⟩ := pair
        rw [tail] at run
        change some (x::ys,z) = some (xs,t) at run; cases run
        obtain ⟨len,seq⟩ := ih tail
        refine ⟨by simp [len],.cons (mid := mid.proof) ?_ seq⟩
        unfold VerifierProgram.readScalar LeanVM.Protocol.Compile.run at step
        split at step
        · rename_i a rest read _
          change some (a,_) = some (x,mid) at step
          cases step; exact read
        · contradiction

theorem stock_scalar_prefix {n : Nat} {s t : VerifierProgramState} {xs : List E}
    (run : stockRun (VerifierProgram.readScalars n) s = some (xs,t)) :
    xs.length = n ∧ ScalarPrefix xs s.proof t.proof := parsed_prefix _ run

/-- A size parser may use a different sponge interpreter and reads the same scalar representation. -/
theorem scalar_prefix_then {α : Type} (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState) (n : Nat)
    (k : List E → VerifierProgram α) (s : VerifierProgramState) {a t}
    (success : LeanVM.Protocol.Compile.run π (VerifierProgram.readScalars n >>= k) s = some (a,t)) :
    ∃ xs mid, xs.length = n ∧ ScalarPrefix xs s.proof mid.proof ∧ LeanVM.Protocol.Compile.run π (k xs) mid = some
    (a,t) := by
  rw [interpretation_bind,Option.bind_eq_some_iff] at success
  obtain ⟨⟨xs,mid⟩,read,endRun⟩ := success
  obtain ⟨sz,raw⟩ := parsed_prefix π read
  exact ⟨xs,mid,sz,raw,endRun⟩

private theorem scalar_step {s : Builder} (hs : Allocated s) {tr : Transcript} (ht : Ready tr s)
    {x : E} {rest : Bytes} (read : takeScalar tr.cursor.proof = some (x,rest)) :
    Stage s tr Transcript.nextScalar (fun v b => ValBound v b ∧ ∀ w, Agrees w b → eval w v = x) ∧
    ∀ v u b, ((Transcript.nextScalar.run tr).run s) = some ((v,u),b) → u.cursor = ⟨rest,tr.cursor.exhausted⟩ := by
  have whole : Replay s (Transcript.nextScalar.run tr) (fun (v,u) b =>
      Ready u b ∧ ValBound v b ∧ (∀ w, Agrees w b → eval w v = x) ∧ u.cursor = ⟨rest,tr.cursor.exhausted⟩) := by
    unfold Transcript.nextScalar
    rw [StateT.run_bind]
    apply (next_replay hs tr).bind
    rintro ⟨v,u⟩ b ab e ⟨hv,hp,fromBytes⟩
    obtain ⟨cursor,value⟩ := fromBytes x rest read
    simp only [Transcript.observe,StateT.run_bind,StateT.run_get,StateT.run_monadLift,StateT.run_set,
      StateT.run_pure,pure_bind,bind_assoc]
    apply (absorb_replay ab (by rw [hp]; exact ht.1.lift e) hv 1 (by rw [hp]; exact ht.2)).bind
    intro p q aq eq h
    exact Replay.pure aq ⟨h,hv.lift eq,fun w hw => value w (eq.agrees hw),cursor⟩
  obtain ⟨⟨v,u⟩,b,run,ab,e,r,hv,eq,cursor⟩ := whole
  refine ⟨⟨(v,u),b,run,ab,e,r,hv,eq⟩,?_⟩
  intro v' u' b' r'
  rw [run] at r'; cases r'; exact cursor

/-- Every consumed stock scalar is assigned to its recorded value and advances the actual cursor. -/
theorem scalar_prefix_replay {s : Builder} (hs : Allocated s) {tr : Transcript} (ht : Ready tr s)
    {xs : List E} {stop : Bytes} (read : ScalarPrefix xs tr.cursor.proof stop) :
    Replay s ((Transcript.nextScalars xs.length).run tr) (fun (vs,u) b =>
      Ready u b ∧ ListBound vs b ∧ u.cursor = ⟨stop,tr.cursor.exhausted⟩ ∧
        ∀ w, Agrees w b → vs.map (eval w) = xs) := by
  generalize startEq : tr.cursor.proof = start at read
  induction read generalizing tr s with
  | nil =>
    exact Replay.pure hs ⟨ht,by simp [ListBound],by cases tr with | mk c sponge front => cases c; simp_all,
        fun _ _ => rfl⟩
  | @cons x xs bytes mid stop first rest ih =>
    have first' := startEq ▸ first
    obtain ⟨a,position⟩ := scalar_step hs ht first'
    obtain ⟨⟨v,u⟩,b,run,ab,g,ru,hv,value⟩ := a
    have cu := position _ _ _ run
    obtain ⟨⟨vs,z⟩,t,tail,at',g',rz,bvs,cz,vals⟩ := ih ab ru (congrArg Cursor.proof cu)
    refine ⟨(v::vs,z),t,?_,at',g.trans g',rz,?_,?_,?_⟩
    · change (((List.range xs.length).mapM (fun _ => Transcript.nextScalar) : Walk _).run u).run b = _ at tail
      simp [Transcript.nextScalars,List.range_succ_eq_map,List.mapM_cons,List.mapM_map,Function.comp_def,run,tail]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hv.lift g'
      · exact bvs _ ha
    · rw [cz,cu]
    · intro w hw; exact List.cons_eq_cons.mpr ⟨value w (g'.agrees hw),vals w hw⟩

end VerifierCircuit.Proof
