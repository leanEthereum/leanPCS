module

public import VerifierCircuit.Proof.ComposeStock
public import VerifierCircuit.Proof.FinishHeight

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.Verifier Spec.Verifier.Compile
open LeanPCS.Spec.LeanIsa (bytecodeWords LeanIsaProgram)

private structure Ret {α : Type} (f : VerifierProgram α) (P : α → Prop) : Prop where
  run {s t a} : stockRun f s = some (a,t) → P a

private theorem Ret.pure {α : Type} {v : α} {P : α → Prop} (ok : P v) : Ret (pure v) P :=
  ⟨fun he => by cases he; exact ok⟩

private theorem Ret.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β} {P : α → Prop} {Q : β → Prop}
    (h : Ret p P) (next : ∀ x, P x → Ret (f x) Q) : Ret (p >>= f) Q := by
  constructor; intro s t a run
  rw [stockRun_bind] at run
  obtain ⟨⟨v,b⟩,first,last⟩ := Option.bind_eq_some_iff.mp run
  exact (next v (h.run first)).run last

private theorem Ret.skip {α β : Type} (p : VerifierProgram α) {f : α → VerifierProgram β} {Q : β → Prop}
    (next : ∀ x, Ret (f x) Q) : Ret (p >>= f) Q :=
  Ret.bind (P := fun _ => True) ⟨fun _ => trivial⟩ (fun x _ => next x)

private theorem Ret.imp {α : Type} {p : VerifierProgram α} {P Q : α → Prop} (h : Ret p P)
    (next : ∀ x, P x → Q x) : Ret p Q := ⟨fun r => next _ (h.run r)⟩

private theorem sample_count (n : Nat) : Ret (VerifierProgram.sampleChallenges n) (fun xs => xs.length = n) := by
  induction n with
  | zero => exact .pure rfl
  | succ n ih =>
    apply Ret.skip; intro _
    apply ih.bind; intro xs h
    apply Ret.pure; simp [h]

private theorem sumcheck_count (target : E) (count : Nat) (ds : List (Option E)) :
    Ret (sumcheck target count ds) (fun a => a.1.length = ds.length) := by
  induction ds generalizing target with
  | nil => exact .pure rfl
  | cons d ds ih =>
    apply Ret.skip; intro msg
    apply Ret.skip; intro r
    apply (ih (polyEval msg r)).bind; rintro ⟨xs,v⟩ h
    exact .pure (congrArg Nat.succ h)

private theorem step_count (n : Nat) (s : GkrState) :
    Ret (gkrStep n s) (fun t => t.point.length = n + s.point.length) := by
  unfold gkrStep
  apply Ret.skip; intro r
  apply (sumcheck_count ..).bind; rintro ⟨xs,v⟩ h
  repeat' (apply Ret.skip (VerifierProgram.readScalars _); intro c)
  apply Ret.skip (VerifierProgram.require _); intro _
  apply (sample_count n).bind; intro ys eq
  apply Ret.pure; simpa only [List.length_append,eq,List.length_map] using congrArg (n + ·) h

private theorem layer_count (n : Nat) (s : GkrState) :
    Ret (gkrLayers n s) (fun t => t.point.length = n + s.point.length) := by
  match n with
  | 0 => apply Ret.pure; simp
  | 1 =>
    apply (step_count 1 s).bind; intro t ht
    exact Ret.pure ht
  | n+2 =>
    unfold gkrLayers
    split
    · apply (step_count 1 s).bind; intro t ht
      exact (layer_count (n+1) t).imp (fun a h => by omega)
    · apply (step_count 2 s).bind; intro t ht
      exact (layer_count n t).imp (fun a h => by omega)

private theorem tree_count (n : Nat) : Ret (verifyGkrGrandProducts n) (fun x => x.2.1.length = n) := by
  apply Ret.skip; intro a
  apply Ret.skip; intro b
  apply (layer_count n ⟨[a,a,b],[]⟩).bind; intro s h
  apply Ret.pure; simpa using h

private theorem slot_count (ws low : List E) :
    Ret (bytecodeShare ws low) (fun x => x.2.1.length = low.length + busBits) := by
  apply Ret.skip; intro a
  apply (sumcheck_count ..).bind; rintro ⟨xs,v⟩ h
  apply Ret.skip; intro value
  apply Ret.skip; intro _
  apply Ret.pure; simpa using congrArg (low.length + ·) h

private theorem depth_ge (m n : Nat) (push : List BusBlock) : n ≤ (busLayout [0,m,n] push).depth := by
  let sizes := [0,m,n] ++ push.map (·.logRows)
  let weight := fun i => 2 ^ sizes.getD i 0
  let step := fun (acc : List Nat × Nat) (i : Nat) => (acc.1.set i acc.2, acc.2 + weight i)
  let order := (List.range sizes.length).mergeSort fun i j =>
    decide (sizes.getD j 0 < sizes.getD i 0) || (decide (sizes.getD i 0 = sizes.getD j 0) && decide (i ≤ j))
  have sum (xs : List Nat) (a : List Nat × Nat) : (xs.foldl step a).2 = a.2 + (xs.map weight).sum := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih => simp [ih,step,Nat.add_assoc]
  have mem : 2 ∈ order := by simp [order,sizes]
  have term : 2^n ∈ order.map weight := List.mem_map.mpr ⟨2,mem,rfl⟩
  have member_le (xs : List Nat) (a : Nat) (mem : a ∈ xs) : a ≤ xs.sum := by
    induction xs with
    | nil => cases mem
    | cons x xs ih =>
        rcases List.mem_cons.mp mem with rfl | hm <;> simp only [List.sum_cons]; omega; have := ih hm; omega
  have bound := member_le _ _ term
  change n ≤ log2Ceil (order.foldl step _).2
  rw [sum,Nat.zero_add]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact bound.trans ((log2Ceil_le _ _).mp le_rfl)

private theorem bus_point (l : Layout) : Ret (verifyBusBalance l)
    (fun b => b.bytecodePoint.length = l.logBytecode + busBits) := by
  unfold verifyBusBalance
  apply Ret.skip; intro weights
  apply Ret.skip; intro beta
  apply (tree_count _).bind; rintro ⟨count,pt,trees⟩ h
  apply Ret.skip; intro _
  apply Ret.skip; intro mem
  apply Ret.skip; intro mf
  apply Ret.skip; intro bf
  apply (slot_count weights (pt.take l.logBytecode)).bind; rintro ⟨share,point,val⟩ hp
  apply Ret.pure
  change point.length = _ at hp ⊢
  change pt.length = _ at h
  simpa only [List.length_take,h,Nat.min_eq_left (depth_ge ..)] using hp

private theorem code_length (p : LeanIsaProgram) : (bytecodeWords p).length = 2 ^ (p.logSize + busBits) := by
  simp [bytecodeWords,List.length_flatMap,busBits,pow_add]; omega

private theorem strict_pow (n : Nat) : log2Strict (2^n) = some n := by
  have mask : 2^n &&& (2^n - 1) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow]
    simp only [Nat.zero_testBit,Bool.and_eq_false_iff,decide_eq_false_iff_not]
    by_cases h : n = i <;> simp [h]
  simp [log2Strict,bitLength,Nat.two_pow_pos,mask]

private theorem layout_code (p : LeanIsaProgram) (m : Nat) (rows : List Nat) :
    Ret (liftOption (buildLayout (bytecodeWords p) m rows))
    (fun l => l.bytecode = bytecodeWords p ∧ l.logBytecode = p.logSize) := by
  simp only [buildLayout,code_length,strict_pow,Nat.add_sub_cancel]
  split
  · exact .pure ⟨rfl,rfl⟩
  · constructor; intro _ _ _ run; contradiction

private theorem announced_code (p : LeanIsaProgram) :
    Ret (readAnnouncedSizes (bytecodeWords p))
    (fun (l,_) => l.bytecode = bytecodeWords p ∧ l.logBytecode = p.logSize) := by
  apply Ret.skip; intro vals
  apply Ret.skip; intro _
  apply Ret.skip; intro _
  apply (layout_code p ..).bind; intro l h
  apply Ret.skip; intro _
  exact .pure h

/-- Stock front execution recovers the program's bytecode and a point of exactly its dimension. -/
theorem stockFront_bytecode (p : LeanIsaProgram) (input : Digest256) {s t : VerifierProgramState} {b : StockBoundary}
    (front : stockRun (stockFront (bytecodeWords p) input) s = some (b,t)) :
    b.code = bytecodeWords p ∧ 2^b.claim.bytecodePoint.length = (bytecodeWords p).length := by
  suffices h : Ret (stockFront (bytecodeWords p) input)
      (fun r => r.code = bytecodeWords p ∧ 2^r.claim.bytecodePoint.length = (bytecodeWords p).length) from h.run front
  unfold stockFront
  apply (announced_code p).bind; rintro ⟨l,rate⟩ ⟨same,dim⟩
  apply Ret.skip; intro _
  apply Ret.skip; intro ood
  apply (bus_point l).bind; intro bus hb
  apply Ret.skip; intro ev
  apply Ret.skip; intro pub
  apply Ret.skip; rintro ⟨o,vals⟩
  apply Ret.skip; rintro ⟨target,weight⟩
  apply Ret.skip; rintro ⟨target,basis⟩
  apply Ret.pure
  exact ⟨same,by simp only [hb,dim,code_length]⟩

end VerifierCircuit.Proof
