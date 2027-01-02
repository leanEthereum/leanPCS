module

public import VerifierCircuit.Proof.BusLayoutRows
public import VerifierCircuit.Proof.FinishHeight

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Protocol.KeccakHash
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Parameters (keccakRC keccakRho keccakPi)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout BusBlock Table Placement busLayout stackOffsets busBlocks tables)

/-- Every input gets one placement and its log-size fits the stack. -/
theorem stackOffsets_dimensions (sizes : List Nat) :
    (stackOffsets sizes).1.length=sizes.length ∧ ∀ n ∈ sizes, n≤(stackOffsets sizes).2 := by
  let weight := fun i => 2^sizes.getD i 0
  let order := (List.range sizes.length).mergeSort fun i j =>
    decide (sizes.getD j 0 < sizes.getD i 0) || (decide (sizes.getD i 0 = sizes.getD j 0) && decide (i ≤ j))
  let step := fun (acc : List Nat × Nat) (i : Nat) => (acc.1.set i acc.2,acc.2+weight i)
  have fold (xs : List Nat) (a : List Nat × Nat) : (xs.foldl step a).1.length=a.1.length ∧
      (xs.foldl step a).2=a.2+(xs.map weight).sum := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨len,sum⟩ := ih (step a x)
      simpa only [List.foldl_cons,step,List.length_set,List.map_cons,List.sum_cons,
          Nat.add_assoc] using And.intro len sum
  obtain ⟨len,sum⟩ := fold order (List.replicate sizes.length 0,0)
  constructor
  · change (order.foldl step (List.replicate sizes.length 0,0)).1.length=_
    simpa using len
  intro n h
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
  have mem : i ∈ order := by simpa [order] using hi
  have member_le (xs : List Nat) (x : Nat) (mem : x∈xs) : x≤xs.sum := by
    induction xs with
    | nil => cases mem
    | cons y ys ih =>
      rcases List.mem_cons.mp mem with rfl | h
      · simp
      · exact (ih h).trans (Nat.le_add_left _ _)
  have le := member_le (order.map weight) (weight i) (List.mem_map.mpr ⟨i,mem,rfl⟩)
  change sizes[i]≤log2Ceil (order.foldl step _).2
  rw [sum,Nat.zero_add]
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  exact (show 2^sizes[i] ≤
      (order.map weight).sum by simpa [weight,List.getD,List.getElem?_eq_getElem hi] using le).trans ((log2Ceil_le _
      _).mp le_rfl)

/-- Each instruction table has a push at its own height, so the GKR bus point covers every table. -/
theorem busBlocks_depth (m n : Nat) (hs ns : List Nat) (hh : hs.length=tables.length) (hn : ns.length=tables.length) :
    ∀ k ∈ hs, k≤(busLayout [0,1,m,n] (busBlocks hs ns).1).depth := by
  intro k h
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
  let bs := (busBlocks hs ns).1
  apply (stackOffsets_dimensions ([0,1,m,n]++bs.map BusBlock.logRows)).2
  apply List.mem_append_right
  have it : i<tables.length := hh ▸ hi
  have ir : i<ns.length := hn ▸ it
  let t := tables[i]
  have nonempty : ∀ x ∈ tables, x.flushes.push.isEmpty=false := by decide
  have push := nonempty t (List.getElem_mem it)
  cases cells : t.flushes.push with
  | nil => simp [cells] at push
  | cons c cs =>
    let b : BusBlock := ⟨hs[i],ns[i],c,t.opcode⟩
    refine List.mem_map.mpr ⟨b,?_,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨(t,hs[i],ns[i]),?_,List.mem_map.mpr ⟨c,by simp [cells],rfl⟩⟩
    have ix : i<(tables.zip (hs.zip ns)).length := by simp [hh,hn,it]
    simpa [t] using List.getElem_mem (l := tables.zip (hs.zip ns)) ix

end VerifierCircuit.Proof
