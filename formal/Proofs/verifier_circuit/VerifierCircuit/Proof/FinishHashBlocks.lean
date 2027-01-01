module

public import VerifierCircuit.Proof.FinishMerkleDependencies
import Batteries.Control.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof.MerkleBlock

open Spec.VerifierCircuit

attribute [local instance] growthInvariant

def grab (xs : List Word) (start : Nat) : Ext := Vector.ofFn fun j => xs.getD (start+j.val) 0

def write (start : Nat) (sum : Ext) (xs : List Nat) (lanes : Lanes) : Lanes :=
  xs.foldl (fun a j => a.set! (start+j) sum[j]!) lanes

def mix (input : Vector Word 17) (lanes : Lanes) (group : Nat) : Build Lanes := do
  let start := 3*group
  if !((input.toList.drop start).take 3).any (· != 0) then return lanes
  let out ← (← (Val.fromLimbs (grab (lanes.toList.take 17) start)).add (.fromLimbs (grab input.toList start))).limbs
  return write start out (List.range (min 3 (17-start))) lanes

private theorem write_other (start : Nat) (sum : Ext) (xs : List Nat) (lanes : Lanes) (k : Fin 25)
    (miss : ∀ j ∈ xs, start+j ≠ k.val) : (write start sum xs lanes)[k] = lanes[k] := by
  induction xs generalizing lanes with
  | nil => rfl
  | cons j js ih =>
    change (write start sum js (lanes.set! (start+j) sum[j]!))[k] = _
    rw [ih _ (fun a ha => miss a (List.mem_cons_of_mem j ha))]
    exact Vector.getElem_set!_ne k.isLt (miss j (by simp))

private theorem first_written (start : Nat) (hs : start < 17) (sum : Ext) (lanes : Lanes) :
    (write start sum (List.range (min 3 (17-start))) lanes)[start]'(by omega) = sum[0] := by
  have len : min 3 (17-start) = (min 3 (17-start) - 1)+1 := by omega
  rw [len,List.range_eq_range',List.range'_succ]
  change (write start sum (List.range' 1 (min 3 (17-start)-1)) (lanes.set! (start+0) sum[0]!))[start] = _
  apply Eq.trans (write_other _ _ _ _ (⟨start,by omega⟩ : Fin 25) ?_)
  · simp
  · intro j hj
    obtain ⟨k,_,rfl⟩ := List.mem_range'.mp hj
    change start + (1+1*k) ≠ start
    omega

theorem mix_growth (input : Vector Word 17) (lanes : Lanes) (g : Nat) : KeepsPorts (mix input lanes g) := by
  simp only [mix]; split
  · exact KeepsPorts.pure _
  · exact (KeepsPorts.add _ _).bind fun v => (limbs_ports v).bind fun _ => KeepsPorts.pure _

private theorem mix_unchanged {input lanes g s t v} (run : (mix input lanes g).run s = some (v,t))
    (k : Fin 25) (outside : k.val < 3*g ∨ 3*g+3 ≤ k.val) : v[k] = lanes[k] := by
  simp only [mix] at run; split at run
  · cases run; rfl
  · simp only [StateT.run_bind] at run
    obtain ⟨⟨a,b⟩,_,tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨out,q⟩,_,done⟩ := Option.bind_eq_some_iff.mp tail
    cases done
    exact write_other _ _ _ _ k (by intro j hj; have := List.mem_range.mp hj; omega)

private theorem skip_groups {input : Vector Word 17} (xs : List Nat) {lanes out : Lanes} {s t : Builder}
    (run : (xs.foldlM (mix input) lanes).run s = some (out,t))
    (k : Fin 25) (outside : ∀ g ∈ xs, k.val < 3*g ∨ 3*g+3 ≤ k.val) : out[k] = lanes[k] := by
  induction xs generalizing s lanes with
  | nil => cases run; rfl
  | cons g gs ih =>
    rw [List.foldlM_cons] at run
    change ((mix input lanes g).run s).bind _ = _ at run
    obtain ⟨⟨next,q⟩,apply,tail⟩ := Option.bind_eq_some_iff.mp run
    exact (ih tail (fun a ha => outside a (List.mem_cons_of_mem _ ha))).trans
      (mix_unchanged apply k (outside g (by simp)))

private theorem groups_split {g : Nat} (hg : g < 6) :
    List.range 6 = List.range g ++ g :: List.range' (g+1) (6-(g+1)) := by
  have eq := List.range'_append_1 (s := 0) (m := g) (n := 6-(g+1)+1)
  rw [show g+(6-(g+1)+1) = 6 by omega,List.range'_succ] at eq
  simpa [List.range_eq_range'] using eq.symm

private theorem zero_dep {s : Builder} (hs : ForestReady s) : RawDependency s 0 :=
  .covered (.inr ⟨0,hs.zero⟩)

/-- All seventeen absorption inputs reach the final permutation through the actual six mixing groups. -/
theorem mix_block_reaches {input : Vector Word 17} {lanes out : Lanes} {s t final : Builder}
    (run : ((List.range 6).foldlM (mix input) lanes).run s = some (out,t))
    (later : RecordingGrowth t final) (forest : ForestReady final)
    (prior : ∀ w ∈ lanes.toList, RawDependency final w) (next : ∀ w ∈ out.toList, RawDependency final w) :
    ∀ w ∈ input.toList, RawDependency final w := by
  intro w member
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp member
  have hk' : k < 17 := by simpa using hk
  let g := k/3
  let start := 3*g
  have hg : g < 6 := by dsimp [g]; omega
  have hs : start < 17 := by dsimp [start,g]; omega
  have off : start+k%3 = k := by dsimp [start,g]; omega
  rw [groups_split hg,List.foldlM_append] at run
  simp only [List.foldlM_cons,StateT.run_bind] at run
  obtain ⟨⟨before,b⟩,earlier,tail⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨middle,q⟩,one,suffix⟩ := Option.bind_eq_some_iff.mp tail
  have rest : RecordingGrowth q t := (show KeepsPorts _ from
    keepPorts_fold (m := Build) (f := mix input) _ _ (fun a j => mix_growth input a j)).eq suffix
  let slot : Fin 25 := ⟨start,by omega⟩
  have written : out[slot] = middle[slot] := skip_groups _ suffix slot (by
    intro j hj; obtain ⟨n,_,rfl⟩ := List.mem_range'.mp hj
    left; change 3*g < 3*((g+1) + 1*n); omega)
  have reached : RawDependency final middle[slot] := written ▸ next out[slot] (by simp)
  have left (w) (hw : w ∈ (grab (before.toList.take 17) start).toList) : RawDependency final w := by
    obtain ⟨j,bj,word⟩ := List.mem_iff_getElem.mp hw
    have bj' : j < 3 := by simpa using bj
    rw [← word]
    simp only [grab,Vector.getElem_toList,Vector.getElem_ofFn]
    by_cases fits : start+j < 17
    · have idx : start+j < 25 := by omega
      have eq := skip_groups _ earlier (⟨start+j,idx⟩ : Fin 25) (by
        intro a ha; right; have := List.mem_range.mp ha; change 3*a+3 ≤ 3*g+j; omega)
      have lim : start+j < (before.toList.take 17).length := by simpa using fits
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lim,Option.getD_some,List.getElem_take,
          Vector.getElem_toList]
      exact eq ▸ prior lanes[start+j] (by simp)
    · simpa [List.getD_eq_getElem?_getD,fits] using zero_dep forest
  have inSlice : input[k] ∈ (input.toList.drop start).take 3 := by
    have pos : k%3 < ((input.toList.drop start).take 3).length := by simp; omega
    apply List.mem_iff_getElem.mpr ⟨k%3,pos,?_⟩
    simp [off]
  simp only [mix] at one
  split at one
  next inactive =>
    have all : ∀ x ∈ (input.toList.drop start).take 3, x = 0 := by
      simpa [start,List.any_eq_false] using inactive
    rw [show input.toList[k] = 0 from all _ inSlice]
    exact zero_dep forest
  next active =>
    simp only [StateT.run_bind] at one
    obtain ⟨⟨v,d⟩,add,tail⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨⟨sum,e⟩,limbs,done⟩ := Option.bind_eq_some_iff.mp tail
    cases done
    have combined : ((do (← (Val.fromLimbs (grab (before.toList.take 17) start)).add
        (.fromLimbs (grab input.toList start))).limbs : Build Ext).run b) = some (sum,e) := by
      exact Option.bind_eq_some_iff.mpr ⟨_,add,limbs⟩
    have root : RawDependency final sum[0] := first_written start hs sum before ▸ reached
    apply merkle_mix_operands combined (growthInvariant.trans rest later) left root
    let j : Fin 3 := ⟨k%3,by omega⟩
    have eq : (grab input.toList start)[j] = input[k] := by
      simp [grab,j,off,List.getD_eq_getElem?_getD,hk']
    exact eq ▸ (show (grab input.toList start)[j] ∈ (grab input.toList start).toList by simp)

end VerifierCircuit.Proof.MerkleBlock
