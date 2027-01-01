module

public import VerifierCircuit.Proof.FinishFuse
import LeanPcs.Common.FieldLaws
import Std.Data.TreeMap.Lemmas
import Mathlib.Tactic.Tauto

/-! # Fusion keeps a word that a gate other than an addition reads

`fuse` merges a product into an addition gate (second operand one) that reads the whole output of the product as its
first or third operand, and only where each output word of the product has two uses. A word that also a gate with
another second operand reads has a third use. So fusion keeps each occurrence of such a word
(`fuse_operand_count`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

/-- The gates at index `i` and later are the gates of the circuit or removed. -/
private def Unvisited (c : Circuit) (gs : Gates) (i : Nat) : Prop :=
  ∀ m g, i ≤ m → gs[m]! = some g → c.gates[m]? = some g

private theorem fuseAt_cases (m : Products) (p : Array Bool) (u : Array Nat) (gs : Gates) (i : Nat) :
    fuseAt m p u gs i = gs ∨ ∃ j q other d, fuseAt m p u gs i = combine gs i j q other d := by
  unfold fuseAt; dsimp only
  split
  · cases candidate m p u gs gs[i]!.get!.a with
    | some x => exact .inr ⟨x.1, x.2, _, _, rfl⟩
    | none =>
      cases candidate m p u gs gs[i]!.get!.c with
      | some x => exact .inr ⟨x.1, x.2, _, _, rfl⟩
      | none => exact .inl rfl
  · exact .inl rfl

private theorem unvisited_step {c : Circuit} {gs : Gates} {i : Nat} (h : Unvisited c gs i) (m : Products)
    (p : Array Bool) (u : Array Nat) : Unvisited c (fuseAt m p u gs i) (i + 1) := by
  intro k g le get
  rcases fuseAt_cases m p u gs i with same | ⟨j, q, other, d, eq⟩
  · rw [same] at get; exact h k g (Nat.le_of_succ_le le) get
  · rw [eq] at get
    rcases combined_cases get with ⟨rfl, _⟩ | ⟨_, _, old⟩
    · exact absurd le (Nat.not_succ_le_self _)
    · exact h k g (Nat.le_of_succ_le le) old

private theorem refs_remove (gs : Gates) {i : Nat} {g : Gate} (h : gs[i]! = some g) (k : Word) :
    (refs (gs.set! i none)).count k + (gateSlots g).count k = (refs gs).count k := by
  have b := get_bound h
  have e := replace_count gs b none k
  rw [← get_optional _ b, h] at e
  simpa using e

private theorem seed_at (c : Circuit) {n : Nat} {g : Gate} (h : c.gates[n]? = some g) :
    (c.gates.map some)[n]! = some g := by
  obtain ⟨b, e⟩ := Array.getElem?_eq_some_iff.mp h
  simp [b, e]

private theorem seed_count (c : Circuit) (k : Word) :
    (refs (c.gates.map some)).count k = (c.gates.toList.flatMap gateSlots).count k := by
  simp [refs, List.flatMap_map]

/-- Two gates at different indices count apart. -/
private theorem count_two (c : Circuit) {i j : Nat} {gi gj : Gate} (ij : i ≠ j) (hi : c.gates[i]? = some gi)
    (hj : c.gates[j]? = some gj) (k : Word) :
    (gateSlots gi).count k + (gateSlots gj).count k ≤ (c.gates.toList.flatMap gateSlots).count k := by
  have at1 : ((c.gates.map some).set! i none)[j]! = some gj := by
    rw [get_update _ _ _ _ (get_bound (seed_at c hj)), ite_eq_right ij]; exact seed_at c hj
  have e₀ := refs_remove _ (seed_at c hi) k
  have e₁ := refs_remove _ at1 k
  have := seed_count c k
  omega

/-- Three gates at different indices count apart. -/
private theorem count_three (c : Circuit) {i j m : Nat} {gi gj gm : Gate} (ij : i ≠ j) (im : i ≠ m) (jm : j ≠ m)
    (hi : c.gates[i]? = some gi) (hj : c.gates[j]? = some gj) (hm : c.gates[m]? = some gm) (k : Word) :
    (gateSlots gi).count k + (gateSlots gj).count k + (gateSlots gm).count k ≤
      (c.gates.toList.flatMap gateSlots).count k := by
  have b₂ : m < ((c.gates.map some).set! i none).size := by simpa using get_bound (seed_at c hm)
  have at1 : ((c.gates.map some).set! i none)[j]! = some gj := by
    rw [get_update _ _ _ _ (get_bound (seed_at c hj)), ite_eq_right ij]; exact seed_at c hj
  have at2 : (((c.gates.map some).set! i none).set! j none)[m]! = some gm := by
    rw [get_update _ _ _ _ b₂, ite_eq_right jm, get_update _ _ _ _ (by simpa using b₂), ite_eq_right im]
    exact seed_at c hm
  have e₀ := refs_remove _ (seed_at c hi) k
  have e₁ := refs_remove _ at1 k
  have e₂ := refs_remove _ at2 k
  have := seed_count c k
  omega

private theorem operand_count_step {c : Circuit} {gs : Gates} (same : SameOutputs c gs) {p : Array Bool}
    (pin0 : p[0]! = true) (u : Array Nat) {i : Nat} (fresh : Unvisited c gs i) (k : Word) (z : k ≠ 0) (o : k ≠ 1)
    (apart : ∀ (i j : Nat) (gi gj : Gate), i ≠ j → c.gates[i]? = some gi → c.gates[j]? = some gj → gi.b = oneExt →
      (k ∈ gi.a.toList ∨ k ∈ gi.c.toList) → k ∈ gj.d.toList → u[k]! ≠ 2) :
    (refs (fuseAt (productMap c) p u gs i)).count k = (refs gs).count k := by
  have hit {g q : Gate} {j : Nat} {r other : Ext} (ig : gs[i]! = some g) (one : g.b = oneExt)
      (choice : (r = g.a ∧ other = g.c) ∨ (r = g.c ∧ other = g.a))
      (cand : candidate (productMap c) p u gs r = some (j,q)) :
      (refs (combine gs i j q other g.d)).count k = (refs gs).count k := by
    obtain ⟨key,_,_⟩ := (candidate_iff ..).mp cand
    obtain ⟨orig,entry,_,outOrig⟩ := product_origin key
    obtain ⟨jq,zero,output,owned⟩ := existing_product same cand
    by_cases self : i = j
    · subst j; rw [ig] at jq; cases jq
      have e : other = g.c := choice.elim And.right (fun h =>
          False.elim (nonzero_output pin0 owned (output.trans (h.1.trans zero))))
      subst other; rw [show combine gs i i g g.c g.d = gs from set_self _ _ ig]
    · have missing : k ∉ r.toList := by
        intro mem
        obtain ⟨n,hn,hk⟩ := List.mem_iff_getElem.mp (output ▸ mem : k ∈ q.d.toList)
        let lane : Fin 3 := ⟨n,by simpa using hn⟩
        have val : q.d[lane] = k := hk
        have test := List.all_eq_true.mp owned lane (by simp)
        dsimp only at test
        by_cases pin : p[k]! = true
        · simp [val,pin,z] at test
        · have two : u[k]! = 2 := by simpa [val,pin] using test
          refine apart i j g orig self (fresh i g (Nat.le_refl i) ig) entry one ?_ (outOrig ▸ mem) two
          rcases choice with ⟨rfl,_⟩ | ⟨rfl,_⟩
          · exact .inl mem
          · exact .inr mem
      have cnt := costs ig jq self (z := some ⟨q.a,q.b,other,g.d⟩) k
      have zeros : zeroExt.toList.count k = 0 := by simp [zeroExt,Ne.symm z]
      have ones : oneExt.toList.count k = 0 := by simp [oneExt,Ne.symm z,Ne.symm o]
      simp only [Option.elim_some,gateSlots,List.count_append,zero,one,output,zeros,ones,
          List.count_eq_zero_of_not_mem missing] at cnt
      rcases choice with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [List.count_eq_zero_of_not_mem
          missing] at cnt <;> exact (by unfold combine; omega)
  unfold fuseAt; dsimp only
  split
  next he =>
    cases src : gs[i]! with
    | none =>
      rw [src] at he
      exact False.elim ((by decide +kernel : (none : Option Gate).get!.b ≠ oneExt) (beq_iff_eq.mp he))
    | some g =>
      simp only [src,Option.get!_some,beq_iff_eq] at he
      simp only [Option.get!_some]
      cases ha : candidate (productMap c) p u gs g.a with
      | some x => obtain ⟨j,q⟩ := x; exact hit src he (.inl ⟨rfl,rfl⟩) ha
      | none =>
        cases hc : candidate (productMap c) p u gs g.c with
        | some x => obtain ⟨j,q⟩ := x; exact hit src he (.inr ⟨rfl,rfl⟩) hc
        | none => rfl
  next => rfl

private theorem uses_size (c : Circuit) (n : Nat) : (uses c n).size = n := by
  have h (xs : List Word) (u : Array Nat) : (xs.foldl (fun u i => u.modify i (· + 1)) u).size = u.size := by
    induction xs generalizing u with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp [uses, h]

/-- Fusion keeps each occurrence of a word other than 0 and 1 that a gate whose second operand is not one reads as an
operand. -/
theorem fuse_operand_count (c : Circuit) (p : Array Bool) (pin0 : p[0]! = true) (k : Word) (z : k ≠ 0)
    (o : k ≠ 1) {g : Gate} (hg : g ∈ c.gates) (read : k ∈ g.a.toList ∨ k ∈ g.b.toList ∨ k ∈ g.c.toList)
    (factor : g.b ≠ oneExt) :
    ((fuse c p).toList.flatMap gateSlots).count k = (c.gates.toList.flatMap gateSlots).count k := by
  have apart : ∀ (i j : Nat) (gi gj : Gate), i ≠ j → c.gates[i]? = some gi → c.gates[j]? = some gj → gi.b = oneExt →
      (k ∈ gi.a.toList ∨ k ∈ gi.c.toList) → k ∈ gj.d.toList → (uses c p.size)[k]! ≠ 2 := by
    intro i j gi gj ij hi hj one ri rj two
    obtain ⟨m,hm⟩ := Array.mem_iff_getElem?.mp hg
    have pos (x : Gate) (h : k ∈ gateSlots x) : 1 ≤ (gateSlots x).count k := List.count_pos_iff.mpr h
    have ci : 1 ≤ (gateSlots gi).count k := pos gi (by simp only [gateSlots, List.mem_append]; tauto)
    have cj : 1 ≤ (gateSlots gj).count k := pos gj (by simp only [gateSlots, List.mem_append]; tauto)
    have three : 3 ≤ (c.gates.toList.flatMap gateSlots).count k := by
      by_cases mi : m = i
      · subst mi; rw [hm] at hi; cases hi; exact absurd one factor
      by_cases mj : m = j
      · subst mj; rw [hm] at hj; cases hj
        have twice : 2 ≤ (gateSlots g).count k := by
          simp only [gateSlots, List.count_append]
          have := List.count_pos_iff.mpr rj
          rcases read with h | h | h <;> have := List.count_pos_iff.mpr h <;> omega
        have := count_two c ij hi hm k
        omega
      · have := count_three c ij (Ne.symm mi) (Ne.symm mj) hi hj hm k
        have := pos g (by simp only [gateSlots, List.mem_append]; tauto)
        omega
    have size : k < p.size := by
      by_contra out
      have : (uses c p.size)[k]! = 0 := by rw [getElem!_neg _ k (by rw [uses_size]; exact out)]; rfl
      omega
    have slots : (c.gates.toList.flatMap gateSlots).count k ≤ c.slots.count k := by
      change _ ≤ ((c.gates.toList.flatMap gateSlots) ++ _ ++ _ ++ _).count k
      simp only [List.count_append]; omega
    have := uses_eq_count c size
    omega
  let seed := c.gates.map some
  have init (i : Nat) (g : Gate) (x : seed[i]! = some g) : c.gates[i]? = some g := by
    have h := get_bound x
    have b : i < c.gates.size := by simpa [seed] using h
    simpa [seed,h,b] using x
  have same : SameOutputs c seed := ⟨by simp [seed],fun i g h => ⟨g,init i g h,rfl,id⟩⟩
  have all (n : Nat) : let gs := (List.range n).foldl (fuseAt (productMap c) p (uses c p.size)) seed
      SameOutputs c gs ∧ Unvisited c gs n ∧ (refs gs).count k = (refs seed).count k := by
    induction n with
    | zero => exact ⟨same, fun m g _ h => init m g h, rfl⟩
    | succ n ih =>
      obtain ⟨s, f, e⟩ := ih
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ⟨(step_ok s pin0 n).1, unvisited_step f _ _ _,
        (operand_count_step s pin0 _ f k z o apart).trans e⟩
  have out (gs : Gates) : (gs.filterMap id).toList.flatMap gateSlots = refs gs := by
    simp only [Array.toList_filterMap,refs]; induction gs.toList with
    | nil => rfl
    | cons o xs ih => cases o <;> simp_all
  rw [fuse_fold,out]
  exact (all c.gates.size).2.2.trans (seed_count c k)

end VerifierCircuit.Proof
