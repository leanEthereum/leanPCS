module

public import VerifierCircuit.Proof.FinishLive
import Common.FieldLaws
import Std.Data.TreeMap.Lemmas
import Mathlib.Tactic.Tauto

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

abbrev Products := Std.TreeMap (Array Word) Nat
abbrev Gates := Array (Option Gate)
def insertProduct (m : Products) (x : Gate × Nat) :=
  if x.1.c == zeroExt then m.insert x.1.d.toArray x.2 else m

def productMap (c : Circuit) : Products := c.gates.toList.zipIdx.foldl insertProduct {}

def candidate (m : Products) (p : Array Bool) (u : Array Nat) (gs : Gates) (d : Ext) : Option (Nat × Gate) := do
  let j ← m[d.toArray]?
  let g ← gs[j]!
  guard (ownsOutput g p u 1)
  return (j,g)

def combine (gs : Gates) (i j : Nat) (q : Gate) (c d : Ext) : Gates :=
  (gs.set! j none).set! i (some ⟨q.a,q.b,c,d⟩)

def fuseAt (m : Products) (p : Array Bool) (u : Array Nat) (gs : Gates) (i : Nat) : Gates :=
  let g := gs[i]!.get!
  if g.b == oneExt then
    match candidate m p u gs g.a with
    | some (j,q) => combine gs i j q g.c g.d
    | none => match candidate m p u gs g.c with
      | some (j,q) => combine gs i j q g.a g.d
      | none => gs
  else gs

private theorem product_loop (c : Circuit) :
    (forIn (m := Id) c.gates.toList.zipIdx ({} : Products) (fun (g,i) m =>
      if g.c == zeroExt then pure (.yield (m.insert g.d.toArray i)) else pure (.yield m))) = productMap c := by
  refine Eq.trans ?_ (List.forIn_pure_yield_eq_foldl (m := Id) (fun e m => insertProduct m e) _)
  congr 1
  funext ⟨g,i⟩ m
  dsimp [insertProduct]
  split <;> rfl

theorem fuse_fold (c : Circuit) (p : Array Bool) :
    fuse c p = ((List.range c.gates.size).foldl (fuseAt (productMap c) p (uses c p.size))
      (c.gates.map some)).filterMap id := by
  unfold fuse
  simp only [product_loop,Id.run,Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_one_sub_one,Nat.div_one, ← List.range_eq_range',Array.size_map]
  change (forIn (m := Id) (List.range c.gates.size) (c.gates.map some) _ : Gates).filterMap id = _
  apply congrArg (Array.filterMap id)
  refine Eq.trans ?_ (List.forIn_pure_yield_eq_foldl (m := Id)
      (fun i gs => fuseAt (productMap c) p (uses c p.size) gs i) _)
  congr 1
  funext i gs
  simp only [fuseAt]
  split
  · simp only [List.forIn_cons,List.forIn_nil]
    cases ha : (productMap c)[gs[i]!.get!.a.toArray]?
    case' some j =>
      cases hq : gs[j]!
      case' some q =>
        by_cases ho : ownsOutput q p (uses c p.size) 1
        · simp [candidate,ha,hq,ho,combine]
        case' neg => simp [candidate,ha,hq,ho]
      case' none => simp [candidate,ha,hq]
    all_goals
      cases hc : (productMap c)[gs[i]!.get!.c.toArray]? with
      | none => simp [candidate,ha,hc]
      | some j =>
        cases hq : gs[j]! with
        | none => simp_all [candidate]
        | some q =>
          by_cases ho : ownsOutput q p (uses c p.size) 1 <;> simp_all [candidate,combine]
  · rfl


private theorem map_origin (xs : List (Gate × Nat)) (m : Products) (d : Array Word) (j : Nat)
    (he : (xs.foldl insertProduct m)[d]? = some j) :
    m[d]? = some j ∨ ∃ g, (g,j) ∈ xs ∧ g.c = zeroExt ∧ g.d.toArray = d := by
  induction xs generalizing m with
  | nil => exact .inl he
  | cons x xs ih =>
    obtain ⟨g,i⟩ := x
    rcases ih _ he with hm | ⟨q,hq,hc,hd⟩
    · by_cases hc : g.c = zeroExt
      · simp only [insertProduct,hc,beq_self_eq_true,ite_true] at hm
        by_cases hd : g.d.toArray = d
        · subst d
          simp at hm
          exact .inr ⟨g,by simp [hm],hc,rfl⟩
        · exact .inl (by simpa [Std.TreeMap.getElem?_insert, hd] using hm)
      · exact .inl (by simpa [insertProduct,hc] using hm)
    · exact .inr ⟨q,List.mem_cons_of_mem _ hq,hc,hd⟩

theorem product_origin {c : Circuit} {d : Ext} {j : Nat} (he : (productMap c)[d.toArray]? = some j) :
    ∃ g, c.gates[j]? = some g ∧ g.c = zeroExt ∧ g.d = d := by
  rcases map_origin _ _ _ _ he with hm | ⟨g,hg,hc,hd⟩
  · simp at hm
  · refine ⟨g,?_,hc,Vector.toArray_inj.mp hd⟩
    simpa using List.mem_zipIdx_iff_getElem?.mp hg

theorem candidate_iff (m : Products) (p : Array Bool) (u : Array Nat) (gs : Gates) (d : Ext) (j : Nat)
    (q : Gate) :
    candidate m p u gs d = some (j,q) ↔ m[d.toArray]? = some j ∧ gs[j]! = some q ∧ ownsOutput q p u 1 := by
  simp [candidate,Option.bind_eq_some_iff,guard]

structure SameOutputs (c : Circuit) (gs : Gates) : Prop where
  size : gs.size = c.gates.size
  cell : ∀ (i : Nat) (q : Gate), gs[i]! = some q → ∃ g : Gate, c.gates[i]? = some g ∧ q.d = g.d ∧ (g.c = zeroExt →
      q.c = zeroExt)

theorem existing_product {c : Circuit} {gs : Gates} (same : SameOutputs c gs) {p : Array Bool} {u : Array Nat}
    {read : Ext} {j : Nat} {q : Gate} (cand : candidate (productMap c) p u gs read = some (j,q)) :
    gs[j]! = some q ∧ q.c = zeroExt ∧ q.d = read ∧ ownsOutput q p u 1 := by
  obtain ⟨key,entry,owned⟩ := (candidate_iff ..).mp cand
  obtain ⟨g,hg,hc,hd⟩ := product_origin key
  obtain ⟨g',hg',d',c'⟩ := same.cell _ _ entry
  rw [hg] at hg'
  cases hg'
  exact ⟨entry,c' hc,d'.trans hd,owned⟩

theorem nonzero_output {p : Array Bool} {u : Array Nat} {q : Gate}
    (hp : p[0]! = true) (own : ownsOutput q p u 1) : q.d ≠ zeroExt := by
  intro eq
  have h := List.all_eq_true.mp own (0 : Fin 3) (by simp)
  simp [eq,zeroExt,hp] at h

/-- Evaluating either order of the addition after matching the product's output. -/
theorem fused_gate_holds (q : Gate) (other dest : Ext) (w : Word → UInt64)
    (hz : readExt w zeroExt = 0) (ho : readExt w oneExt = 1) (hc : q.c = zeroExt)
    (mul : q.Holds w) (add : (Gate.mk q.d oneExt other dest).Holds w ∨ (Gate.mk other oneExt q.d dest).Holds w) :
    (Gate.mk q.a q.b other dest).Holds w := by
  unfold Gate.Holds at *
  rw [hc,hz,add_zero] at mul
  rcases add with h | h <;> simpa [ho,mul,add_comm] using h


def AllHold (gs : Gates) (w : Word → UInt64) : Prop :=
  ∀ (i : Nat) (g : Gate), gs[i]! = some g → g.Holds w

theorem get_bound {gs : Gates} {i : Nat} {g : Gate} (h : gs[i]! = some g) : i < gs.size := by
  by_contra hn
  simp [getElem!_neg,hn] at h

theorem get_update (gs : Gates) (i k : Nat) (v : Option Gate) (hk : k < gs.size) :
    (gs.set! i v)[k]! = if i = k then v else gs[k]! := by
  have b : k < (gs.set! i v).size := by simpa using hk
  simp only [getElem!_pos, hk, b]
  exact Array.getElem_setIfInBounds (a := v) (i := i) hk

theorem combined_cases {gs : Gates} {i j k : Nat} {q : Gate} {other d : Ext} {g : Gate}
    (h : (combine gs i j q other d)[k]! = some g) :
    (k = i ∧ g = ⟨q.a,q.b,other,d⟩) ∨ (k ≠ i ∧ k ≠ j ∧ gs[k]! = some g) := by
  have hk := get_bound h
  simp only [combine,Array.size_set!] at hk
  rw [combine,get_update _ _ _ _ (by simpa using hk), get_update _ _ _ _ hk] at h
  split at h
  next eq => exact .inl ⟨eq.symm,(Option.some.inj h).symm⟩
  next ne =>
    split at h
    next => contradiction
    next ne' => exact .inr ⟨Ne.symm ne,Ne.symm ne',h⟩

private theorem combine_ok {c : Circuit} {gs : Gates} (same : SameOutputs c gs)
    {p : Array Bool} {u : Array Nat} (pin : p[0]! = true)
    {i j : Nat} {g q : Gate} {read other : Ext} (src : gs[i]! = some g) (one : g.b = oneExt)
    (choice : (read = g.a ∧ other = g.c) ∨ (read = g.c ∧ other = g.a))
    (cand : candidate (productMap c) p u gs read = some (j,q)) :
    SameOutputs c (combine gs i j q other g.d) ∧
    (∀ w, readExt w zeroExt = 0 → readExt w oneExt = 1 → AllHold gs w → AllHold (combine gs i j q other g.d) w) := by
  obtain ⟨entry,hc,hd,own⟩ := existing_product same cand
  have nr : read ≠ zeroExt := hd ▸ nonzero_output pin own
  constructor
  · refine ⟨by simpa [combine] using same.size,?_⟩
    intro k a he
    rcases combined_cases he with ⟨rfl,rfl⟩ | ⟨_,_,old⟩
    · obtain ⟨orig,h,od,oc⟩ := same.cell _ _ src
      refine ⟨orig,h,od,fun h0 => ?_⟩
      rcases choice with ⟨_,rfl⟩ | ⟨rfl,_⟩
      · exact oc h0
      · exact False.elim (nr (oc h0))
    · exact same.cell _ _ old
  · intro w hz ho valid k a he
    rcases combined_cases he with ⟨_,rfl⟩ | ⟨_,_,old⟩
    · apply fused_gate_holds q other g.d w hz ho hc (valid j q entry)
      have hg := valid i g src
      rcases choice with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl (by simpa only [Gate.Holds,one,hd] using hg)
      · exact Or.inr (by simpa only [Gate.Holds,one,hd] using hg)
    · exact valid _ _ old

theorem step_ok {c : Circuit} {gs : Gates} (same : SameOutputs c gs)
    {p : Array Bool} {u : Array Nat} (pin : p[0]! = true) (i : Nat) :
    let gs' := fuseAt (productMap c) p u gs i
    SameOutputs c gs' ∧ (∀ w, readExt w zeroExt = 0 → readExt w oneExt = 1 → AllHold gs w → AllHold gs' w) := by
  unfold fuseAt
  dsimp only
  split
  next he =>
    cases src : gs[i]! with
    | none =>
      rw [src] at he
      have h : (none : Option Gate).get!.b ≠ oneExt := by decide +kernel
      exact False.elim (h (beq_iff_eq.mp he))
    | some g =>
      simp only [src,Option.get!_some,beq_iff_eq] at he
      simp only [Option.get!_some]
      cases ha : candidate (productMap c) p u gs g.a with
      | some x =>
        obtain ⟨j,q⟩ := x
        exact combine_ok same pin src he (.inl ⟨rfl,rfl⟩) ha
      | none =>
        cases hc : candidate (productMap c) p u gs g.c with
        | some x =>
          obtain ⟨j,q⟩ := x
          exact combine_ok same pin src he (.inr ⟨rfl,rfl⟩) hc
        | none => exact ⟨same,fun _ _ _ => id⟩
  next => exact ⟨same,fun _ _ _ => id⟩

theorem fuse_preserves (c : Circuit) (p : Array Bool) (w : Word → UInt64)
    (pin : p[0]! = true) (hz : readExt w zeroExt = 0) (ho : readExt w oneExt = 1)
    (hw : Constraints c w) : Constraints { c with gates := fuse c p } w := by
  have init (i : Nat) (g : Gate) (x : (c.gates.map some)[i]! = some g) : c.gates[i]? = some g := by
    have h := get_bound x
    have b : i < c.gates.size := by simpa using h
    simpa [h,b] using x
  have same : SameOutputs c (c.gates.map some) := ⟨by simp,fun i g h => ⟨g,init i g h,rfl,id⟩⟩
  have valid : AllHold (c.gates.map some) w := fun i g e => hw.1 g (Array.mem_iff_getElem?.mpr ⟨i,init i g e⟩)
  have all (is : List Nat) (gs : Gates) (s : SameOutputs c gs) (v : AllHold gs w) :
      AllHold (is.foldl (fuseAt (productMap c) p (uses c p.size)) gs) w := by
    induction is generalizing gs with
    | nil => exact v
    | cons i is ih => exact ih _ (step_ok (u := uses c p.size) s pin i).1 ((step_ok s pin i).2 w hz ho v)
  refine ⟨fun g hg => ?_,hw.2⟩
  change g ∈ fuse c p at hg
  rw [fuse_fold] at hg
  obtain ⟨x,hx,hg⟩ := Array.mem_filterMap.mp hg
  change x = some g at hg
  subst x
  obtain ⟨i,hi⟩ := Array.mem_iff_getElem?.mp hx
  apply all (List.range c.gates.size) _ same valid i g
  simp [getElem!_def,hi]

def refs (gs : Gates) : List Word := gs.toList.flatMap (fun g => g.elim [] gateSlots)

theorem replace_count (gs : Gates) {i : Nat} (hi : i < gs.size) (x : Option Gate) (k : Word) :
    (refs (gs.set! i x)).count k + (gs[i].elim [] gateSlots).count k =
      (refs gs).count k + (x.elim [] gateSlots).count k := by
  let l := gs.toList
  have h : i < l.length := by simpa [l] using hi
  have same : l = l.take i ++ l[i] :: l.drop (i+1) := by
    rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
  simp only [refs,Array.set!,Array.toList_setIfInBounds]
  change (((l.set i x).flatMap _).count k) + _ = (l.flatMap _).count k + _
  rw [List.set_eq_take_append_cons_drop]
  have total := congrArg (fun ys : List (Option Gate) => (ys.flatMap (fun o => o.elim [] gateSlots)).count k) same
  simp only [ite_eq_left h,List.flatMap_append,List.flatMap_cons,List.count_append] at total ⊢
  rw [show l[i] = gs[i] from Array.getElem_toList h] at total
  omega

theorem get_optional (gs : Gates) {i : Nat} (b : i < gs.size) : gs[i]! = gs[i] := by simp [b]

theorem set_self (gs : Gates) (i : Nat) {q : Gate} (h : gs[i]! = some q) :
    (gs.set! i none).set! i (some q) = gs := by
  apply Array.ext (by simp)
  intro k hb hk
  have hk' : k < (gs.set! i none).size := by simpa using hk
  have he := get_update (gs.set! i none) i k (some q) hk'
  rw [get_update _ _ _ _ hk] at he
  rw [← get_optional _ hb,he,← get_optional _ hk]
  by_cases eq : i = k <;> simp_all

private def removed (gs : Gates) (i j : Nat) := (gs.set! j none).set! i none

theorem costs {gs : Gates} {g q : Gate} {i j : Nat} (ig : gs[i]! = some g) (jq : gs[j]! = some q)
    (ij : i ≠ j) {z : Option Gate} (k : Word) :
    (refs ((gs.set! j none).set! i z)).count k + (gateSlots q).count k + (gateSlots g).count k =
      (refs gs).count k + (z.elim [] gateSlots).count k := by
  have bi := get_bound ig
  have bj := get_bound jq
  have bi' : i < (gs.set! j none).size := by simpa using bi
  have after : (gs.set! j none)[i] = some g := by
    rw [← get_optional _ bi',get_update _ _ _ _ bi,ite_eq_right (Ne.symm ij)]
    exact ig
  have e := replace_count gs bj none k
  have f := replace_count (gs.set! j none) bi' z k
  rw [after] at f
  rw [← get_optional _ bj,jq] at e
  simp only [Option.elim_none,Option.elim_some,List.count_nil,Nat.add_zero] at e f
  omega

private theorem left_removed {gs : Gates} {i j k : Nat} {a : Gate} (hk : gs[k]! = some a)
    (ki : k ≠ i) (kj : k ≠ j) : (removed gs i j)[k]! = some a := by
  have b := get_bound hk
  simp only [removed,get_update _ _ _ _ (by simpa using b : k < (gs.set! j none).size),
    get_update _ _ _ _ b, ite_eq_right (Ne.symm ki),ite_eq_right (Ne.symm kj),hk]

private theorem left_combined {gs : Gates} {i j k : Nat} {a q : Gate} {other d : Ext} (hk : gs[k]! = some a)
    (ki : k ≠ i) (kj : k ≠ j) : (combine gs i j q other d)[k]! = some a := by
  have b := get_bound hk
  simp only [combine,get_update _ _ _ _ (by simpa using b : k < (gs.set! j none).size),
    get_update _ _ _ _ b, ite_eq_right (Ne.symm ki),ite_eq_right (Ne.symm kj),hk]

private theorem in_refs {gs : Gates} {i : Nat} {q : Gate} (h : gs[i]! = some q) (k : Word) (hk : k ∈ gateSlots q) :
    k ∈ refs gs := by
  have b := get_bound h
  have eq : gs[i] = some q := (get_optional _ b).symm.trans h
  exact List.mem_flatMap.mpr ⟨some q,Array.mem_toList_iff.mpr (eq ▸ Array.getElem_mem b),hk⟩

private theorem combine_count {gs : Gates} {i j : Nat} {g q : Gate} {other : Ext}
    (ig : gs[i]! = some g) (jq : gs[j]! = some q) (ne : i ≠ j)
    (choice : (q.d = g.a ∧ other = g.c) ∨ (q.d = g.c ∧ other = g.a)) (k : Word) :
    (refs (combine gs i j q other g.d)).count k ≤ (refs gs).count k := by
  have hc := costs ig jq ne (z := some ⟨q.a,q.b,other,g.d⟩) k
  change (refs ((gs.set! j none).set! i _)).count k ≤ _
  simp only [Option.elim_some, gateSlots, List.count_append] at hc
  rcases choice with ⟨eq,rfl⟩ | ⟨eq,rfl⟩ <;> rw [← eq] at hc <;> omega


private def Back (src dst : Gates) (p : Array Bool) (ext : List Word) : Prop :=
  ∀ w : Word → UInt64, w 0 = 0 → w 1 = 1 → AllHold dst w →
  ∃ v, AllHold src v ∧ ∀ i, i ∈ refs dst ∨ i ∈ ext ∨ p[i]! = true → v i = w i

private theorem self_back (gs : Gates) (p : Array Bool) (ext : List Word) : Back gs gs p ext :=
  fun w _ _ hw => ⟨w,hw,fun _ _ => rfl⟩

private theorem gate_same {v w : Word → UInt64} (g : Gate) (h : ∀ i ∈ gateSlots g, v i = w i) :
    g.Holds v ↔ g.Holds w := by
  have e (x : Ext) (hx : ∀ i ∈ x.toList, v i = w i) : readExt v x = readExt w x := by
    simp only [readExt]
    rw [hx _ (by simp),hx _ (by simp),hx _ (by simp)]
  unfold Gate.Holds
  rw [e g.a (fun i hi => h i (by simp [gateSlots,hi])), e g.b (fun i hi => h i (by simp [gateSlots,hi])),
    e g.c (fun i hi => h i (by simp [gateSlots,hi])), e g.d (fun i hi => h i (by simp [gateSlots,hi]))]

private theorem merge_back {gs : Gates} {i j : Nat} {g q : Gate} {other : Ext} {p : Array Bool} {u : Array Nat}
    (ext : List Word) (ig : gs[i]! = some g) (jq : gs[j]! = some q)
    (choice : (q.d = g.a ∧ other = g.c) ∨ (q.d = g.c ∧ other = g.a))
    (one : g.b = oneExt) (zero : q.c = zeroExt) (pin0 : p[0]! = true) (pin1 : p[1]! = true)
    (own : ownsOutput q p u 1) (budget : ∀ k, (refs gs ++ ext).count k ≤ u[k]!) :
    (∀ k, (refs (combine gs i j q other g.d)).count k ≤ (refs gs).count k) ∧
      Back gs (combine gs i j q other g.d) p ext := by
  by_cases same : i = j
  · subst j; rw [ig] at jq; cases jq
    have e : other = g.c := choice.elim And.right (fun h => False.elim (nonzero_output pin0 own (h.1.trans zero)))
    subst other
    have eq : combine gs i i g g.c g.d = gs := set_self _ _ ig
    rw [eq]
    exact ⟨fun k => Nat.le_refl _,self_back gs p ext⟩
  refine ⟨combine_count ig jq same choice,?_⟩
  intro w wz wo hw
  let rest := refs (removed gs i j) ++ ext ++ other.toList ++ g.d.toList
  let fused : Gate := ⟨q.a,q.b,other,g.d⟩
  have lower (k : Fin 3) : (gateSlots q ++ rest).count q.d[k] + 1 ≤ u[q.d[k]]! := by
    let x := q.d[k]
    have dpos : 0 < q.d.toList.count x := List.count_pos_iff.mpr (by simp [x])
    have h := costs ig jq same (z := none) x
    change (refs (removed gs i j)).count x + (gateSlots q).count x + (gateSlots g).count x =
      (refs gs).count x + 0 at h
    have ub := budget x
    change (gateSlots q ++ rest).count x + 1 ≤ u[x]!
    simp only [List.count_append,rest] at ub ⊢
    simp only [gateSlots,List.count_append] at h
    rcases choice with ⟨eq,rfl⟩ | ⟨eq,rfl⟩ <;> rw [← eq] at h <;> simp only [gateSlots,List.count_append] <;> omega
  obtain ⟨v,vm,unchanged,pins⟩ := extend_owned_gate q p u rest 1 lower own w wz
  have due : (combine gs i j q other g.d)[i]! = some fused := by
    rw [combine,get_update _ _ _ _ (by simpa using get_bound ig)]
    simp [fused]
  have hnew (k : Word) (hk : k ∈ refs (combine gs i j q other g.d)) : v k = w k := by
    obtain ⟨o,ho,hr⟩ := List.mem_flatMap.mp hk
    cases o with
    | none => contradiction
    | some a =>
      obtain ⟨t,ht⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp ho)
      have ent : (combine gs i j q other g.d)[t]! = some a := by simp [getElem!_def,ht]
      rcases combined_cases ent with ⟨_,rfl⟩ | ⟨ki,kj,old⟩
      · apply unchanged
        simp [gateSlots] at hr
        simp only [List.mem_append, rest, Vector.mem_toList_iff]
        tauto
      · exact unchanged k (.inr (by simp [rest, in_refs (left_removed old ki kj) _ hr]))
  have fholds := (gate_same fused (fun _ h => hnew _ (in_refs due _ h))).mpr (hw _ _ due)
  have unit : readExt v oneExt = 1 := by simp [readExt,oneExt,pins 0 pin0,pins 1 pin1,wz,wo]; rfl
  have nul : readExt v zeroExt = 0 := by simp [readExt,zeroExt,pins 0 pin0,wz]; rfl
  refine ⟨v,?_,?_⟩
  · intro t a ent
    by_cases ti : t = i
    · subst t; rw [ig] at ent; cases ent
      have old : readExt v q.d = readExt v q.a * readExt v q.b := by simpa [Gate.Holds,zero,nul] using vm
      change readExt v g.d = readExt v q.a * readExt v q.b + readExt v other at fholds
      unfold Gate.Holds
      rw [one,unit,mul_one]
      rcases choice with ⟨eq,rfl⟩ | ⟨eq,rfl⟩ <;> simpa only [← old,eq,add_comm] using fholds
    by_cases tj : t = j
    · subst t; rw [jq] at ent; cases ent; exact vm
    · have ent' := left_combined (q := q) (other := other) (d := g.d) ent ti tj
      exact (gate_same a (fun _ h => hnew _ (in_refs ent' _ h))).mpr (hw _ _ ent')
  · intro k hk
    rcases hk with h | h | h
    · exact hnew k h
    · exact unchanged k (.inr (by simp [rest,h]))
    · exact pins k h


private theorem step_back {c : Circuit} {gs : Gates} (same : SameOutputs c gs) (ext : List Word)
    {p : Array Bool} (pin0 : p[0]! = true) (pin1 : p[1]! = true) {u : Array Nat}
    (budget : ∀ k, (refs gs ++ ext).count k ≤ u[k]!) (i : Nat) :
    let dst := fuseAt (productMap c) p u gs i
    (∀ k, (refs dst).count k ≤ (refs gs).count k) ∧ Back gs dst p ext := by
  have stay : (∀ k, (refs gs).count k ≤ (refs gs).count k) ∧ Back gs gs p ext :=
    ⟨fun _ => Nat.le_refl _,self_back gs p ext⟩
  unfold fuseAt
  dsimp only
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
      | some x =>
        obtain ⟨j,q⟩ := x
        obtain ⟨entry,hc,hd,own⟩ := existing_product same ha
        exact merge_back ext src entry (.inl ⟨hd,rfl⟩) he hc pin0 pin1 own budget
      | none =>
        cases hc : candidate (productMap c) p u gs g.c with
        | some x =>
          obtain ⟨j,q⟩ := x
          obtain ⟨entry,hz,hd,own⟩ := existing_product same hc
          exact merge_back ext src entry (.inr ⟨hd,rfl⟩) he hz pin0 pin1 own budget
        | none => exact stay
  next => exact stay

private theorem fold_back (c : Circuit) (p : Array Bool) (ext : List Word) (u : Array Nat)
    (pin0 : p[0]! = true) (pin1 : p[1]! = true) (is : List Nat) (gs : Gates) (same : SameOutputs c gs)
    (budget : ∀ k, (refs gs ++ ext).count k ≤ u[k]!) :
    let dst := is.foldl (fuseAt (productMap c) p u) gs
    (∀ k, (refs dst).count k ≤ (refs gs).count k) ∧ Back gs dst p ext := by
  induction is generalizing gs with
  | nil => exact ⟨fun _ => Nat.le_refl _,self_back gs p ext⟩
  | cons i is ih =>
    obtain ⟨cost,back⟩ := step_back same ext pin0 pin1 budget i
    obtain ⟨cost',back'⟩ := ih _ ((step_ok same pin0 i).1) (fun k => by
      simp only [List.count_append]
      exact Nat.le_trans (Nat.add_le_add_right (cost k) _) (by simpa only [List.count_append] using budget k))
    refine ⟨fun k => Nat.le_trans (cost' k) (cost k),?_⟩
    intro w hz ho valid
    obtain ⟨v,hv,eq⟩ := back' w hz ho valid
    obtain ⟨r,hr,eq'⟩ := back v ((eq 0 (.inr (.inr pin0))).trans hz) ((eq 1 (.inr (.inr pin1))).trans ho) hv
    refine ⟨r,hr,fun k hk => (eq' k ?_).trans (eq k hk)⟩
    rcases hk with hk | hk
    · exact .inl (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hk) (cost' k)))
    · exact .inr hk

private theorem fuse_analysis (c : Circuit) (p : Array Bool)
    (bounds : ∀ i ∈ c.slots, i < p.size) (pin0 : p[0]! = true) (pin1 : p[1]! = true) :
    (∀ i ∈ ({c with gates := fuse c p} : Circuit).slots, i ∈ c.slots) ∧
    (∀ w : Word → UInt64, w 0 = 0 → w 1 = 1 → (∀ g ∈ fuse c p, g.Holds w) →
      ∃ v, (∀ g ∈ c.gates, g.Holds v) ∧
        ∀ i, i ∈ ({c with gates := fuse c p} : Circuit).slots ∨ p[i]! = true → v i = w i) := by
  let ext := ({c with gates := #[]} : Circuit).slots
  let seed := c.gates.map some
  let dst := (List.range c.gates.size).foldl (fuseAt (productMap c) p (uses c p.size)) seed
  have atSeed (i : Nat) (g : Gate) (h : seed[i]! = some g) : c.gates[i]? = some g := by
    have bi := get_bound h
    have bc : i < c.gates.size := by simpa [seed] using bi
    simpa [seed,bi,bc] using h
  have same : SameOutputs c seed := ⟨by simp [seed],fun i g h => ⟨g,atSeed i g h,rfl,id⟩⟩
  have slots (xs : Array Gate) : ({c with gates := xs} : Circuit).slots = xs.toList.flatMap gateSlots ++ ext := by
    simp [Circuit.slots,ext,List.append_assoc]
    congr 1
    funext g
    simp [gateSlots,List.append_assoc]
  have start : c.slots = refs seed ++ ext := by
    rw [show c.slots = c.gates.toList.flatMap gateSlots ++ ext from slots _]
    simp [refs,seed,List.flatMap_map]
  have ub (k : Word) : (refs seed ++ ext).count k ≤ (uses c p.size)[k]! := by
    rw [← start]
    by_cases hm : k ∈ c.slots
    · rw [uses_eq_count c (bounds k hm)]
    · simp [List.count_eq_zero_of_not_mem hm]
  have rev := (fold_back c p ext (uses c p.size) pin0 pin1 (List.range c.gates.size) seed same ub)
  have dest : fuse c p = dst.filterMap id := fuse_fold c p
  have member {i : Word} (hi : i ∈ ({c with gates := fuse c p} : Circuit).slots) :
      i ∈ refs dst ∨ i ∈ ext := by
    rw [slots,dest] at hi
    rcases List.mem_append.mp hi with hm | hm
    · obtain ⟨g,hg,hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨x,hx,hx'⟩ := Array.mem_filterMap.mp (Array.mem_toList_iff.mp hg)
      change x = some g at hx'
      exact .inl (List.mem_flatMap.mpr ⟨some g,Array.mem_toList_iff.mpr (hx' ▸ hx),hm⟩)
    · exact .inr hm
  constructor
  · intro i hi
    rw [start,List.mem_append]
    rcases member hi with h | h
    · exact .inl (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr h) (rev.1 i)))
    · exact .inr h
  intro w hz ho hw
  have hdst : AllHold dst w := by
    intro i g he
    apply hw
    rw [dest]
    exact Array.mem_filterMap.mpr ⟨some g,
      Array.mem_iff_getElem?.mpr ⟨i,by simpa [get_bound he] using congrArg some he⟩,rfl⟩
  obtain ⟨v,hg,hv⟩ := rev.2 w hz ho hdst
  refine ⟨v,?_,?_⟩
  · intro g hm
    obtain ⟨i,hi⟩ := Array.mem_iff_getElem?.mp hm
    exact hg i g (by simp [seed,getElem!_def,hi])
  · intro i hi
    apply hv
    rcases hi with hi | hi
    · exact (member hi).elim Or.inl (fun h => .inr (.inl h))
    · exact .inr (.inr hi)

theorem fuse_slots_subset (c : Circuit) (p : Array Bool) (bounds : ∀ i ∈ c.slots, i < p.size)
    (pin0 : p[0]! = true) (pin1 : p[1]! = true) :
    ∀ i ∈ ({c with gates := fuse c p} : Circuit).slots, i ∈ c.slots :=
  (fuse_analysis c p bounds pin0 pin1).1

/-- Fusion preserves every retained reference and pin when reconstructing all product gates. -/
theorem fuse_extends (c : Circuit) (p : Array Bool) (w : Word → UInt64)
    (bounds : ∀ i ∈ c.slots, i < p.size) (pin0 : p[0]! = true) (pin1 : p[1]! = true)
    (hz : w 0 = 0) (ho : w 1 = 1) (hw : ∀ g ∈ fuse c p, g.Holds w) :
    ∃ v, (∀ g ∈ c.gates, g.Holds v) ∧
      ∀ i, i ∈ ({c with gates := fuse c p} : Circuit).slots ∨ p[i]! = true → v i = w i :=
  (fuse_analysis c p bounds pin0 pin1).2 w hz ho hw

private theorem source_count_step {c : Circuit} {gs : Gates} (same : SameOutputs c gs) {p : Array Bool}
    (pin0 : p[0]! = true) (u : Array Nat) (i k : Nat) (z : k ≠ 0) (o : k ≠ 1)
    (protectedWire : (∀ g ∈ c.gates, g.c = zeroExt → k ∉ g.d.toList) ∨ u[k]! ≠ 2 ∨ p[k]! = true) :
    (refs (fuseAt (productMap c) p u gs i)).count k = (refs gs).count k := by
  have hit {g q : Gate} {j : Nat} {r other : Ext} (ig : gs[i]! = some g) (one : g.b = oneExt)
      (choice : (r = g.a ∧ other = g.c) ∨ (r = g.c ∧ other = g.a))
      (cand : candidate (productMap c) p u gs r = some (j,q)) :
      (refs (combine gs i j q other g.d)).count k = (refs gs).count k := by
    obtain ⟨key,_,_⟩ := (candidate_iff ..).mp cand
    obtain ⟨orig,entry,zeroOrig,outOrig⟩ := product_origin key
    obtain ⟨jq,zero,output,owned⟩ := existing_product same cand
    have missing : k ∉ r.toList := by
      rcases protectedWire with source | count
      · exact outOrig ▸ source orig (Array.mem_iff_getElem?.mpr ⟨_,entry⟩) zeroOrig
      · rw [← output]
        intro mem
        obtain ⟨j,hj,hk⟩ := List.mem_iff_getElem.mp mem
        let lane : Fin 3 := ⟨j,by simpa using hj⟩
        have val : q.d[lane] = k := hk
        have test := List.all_eq_true.mp owned lane (by simp)
        dsimp only at test
        by_cases pin : p[k]! = true
        · simp [val,pin,z] at test
        · have two := count.resolve_right pin
          simp [val,pin,two] at test
    by_cases self : i = j
    · subst j; rw [ig] at jq; cases jq
      have e : other = g.c := choice.elim And.right (fun h =>
          False.elim (nonzero_output pin0 owned (output.trans (h.1.trans zero))))
      subst other; rw [show combine gs i i g g.c g.d = gs from set_self _ _ ig]
    · have cnt := costs ig jq self (z := some ⟨q.a,q.b,other,g.d⟩) k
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

/-- Nonreserved pinned wires, source wires and wires with counts other than two retain their multiplicity. -/
theorem fuse_protected_count (c : Circuit) (p : Array Bool) (pin0 : p[0]! = true) (k : Word)
    (z : k ≠ 0) (o : k ≠ 1)
    (keep : (∀ g ∈ c.gates, g.c = zeroExt → k ∉ g.d.toList) ∨ (uses c p.size)[k]! ≠ 2 ∨ p[k]! = true) :
    ((fuse c p).toList.flatMap gateSlots).count k = (c.gates.toList.flatMap gateSlots).count k := by
  let seed := c.gates.map some
  let u := uses c p.size
  have init (i : Nat) (g : Gate) (x : seed[i]! = some g) : c.gates[i]? = some g := by
    have h := get_bound x
    have b : i < c.gates.size := by simpa [seed] using h
    simpa [seed,h,b] using x
  have same : SameOutputs c seed := ⟨by simp [seed],fun i g h => ⟨g,init i g h,rfl,id⟩⟩
  have counts (xs : List Nat) (gs : Gates) (s : SameOutputs c gs) :
      (refs (xs.foldl (fuseAt (productMap c) p u) gs)).count k = (refs gs).count k := by
    induction xs generalizing gs with
    | nil => rfl
    | cons i xs ih =>
      exact (ih _ (step_ok (u := u) s pin0 i).1).trans (source_count_step s pin0 u i k z o keep)
  have out (gs : Gates) : (gs.filterMap id).toList.flatMap gateSlots = refs gs := by
    simp only [Array.toList_filterMap,refs]; induction gs.toList with
    | nil => rfl
    | cons o xs ih => cases o <;> simp_all
  rw [fuse_fold,out]
  exact (counts _ seed same).trans (by simp [refs,seed,List.flatMap_map])

/-- Fusion can remove a non-reserved wire only when it is a product output with exactly two references. -/
theorem fuse_retained_count (c : Circuit) (p : Array Bool) (pin0 : p[0]! = true) (k : Word)
    (z : k ≠ 0) (o : k ≠ 1) (keep : (∀ g ∈ c.gates, g.c = zeroExt → k ∉ g.d.toList) ∨ (uses c p.size)[k]! ≠ 2) :
    ((fuse c p).toList.flatMap gateSlots).count k = (c.gates.toList.flatMap gateSlots).count k :=
  fuse_protected_count c p pin0 k z o (keep.imp_right Or.inl)

end VerifierCircuit.Proof
