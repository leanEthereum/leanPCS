module

public import Spec.Pi2.VerifierSpec
public import Common.FieldLaws
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# The verifier's groups partition the pairs

`crates/leanvm/rec/src/pi2/verifier.rs`'s `Spec::of` groups the pairs by (role, pulls, formula) — in rows of 32 or more
by their formula relative to their role, role `0` (`groupsOf`). Every pair is in exactly one group
(`sum_groupsOf`: a sum over the groups' pairs is the sum over the pairs) and its group's key is its own
(`groupsOf_key`).
-/

@[expose] public section

namespace Pi2.Piop

open LeanVM.Parameters Spec.Pi2

/-- A pair's key in `c`'s grouping: (role, formula), relative to the role in rows of 32 or more. -/
def pairKey (c : Circuit) (p : Pair) : Nat × Formula :=
  let f := c.formulas.getD p.formula default
  if c.logRow ≥ 5 then (0, f.shifted p.role) else (p.role, f)

/-- The sum over the groups' pairs. -/
def gsum (gs : List Group) (f : Nat → E) : E := (gs.map fun g ↦ (g.pairs.map f).sum).sum

theorem gsum_modify (f : Nat → E) (h : Group → Group) :
    ∀ (gs : List Group) (i : Nat) (hi : i < gs.length),
      gsum (gs.modify i h) f = gsum gs f + ((h gs[i]).pairs.map f).sum - (gs[i].pairs.map f).sum
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | g :: gs, 0, _ => by simp [gsum, List.modify]; ring
  | g :: gs, i + 1, hi => by
    have := gsum_modify f h gs i (by simpa using hi)
    simp only [gsum, List.modify_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ] at this ⊢
    rw [this]; ring

/-- A member of a modified list is an old member or the modified entry. -/
theorem mem_modify_of {gs : List Group} {i : Nat} {h : Group → Group} {g : Group} (hg : g ∈ gs.modify i h) :
    g ∈ gs ∨ ∃ hi : i < gs.length, g = h gs[i] := by
  induction gs generalizing i with
  | nil => simp at hg
  | cons a gs ih =>
    cases i with
    | zero =>
      rw [List.modify_zero_cons, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact Or.inr ⟨by simp, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ hg)
    | succ i =>
      rw [List.modify_succ_cons, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih hg with h1 | ⟨hi, rfl⟩
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr ⟨by simp; omega, by simp⟩

/-- The grouping step of `groupsOf`. -/
def groupStep (c : Circuit) (groups : Array Group) (x : Pair × Nat) : Array Group :=
  let (p, index) := x
  let f := c.formulas.getD p.formula default
  let (role, formula) := if c.logRow ≥ 5 then (0, f.shifted p.role) else (p.role, f)
  match groups.findIdx? fun g ↦ g.role = role && g.pulls = p.pulls && g.formula = formula with
  | some i => groups.modify i fun g ↦ { g with pairs := g.pairs ++ [index] }
  | none => groups.push ⟨role, formula, p.pulls, [index]⟩

/-- `groupsOf` is the fold of `groupStep` over the indexed pairs. -/
theorem groupsOf_eq (c : Circuit) : groupsOf c = (c.pairs.toList.zipIdx.foldl (groupStep c) #[]).toList := rfl

/-- What a grouping keeps: every listed pair in its group's key, and the sum. -/
theorem groupStep_spec (c : Circuit) (f : Nat → E) (P : Pair → Nat → Prop) :
    ∀ (xs : List (Pair × Nat)) (gs : Array Group),
      (∀ x ∈ xs, P x.1 x.2) →
      (∀ g ∈ gs.toList, ∀ i ∈ g.pairs, ∃ p, P p i ∧ (g.role, g.formula) = pairKey c p ∧ g.pulls = p.pulls) →
      gsum (xs.foldl (groupStep c) gs).toList f = gsum gs.toList f + (xs.map fun x ↦ f x.2).sum ∧
      (∀ g ∈ (xs.foldl (groupStep c) gs).toList, ∀ i ∈ g.pairs,
        ∃ p, P p i ∧ (g.role, g.formula) = pairKey c p ∧ g.pulls = p.pulls)
  | [], gs, _, hg => ⟨by simp, hg⟩
  | x :: xs, gs, hx, hg => by
    obtain ⟨p, index⟩ := x
    have hP : P p index := hx _ (List.mem_cons_self ..)
    have key : ∀ g ∈ (groupStep c gs (p, index)).toList, ∀ i ∈ g.pairs,
        ∃ q, P q i ∧ (g.role, g.formula) = pairKey c q ∧ g.pulls = q.pulls := by
      unfold groupStep
      simp only
      split
      · rename_i i hfind
        intro g hgm j hj
        rw [Array.toList_modify] at hgm
        rcases mem_modify_of hgm with hg' | ⟨hi, rfl⟩
        · exact hg g hg' j hj
        · obtain ⟨hi', hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hfind
          simp only [List.mem_append, List.mem_singleton] at hj
          rcases hj with hj | rfl
          · exact hg _ (List.getElem_mem hi) j hj
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hpi
            obtain ⟨⟨hr, hpl⟩, hf⟩ := hpi
            exact ⟨p, hP, Prod.ext hr hf, hpl⟩
      · intro g hgm j hj
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hgm
        rcases hgm with hg' | rfl
        · exact hg g hg' j hj
        · simp only [List.mem_singleton] at hj
          subst hj
          refine ⟨p, hP, ?_, rfl⟩
          unfold pairKey
          split <;> rfl
    have hsum : gsum (groupStep c gs (p, index)).toList f = gsum gs.toList f + f index := by
      unfold groupStep
      simp only
      split
      · rename_i i hfind
        obtain ⟨hi, -, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hfind
        rw [Array.toList_modify, gsum_modify f _ gs.toList i (by simpa using hi)]
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        ring
      · simp [gsum, Array.toList_push]
    obtain ⟨h1, h2⟩ := groupStep_spec c f P xs _ (fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)) key
    refine ⟨?_, h2⟩
    rw [List.foldl_cons, h1, hsum, List.map_cons, List.sum_cons]
    ring

/-- **A sum over the groups' pairs is the sum over the pairs.** -/
theorem sum_groupsOf (c : Circuit) (f : Nat → E) :
    gsum (groupsOf c) f = ((List.range c.pairs.size).map f).sum := by
  rw [groupsOf_eq, (groupStep_spec c f (fun _ _ ↦ True) _ #[] (fun _ _ ↦ trivial) (by simp)).1]
  simp only [gsum, List.map_nil, List.sum_nil, zero_add]
  have : c.pairs.toList.zipIdx.map Prod.snd = List.range c.pairs.size := by
    apply List.ext_getElem <;> simp
  rw [← this, List.map_map]
  rfl

/-- **A group's pairs have its key**: each is a pair of `c` whose key and pulls are the group's. -/
theorem groupsOf_key (c : Circuit) {g : Group} (hg : g ∈ groupsOf c) {i : Nat} (hi : i ∈ g.pairs) :
    ∃ h : i < c.pairs.size, (g.role, g.formula) = pairKey c c.pairs[i] ∧ g.pulls = c.pairs[i].pulls := by
  rw [groupsOf_eq] at hg
  have hx : ∀ x ∈ c.pairs.toList.zipIdx, ∃ h : x.2 < c.pairs.size, c.pairs[x.2] = x.1 := by
    intro x hx
    obtain ⟨p, k⟩ := x
    obtain ⟨-, hlt, heq⟩ := List.mem_zipIdx hx
    simp only [Nat.sub_zero, Array.length_toList, zero_add] at hlt heq
    exact ⟨hlt, by rw [heq]; rfl⟩
  obtain ⟨p, ⟨h, hp⟩, hk, hpl⟩ := (groupStep_spec c (fun _ ↦ 0) (fun p i ↦ ∃ h : i < c.pairs.size, c.pairs[i] = p)
    _ #[] hx (by simp)).2 g hg i hi
  subst hp
  exact ⟨h, hk, hpl⟩

/-- info: 'Pi2.Piop.sum_groupsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.sum_groupsOf

/-- info: 'Pi2.Piop.groupsOf_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.groupsOf_key

/-- What the grouping keeps of the indices: each group's are distinct, nonempty, and below the next index. -/
theorem groupStep_wf (c : Circuit) :
    ∀ (xs : List (Pair × Nat)) (gs : Array Group) (k : Nat),
      (∀ n < xs.length, xs[n]!.2 = k + n) →
      (∀ g ∈ gs.toList, g.pairs.Nodup ∧ g.pairs ≠ [] ∧ ∀ i ∈ g.pairs, i < k) →
      ∀ g ∈ (xs.foldl (groupStep c) gs).toList, g.pairs.Nodup ∧ g.pairs ≠ []
  | [], gs, _, _, hg => fun g hgm ↦ ⟨(hg g hgm).1, (hg g hgm).2.1⟩
  | x :: xs, gs, k, hx, hg => by
    obtain ⟨p, index⟩ := x
    have hi : index = k := by simpa using hx 0 (by simp)
    subst hi
    refine groupStep_wf c xs _ (index + 1) (fun n hn ↦ ?_) ?_
    · have := hx (n + 1) (by simp; omega)
      simp only [List.getElem!_cons_succ] at this
      rw [this]; omega
    · intro g hgm
      unfold groupStep at hgm
      simp only at hgm
      split at hgm
      · rw [Array.toList_modify] at hgm
        rcases mem_modify_of hgm with hg' | ⟨hlt, rfl⟩
        · obtain ⟨h1, h2, h3⟩ := hg g hg'
          exact ⟨h1, h2, fun i hi ↦ by have := h3 i hi; omega⟩
        · obtain ⟨h1, h2, h3⟩ := hg _ (List.getElem_mem hlt)
          refine ⟨List.nodup_append.mpr ⟨h1, List.nodup_singleton _, ?_⟩, by simp, fun i hi ↦ ?_⟩
          · intro a ha b hb hab
            rw [List.mem_singleton] at hb
            subst hb hab
            exact absurd (h3 _ ha) (lt_irrefl _)
          · simp only [List.mem_append, List.mem_singleton] at hi
            rcases hi with hi | rfl
            · have := h3 i hi; omega
            · omega
      · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hgm
        rcases hgm with hg' | rfl
        · obtain ⟨h1, h2, h3⟩ := hg g hg'
          exact ⟨h1, h2, fun i hi ↦ by have := h3 i hi; omega⟩
        · exact ⟨List.nodup_singleton _, by simp, fun i hi ↦ by simp at hi; omega⟩

/-- **Every group's pairs are distinct and some.** -/
theorem groupsOf_wf (c : Circuit) : ∀ g ∈ groupsOf c, g.pairs.Nodup ∧ g.pairs ≠ [] := by
  rw [groupsOf_eq]
  exact groupStep_wf c _ #[] 0 (fun n hn ↦ by
    simp only [List.length_zipIdx, Array.length_toList] at hn
    simp [List.getElem!_eq_getElem?_getD, Array.getElem?_eq_getElem hn]) (by simp)

/-- info: 'Pi2.Piop.groupsOf_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.groupsOf_wf

end Pi2.Piop

end
