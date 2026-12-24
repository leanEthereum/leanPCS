-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Code.PureEq
public import Pi1.Sound.Code.Sumcheck

/-!
# The values at `t`: a table's part reads a fixed number of values

`Spec.Pi1.tablePart` reads a fingerprint where `linearise` leaves terms in unsent columns; which columns it leaves
depends on which columns are sent, not on the values (`lineariseE_cols`: the columns `linearise` leaves are
`lineariseColsE`'s, a function of the tuple, the weights' number and the sent columns). So a table part reads
`tableReadsE t` values (`tablePart_eq`), whatever the stream.
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 Spec.KeccakVm LeanVM.Parameters Pi1.Flock

/-! ## The columns `linearise` leaves -/

theorem findIdx?_map_fst (terms : Array (Nat × E)) (column : Nat) :
    (terms.map Prod.fst).findIdx? (· == column) = terms.findIdx? (·.1 == column) := by
  rw [Array.findIdx?_map]
  rfl

theorem map_fst_addTermE (terms : Array (Nat × E)) (column : Nat) (c : E) :
    (addTermE terms column c).map Prod.fst = addColE (terms.map Prod.fst) column := by
  unfold addTermE addColE
  rw [findIdx?_map_fst]
  split
  · rename_i i hi
    have hlt : i < terms.size := (Array.findIdx?_eq_some_iff_getElem.mp hi).1
    have hcol : terms[i].1 = column := by
      have := (Array.findIdx?_eq_some_iff_getElem.mp hi).2.1
      simpa using this
    refine Array.ext (by simp) fun k h1 h2 ↦ ?_
    simp only [Array.getElem_map, Array.set!_eq_setIfInBounds]
    by_cases hk : i = k
    · subst hk; simp [hcol]
    · rw [Array.getElem_setIfInBounds_ne _ hk]
  · simp_all

/-- Whether column `i` is sent is read off the sent pattern. -/
theorem isSome_join (sent : Array (Option E)) (i : Nat) :
    (sent[i]?.join).isSome = (sent.map Option.isSome).getD i false := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases sent[i]? <;> rfl

theorem map_fst_zip_take {α β : Type} : ∀ (l₁ : List α) (l₂ : List β), (l₁.zip l₂).map Prod.fst = l₁.take l₂.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l₁, b :: l₂ => by simp [map_fst_zip_take l₁ l₂]

theorem lineariseStepE_cols (sent : Array (Option E)) (weight : E) (acc : E × Array (Nat × E)) (mc : List Nat × E) :
    (lineariseStepE sent weight acc mc).2.map Prod.fst =
      lineariseColStepE (sent.map Option.isSome) (acc.2.map Prod.fst) mc := by
  obtain ⟨known, terms⟩ := acc
  obtain ⟨monomial, coefficient⟩ := mc
  by_cases hc : coefficient = 0
  · simp [lineariseStepE, lineariseColStepE, hc]
  · rcases monomial with _ | ⟨i, _ | ⟨j, _ | ⟨k, rest⟩⟩⟩
    · simp [lineariseStepE, lineariseColStepE, hc]
    · simp only [lineariseStepE, lineariseColStepE, hc, ↓reduceIte, ← isSome_join]
      rcases sent[i]?.join with _ | a <;> simp [map_fst_addTermE]
    · simp only [lineariseStepE, lineariseColStepE, hc, ↓reduceIte, ← isSome_join]
      rcases sent[i]?.join with _ | a <;> rcases sent[j]?.join with _ | b <;> simp [map_fst_addTermE]
    · simp [lineariseStepE, lineariseColStepE, hc]

/-- **The columns `linearise` leaves do not depend on the values.** -/
theorem lineariseE_cols (tuple : List Form) (weights : List E) (sent : Array (Option E)) :
    (lineariseE tuple weights sent).2.map Prod.fst =
      (lineariseColsE tuple weights.length (sent.map Option.isSome)).toList := by
  have hform : ∀ (weight : E) (ts : List (List Nat × E)) (acc : E × Array (Nat × E)),
      (ts.foldl (lineariseStepE sent weight) acc).2.map Prod.fst =
        ts.foldl (lineariseColStepE (sent.map Option.isSome)) (acc.2.map Prod.fst) := by
    intro weight ts
    induction ts with
    | nil => intro acc; rfl
    | cons mc l ih => intro acc; rw [List.foldl_cons, List.foldl_cons, ih, lineariseStepE_cols]
  have hall : ∀ (l : List (Form × E)) (acc : E × Array (Nat × E)),
      (l.foldl (fun acc fw ↦ fw.1.terms.foldl (lineariseStepE sent fw.2) acc) acc).2.map Prod.fst =
        (l.map Prod.fst).foldl (fun cols form ↦ form.terms.foldl (lineariseColStepE (sent.map Option.isSome)) cols)
          (acc.2.map Prod.fst) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons fw l ih => intro acc; rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih, hform]
  unfold lineariseE lineariseColsE
  simp only [Array.toList_map.symm]
  rw [hall, map_fst_zip_take]
  simp

/-! ## Reading fixed numbers of values -/

section Reads

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- `n` scalars read, with their number. -/
def nextVecL : (n : Nat) → ChannelM m {l : List E // l.length = n}
  | 0 => pure ⟨[], rfl⟩
  | n + 1 => do
    let a ← Channel.nextScalar (S := E) (M := ChannelM m)
    let t ← nextVecL n
    pure ⟨a :: t.1, by simp [t.2]⟩

/-- `nextScalars n` is `nextVecL n` with the length proof forgotten. -/
theorem nextScalars_eq_vec : ∀ n, nextScalars (S := E) (M := ChannelM m) n = Subtype.val <$> nextVecL n
  | 0 => by simp [nextScalars, nextVecL]
  | n + 1 => by
    rw [nextScalars_succ, nextScalars_eq_vec n]
    simp [nextVecL, map_bind]

/-- **What follows a read of `n` values sees `n` values.** -/
theorem nextScalars_bind_congr {β : Type} (n : Nat) {f g : List E → ChannelM m β}
    (h : ∀ x : List E, x.length = n → f x = g x) :
    nextScalars (S := E) (M := ChannelM m) n >>= f = nextScalars (S := E) (M := ChannelM m) n >>= g := by
  rw [nextScalars_eq_vec, bind_map_left, bind_map_left]
  exact bind_congr fun v ↦ h v.1 v.2

omit [LawfulMonad m] in
/-- A read of no scalars returns `[]`. -/
theorem nextScalars_zero : nextScalars (S := E) (M := ChannelM m) 0 = pure [] := rfl

/-- **A read of `a + b` values is a read of `a`, then of `b`.** -/
theorem nextScalars_add (a b : Nat) :
    nextScalars (S := E) (M := ChannelM m) (a + b) = (do
      let x ← nextScalars (S := E) (M := ChannelM m) a
      let y ← nextScalars (S := E) (M := ChannelM m) b
      pure (x ++ y)) := by
  induction a with
  | zero => simp [nextScalars_zero]
  | succ a ih =>
    rw [Nat.add_right_comm, nextScalars_succ, nextScalars_succ, ih]
    simp [bind_assoc]

/-- **A fold whose items each read a fixed number of values** reads their sum, then folds. -/
theorem foldlM_reads_var {σ α : Type} (f : σ → α → ChannelM m σ) (k : α → Nat) (step : σ → α → List E → σ)
    (hf : ∀ s a, f s a = (fun vs ↦ step s a vs) <$> nextScalars (S := E) (M := ChannelM m) (k a)) :
    ∀ (l : List α) (s : σ), l.foldlM f s =
      (fun vs ↦ foldReads step k l s vs) <$> nextScalars (S := E) (M := ChannelM m) (l.map k).sum
  | [], s => by simp [foldReads, nextScalars_zero]
  | a :: l, s => by
    rw [List.foldlM_cons, hf, List.map_cons, List.sum_cons, nextScalars_add, bind_map_left]
    simp only [map_bind, map_pure]
    refine nextScalars_bind_congr (k a) fun x hx ↦ ?_
    rw [foldlM_reads_var f k step hf l, map_eq_bind_pure_comp]
    refine bind_congr fun y ↦ ?_
    simp only [Function.comp_apply, foldReads, List.take_left' hx, List.drop_left' hx]

/-- A read of a list's length of values, item by item. -/
theorem mapM_nextScalar {α : Type} (l : List α) :
    l.mapM (fun _ ↦ Channel.nextScalar (S := E) (M := ChannelM m)) = nextScalars (S := E) (M := ChannelM m) l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, ih, List.length_cons, nextScalars_succ]

end Reads

/-! ## A table's part -/

/-- Which values `tableSentE` sends depends only on the table. -/
theorem pattern_tableSent (t : KeccakVm.Table) (pt x : List E) (hx : x.length = (sentColumns t).length) :
    (tableSentE t pt x).1.map Option.isSome = sentPatternE t := by
  unfold tableSentE sentPatternE
  have key : ∀ (l : List Nat) (x : List E) (acc : Array (Option E) × Array (Relation E)), x.length = l.length →
      ((l.zip x).foldl (fun (acc : Array (Option E) × Array (Relation E)) cv ↦
        (acc.1.set! cv.1 (some cv.2), acc.2.push ⟨[term (.table t.opcode cv.1) pt 1], cv.2⟩)) acc).1.map
          Option.isSome = l.foldl (fun s c ↦ s.set! c true) (acc.1.map Option.isSome) := by
    intro l
    induction l with
    | nil => intro x acc _; simp
    | cons c l ih =>
      intro x acc hx
      obtain _ | ⟨v, x⟩ := x
      · simp at hx
      · simp only [List.zip_cons_cons, List.foldl_cons]
        rw [ih x _ (by simpa using hx)]
        congr 1
        simp only [Array.set!_eq_setIfInBounds, Array.map_setIfInBounds, Option.isSome_some]
  rw [key _ x _ hx]
  congr 1
  simp

/-- Whether `lineariseE` leaves terms depends only on which columns are sent. -/
theorem isEmpty_lineariseE (tuple : List Form) (weights : List E) (hw : weights.length = 16)
    (sent : Array (Option E)) {pattern : Array Bool} (hp : sent.map Option.isSome = pattern) :
    (lineariseE tuple weights sent).2.isEmpty = (lineariseColsE tuple 16 pattern).isEmpty := by
  have h := lineariseE_cols tuple weights sent
  rw [hw, hp] at h
  rw [← List.isEmpty_map (f := Prod.fst), h, Array.isEmpty_toList]

variable {m : Type → Type} [Monad m] [LawfulMonad m] in
/-- **`table_part` reads `tableReadsE t` values**, then is `tablePartE`. -/
theorem tablePart_eq (t : KeccakVm.Table) (logHeight : Nat) (weights : List E) (hw : weights.length = 16)
    (beta : E) (point : List E) :
    (tablePart t logHeight weights beta point : ChannelM m (TablePart E × List (Relation E))) =
      (fun vals ↦ (tablePartE t logHeight weights beta point vals).1) <$>
        nextScalars (S := E) (M := ChannelM m) (tableReadsE t) := by
  unfold tablePart
  dsimp only
  rw [foldlM_reads _ (Channel.nextScalar (S := E) (M := ChannelM m))
    (fun (s : Array (Option E) × Array (Relation E)) c v ↦
      (s.1.set! c (some v), s.2.push ⟨[term (.table t.opcode c) (point.take logHeight) 1], v⟩))
    (fun s c ↦ by obtain ⟨sent, rels⟩ := s; simp [equalRelation, map_eq_bind_pure_comp]),
    mapM_nextScalar, bind_map_left, tableReadsE, nextScalars_add]
  simp only [map_bind, map_pure, one_eq, pure_bind]
  refine nextScalars_bind_congr _ fun x hx ↦ ?_
  generalize hs : List.foldl _ (Array.replicate t.width none, #[]) ((sentColumns t).zip x) = st
  have hst : tableSentE t (point.take logHeight) x = st := hs
  have hp : st.1.map Option.isSome = sentPatternE t := hst ▸ pattern_tableSent t _ x hx
  rw [foldlM_reads_var _ (flushReadsE (sentPatternE t)) (flushStepE t (point.take logHeight) weights beta st.1)
    (fun s pp ↦ ?_)]
  · simp only [bind_map_left]
    refine bind_congr fun a ↦ ?_
    simp only [tablePartE, List.take_left' hx, List.drop_left' hx, hst]
  · obtain ⟨pull, push, rels⟩ := s
    obtain ⟨pulled, pushed⟩ := pp
    have e1 := isEmpty_lineariseE pulled weights hw st.1 hp
    have e2 := isEmpty_lineariseE (flushDifference pushed pulled) weights hw st.1 hp
    simp only [linearise_eq, pure_bind, e1, e2]
    unfold flushStepE flushReadsE
    simp only [e1, e2]
    cases h1 : (lineariseColsE pulled 16 (sentPatternE t)).isEmpty <;>
      cases h2 : (lineariseColsE (flushDifference pushed pulled) 16 (sentPatternE t)).isEmpty <;>
      simp [nextScalars_succ, nextScalars_zero]

end Pi1.Sound.Code

end

/-- info: 'Pi1.Sound.Code.tablePart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Code.tablePart_eq
