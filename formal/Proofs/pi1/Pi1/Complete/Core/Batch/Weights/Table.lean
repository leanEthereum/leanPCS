-- New here: the prover's weight table (`Spec.Pi1.Prover.weightTable`) as the sum of its terms' entries.
module

public import Pi1.Complete.Core.Batch.Weights.Ring

/-!
# A weight table, term by term

`Spec.Pi1.Prover.weightTable` folds its claim's terms over a cache of eq tables (by point, length and twist).
Every cache entry is the table its key names (`rowTab`, `CacheOK`), so each word of the table is the sum over the
terms of the term's entry there (**`weightTable_getD`**, `termEntry`): a row term's coefficient times its limb's basis
element times its eq table's entry, on each of its limbs' blocks; a `q_flock` slot's coefficient times its point's
eq product at the slot's word of each row.
-/

@[expose] public section

namespace Pi1.Complete.Weights

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Finset

/-- **The eq table a cache key names** (`weightTable`'s `rowTable`, fresh). -/
def rowTab (claim : Combined E) (images : Array E) (p len twist : ℕ) : Array E :=
  if twist = ringTwist then (eqTable ((List.range len).map fun k ↦ (claim.points.getD p []).getD k 0)).map
      (applyLinear images)
  else eqTable (((List.range len).map fun k ↦ (claim.points.getD p []).getD k 0).map fun x ↦ Tower.frob x twist)

/-- `weightTable`'s `rowTable`. -/
def rowTableC (claim : Combined E) (images : Array E) (cache : List ((ℕ × ℕ × ℕ) × Array E)) (p len twist : ℕ) :
    Array E × List ((ℕ × ℕ × ℕ) × Array E) :=
  match cache.lookup (p, len, twist) with
  | some t => (t, cache)
  | none =>
    let point := claim.points.getD p []
    let coordinates := (List.range len).map fun k ↦ point.getD k 0
    let t := if twist = ringTwist then (eqTable coordinates).map (applyLinear images)
      else eqTable (coordinates.map fun x ↦ Tower.frob x twist)
    (t, cache ++ [((p, len, twist), t)])

/-- `weightTable`'s step on a term. -/
def wStep (claim : Combined E) (layout : StackLayout) (images : Array E) (qflockVars qflockOffset : ℕ) :
    Array E × List ((ℕ × ℕ × ℕ) × Array E) → Column × ℕ × ℕ × E → Array E × List ((ℕ × ℕ × ℕ) × Array E)
  | (table, cache), (column, p, twist, coefficient) =>
    match column with
    | .qflockSlot j =>
      let point := claim.points.getD p []
      let slotBits := qflockVars - point.length
      let e := eqTable point
      (Nat.fold e.size (fun m _ t ↦
        t.modify (qflockOffset + j + 2 ^ slotBits * m) (· + coefficient * e.getD m 0)) table, cache)
    | _ =>
      let limbs := layout.limbs column
      let len := (limbs.head?.map (·.2.1)).getD 0
      let (t, cache) := rowTableC claim images cache p len twist
      (limbs.foldl (fun table (limb, _, offset) ↦
        addScaledAt table offset (coefficient * limbBasisE.getD limb 0) t) table, cache)

/-- `q_flock`'s variables and offset in a layout (`weightTable`'s). -/
def qfOf (layout : StackLayout) : ℕ × ℕ := ((layout.limbs .qflock).head?.map fun (_, v, o) ↦ (v, o)).getD (0, 0)

theorem foldl_congr2 {α β : Type} (F G : α → β → α) (h : ∀ a b, F a b = G a b) (init : α) (l : List β) :
    l.foldl F init = l.foldl G init := by
  rw [show F = G from funext fun a ↦ funext fun b ↦ h a b]

/-- `weightTable` as the fold of `wStep`. -/
theorem weightTable_eq (claim : Combined E) (layout : StackLayout) (rm : List E) :
    weightTable claim layout rm = (claim.terms.foldl
      (wStep claim layout (linearImages (ringCoefficients rm)) (qfOf layout).1 (qfOf layout).2)
      (Array.replicate (2 ^ layout.vars) (0 : E), [])).1 := by
  unfold weightTable
  dsimp only
  rw [foldl_congr2 _ (wStep claim layout (linearImages (ringCoefficients rm)) (qfOf layout).1 (qfOf layout).2)
    fun acc tm ↦ ?_]
  obtain ⟨table, cache⟩ := acc
  obtain ⟨column, p, twist, coefficient⟩ := tm
  unfold wStep qfOf rowTableC
  cases column <;> rfl

/-! ## The cache -/

/-- **Every cache entry is the table its key names.** -/
def CacheOK (claim : Combined E) (images : Array E) (cache : List ((ℕ × ℕ × ℕ) × Array E)) : Prop :=
  ∀ x ∈ cache, x.2 = rowTab claim images x.1.1 x.1.2.1 x.1.2.2

theorem rowTableC_ok (claim : Combined E) (images : Array E) (cache : List ((ℕ × ℕ × ℕ) × Array E))
    (h : CacheOK claim images cache) (p len twist : ℕ) :
    (rowTableC claim images cache p len twist).1 = rowTab claim images p len twist ∧
      CacheOK claim images (rowTableC claim images cache p len twist).2 := by
  unfold rowTableC
  split
  · rename_i t hl
    exact ⟨h _ (Pi1.Ids.lookup_mem hl), h⟩
  · refine ⟨rfl, fun x hx ↦ ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact h x hx
    · rw [List.mem_singleton] at hx
      subst hx
      rfl

/-! ## Entries -/

/-- `Nat.fold` of `modify`s adding `g i` at `f i`, read at `u`. -/
theorem foldModify_getD (f : ℕ → ℕ) (g : ℕ → E) (u : ℕ) :
    ∀ (n : ℕ) (t : Array E), u < t.size →
      (Nat.fold n (fun i _ (t : Array E) ↦ t.modify (f i) (· + g i)) t).getD u 0 =
        t.getD u 0 + ∑ i ∈ range n, (if f i = u then g i else 0)
  | 0, t, _ => by simp
  | n + 1, t, hu => by
    rw [Nat.fold_succ, FlockSound.Uni.getD_modify _ _ _ _ _ (by rw [size_foldModify]; exact hu),
      foldModify_getD f g u n t hu, Finset.sum_range_succ]
    split_ifs <;> simp [add_assoc]

/-- `addScaledAt` over limbs, read at `u`. -/
theorem foldl_limbs_getD (F : Array E → ℕ × ℕ × ℕ → Array E) (s : ℕ × ℕ × ℕ → E) (tb : Array E) (u : ℕ)
    (hF : ∀ t x, F t x = addScaledAt t x.2.2 (s x) tb) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (t : Array E), u < t.size →
      (l.foldl F t).size = t.size ∧
      (l.foldl F t).getD u 0 =
        t.getD u 0 + (l.map fun x ↦ if x.2.2 ≤ u ∧ u < x.2.2 + tb.size then s x * tb.getD (u - x.2.2) 0
          else 0).sum
  | [], t, _ => by simp
  | x :: l, t, hu => by
    have hs : (F t x).size = t.size := by rw [hF, size_addScaledAt]
    obtain ⟨h1, h2⟩ := foldl_limbs_getD F s tb u hF l (F t x) (by rw [hs]; exact hu)
    rw [List.foldl_cons, h1, hs, h2, hF, addScaledAt_getD _ _ _ _ _ hu, List.map_cons, List.sum_cons, add_assoc]
    exact ⟨rfl, rfl⟩

/-- **A term's entry** at word `u`: a slot's coefficient times its point's eq product where `u` is the slot's word of
a row; a row term's, on each limb's block, its coefficient times the limb's basis element times its eq table. -/
def termEntry (claim : Combined E) (layout : StackLayout) (images : Array E) (tm : Column × ℕ × ℕ × E) (u : ℕ) :
    E :=
  match tm.1 with
  | .qflockSlot j =>
    let point := claim.points.getD tm.2.1 []
    ∑ m ∈ range (2 ^ point.length), (if (qfOf layout).2 + j + 2 ^ ((qfOf layout).1 - point.length) * m = u then
      tm.2.2.2 * eqProd point m else 0)
  | col =>
    let t := rowTab claim images tm.2.1 (Pi1.Ids.lv layout col) tm.2.2.1
    ((layout.limbs col).map fun x ↦ if x.2.2 ≤ u ∧ u < x.2.2 + t.size then
      tm.2.2.2 * limbBasisE.getD x.1 0 * t.getD (u - x.2.2) 0 else 0).sum

theorem lv_eq (layout : StackLayout) (col : Column) :
    ((layout.limbs col).head?.map (·.2.1)).getD 0 = Pi1.Ids.lv layout col := rfl

theorem wStep_row (claim : Combined E) (layout : StackLayout) (images : Array E) (qv qo : ℕ) (table : Array E)
    (cache : List ((ℕ × ℕ × ℕ) × Array E)) (column : Column) (p twist : ℕ) (coefficient : E)
    (hcol : ∀ j, column ≠ .qflockSlot j) :
    wStep claim layout images qv qo (table, cache) (column, p, twist, coefficient) =
      ((layout.limbs column).foldl (fun table (x : ℕ × ℕ × ℕ) ↦ addScaledAt table x.2.2
        (coefficient * limbBasisE.getD x.1 0) (rowTableC claim images cache p (Pi1.Ids.lv layout column) twist).1)
        table, (rowTableC claim images cache p (Pi1.Ids.lv layout column) twist).2) := by
  unfold wStep
  cases column <;> first | exact absurd rfl (hcol _) | rfl

theorem termEntry_row (claim : Combined E) (layout : StackLayout) (images : Array E) (tm : Column × ℕ × ℕ × E)
    (u : ℕ) (hcol : ∀ j, tm.1 ≠ .qflockSlot j) :
    termEntry claim layout images tm u =
      ((layout.limbs tm.1).map fun x ↦
        if x.2.2 ≤ u ∧ u < x.2.2 + (rowTab claim images tm.2.1 (Pi1.Ids.lv layout tm.1) tm.2.2.1).size then
          tm.2.2.2 * limbBasisE.getD x.1 0 *
            (rowTab claim images tm.2.1 (Pi1.Ids.lv layout tm.1) tm.2.2.1).getD (u - x.2.2) 0 else 0).sum := by
  obtain ⟨column, p, twist, coefficient⟩ := tm
  unfold termEntry
  cases column <;> first | exact absurd rfl (hcol _) | rfl

/-- **A step adds its term's entry**, keeps the size and the cache's invariant. -/
theorem wStep_getD (claim : Combined E) (layout : StackLayout) (images : Array E)
    (acc : Array E × List ((ℕ × ℕ × ℕ) × Array E)) (h : CacheOK claim images acc.2) (tm : Column × ℕ × ℕ × E)
    (u : ℕ) (hu : u < acc.1.size) :
    (wStep claim layout images (qfOf layout).1 (qfOf layout).2 acc tm).1.size = acc.1.size ∧
    CacheOK claim images (wStep claim layout images (qfOf layout).1 (qfOf layout).2 acc tm).2 ∧
    (wStep claim layout images (qfOf layout).1 (qfOf layout).2 acc tm).1.getD u 0 =
      acc.1.getD u 0 + termEntry claim layout images tm u := by
  obtain ⟨table, cache⟩ := acc
  obtain ⟨column, p, twist, coefficient⟩ := tm
  by_cases hs : ∃ j, column = .qflockSlot j
  · obtain ⟨j, rfl⟩ := hs
    refine ⟨size_foldModify _ _ _ _, h, ?_⟩
    show (Nat.fold (eqTable (claim.points.getD p [])).size (fun m _ (t : Array E) ↦ t.modify
      ((qfOf layout).2 + j + 2 ^ ((qfOf layout).1 - (claim.points.getD p []).length) * m)
      (· + coefficient * (eqTable (claim.points.getD p [])).getD m 0)) table).getD u 0 = _
    rw [foldModify_getD (fun m ↦ (qfOf layout).2 + j + 2 ^ ((qfOf layout).1 - (claim.points.getD p []).length) * m)
      (fun m ↦ coefficient * (eqTable (claim.points.getD p [])).getD m 0) u _ table hu, size_eqTable]
    show _ = table.getD u 0 + ∑ m ∈ range (2 ^ (claim.points.getD p []).length), _
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [eqTable_getD _ _ (Finset.mem_range.mp hm)]
  · have hcol : ∀ j, column ≠ .qflockSlot j := fun j hj ↦ hs ⟨j, hj⟩
    obtain ⟨h1, h2⟩ := rowTableC_ok claim images cache h p (Pi1.Ids.lv layout column) twist
    rw [wStep_row _ _ _ _ _ _ _ _ _ _ _ hcol]
    obtain ⟨s1, s2⟩ := foldl_limbs_getD _ (fun x ↦ coefficient * limbBasisE.getD x.1 0)
      (rowTableC claim images cache p (Pi1.Ids.lv layout column) twist).1 u (fun _ _ ↦ rfl) _ table hu
    refine ⟨s1, h2, ?_⟩
    rw [s2, termEntry_row _ _ _ _ _ hcol, h1]

/-- **The fold of the steps**: each word is the sum of the terms' entries. -/
theorem foldl_wStep (claim : Combined E) (layout : StackLayout) (images : Array E) (u : ℕ) :
    ∀ (terms : List (Column × ℕ × ℕ × E)) (acc : Array E × List ((ℕ × ℕ × ℕ) × Array E)),
      CacheOK claim images acc.2 → u < acc.1.size →
      (terms.foldl (wStep claim layout images (qfOf layout).1 (qfOf layout).2) acc).1.getD u 0 =
        acc.1.getD u 0 + (terms.map fun tm ↦ termEntry claim layout images tm u).sum
  | [], _, _, _ => by simp
  | tm :: terms, acc, h, hu => by
    obtain ⟨s1, s2, s3⟩ := wStep_getD claim layout images acc h tm u hu
    rw [List.foldl_cons, foldl_wStep claim layout images u terms _ s2 (by rw [s1]; exact hu), s3,
      List.map_cons, List.sum_cons, add_assoc]

/-- **A weight table's word** is the sum of its terms' entries. -/
theorem weightTable_getD (claim : Combined E) (layout : StackLayout) (rm : List E) (u : ℕ)
    (hu : u < 2 ^ layout.vars) :
    (weightTable claim layout rm).getD u 0 =
      (claim.terms.map fun tm ↦ termEntry claim layout (linearImages (ringCoefficients rm)) tm u).sum := by
  rw [weightTable_eq, foldl_wStep claim layout _ u claim.terms _ (fun _ h ↦ by simp at h) (by simpa using hu)]
  simp [Array.getD_eq_getD_getElem?, hu]

end Pi1.Complete.Weights

end

/-- info: 'Pi1.Complete.Weights.weightTable_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Weights.weightTable_getD
