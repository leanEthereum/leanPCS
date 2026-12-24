-- New here: the prover's batching sumcheck (`batchProve`) against the verifier's `batch`, on the stream it writes.
module

public import Pi1.Complete.Core.Batch.Rounds

/-!
# The batch, prover and verifier

`Spec.Pi1.Prover.batchProve` on the combined claims: its tables at the start (`tables0`: each claim's weight table
and stack zero-extended to the longest stack), their sum of products (`prodOf`, coefficients `λ^k`), its target
(`batchTargetE`). **`batch_sync`**: when the target is the sum of products at the empty point (the claims' values hold
of the weights and stacks), the prover makes its point and values, and the verifier's `batch` (`Spec.Pi1.batch`) at
the reader of what it wrote returns `batchEndE`'s openings at that point with the sumcheck's claim `P.T` there,
requiring `batchEndE`'s terminal zero; the values are the stacks' folds at their own variables.
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 UniSound UniStatement Finset Pi1.Sound.Code

section Batch

variable (combined : List (Commitment × Combined E)) (layouts : List (Commitment × StackLayout))
  (ringMap : List E) (lambda : E) (stk : Commitment → Array K)

/-- A commitment's layout (`batchProve`'s `layoutOf`). -/
def layoutOf (c : Commitment) : StackLayout := ((layouts.find? (·.1 == c)).map (·.2)).getD default

/-- A table zero-extended to `2^V` words. -/
def extendTo (V : ℕ) (t : Array E) : Array E := t ++ Array.replicate (2 ^ V - t.size) (0 : E)

/-- **The batch's tables at the start** (`batchProve`'s `tables`). -/
def tables0 : Spec.Pi1.Prover.BatchTables :=
  ⟨(combined.map fun (c, claim) ↦
      extendTo (batchVarsOf layouts) (Spec.Pi1.Prover.weightTable claim (layoutOf layouts c) ringMap)).toArray,
    (combined.map fun (c, _) ↦ extendTo (batchVarsOf layouts) ((stk c).map ofK)).toArray,
    (combined.map fun (c, _) ↦ (layoutOf layouts c).vars).toArray, Array.replicate combined.length 0⟩

/-- The scales `λ^k`. -/
def scalesOf : List E := (List.range combined.length).map fun k ↦ lambda ^ k

/-- **The batch's sum of products**: the tables at the start, the coefficients `λ^k`. -/
def prodOf : ProdSum :=
  ⟨batchVarsOf layouts, combined.length, fun k ↦ lambda ^ k,
    fun k u ↦ ((tables0 combined layouts ringMap stk).weights.getD k #[]).getD u 0,
    fun k u ↦ ((tables0 combined layouts ringMap stk).stacks.getD k #[]).getD u 0⟩

/-- `batchProve`, its lets named. -/
theorem batchProve_eq (π : KeccakState → Id KeccakState) :
    Spec.Pi1.Prover.batchProve π combined layouts ringMap lambda stk = (do
      let some (t, point, _) ← Spec.Pi1.Prover.batchRounds π (scalesOf combined lambda) (batchVarsOf layouts)
          (batchVarsOf layouts) (tables0 combined layouts ringMap stk, [],
            ((combined.zip (scalesOf combined lambda)).foldl (fun acc ((_, claim), s) ↦ acc + s * claim.value) 0))
        | pure none
      sendAll t.values.toList
      pure (some (point, t.values.toList))) := rfl

/-! ## Sizes -/

/-- A fold of `modify` steps keeps the array's size. -/
theorem size_foldModify {α : Type} (n : ℕ) (idx : ℕ → ℕ) (f : ℕ → α → α) (t : Array α) :
    (Nat.fold n (fun i _ (t : Array α) ↦ t.modify (idx i) (f i)) t).size = t.size := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.fold_succ, Array.size_modify, ih]

/-- `addScaledAt` keeps the array's size. -/
theorem size_addScaledAt (t : Array E) (off : ℕ) (s : E) (v : Array E) :
    (Spec.Pi1.Prover.addScaledAt t off s v).size = t.size :=
  size_foldModify v.size (off + ·) (fun i x ↦ x + s * v.getD i 0) t

theorem size_foldl_limbs (l : List (ℕ × ℕ × ℕ)) (f : ℕ × ℕ × ℕ → E) (tb : Array E) (t : Array E) :
    (l.foldl (fun table (x : ℕ × ℕ × ℕ) ↦ Spec.Pi1.Prover.addScaledAt table x.2.2 (f x) tb) t).size = t.size := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih, size_addScaledAt]

theorem size_foldl_fst {α β γ : Type} (l : List γ) (f : Array α × β → γ → Array α × β)
    (hf : ∀ acc x, (f acc x).1.size = acc.1.size) (acc : Array α × β) : (l.foldl f acc).1.size = acc.1.size := by
  induction l generalizing acc with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih, hf]

/-- **A weight table has its stack's `2^vars` words.** -/
theorem size_weightTable (claim : Combined E) (layout : StackLayout) (rm : List E) :
    (Spec.Pi1.Prover.weightTable claim layout rm).size = 2 ^ layout.vars := by
  unfold Spec.Pi1.Prover.weightTable
  dsimp only
  rw [size_foldl_fst]
  · simp
  · intro acc x
    obtain ⟨column, p, twist, coefficient⟩ := x
    cases column <;> dsimp only <;>
      first
        | exact size_foldModify _ _ _ _
        | (split <;> dsimp only <;> exact size_foldl_limbs _ _ _ _)

theorem le_foldl_max {α : Type} (f : α → ℕ) : ∀ (l : List α) (m : ℕ),
    m ≤ l.foldl (fun m x ↦ max m (f x)) m ∧ ∀ x ∈ l, f x ≤ l.foldl (fun m x ↦ max m (f x)) m
  | [], m => ⟨le_rfl, by simp⟩
  | y :: l, m => by
    obtain ⟨h1, h2⟩ := le_foldl_max f l (max m (f y))
    refine ⟨(le_max_left _ _).trans h1, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx

/-- **Every layout has at most the batch's variables.** -/
theorem layoutOf_le (c : Commitment) : (layoutOf layouts c).vars ≤ batchVarsOf layouts := by
  unfold layoutOf batchVarsOf
  cases hf : layouts.find? (·.1 == c) with
  | none => exact Nat.zero_le _
  | some x =>
    exact (le_foldl_max (fun x : Commitment × StackLayout ↦ x.2.vars) layouts 0).2 x (List.mem_of_find?_eq_some hf)

theorem target_gen : ∀ (l : List (Commitment × Combined E)) (j : ℕ) (a : E),
    (l.foldl (fun (acc : E × E) (x : Commitment × Combined E) ↦ (acc.1 + acc.2 * x.2.value, acc.2 * lambda))
      (a, lambda ^ j)).1 =
    (l.zip ((List.range' j l.length).map fun k ↦ lambda ^ k)).foldl
      (fun acc (x : (Commitment × Combined E) × E) ↦ acc + x.2 * x.1.2.value) a
  | [], _, _ => rfl
  | x :: l, j, a => by
    rw [List.foldl_cons, List.length_cons, List.range'_succ, List.map_cons, List.zip_cons_cons, List.foldl_cons,
      ← target_gen l (j + 1), pow_succ]

/-- **The prover's target is the verifier's** (`batchTargetE`). -/
theorem target_eq :
    (combined.zip (scalesOf combined lambda)).foldl (fun acc ((_, claim), s) ↦ acc + s * claim.value) 0 =
      batchTargetE combined lambda := by
  unfold batchTargetE scalesOf
  rw [show ((0 : E), (1 : E)) = (0, lambda ^ 0) by simp, target_gen, List.range_eq_range']

/-- Entry `k` of a mapped list's array is `f` of entry `k` of the list. -/
theorem getD_toArray_map {α β : Type} (l : List α) (f : α → β) (k : ℕ) (d : β) (hk : k < l.length) :
    (l.map f).toArray.getD k d = f (l.get ⟨k, hk⟩) := by
  simp [Array.getD_eq_getD_getElem?, hk]

/-- **The tables at the start are `prodOf`'s**, given each stack's `2^vars` words and positive variables. -/
theorem tabsAt_tables0 (hsize : ∀ x ∈ combined, (stk x.1).size = 2 ^ (layoutOf layouts x.1).vars) :
    TabsAt (prodOf combined layouts ringMap lambda stk) [] (tables0 combined layouts ringMap stk) := by
  have hV := layoutOf_le layouts
  have hext : ∀ (t : Array E) (v : ℕ), t.size = 2 ^ v → v ≤ batchVarsOf layouts →
      (extendTo (batchVarsOf layouts) t).size = 2 ^ batchVarsOf layouts := fun t v ht hv ↦ by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hv
    simp [extendTo, ht]; omega
  refine ⟨by simp [prodOf], by simp [tables0, prodOf], by simp [tables0, prodOf], by simp [tables0, prodOf],
    by simp [tables0, prodOf], fun k hk ↦ ?_, fun k hk ↦ ?_, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
    fun k _ h0 h1 ↦ absurd h1 (by simp only [List.length_nil]; omega)⟩
  · simp only [prodOf] at hk ⊢
    simp only [tables0, List.length_nil, Nat.sub_zero]
    rw [getD_toArray_map _ _ _ _ hk]
    exact hext _ _ (size_weightTable _ _ _) (hV _)
  · simp only [prodOf] at hk ⊢
    simp only [tables0, List.length_nil, Nat.sub_zero]
    rw [getD_toArray_map _ _ _ _ hk]
    exact hext _ (layoutOf layouts (combined.get ⟨k, hk⟩).1).vars
      (by rw [Array.size_map]; exact hsize _ (List.get_mem _ _)) (hV _)

/-- **The batch, prover and verifier**: when the verifier's target is the sum of products at the empty point, the
prover makes a point of every variable and the stacks' values (each its stack's fold at its own variables); it writes
bytes `B` that the verifier's `batch` reads at the reader of the stream, returning `batchEndE`'s openings at that point
with the claim `P.T` there and requiring `batchEndE`'s terminal zero. -/
theorem batch_sync (g : KeccakState → KeccakState) (c : KeccakChannel) (hc : Written c)
    (hsize : ∀ x ∈ combined, (stk x.1).size = 2 ^ (layoutOf layouts x.1).vars)
    (hpos : ∀ x ∈ combined, 0 < (layoutOf layouts x.1).vars)
    (htarget : batchTargetE combined lambda = (prodOf combined layouts ringMap lambda stk).T []) :
    ∃ (point values : List E) (c' : KeccakChannel) (B : Bytes),
      (Spec.Pi1.Prover.batchProve (permOf g) combined layouts ringMap lambda stk).run c =
        pure (some (point, values), c') ∧
      Written c' ∧ c'.stream.toList = c.stream.toList ++ B ∧ point.length = batchVarsOf layouts ∧
      values.length = combined.length ∧
      (∀ k (hk : k < combined.length), values.getD k 0 = foldAll ((prodOf combined layouts ringMap lambda stk).B k)
        (point.take (layoutOf layouts (combined.get ⟨k, hk⟩).1).vars) 0) ∧
      ∀ (rest : Bytes) (Z : Array E),
        runC (batch combined layouts ringMap lambda : ChannelM Id _) (permOf g) (R c (B ++ rest) Z) =
          pure (.ok (batchEndE combined layouts ringMap lambda point
              ((prodOf combined layouts ringMap lambda stk).T point) values).1,
            R c' rest (Z.push (batchEndE combined layouts ringMap lambda point
              ((prodOf combined layouts ringMap lambda stk).T point) values).2)) := by
  set P := prodOf combined layouts ringMap lambda stk
  have hs : ∀ k < P.n, (scalesOf combined lambda).getD k 0 = P.coef k := fun k hk ↦ by
    simp [scalesOf, prodOf, P] at hk ⊢; simp [hk]
  obtain ⟨t', r, cR, BR, recs, hrun, hT, hvars, hr, hcR, hstr, hread, hpt, hcl⟩ :=
    rounds_sync g (scalesOf combined lambda) hs (tables0 combined layouts ringMap stk)
      (tabsAt_tables0 combined layouts ringMap lambda stk hsize) c hc
  set vals := t'.values.toList
  have hvl : vals.length = combined.length := by simp [vals, hT.nvalues, P, prodOf]
  refine ⟨r, vals, cR.write (scalarsBytes vals), BR ++ scalarsBytes vals, ?_, hcR.write _, ?_, hr, hvl,
    fun k hk ↦ ?_, fun rest Z ↦ ?_⟩
  · rw [batchProve_eq, target_eq, htarget, StateT.run_bind]
    change (Spec.Pi1.Prover.batchRounds (permOf g) (scalesOf combined lambda) P.vars P.vars
      (tables0 combined layouts ringMap stk, [], P.T [])).run c >>= _ = _
    rw [hrun]
    simp only [pure_bind, StateT.run_bind, sendAll_run]
    rfl
  · rw [write_stream, hstr, List.append_assoc]
  · have hk' : k < P.n := by simp [P, prodOf, hk]
    have hvk : t'.vars.getD k 0 = (layoutOf layouts (combined.get ⟨k, hk⟩).1).vars := by
      rw [hvars]; simp only [tables0]; rw [getD_toArray_map _ _ _ _ hk]
    rw [show vals.getD k 0 = t'.values.getD k 0 by simp [vals, Array.getD_eq_getD_getElem?],
      hT.vals k hk' (by rw [hvk]; exact hpos _ (List.get_mem _ _))
        (by rw [hvk, hr]; exact layoutOf_le layouts _), hvk]
  · rw [batch_eq, runC_bind, List.append_assoc]
    change runC (batchRoundsRead (m := Id) P.vars) (permOf g) (R c (BR ++ (scalarsBytes vals ++ rest)) Z) >>= _ = _
    rw [hread]
    simp only [pure_bind]
    rw [runC_bind, ← hvl, runC_nextScalars_R g hcR vals rest Z]
    simp only [pure_bind]
    rw [show (sumcheckPairsE (batchTargetE combined lambda) 2 (batchVarsOf layouts) recs).1 = r from
      by rw [htarget]; exact hpt, show (sumcheckPairsE (batchTargetE combined lambda) 2 (batchVarsOf layouts)
        recs).2.2 = P.T r from by rw [htarget]; exact hcl]
    rw [runC_bind, runC_requireZero]
    simp only [pure_bind, runC_pure]
    rfl

end Batch

end Pi1.Complete

end

/-- info: 'Pi1.Complete.batch_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.batch_sync
