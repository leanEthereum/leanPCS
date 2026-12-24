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

theorem size_foldModify {α : Type} (n : ℕ) (idx : ℕ → ℕ) (f : ℕ → α → α) (t : Array α) :
    (Nat.fold n (fun i _ (t : Array α) ↦ t.modify (idx i) (f i)) t).size = t.size := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.fold_succ, Array.size_modify, ih]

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

end Batch

end Pi1.Complete

end
