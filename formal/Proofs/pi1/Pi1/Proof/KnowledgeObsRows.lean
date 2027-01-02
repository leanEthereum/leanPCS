module

public import Pi1.Proof.KnowledgeObsRun
public import Pi1.Proof.KnowledgeObsCheck
public import Pi1.Proof.Sound

/-!
# π1's row loop on its reads

The verifier's loop over the row variables reads one sumcheck round for each row variable and one cover for each table
after its last row variable. If each step of a loop is its reads and then `rowRead` (a round, and the cover of the
table that ends at it), the loop is all its reads and then the fold of the Spec's `rowStep` on them
(**`foldlM_rows`**). The reads' challenges and messages are those from challenge `8` on.
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Pi1.Proof.FiatShamir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Transcript (ChannelM)

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-! ## Reads -/

theorem mapM_range_add {α : Type} (R : ChannelM m α) (a : ℕ) : ∀ b : ℕ,
    (List.range (a + b)).mapM (fun _ ↦ R) = (do
      let x ← (List.range a).mapM fun _ ↦ R
      let y ← (List.range b).mapM fun _ ↦ R
      pure (x ++ y))
  | 0 => by simp
  | b + 1 => by
    simp only [← Nat.add_assoc, List.range_succ, List.mapM_append, mapM_range_add R a b, bind_assoc, pure_bind,
      List.append_assoc, List.mapM_cons, List.mapM_nil]

/-- Two continuations that agree on lists of `k` reads keep the reads' binds equal. -/
theorem reads_bind_congr {β : Type} (k : ℕ) {g g' : List (List E × E) → ChannelM m β}
    (h : ∀ l, l.length = k → g l = g' l) :
    ((List.range k).mapM fun _ ↦ plainRead (m := m) 3) >>= g =
      ((List.range k).mapM fun _ ↦ plainRead (m := m) 3) >>= g' := by
  obtain ⟨q, hq⟩ := outs_mapM (fun _ ↦ plainRead (m := m) 3) (fun _ ↦ outs_plainRead 3) (List.range k)
  rw [hq, bind_map_left, bind_map_left]
  exact bind_congr fun l ↦ h l.1 (l.2.1.trans List.length_range)

theorem round_eq_read (target : E) (k : ℕ) (point : List E) :
    (Spec.Pi1.round target k point : ChannelM m (E × List E)) =
      (fun p ↦ (roundVal target p.1 p.2, point ++ [p.2])) <$> plainRead k := by
  simp only [Spec.Pi1.round, plainRead, Pi1.Flock.sumList_eq, Pi1.Flock.add_eq, Pi1.Sound.Code.polyEval_eq,
    pure_bind, map_bind, map_pure, roundVal]

/-- **A sumcheck round of three values** is its read, then the Spec's round. -/
theorem round_read (target : E) (point : List E) :
    (Spec.Pi1.round target 3 point : ChannelM m (E × List E)) =
      (fun p ↦ (round target p.1 3 p.2, point ++ [p.2])) <$> plainRead 3 := by
  rw [round_eq_read]
  obtain ⟨q, hq⟩ := outs_plainRead (m := m) 3
  rw [hq, Functor.map_map, Functor.map_map]
  exact congrArg (· <$> q) (funext fun p ↦ by rw [roundVal_eq _ p.2 p.1.2])

/-! ## The cover on `E` -/

/-- Setting `g k` at `a + k` for each `k < n` gives `g (σ - a)` on `[a, a + n)` and keeps the rest. -/
theorem foldl_set (a : ℕ) (g : ℕ → E) (Z : List E) : ∀ n : ℕ,
    (List.range n).foldl (fun S k ↦ S.set (a + k) (g k)) Z =
      (List.range Z.length).map fun σ ↦ if a ≤ σ ∧ σ < a + n then g (σ - a) else Z.getD σ 0
  | 0 => by
    rw [List.range_zero, List.foldl_nil]
    conv_lhs => rw [Generic.eq_map_getD Z]
    exact List.map_congr_left fun σ _ ↦ (ite_eq_right (by omega)).symm
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_set a g Z n, List.foldl_cons, List.foldl_nil]
    refine List.ext_getElem (by simp) fun σ h1 h2 ↦ ?_
    simp only [List.getElem_set, List.getElem_map, List.getElem_range]
    split_ifs <;> first | rfl | omega | exact congrArg g (by omega)

/-- The verifier's fold of the slot weights is `fold`. -/
theorem map_fold (W : List E) (y : E) {n : ℕ} (hW : W.length = 2 ^ (n + 1)) :
    (List.range (2 ^ n)).map (fun k ↦ W[2 * k]! + y * (W[2 * k]! + W[2 * k + 1]!)) = fold W y := by
  rw [fold, hW, pow_succ, Nat.mul_div_cancel _ two_pos]
  simp only [Generic.getElem!_eq_getD]

/-- **The verifier's cover is `coverStep`'s.** The columns are the slot weights and the linear weights at the table's
slots, and the cover sets them back. -/
theorem cover_slots (Z : List E) (T : Keccak.Terminal) (a : ℕ) (even : List E) (xi : E) :
    (List.range 5).foldl (fun S k ↦ S.set (a + k) (((List.range 5).map (Keccak.cover
      (((List.range 5).map fun k ↦ Z.getD (a + k) 0 + ((List.range 5).map T.linear).getD k 0).getD · 0)
      (((List.range 5).map T.product).getD · 0) even xi).1).getD k 0)) Z =
    (List.range Z.length).map fun σ ↦ if a ≤ σ ∧ σ < a + 5 then
      (Keccak.cover (fun σ ↦ Z.getD (a + σ) 0 + T.linear σ) T.product even xi).1 (σ - a) else Z.getD σ 0 := by
  rw [foldl_set]
  refine List.map_congr_left fun σ _ ↦ ?_
  split_ifs with h
  · rw [Generic.getD_map_range _ (by omega)]
    simp only [Keccak.cover]
    rw [Generic.getD_map_range _ (by omega), Generic.getD_map_range _ (by omega)]
    refine congrArg (· + _) (congrArg (_ + ·) (Generic.sum_congr' 5 _ _ fun x hx ↦ ?_))
    rw [Generic.getD_map_range _ hx]
  · rfl

/-! ## The rows on their reads -/

variable (R : JointSum) (t0 : E)

/-- The reads' challenges from challenge `8` on. -/
def readsX (rs : List (List E × E)) : List E := List.replicate 8 0 ++ rs.map (·.2)

/-- The reads' values from challenge `8` on. -/
def readsSent (rs : List (List E × E)) (c : ℕ) : List E := (rs.getD (c - 8) default).1

/-- The verifier's target, row point and slot weights after `i` row rounds on the reads `rs`. -/
def rowsAt (i : ℕ) (rs : List (List E × E)) : E × List E × List E :=
  let st := R.rowState (readsX rs) (readsSent rs) t0 i
  (st.1, rowPoint R.packs (readsX rs) i, st.2)

/-- The reads of row round `i`, two if a table ends at it. -/
def readsAt (i : ℕ) : ℕ := if (R.packs.tables.find? (·.rowVars == i + 1)).isSome then 2 else 1

/-- Row round `i` on its reads `rs`, a round and then the cover of the table that ends at it. -/
def rowRead (i : ℕ) (st : E × List E × List E) (rs : List (List E × E)) : E × List E × List E :=
  let p := rs.getD 0 default
  let q := rs.getD 1 default
  let half := JointSum.roundStep p.1 p.2 (st.1, st.2.2)
  let r := st.2.1 ++ [p.2]
  match R.packs.tables.find? (·.rowVars == i + 1) with
  | none => (half.1, r, half.2)
  | some t =>
    let st := R.coverStep t (i + 1) r q.1 q.2 half
    (st.1, r, st.2)

variable {R t0}

/-- Row round `i` on the reads after those of the first `i` rows gives the state after `i + 1` rows. -/
theorem rowRead_rowsAt (hR : R.Fits) {i : ℕ} (hi : i < R.packs.rowVars)
    {rs rs' : List (List E × E)} (hrs : rs.length = R.packs.rowAt i - 8) (hrs' : rs'.length = readsAt R i) :
    rowRead R i (rowsAt R t0 i rs) rs' = rowsAt R t0 (i + 1) (rs ++ rs') := by
  have h8 := rowAt_zero (packs := R.packs) ▸ rowAt_le hR.packs (Nat.zero_le i)
  have hsucc := rowAt_succ hR.packs i
  have hx (c : ℕ) (hc : c < R.packs.rowAt i) :
      (readsX (rs ++ rs')).getD c 0 = (readsX rs).getD c 0 := by
    rw [readsX, readsX, List.map_append, ← List.append_assoc, List.getD_append _ _ _ _ (by simp; omega)]
  have hs (c : ℕ) (h8c : 8 ≤ c) (hc : c < R.packs.rowAt i) : readsSent (rs ++ rs') c = readsSent rs c := by
    rw [readsSent, readsSent, List.getD_append _ _ _ _ (by omega)]
  have hxj (j : ℕ) (hj : j < rs'.length) :
      (readsX (rs ++ rs')).getD (R.packs.rowAt i + j) 0 = (rs'.getD j default).2 := by
    rw [readsX, List.map_append, ← List.append_assoc, List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj, List.getElem_map]
    congr 2
    simp; omega
  have hsj (j : ℕ) (hj : j < rs'.length) : readsSent (rs ++ rs') (R.packs.rowAt i + j) = (rs'.getD j default).1 := by
    rw [readsSent, List.getD_append_right _ _ _ _ (by omega)]
    congr 2
    omega
  have hpt : rowPoint R.packs (readsX (rs ++ rs')) i = rowPoint R.packs (readsX rs) i :=
    List.map_congr_left fun k hk ↦ hx _ (rowAt_lt hR.packs (List.mem_range.mp hk))
  have hst : R.rowState (readsX (rs ++ rs')) (readsSent (rs ++ rs')) t0 i =
      R.rowState (readsX rs) (readsSent rs) t0 i :=
    R.rowState_congr_rows _ _ t0 hR i hi.le (fun c _ hc ↦ hx c hc) hs
  have h0 : 0 < rs'.length := by rw [hrs', readsAt]; split_ifs <;> omega
  have hx0 : (readsX (rs ++ rs')).getD (R.packs.rowAt i) 0 = (rs'.getD 0 default).2 := by
    simpa using hxj 0 h0
  have hs0 : readsSent (rs ++ rs') (R.packs.rowAt i) = (rs'.getD 0 default).1 := by simpa using hsj 0 h0
  simp only [rowsAt, R.rowState_succ, rowPoint_succ, hpt, hst, JointSum.rowStep_eq, rowRead, hx0, hs0]
  cases hf : R.packs.tables.find? (·.rowVars == i + 1) with
  | none => rfl
  | some t =>
    have h1 : 1 < rs'.length := by simp [hrs', readsAt, hf]
    dsimp only
    rw [hxj 1 h1, hsj 1 h1, point_take _ _ hi, rowPoint_succ, hpt, hx0]

/-- **The row loop is its reads, then the rows' fold**, if each step is its reads and then `rowRead`. -/
theorem foldlM_rows (hR : R.Fits) (f : E × List E × List E → ℕ → ChannelM m (E × List E × List E))
    (hf : ∀ i < R.packs.rowVars, ∀ rs, f (rowsAt R t0 i rs) i =
      (fun rs' ↦ rowRead R i (rowsAt R t0 i rs) rs') <$>
        (List.range (readsAt R i)).mapM fun _ ↦ plainRead 3) :
    ∀ n ≤ R.packs.rowVars, (List.range n).foldlM f (t0, [], []) =
      (fun rs ↦ rowsAt R t0 n rs) <$> (List.range (R.packs.rowAt n - 8)).mapM fun _ ↦ plainRead 3
  | 0, _ => by simp [rowAt_zero, rowsAt, JointSum.rowState, rowPoint]
  | n + 1, hn => by
    have hsucc := rowAt_succ hR.packs n
    rw [List.range_succ, List.foldlM_append, foldlM_rows hR f hf n (by omega), bind_map_left,
      show R.packs.rowAt (n + 1) - 8 = R.packs.rowAt n - 8 + readsAt R n by
        have := rowAt_zero (packs := R.packs) ▸ rowAt_le hR.packs (Nat.zero_le n)
        unfold readsAt; split_ifs <;> simp_all <;> omega,
      mapM_range_add, map_bind]
    refine reads_bind_congr _ fun rs hrs ↦ ?_
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
    rw [hf n (by omega), map_bind, map_eq_bind_pure_comp]
    refine reads_bind_congr _ fun rs' hrs' ↦ ?_
    rw [Function.comp_apply, map_pure, rowRead_rowsAt hR (by omega) hrs hrs']

end Pi1.Proof.Knowledge

end
