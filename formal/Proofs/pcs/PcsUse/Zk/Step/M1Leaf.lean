module

public import PcsUse.Zk.Step.M1Defs
import LeanVM.Protocol.Compile.Rom.Encoding

/-!
# A leaf that is not opened is hidden

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/M1Leaf.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

Given that the honest table's strategy reaches a move after a history that is not bad
(`LeafBad`), or follows it to its end, bytes that the history does not send for the tree of
level `0` are those of a leaf of one of the masks with probability at most `leafProb`
(`leaf_reaches_le`, `leaf_follows_le`): the words `ZkLayout.rowBlock` of each such
leaf are uniform.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`, `[ZkLayoutFacts]`, `[ZkLayoutM2]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts] [ZkLayoutM2]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script stackWordFast stackCodes)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## A shifted event is rare, given an event that the shifts keep -/

/-- **A shifted event is rare, given an event that the shifts keep.** If each map of a family
indexed by `T` keeps a law and an event `C`, and at most one of them sends a given value into an
event `bad`, then `bad` has probability at most `1 / |T|` given `C`. -/
theorem prEvent_shift_cond_le {α T : Type} [Fintype T] (law : ProbComp α) (f : T → α → α)
    (hf : ∀ t, f t <$> law =ᵈ law) (C bad : α → Prop) (hC : ∀ t a, C (f t a) ↔ C a)
    (huniq : ∀ a t t', bad (f t a) → bad (f t' a) → t = t') :
    Fintype.card T * Pr{let a ← law}[C a ∧ bad a] ≤ Pr{let a ← law}[C a] := by
  classical
  have hterm : ∀ t, Pr{let a ← law}[C a ∧ bad a] =
      ∑' a, if C a ∧ bad (f t a) then Pr{let y ← law}[y = a] else 0 := fun t ↦ by
    rw [← (hf t).prEvent_eq fun a ↦ C a ∧ bad a, prEvent_map, prEvent_eq_tsum_ite]
    exact tsum_congr fun a ↦ by simp only [hC]
  have hsum : ∀ a, (∑ t : T, if C a ∧ bad (f t a) then Pr{let y ← law}[y = a] else 0) ≤
      if C a then Pr{let y ← law}[y = a] else 0 := fun a ↦ by
    by_cases hCa : C a
    · simp only [hCa, true_and, ↓reduceIte]
      by_cases h : ∃ t₀, bad (f t₀ a)
      · obtain ⟨t₀, ht₀⟩ := h
        rw [Finset.sum_eq_single t₀ (fun t _ hne ↦ by
          have : ¬ bad (f t a) := fun hb ↦ hne (huniq a t t₀ hb ht₀)
          simp [this]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [ht₀]
      · rw [Finset.sum_eq_zero fun t _ ↦ by
          have : ¬ bad (f t a) := fun hb ↦ h ⟨t, hb⟩
          simp [this]]
        exact zero_le
    · simp [hCa]
  calc (Fintype.card T : ℝ≥0∞) * Pr{let a ← law}[C a ∧ bad a]
      = ∑ _t : T, Pr{let a ← law}[C a ∧ bad a] := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ t : T, ∑' a, if C a ∧ bad (f t a) then Pr{let y ← law}[y = a] else 0 :=
        Finset.sum_congr rfl fun t _ ↦ hterm t
    _ = ∑' a, ∑ t : T, if C a ∧ bad (f t a) then Pr{let y ← law}[y = a] else 0 :=
        (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ ≤ ∑' a, if C a then Pr{let y ← law}[y = a] else 0 := tsum_le_tsum hsum
    _ = Pr{let a ← law}[C a] := (prEvent_eq_tsum_ite law C).symm

/-! ## The rows of a table and the leaves of the masks -/

/-- The row of level `0` of a table of `2^(n + 2)` words at a position. -/
def rowAt (n logInvRate : Nat) (t : Vector K (2 ^ (n + 2))) (x : Nat) : List K :=
  stackWordFast (n + 2) logInvRate t.toArray x

/-- The leaf of the table of the data and masks at a position: the bytes of its row. -/
def leafOf (n logInvRate : Nat) (data : Vector K (ZkLayout.dataLen n)) (m : Vector K (2 ^ (n + 2)))
    (x : Nat) : Bytes :=
  rowBytes (rowAt n logInvRate (ZkLayout.table data m) x)

theorem rowAt_length (n logInvRate : Nat) (t : Vector K (2 ^ (n + 2))) (x : Nat) :
    (rowAt n logInvRate t x).length = 64 := by
  simp [rowAt, stackWordFast, stackWordFast.stackWordOf]

/-- Rows of two sums with one first table are equal only if the rows of the second tables are. -/
theorem rowAt_add_cancel {n logInvRate : Nat} (a b b' : Vector K (2 ^ (n + 2))) (x : Nat)
    (h : rowAt n logInvRate (addWords a b) x = rowAt n logInvRate (addWords a b') x) :
    rowAt n logInvRate b x = rowAt n logInvRate b' x := by
  simp only [rowAt, stackWordFast, stackWordFast.stackWordOf] at h ⊢
  refine congrArg List.reverse (List.map_congr_left fun u hu ↦ ?_)
  have hu' : u < 64 := by simpa using hu
  have h' := List.map_inj_left.1 (List.reverse_injective h) u hu
  rw [stackCodes_getD_add _ _ a b hu', stackCodes_getD_add _ _ a b' hu'] at h'
  exact add_left_cancel h'

/-- The table of the data and a sum of masks is the table of the data and the first masks plus
the table of no data and the second. -/
theorem table_add_masks {n : Nat} (data : Vector K (ZkLayout.dataLen n)) (m κ : Vector K (2 ^ (n + 2))) :
    ZkLayout.table data (addWords m κ) =
      addWords (ZkLayout.table data m) (ZkLayout.table (Vector.replicate _ 0) κ) := by
  rw [← table_add, addWords_zero]

/-- **Two shifts of the masks that give one leaf** have tables of no data with one row there. -/
theorem rowAt_eq_of_leafOf_eq {n logInvRate : Nat} (data : Vector K (ZkLayout.dataLen n))
    (m κ κ' : Vector K (2 ^ (n + 2))) (x : Nat)
    (h : leafOf n logInvRate data (addWords m κ) x = leafOf n logInvRate data (addWords m κ') x) :
    rowAt n logInvRate (ZkLayout.table (Vector.replicate _ 0) κ) x =
      rowAt n logInvRate (ZkLayout.table (Vector.replicate _ 0) κ') x := by
  have h' := Rom.flatMap_kBytes_inj (by rw [rowAt_length, rowAt_length]) h
  rw [table_add_masks, table_add_masks] at h'
  exact rowAt_add_cancel _ _ _ x h'

/-- A leaf of all the masks is the leaf of one of them at a position. -/
theorem exists_of_mem_allLeaves {n logInvRate : Nat} {data : Vector K (ZkLayout.dataLen n)}
    {ρ : List (Vector K (2 ^ (n + 2)))} {g : Bytes} (h : g ∈ allLeaves n logInvRate data ρ) :
    ∃ i < ρ.length, ∃ x < 2 ^ (n - 4 + logInvRate), ∃ m, ρ[i]? = some m ∧
      leafOf n logInvRate data m x = g := by
  obtain ⟨m, hm, hg⟩ := List.mem_flatMap.mp h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  simp only [plantedLeaves, leafContents, List.mem_map, List.mem_range] at hg
  obtain ⟨x, hx, rfl⟩ := hg
  exact ⟨i, hi, x, hx, ρ[i], List.getElem?_eq_getElem hi, rfl⟩

/-! ## Families of shifts that hide a leaf -/

/-- **A family of shifts of the masks `i` that hides the leaf `x` along a history**: at least
`2^1088` shifts, each of which keeps how the honest table's strategy is followed along the
history, and no two of which have tables of no data with one row at `x`. -/
def LeafFamily {n : Nat} (logInvRate : Nat) (data : Vector K (ZkLayout.dataLen n)) (τ : GHistory n)
    (i x : Nat) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (κ : T → Vector K (2 ^ (n + 2))),
    2 ^ 1088 ≤ Fintype.card T ∧
      (∀ t l, Same (gameStrategy (realPick n data) logInvRate l)
        (gameStrategy (realPick n data) logInvRate (l.modify i fun m ↦ addWords m (κ t))) τ) ∧
      ∀ t t', rowAt n logInvRate (ZkLayout.table (Vector.replicate _ 0) (κ t)) x =
        rowAt n logInvRate (ZkLayout.table (Vector.replicate _ 0) (κ t')) x → t = t'

/-- **The leaf `x` of the masks `i` is sent along a history**: where the honest table's strategy
reaches a move after the history, the history and the move send that leaf for the tree of level
`0`, and where it follows the history to its end, the history sends it. -/
def LeafSent {n : Nat} (logInvRate : Nat) (data : Vector K (ZkLayout.dataLen n)) (τ : GHistory n)
    (i x : Nat) : Prop :=
  ∀ l m, l[i]? = some m →
    (∀ q, (gameStrategy (realPick n data) logInvRate l).Reaches τ q →
      SentRowAt τ q (leafOf n logInvRate data m x)) ∧
    ∀ a, (gameStrategy (realPick n data) logInvRate l).Follows τ a →
      SentRow τ (leafOf n logInvRate data m x)

/-- **Shifts by masks of no data, free.** On an admitted layout, a family of at least `2^1088`
masks no two of which have tables of no data with one row at a given leaf
(`ZkLayoutFacts.freeRows`). -/
theorem free_family {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate) (x : Nat)
    (hx : x < 2 ^ (n - 4 + logInvRate)) :
    ∃ (T : Type) (_ : Fintype T) (κ : T → Vector K (2 ^ (n + 2))),
      2 ^ 1088 ≤ Fintype.card T ∧
        ∀ t t', rowAt n logInvRate (ZkLayout.table (Vector.replicate _ 0) (κ t)) x =
          rowAt n logInvRate (ZkLayout.table (Vector.replicate _ 0) (κ t')) x → t = t' :=
  ZkLayoutFacts.freeRows hvalid x hx

/-- **Shifts by masks of no data, invisible.** For challenges that are good with a leaf added to
their opened positions, a family of `2^1088` masks whose tables of no data are invisible, no two
with one row at that leaf. -/
theorem block_family {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate) (p : Vector E n)
    (z : List E) (coins : Level0Coins) (x : Nat)
    (hgood : ZkLayout.good n logInvRate p z { coins with queries := x :: coins.queries })
    (hx : x < 2 ^ (n - 4 + logInvRate))
    (hq : ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ x) :
    ∃ κ : (Fin 17 → K) → Vector K (2 ^ (n + 2)),
      (∀ b, Invisible (n + 2) logInvRate (ZkLayout.point p).toList z coins
        (ZkLayout.table (Vector.replicate _ 0) (κ b))) ∧
      ∀ b b', rowAt n logInvRate (ZkLayout.table (Vector.replicate _ 0) (κ b)) x =
        rowAt n logInvRate (ZkLayout.table (Vector.replicate _ 0) (κ b')) x → b = b' := by
  choose κ hinv hblock using fun b : Fin 17 → K ↦
    ZkLayoutFacts.moveBlock hvalid p z coins x hgood hx hq (List.ofFn b) (by simp)
  refine ⟨κ, hinv, fun b b' h ↦ List.ofFn_injective ?_⟩
  rw [← hblock b, ← hblock b']
  exact congrArg ZkLayout.rowBlock h

/-- There are at least `2^1088` values of 17 words. -/
theorem card_block : 2 ^ 1088 ≤ Fintype.card (Fin 17 → K) := by
  have h : Fintype.card (Fin 17 → K) = (2 ^ 64) ^ 17 := by
    rw [Fintype.card_fun, K.card, Fintype.card_fin]
  calc 2 ^ 1088 ≤ 2 ^ (64 * 17) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ = (2 ^ 64) ^ 17 := pow_mul 2 64 17
    _ = Fintype.card (Fin 17 → K) := h.symm

/-! ## The bound from the families -/

/-- **A leaf hidden by a family of shifts is hit rarely**, given an event that the shifts keep. -/
theorem leafFamily_le {n logInvRate : Nat} {data : Vector K (ZkLayout.dataLen n)} {τ : GHistory n}
    {i x : Nat} (hfam : LeafFamily logInvRate data τ i x)
    (C : List (Vector K (2 ^ (n + 2))) → Prop)
    (hC : ∀ l l', Same (gameStrategy (realPick n data) logInvRate l)
      (gameStrategy (realPick n data) logInvRate l') τ → (C l ↔ C l')) (g : Bytes) :
    Pr{let ρ ← masksLaw (n + 2)}[C ρ ∧ ∃ m, ρ[i]? = some m ∧
        leafOf n logInvRate data m x = g] ≤
      (2 ^ 1088 : ℝ≥0∞)⁻¹ * Pr{let ρ ← masksLaw (n + 2)}[C ρ] := by
  obtain ⟨T, _, κ, hcard, hsame, hinj⟩ := hfam
  have h := prEvent_shift_cond_le (masksLaw (n + 2))
    (fun (t : T) ρ ↦ ρ.modify i fun m ↦ addWords m (κ t))
    (fun t ↦ masksLaw_modify_evalDistEq i
      (Function.Involutive.bijective fun m ↦ addWords_cancel_right m (κ t)))
    C (fun ρ ↦ ∃ m, ρ[i]? = some m ∧ leafOf n logInvRate data m x = g)
    (fun t ρ ↦ (hC _ _ (hsame t ρ)).symm) (fun ρ t t' ht ht' ↦ ?_)
  · rw [← ENNReal.mul_le_iff_le_inv (by positivity) (by simp)]
    refine le_trans (mul_le_mul' ?_ le_rfl) h
    exact_mod_cast hcard
  · obtain ⟨m, hm, hg⟩ := ht
    obtain ⟨m', hm', hg'⟩ := ht'
    rw [List.getElem?_modify] at hm hm'
    cases hρ : ρ[i]? with
    | none => rw [hρ] at hm; exact absurd hm (by simp)
    | some m₀ =>
      rw [hρ] at hm hm'
      simp only [↓reduceIte, Option.map_eq_map, Option.map_some, Option.some.injEq] at hm hm'
      subst hm
      subst hm'
      exact hinj t t' (rowAt_eq_of_leafOf_eq data m₀ _ _ x (hg.trans hg'.symm))

/-- **Bytes are a leaf of one of the masks rarely, given an event that the shifts keep**, if each
leaf of each masks is hidden by a family of shifts or is never those bytes under the event. -/
theorem leaf_cond_le {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate)
    (data : Vector K (ZkLayout.dataLen n)) (τ : GHistory n) (C : List (Vector K (2 ^ (n + 2))) → Prop)
    (hC : ∀ l l', Same (gameStrategy (realPick n data) logInvRate l)
      (gameStrategy (realPick n data) logInvRate l') τ → (C l ↔ C l')) (g : Bytes)
    (hcases : ∀ i x, x < 2 ^ (n - 4 + logInvRate) → LeafFamily logInvRate data τ i x ∨
      ∀ l m, l[i]? = some m → C l → leafOf n logInvRate data m x ≠ g) :
    Pr{let ρ ← masksLaw (n + 2)}[C ρ ∧ g ∈ allLeaves n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[C ρ] := by
  set pairs := List.range zkAttempts ×ˢ List.range (2 ^ (n - 4 + logInvRate))
    with hpairs
  have hpair : ∀ ix ∈ pairs, Pr{let ρ ← masksLaw (n + 2)}[C ρ ∧ ∃ m, ρ[ix.1]? = some m ∧
      leafOf n logInvRate data m ix.2 = g] ≤
        (2 ^ 1088 : ℝ≥0∞)⁻¹ * Pr{let ρ ← masksLaw (n + 2)}[C ρ] := fun ix hix ↦ by
    have hx : ix.2 < 2 ^ (n - 4 + logInvRate) := by
      simpa using (List.mem_product.mp hix).2
    rcases hcases ix.1 ix.2 hx with hfam | hne
    · exact leafFamily_le hfam C hC g
    · exact le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun ρ ⟨hCρ, m, hm, hg⟩ ↦
        hne ρ m hm hCρ hg)) zero_le
  refine (prEvent_mono_of_support _ _ (fun ρ ↦ ∃ ix ∈ pairs, C ρ ∧ ∃ m, ρ[ix.1]? = some m ∧
    leafOf n logInvRate data m ix.2 = g) fun ρ hρ ⟨hCρ, hg⟩ ↦ ?_).trans
      ((Common.Interactive.prEvent_exists_mem_list_le _ pairs _ hpair).trans ?_)
  · rw [← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    have hh : n - 4 + logInvRate ≤ 30 := by
      have h1 := hvalid.zk.1.2.1
      have h2 := hvalid.zk.1.2.2.2
      simp only [maxVariables] at h1
      dsimp only at h2
      omega
    have hlen : pairs.length ≤ 2 ^ 31 := by
      rw [hpairs, List.length_product, List.length_range, List.length_range, zkAttempts]
      calc 2 * 2 ^ (n - 4 + logInvRate) ≤ 2 * 2 ^ 30 :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hh)
        _ = 2 ^ 31 := by norm_num
    rw [leafProb, ENNReal.div_eq_inv_mul, mul_comm]
    exact mul_le_mul' le_rfl (by exact_mod_cast hlen)
  · obtain ⟨i, hi, x, hx, m, hm, hgx⟩ := exists_of_mem_allLeaves hg
    rw [length_of_mem_support_masksLaw hρ] at hi
    exact ⟨(i, x), List.mem_product.mpr ⟨List.mem_range.mpr hi, List.mem_range.mpr hx⟩, hCρ, m,
      hm, hgx⟩

/-! ## The rows a script sends -/

theorem SentRow.cons {n : Nat} {τ : GHistory n} {g : Bytes} (y : (q : GMove n) × q.Answer)
    (h : SentRow τ g) : SentRow (y :: τ) g := by
  obtain ⟨before, after, ps, opened, row, rfl, hrow, hg⟩ := h
  exact ⟨y :: before, after, ps, opened, row, rfl, hrow, hg⟩

theorem SentRowAt.cons {n : Nat} {τ : GHistory n} {q : GMove n} {g : Bytes}
    (y : (q : GMove n) × q.Answer) (h : SentRowAt τ q g) : SentRowAt (y :: τ) q g := by
  rcases h with h | ⟨τ₀, ps, opened, row, rfl, hq, hrow, hg⟩
  · exact .inl (h.cons y)
  · exact .inr ⟨y :: τ₀, ps, opened, row, rfl, hq, hrow, hg⟩

/-- **A row that a history of the script's moves sends for the matrix `0`**: a row of a `rows`
move that directly follows a `query` answered by the matrix `0`, among those paired with the
positions of the answer. -/
def SentH (h : History) (row : List K) : Prop :=
  ∃ (h₁ h₂ : History) (ps : List Nat) (opened : List (List K)),
    h = h₁ ++ (⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer) ::
      (⟨.rows opened, ()⟩ : (q : Move Word) × q.Answer) :: h₂ ∧
    row ∈ (ps.zip opened).map Prod.snd

theorem SentH.cons {h : History} {row : List K} (y : (q : Move Word) × q.Answer)
    (hs : SentH h row) : SentH (y :: h) row := by
  obtain ⟨h₁, h₂, ps, opened, rfl, hrow⟩ := hs
  exact ⟨y :: h₁, h₂, ps, opened, rfl, hrow⟩

/-- A row a history of the script's moves sends is sent by the history of the game. -/
theorem SentH.lift {n : Nat} {h : History} {row : List K} (hs : SentH h row) :
    SentRow (liftHistory (n := n) h) (rowBytes row) := by
  obtain ⟨h₁, h₂, ps, opened, rfl, hrow⟩ := hs
  exact ⟨liftHistory h₁, liftHistory h₂, ps, opened, row, by simp [liftHistory], hrow, rfl⟩

/-- The row of a matrix at a position is among its rows at positions that hold it. -/
theorem mem_zip_rows (W : Word) {ps : List Nat} {x : Nat} (hx : x ∈ ps) :
    W x ∈ ((ps.zip (ps.map W)).map Prod.snd) := by
  rw [List.map_snd_zip (by simp)]
  exact List.mem_map_of_mem hx

/-- **Each position a history opens in the matrix `0` has its row sent**, by the history, or by
the next move if the history ends with the query of that position. -/
def SentOr {α : Type} (W : Word) (c' : Rpm.Free (Move Word) Move.Answer α) (h : History) :
    Prop :=
  ∀ (ps : List Nat) (x : Nat), (⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer) ∈ h → x ∈ ps →
    SentH h (W x) ∨ ∃ (h₀ : History) (k : Unit → Rpm.Free (Move Word) Move.Answer α),
      h = h₀ ++ [(⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer)] ∧
        c' = .query (.rows (ps.map W)) k

theorem sentOr_cons {α : Type} {W : Word} {c' : Rpm.Free (Move Word) Move.Answer α}
    {t : History} (y : (q : Move Word) × q.Answer)
    (hy : ∀ ps : List Nat, y ≠ (⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer))
    (h : SentOr W c' t) : SentOr W c' (y :: t) := fun ps x hmem hx ↦ by
  rcases List.mem_cons.mp hmem with heq | hmem'
  · exact absurd heq.symm (hy ps)
  · rcases h ps x hmem' hx with hs | ⟨h₀, k, rfl, hc⟩
    · exact .inl (hs.cons y)
    · exact .inr ⟨y :: h₀, k, rfl, hc⟩

theorem sentOr_of_query {α : Type} {W : Word} {c' : Rpm.Free (Move Word) Move.Answer α}
    {q : Move Word} (hq : q ≠ .query) {k : q.Answer → Rpm.Free (Move Word) Move.Answer α}
    (ih : ∀ r t, (k r).After t c' → SentOr W c' t) :
    ∀ h, (Rpm.Free.query q k).After h c' → SentOr W c' h
  | [], _ => fun ps x hmem ↦ absurd hmem List.not_mem_nil
  | y :: t, hA => by
    obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hA
    exact sentOr_cons _ (fun ps h ↦ hq (Sigma.mk.inj h).1) (ih r t hr)

/-- **A script sends the rows of the first committed matrix at the positions it is asked**: along
a history that a script on committed matrices follows, each position opened in the matrix `0` has
its row sent. -/
theorem moves_sent (W : Word) {α : Type} (S : Script α) :
    ∀ (rest : List Word) (h : History) (c' : Rpm.Free (Move Word) Move.Answer α),
      (S.moves id (W :: rest)).After h c' → SentOr W c' h := by
  induction S with
  | ret a =>
    intro rest h c' hA ps x hmem
    rw [(Rpm.Free.after_pure_iff.mp hA).1] at hmem
    exact absurd hmem List.not_mem_nil
  | send v k ih =>
    exact fun rest h c' hA ↦ sentOr_of_query (q := .send v) (fun hq ↦ nomatch hq)
      (fun r t ↦ ih rest t c') h hA
  | sample k ih =>
    exact fun rest h c' hA ↦ sentOr_of_query (q := .sample) (fun hq ↦ nomatch hq)
      (fun r t ↦ ih r rest t c') h hA
  | grind k ih =>
    exact fun rest h c' hA ↦ sentOr_of_query (q := .grind) (fun hq ↦ nomatch hq)
      (fun r t ↦ ih rest t c') h hA
  | commit word k ih =>
    exact fun rest h c' hA ↦ sentOr_of_query (q := .commit word) (fun hq ↦ nomatch hq)
      (fun r t ↦ ih (rest ++ [word]) t c') h hA
  | query k ih =>
    intro rest h c' hA ps x hmem hx
    rcases h with _ | ⟨y, h'⟩
    · exact absurd hmem List.not_mem_nil
    obtain ⟨opening, rfl, hA'⟩ := Rpm.Free.after_query_cons_iff.mp hA
    have hhead : (⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer) = ⟨.query, opening⟩ →
        opening.2.map ((W :: rest).getD opening.1 fun _ ↦ []) = ps.map W := fun heq ↦ by
      obtain rfl : (0, ps) = opening := eq_of_heq (Sigma.mk.inj heq).2
      rfl
    rcases h' with _ | ⟨y₂, h''⟩
    · rcases List.mem_cons.mp hmem with heq | hmem'
      · have hc := Rpm.Free.after_nil_iff.mp hA'
        rw [hhead heq] at hc
        exact .inr ⟨[], _, by rw [heq]; rfl, hc⟩
      · exact absurd hmem' List.not_mem_nil
    · obtain ⟨r₂, rfl, hA''⟩ := Rpm.Free.after_query_cons_iff.mp hA'
      rcases List.mem_cons.mp hmem with heq | hmem'
      · refine .inl ⟨[], h'', ps, ps.map W, ?_, mem_zip_rows W hx⟩
        rw [← heq, ← hhead heq]
        rfl
      · rcases List.mem_cons.mp hmem' with heq | hmem''
        · exact nomatch (Sigma.mk.inj heq).1
        · rcases ih _ rest h'' c' hA'' ps x hmem'' hx with hs | ⟨h₀, k', rfl, hc⟩
          · exact .inl ((hs.cons _).cons _)
          · exact .inr ⟨_ :: _ :: h₀, k', rfl, hc⟩

/-! ## Each leaf is hidden or sent -/

/-- A bad history stays bad with an answer to `plant` before it. -/
theorem leafBad_cons_plant {n logInvRate : Nat} {data : Vector K (ZkLayout.dataLen n)} {τ : GHistory n}
    (z : List E × List E) (h : LeafBad logInvRate data τ) :
    LeafBad logInvRate data (⟨.plant, z⟩ :: τ) := by
  rcases h with h | ⟨z₀, hz₀, hacc, hrest⟩ | ⟨o, p, v, z', hmem, hrest⟩
  · exact .inl (gBad_cons_plant z h)
  · exact .inr (.inl ⟨z₀, List.mem_cons_of_mem _ hz₀, hacc, hrest⟩)
  · exact .inr (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem, hrest⟩)

/-- The strategies on masks and on the masks with one table replaced are followed alike along the
empty history. -/
theorem same_strategy_nil {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))) (i : Nat) :
    ∀ l, Same (gameStrategy pick logInvRate l) (gameStrategy pick logInvRate (l.modify i g)) []
  | [] => by
    simp only [List.modify_nil]
    exact same_refl _ _
  | m :: rest => by
    cases i with
    | zero =>
      simp only [List.modify_zero_cons, gameStrategy]
      exact same_query_nil
    | succ j =>
      simp only [List.modify_succ_cons, gameStrategy]
      exact same_query_nil

/-- The strategies on masks and on the masks with one table replaced are followed alike along a
history that does not start with `plant`: neither follows it. -/
theorem same_strategy_of_ne {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))) (i : Nat) {q : GMove n}
    (hq : q ≠ .plant) (r : q.Answer) (t : GHistory n) :
    ∀ l, Same (gameStrategy pick logInvRate l) (gameStrategy pick logInvRate (l.modify i g))
      (⟨q, r⟩ :: t)
  | [] => by
    simp only [List.modify_nil]
    exact same_refl _ _
  | m :: rest => by
    cases i with
    | zero =>
      simp only [List.modify_zero_cons, gameStrategy]
      exact same_query_cons_of_ne hq hq
    | succ j =>
      simp only [List.modify_succ_cons, gameStrategy]
      exact same_query_cons_of_ne hq hq

/-- A leaf is hidden by a family of shifts along a history that every replacement of the masks
`i` keeps. -/
theorem leafFamily_of_same {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate)
    (data : Vector K (ZkLayout.dataLen n)) {τ : GHistory n} {i x : Nat} (hx : x < 2 ^ (n - 4 + logInvRate))
    (h : ∀ (g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))) l,
      Same (gameStrategy (realPick n data) logInvRate l)
        (gameStrategy (realPick n data) logInvRate (l.modify i g)) τ) :
    LeafFamily logInvRate data τ i x := by
  obtain ⟨T, inst, κ, hcard, hinj⟩ := free_family hvalid x hx
  exact ⟨T, inst, κ, hcard, fun t l ↦ h _ l, hinj⟩

/-- **The leaf `x` is hidden in an attempt at `z` along `σ`**: a family of at least `2^1088`
shifts of the masks that the attempt follows alike along `σ`, no two with tables of no data with
one row at `x`. -/
def AttemptHidden {n : Nat} (logInvRate : Nat) (data : Vector K (ZkLayout.dataLen n)) (z : List E)
    (σ : GHistory n) (x : Nat) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (κ : T → Vector K (2 ^ (n + 2))),
    2 ^ 1088 ≤ Fintype.card T ∧
      (∀ t m, Same (attemptMoves (realPick n data) logInvRate m z)
        (attemptMoves (realPick n data) logInvRate (addWords m (κ t)) z) σ) ∧
      ∀ t t', rowAt n logInvRate (ZkLayout.table (Vector.replicate _ 0) (κ t)) x =
        rowAt n logInvRate (ZkLayout.table (Vector.replicate _ 0) (κ t')) x → t = t'

/-- **The leaf `x` is sent in an attempt at `z` along `σ`**: for every masks, where the attempt
reaches a move after `σ`, `σ` and the move send the leaf, and where it follows `σ`, `σ` sends it. -/
def AttemptSent {n : Nat} (logInvRate : Nat) (data : Vector K (ZkLayout.dataLen n)) (z : List E)
    (σ : GHistory n) (x : Nat) : Prop :=
  ∀ m, (∀ q, (attemptMoves (realPick n data) logInvRate m z).Reaches σ q →
      SentRowAt σ q (leafOf n logInvRate data m x)) ∧
    ∀ a, (attemptMoves (realPick n data) logInvRate m z).Follows σ a →
      SentRow σ (leafOf n logInvRate data m x)

/-- Shifting the masks by masks whose table of no data vanishes at `z` keeps the committed
table's value at `z`. -/
theorem evalWords_committed_addWords {n : Nat} (data : Vector K (ZkLayout.dataLen n)) (z : List E)
    (κ m : Vector K (2 ^ (n + 2)))
    (h : evalWords (ZkLayout.table (Vector.replicate _ 0) κ) z = 0) :
    evalWords ((realPick n data).committed (addWords m κ)) z =
      evalWords ((realPick n data).committed m) z := by
  show evalWords (ZkLayout.table data (addWords m κ)) z = evalWords (ZkLayout.table data m) z
  rw [table_add_masks, evalWords_add, h, add_zero]

/-- **A leaf the opening opens is sent**: along an answer to `announce` and a rest that opens the
leaf `x`, the attempt sends it. -/
theorem attemptSent_of_opened {n logInvRate : Nat} (data : Vector K (ZkLayout.dataLen n)) (o : E)
    (p : Vector E n) (v : E) (z' : List E) (σ' : GHistory n) (x : Nat)
    (hop : OpenedAt (iopPart σ') x) :
    AttemptSent logInvRate data z' (⟨.announce o, some (p, v, z')⟩ :: σ') x := by
  refine fun m ↦ ⟨fun q hreach ↦ ?_, fun a hfol ↦ ?_⟩
  · unfold attemptMoves at hreach
    by_cases ho : o = evalWords ((realPick n data).committed m) z'
    · subst ho
      rw [Rpm.Free.reaches_query_cons_self_iff] at hreach
      obtain ⟨h, mv, rfl, rfl, k, hA⟩ := (reaches_iopMoves_iff _ _ _).mp hreach
      rw [iopPart_liftHistory] at hop
      obtain ⟨ps, hmem, hxps⟩ := hop
      rcases moves_sent _ _ [] h _ hA ps x hmem hxps with hs | ⟨h₀, k', rfl, hc⟩
      · exact .inl (hs.lift.cons _)
      · obtain ⟨rfl, -⟩ := Rpm.Free.query.inj hc
        exact .inr ⟨(⟨.announce _, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ::
          liftHistory h₀, ps, _, _, by rw [liftHistory, List.map_append]; rfl, rfl,
          mem_zip_rows _ hxps, rfl⟩
    · exact absurd hreach (Rpm.Free.not_reaches_query_cons_of_ne
        fun h ↦ ho (GMove.announce.inj h))
  · unfold attemptMoves at hfol
    by_cases ho : o = evalWords ((realPick n data).committed m) z'
    · subst ho
      rw [Rpm.Free.follows_query_cons_self_iff] at hfol
      obtain ⟨h, rfl, hA⟩ := (follows_iopMoves_iff _ _ _).mp hfol
      rw [iopPart_liftHistory] at hop
      obtain ⟨ps, hmem, hxps⟩ := hop
      rcases moves_sent _ _ [] h _ hA ps x hmem hxps with hs | ⟨h₀, k', rfl, hc⟩
      · exact hs.lift.cons _
      · exact nomatch hc
    · exact absurd hfol (Rpm.Free.not_follows_query_cons_of_ne
        fun h ↦ ho (GMove.announce.inj h))

/-- **A leaf the opening does not open is hidden**: with good challenges for the leaf that the
rest's moves stay within, shifts of the masks invisible to those challenges (`block_family`) keep
the opening (`tableMoves_add_invisible`). -/
theorem attemptHidden_of_not_opened {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate)
    (data : Vector K (ZkLayout.dataLen n)) (o : E) (p : Vector E n) (v : E) (z' : List E)
    (σ' : GHistory n) (x : Nat) (hx : x < 2 ^ (n - 4 + logInvRate)) (coins : Level0Coins)
    (hgood : ZkLayout.good n logInvRate p z' { coins with queries := x :: coins.queries })
    (hwithin : Within coins (iopPart (⟨.announce o, some (p, v, z')⟩ :: σ')))
    (hrange : ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ x) :
    AttemptHidden logInvRate data z' (⟨.announce o, some (p, v, z')⟩ :: σ') x := by
  obtain ⟨first, rest, hladder, hfold, -⟩ := ladder_zkValid hvalid.zk
  have hl : zkLevels n logInvRate = first :: rest := by
    simp only [zkLevels, hladder, Option.getD_some]
  obtain ⟨κ₂, hinv₂, hinj₂⟩ := block_family hvalid p z' coins x hgood hx hrange
  refine ⟨Fin 17 → K, inferInstance, κ₂, card_block, fun b m ↦ ?_, hinj₂⟩
  unfold attemptMoves
  rw [evalWords_committed_addWords data z' _ m (hinv₂ b).ood]
  by_cases ho : o = evalWords ((realPick n data).committed m) z'
  · subst ho
    refine same_query_cons_self ?_
    show Same
      (iopMoves (tableMoves (zkLevels n logInvRate) (n + 2) logInvRate (ZkLayout.point p).toList z'
        (ZkLayout.table data m)))
      (iopMoves (tableMoves (zkLevels n logInvRate) (n + 2) logInvRate (ZkLayout.point p).toList z'
        (ZkLayout.table data (addWords m (κ₂ b))))) σ'
    rw [table_add_masks, hl]
    refine same_iopMoves fun history hh ↦ ?_
    have hw : Within coins history := by
      rw [iopPart_cons_announce, hh, iopPart_liftHistory] at hwithin
      exact hwithin
    exact tableMoves_add_invisible first rest hfold _ z' coins _ _ (hinv₂ b) history hw
  · exact same_query_cons_of_ne (fun h ↦ ho (GMove.announce.inj h))
      (fun h ↦ ho (GMove.announce.inj h))

/-- **One attempt: the leaf is hidden by a family of shifts or sent.** After an accepted answer
to `plant` whose out-of-domain point `z` has `n + 2` coordinates, none in `K`, and good challenges
for each leaf alone, along a rest of the history whose answer to `announce`, if any, claims the
data's value, gives the point `z` again and has, for each leaf it does not open, good challenges
with that leaf that complete the script's moves. Before an answer to `announce` with a point,
shifts invisible to the leaf's challenges alone keep the attempt; after it, the leaf is opened
(`attemptSent_of_opened`) or not (`attemptHidden_of_not_opened`). -/
theorem attempt_cases {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate)
    (data : Vector K (ZkLayout.dataLen n)) (z : List E)
    (hz : ∀ leaf < 2 ^ (n - 4 + logInvRate), ∃ (p : Vector E n) (coins : Level0Coins),
      ZkLayout.good n logInvRate p z coins ∧ coins.queries = [leaf])
    (σ : GHistory n)
    (hσ : ∀ (o : E) (p : Vector E n) (v : E) (z' : List E),
      (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ σ →
        v = ZkLayout.value data p ∧ z' = z ∧
          ∀ leaf < 2 ^ (n - 4 + logInvRate), ¬OpenedAt (iopPart σ) leaf →
            ∃ coins : Level0Coins,
              ZkLayout.good n logInvRate p z' { coins with queries := leaf :: coins.queries } ∧
                Within coins (iopPart σ) ∧
                  ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf)
    (x : Nat) (hx : x < 2 ^ (n - 4 + logInvRate)) :
    AttemptHidden logInvRate data z σ x ∨ AttemptSent logInvRate data z σ x := by
  obtain ⟨p₀, coins₀, hgood₀, hq₀⟩ := hz x hx
  obtain ⟨ε₀, αs₀, qs₀⟩ := coins₀
  obtain rfl : qs₀ = [x] := hq₀
  obtain ⟨κ₁, hinv₁, hinj₁⟩ := block_family hvalid p₀ z ⟨ε₀, αs₀, []⟩ x hgood₀ hx (by simp)
  have hfam₁ : (∀ (b : Fin 17 → K) m, Same (attemptMoves (realPick n data) logInvRate m z)
      (attemptMoves (realPick n data) logInvRate (addWords m (κ₁ b)) z) σ) →
      AttemptHidden logInvRate data z σ x :=
    fun hsame ↦ ⟨Fin 17 → K, inferInstance, κ₁, card_block, hsame, hinj₁⟩
  rcases σ with _ | ⟨⟨q, r⟩, σ'⟩
  · refine .inl (hfam₁ fun b m ↦ ?_)
    unfold attemptMoves
    rw [evalWords_committed_addWords data z _ m (hinv₁ b).ood]
    exact same_query_nil
  cases q with
  | plant =>
    exact .inl (hfam₁ fun b m ↦ same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h))
  | iop mv =>
    exact .inl (hfam₁ fun b m ↦ same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h))
  | announce o =>
    rcases r with _ | ⟨p, v, z'⟩
    · refine .inl (hfam₁ fun b m ↦ ?_)
      unfold attemptMoves
      rw [evalWords_committed_addWords data z _ m (hinv₁ b).ood]
      by_cases ho : o = evalWords ((realPick n data).committed m) z
      · subst ho
        exact same_query_cons_self (same_refl (.pure ()) _)
      · exact same_query_cons_of_ne (fun h ↦ ho (GMove.announce.inj h))
          (fun h ↦ ho (GMove.announce.inj h))
    · obtain ⟨-, rfl, hcoins⟩ := hσ o p v z' List.mem_cons_self
      by_cases hop : OpenedAt (iopPart σ') x
      · exact .inr (attemptSent_of_opened data o p v z' σ' x hop)
      · obtain ⟨coins, hgood, hwithin, hrange⟩ := hcoins x hx hop
        exact .inl (attemptHidden_of_not_opened hvalid data o p v z' σ' x hx coins hgood
          hwithin hrange)

/-- After an accepted answer to `plant`, the strategies on masks and on the masks with a later
table replaced are followed alike: both attempt the first masks. -/
theorem same_strategy_accepted_succ {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))) (j : Nat) {r : List E × List E}
    (hacc : (r.2.all fun y ↦ !inK y) = true) (τ : GHistory n) :
    ∀ l, Same (gameStrategy pick logInvRate l) (gameStrategy pick logInvRate (l.modify (j + 1) g))
      (⟨.plant, r⟩ :: τ)
  | [] => by
    simp only [List.modify_nil]
    exact same_refl _ _
  | m :: rest => by
    simp only [List.modify_succ_cons, gameStrategy]
    refine same_query_cons_self ?_
    simp only [hacc, ↓reduceIte]
    exact same_refl _ _

/-- After a refused answer to `plant`, the strategies on masks and on the masks with the first
table replaced are followed alike: both go on with the rest. -/
theorem same_strategy_refused_zero {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))) {r : List E × List E}
    (hacc : ¬(r.2.all fun y ↦ !inK y) = true) (τ : GHistory n) :
    ∀ l, Same (gameStrategy pick logInvRate l) (gameStrategy pick logInvRate (l.modify 0 g))
      (⟨.plant, r⟩ :: τ)
  | [] => by
    simp only [List.modify_nil]
    exact same_refl _ _
  | m :: rest => by
    simp only [List.modify_zero_cons, gameStrategy]
    refine same_query_cons_self ?_
    simp only [hacc]
    exact same_refl _ _

/-- After an accepted answer to `plant`, a leaf of the first masks hidden in the attempt is
hidden. -/
theorem leafFamily_accepted_zero {n logInvRate : Nat} {data : Vector K (ZkLayout.dataLen n)}
    {r : List E × List E} (hacc : (r.2.all fun y ↦ !inK y) = true) {τ : GHistory n} {x : Nat}
    (h : AttemptHidden logInvRate data r.1 τ x) :
    LeafFamily logInvRate data (⟨.plant, r⟩ :: τ) 0 x := by
  obtain ⟨T, inst, κ, hcard, hsame, hinj⟩ := h
  refine ⟨T, inst, κ, hcard, fun t l ↦ ?_, hinj⟩
  cases l with
  | nil =>
    simp only [List.modify_nil]
    exact same_refl _ _
  | cons m rest =>
    simp only [List.modify_zero_cons, gameStrategy]
    refine same_query_cons_self ?_
    simp only [hacc, ↓reduceIte]
    exact hsame t m

/-- After an accepted answer to `plant`, a leaf of the first masks sent in the attempt is sent. -/
theorem leafSent_accepted_zero {n logInvRate : Nat} {data : Vector K (ZkLayout.dataLen n)}
    {r : List E × List E} (hacc : (r.2.all fun y ↦ !inK y) = true) {τ : GHistory n} {x : Nat}
    (h : AttemptSent logInvRate data r.1 τ x) :
    LeafSent logInvRate data (⟨.plant, r⟩ :: τ) 0 x := by
  refine fun l m hm ↦ ?_
  cases l with
  | nil => exact absurd hm (by simp)
  | cons m₀ rest =>
    obtain rfl : m₀ = m := by simpa using hm
    refine ⟨fun q hreach ↦ ?_, fun a hfol ↦ ?_⟩
    · rw [gameStrategy, Rpm.Free.reaches_query_cons_self_iff] at hreach
      simp only [hacc, ↓reduceIte] at hreach
      exact ((h m₀).1 q hreach).cons _
    · rw [gameStrategy, Rpm.Free.follows_query_cons_self_iff] at hfol
      simp only [hacc, ↓reduceIte] at hfol
      exact ((h m₀).2 a hfol).cons _

/-- After a refused answer to `plant`, a leaf of the masks `j` of the rest hidden along the rest of
the history is a leaf of the masks `j + 1` hidden. -/
theorem leafFamily_refused_succ {n logInvRate : Nat} {data : Vector K (ZkLayout.dataLen n)}
    {r : List E × List E} (hacc : ¬(r.2.all fun y ↦ !inK y) = true) {τ : GHistory n} {j x : Nat}
    (h : LeafFamily logInvRate data τ j x) :
    LeafFamily logInvRate data (⟨.plant, r⟩ :: τ) (j + 1) x := by
  obtain ⟨T, inst, κ, hcard, hsame, hinj⟩ := h
  refine ⟨T, inst, κ, hcard, fun t l ↦ ?_, hinj⟩
  cases l with
  | nil =>
    simp only [List.modify_nil]
    exact same_refl _ _
  | cons m rest =>
    simp only [List.modify_succ_cons, gameStrategy]
    refine same_query_cons_self ?_
    simp only [hacc]
    exact hsame t rest

/-- After a refused answer to `plant`, a leaf of the masks `j` of the rest sent along the rest of
the history is a leaf of the masks `j + 1` sent. -/
theorem leafSent_refused_succ {n logInvRate : Nat} {data : Vector K (ZkLayout.dataLen n)}
    {r : List E × List E} (hacc : ¬(r.2.all fun y ↦ !inK y) = true) {τ : GHistory n} {j x : Nat}
    (h : LeafSent logInvRate data τ j x) :
    LeafSent logInvRate data (⟨.plant, r⟩ :: τ) (j + 1) x := by
  refine fun l m hm ↦ ?_
  cases l with
  | nil => exact absurd hm (by simp)
  | cons m₀ rest =>
    have hm' : rest[j]? = some m := by simpa using hm
    refine ⟨fun q hreach ↦ ?_, fun a hfol ↦ ?_⟩
    · rw [gameStrategy, Rpm.Free.reaches_query_cons_self_iff] at hreach
      simp only [hacc] at hreach
      exact ((h rest m hm').1 q hreach).cons _
    · rw [gameStrategy, Rpm.Free.follows_query_cons_self_iff] at hfol
      simp only [hacc] at hfol
      exact ((h rest m hm').2 a hfol).cons _

/-- **An attempt's hypotheses on a history that is not bad**: after an accepted answer `r` to
`plant`, the leaves have good challenges alone at `r.1`, and every later answer to `announce`
claims the data's value, at `r.1`, with good challenges for each leaf the opening does not open. -/
theorem attempt_hyps_of_not_leafBad {n logInvRate : Nat} {data : Vector K (ZkLayout.dataLen n)}
    {r : List E × List E} (hacc : (r.2.all fun y ↦ !inK y) = true) {τ : GHistory n}
    (hbad : ¬LeafBad logInvRate data (⟨.plant, r⟩ :: τ)) :
    (∀ leaf < 2 ^ (n - 4 + logInvRate), ∃ (p : Vector E n) (coins : Level0Coins),
      ZkLayout.good n logInvRate p r.1 coins ∧ coins.queries = [leaf]) ∧
    ∀ (o : E) (p : Vector E n) (v : E) (z' : List E),
      (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ τ →
        v = ZkLayout.value data p ∧ z' = r.1 ∧
          ∀ leaf < 2 ^ (n - 4 + logInvRate), ¬OpenedAt (iopPart τ) leaf →
            ∃ coins : Level0Coins,
              ZkLayout.good n logInvRate p z' { coins with queries := leaf :: coins.queries } ∧
                Within coins (iopPart τ) ∧
                  ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf := by
  refine ⟨fun leaf hleaf ↦ ?_, fun o p v z' hmem ↦ ⟨?_, ?_, ?_⟩⟩
  · by_contra hc
    exact hbad (.inr (.inl ⟨r, List.mem_cons_self, hacc, leaf, hleaf, hc⟩))
  · by_contra hv
    exact hbad (.inl (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem, .inl hv⟩))
  · by_contra hz'
    exact hbad (.inl (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem,
      .inr (.inl ⟨r, List.mem_cons_self, hacc, fun h ↦ hz' h.symm⟩)⟩))
  · intro leaf hleaf hop
    by_contra hc
    exact hbad (.inr (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem, leaf, hleaf, hop, hc⟩))

/-- **Each leaf of each masks is hidden by a family of shifts or sent**, along a history that is
not bad. By induction on the history: before an answer to `plant`, every strategy is followed
alike; after an accepted one, the first masks are attempted (`attempt_cases`) and the others kept;
after a refused one, the first masks are kept and the others are the rest's. -/
theorem leaf_cases {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate)
    (data : Vector K (ZkLayout.dataLen n)) :
    ∀ τ : GHistory n, ¬LeafBad logInvRate data τ → ∀ i x : Nat, x < 2 ^ (n - 4 + logInvRate) →
      LeafFamily logInvRate data τ i x ∨ LeafSent logInvRate data τ i x
  | [], _, i, x, hx =>
    .inl (leafFamily_of_same hvalid data hx fun g l ↦ same_strategy_nil _ _ g i l)
  | ⟨q, r⟩ :: τ, hbad, i, x, hx => by
    cases q with
    | announce o =>
      exact .inl (leafFamily_of_same hvalid data hx fun g l ↦
        same_strategy_of_ne _ _ g i (q := .announce o) (fun h ↦ nomatch h) r τ l)
    | iop mv =>
      exact .inl (leafFamily_of_same hvalid data hx fun g l ↦
        same_strategy_of_ne _ _ g i (q := .iop mv) (fun h ↦ nomatch h) r τ l)
    | plant =>
      by_cases hacc : (r.2.all fun y ↦ !inK y) = true
      · cases i with
        | succ j =>
          exact .inl (leafFamily_of_same hvalid data hx fun g l ↦
            same_strategy_accepted_succ _ _ g j hacc τ l)
        | zero =>
          obtain ⟨hclause, hσ⟩ := attempt_hyps_of_not_leafBad hacc hbad
          exact (attempt_cases hvalid data r.1 hclause τ hσ x hx).imp
            (leafFamily_accepted_zero hacc) (leafSent_accepted_zero hacc)
      · cases i with
        | zero =>
          exact .inl (leafFamily_of_same hvalid data hx fun g l ↦
            same_strategy_refused_zero _ _ g hacc τ l)
        | succ j =>
          exact (leaf_cases hvalid data τ (fun h ↦ hbad (leafBad_cons_plant r h)) j x hx).imp
            (leafFamily_refused_succ hacc) (leafSent_refused_succ hacc)

/-- **A guess meets a hidden leaf rarely, given that the strategy reaches a move.** After a
history that is not bad, bytes that the history and the move do not send for the tree of level
`0` are a leaf of one of the masks with probability at most `leafProb`, given that the strategy
reaches the move. -/
theorem leaf_reaches_le {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate)
    (data : Vector K (ZkLayout.dataLen n)) (τ : GHistory n) (hτ : ¬LeafBad logInvRate data τ) (q : GMove n)
    (g : Bytes) (hg : ¬SentRowAt τ q g) :
    Pr{let ρ ← masksLaw (n + 2)}[(gameStrategy (realPick n data) logInvRate ρ).Reaches τ q ∧
        g ∈ allLeaves n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[
        (gameStrategy (realPick n data) logInvRate ρ).Reaches τ q] :=
  leaf_cond_le hvalid data τ _ (fun _ _ h ↦ h.2 q) g fun i x hx ↦
    (leaf_cases hvalid data τ hτ i x hx).imp id fun hsent l m hm hC hgx ↦
      hg (hgx ▸ (hsent l m hm).1 q hC)

/-- **A guess meets a hidden leaf rarely, given that the strategy follows a history to its end.**
For a history that is not bad, bytes that the history does not send for the tree of level `0` are
a leaf of one of the masks with probability at most `leafProb`, given that the strategy follows
the history to its end. -/
theorem leaf_follows_le {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate)
    (data : Vector K (ZkLayout.dataLen n)) (τ : GHistory n) (hτ : ¬LeafBad logInvRate data τ) (a : Unit)
    (g : Bytes) (hg : ¬SentRow τ g) :
    Pr{let ρ ← masksLaw (n + 2)}[(gameStrategy (realPick n data) logInvRate ρ).Follows τ a ∧
        g ∈ allLeaves n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[
        (gameStrategy (realPick n data) logInvRate ρ).Follows τ a] :=
  leaf_cond_le hvalid data τ _ (fun _ _ h ↦ h.1 a) g fun i x hx ↦
    (leaf_cases hvalid data τ hτ i x hx).imp id fun hsent l m hm hC hgx ↦
      hg (hgx ▸ (hsent l m hm).2 a hC)

end LeanPcs.Zk.Masked

end
