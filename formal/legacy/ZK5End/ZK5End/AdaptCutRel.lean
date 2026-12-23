-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): `FrozenRel` for the opening's history view, the opening-only
-- analogue of `PlainZkTable`'s `histView` (`PrefixWhir.lean`) and `frzRel`/`frz_traceRel` (`CoupleTrace.lean`).
import ZK5End.AdaptCutMid

/-!
# `FrozenRel` from the opening's history view: `frozenRel_badO`, `cutSwapO_W`, `cutSwapO_T`

**The opening's history view** (the opening-only `histView`): at the answers `h`, the class of a table `t` is the
opening's moves along `h` (`clsO`: `nxtT … t` at every prefix of `h`, the heads of `openC` on the stream `h`, the
committed levels given). A history is **good** (`GoodO`) where the commitment's point has `Surj` and

* (`ShiftAt`) data with equal values at the claim's point have a mask shift `ρ` keeping the out-of-domain answer
  (`V(ρ)(z) = D(z) − D'(z)`) and carrying `D`'s classes onto `D'`'s (Lemma 2 with the out-of-domain answer in the
  view, `ZK_PLAIN_WHIR.md` §4, §9: `Cancels` at the claim's point and the answer at `z`);
* (`RowsAt`) two tables whose opening outputs the same proof after `h` agree on the leaves `rev` reveals of it
  (`ProverFacts.reveal`'s analogue for the given `rev`).

**The bad histories** `badO L rev`: the histories that are not good (as `histView.bad`, a step leaving the good
states). They are a predicate of the answers, the commitment and the claim, not of the data.

**`frozenRel_badO`**: `FrozenRel L good rev D (badO L rev) t₀` for every layout, `good`, `rev`, data `D` and
fallback table `t₀`. The relation is `frzRel`'s on the fibres: both sets are the masks of their fibre whose
**frozen** classes (`movesAlong` of the frozen moves) lie in one set of class values. It is refined by a move (the
move is the class's last entry), kept by an answer (the class before it is the class after it less its last entry),
its masses equal by a shift: at a history with no bad prefix `ShiftAt`'s, after one the shift of the last good prefix
(the frozen moves after it read no mask), at a bad empty history `shift0` (`Surj`). Off a bad prefix the opened rows
agree by `RowsAt`.

**`cutSwapO_W`**, **`cutSwapO_T`**: C1 ≈ C2 at `W` and `T` with no relational hypothesis left, at the bad histories
`badO` and the zero table: within the two flags of `flagOpen … (badO L rev)` and `3 · 2^-128 + εzW Qpre`
(`εzT Qpre`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### Moves along a history -/

section Along

variable {M : Type}

/-- **The moves along the answers `h`**: the move after each prefix of `h`, the empty one first. -/
def movesAlong (n : List KeccakState → M) (h : List KeccakState) : List M :=
  (List.range (h.length + 1)).map fun j ↦ n (h.take j)

theorem movesAlong_concat (n : List KeccakState → M) (h : List KeccakState) (y : KeccakState) :
    movesAlong n (h ++ [y]) = movesAlong n h ++ [n (h ++ [y])] := by
  unfold movesAlong
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · refine List.map_congr_left fun j hj ↦ ?_
    rw [List.mem_range] at hj
    rw [List.take_append_of_le_length (by omega)]
  · rw [List.take_of_length_le (by simp)]

theorem getLast?_movesAlong (n : List KeccakState → M) (h : List KeccakState) :
    (movesAlong n h).getLast? = some (n h) := by
  induction h using List.reverseRecOn with
  | nil => simp [movesAlong]
  | append_singleton h y _ => rw [movesAlong_concat, List.getLast?_concat]

theorem dropLast_movesAlong_concat (n : List KeccakState → M) (h : List KeccakState) (y : KeccakState) :
    (movesAlong n (h ++ [y])).dropLast = movesAlong n h := by
  rw [movesAlong_concat, List.dropLast_concat]

theorem movesAlong_congr (n n' : List KeccakState → M) (h : List KeccakState)
    (e : ∀ j ≤ h.length, n (h.take j) = n' (h.take j)) : movesAlong n h = movesAlong n' h := by
  unfold movesAlong
  refine List.map_congr_left fun j hj ↦ e j ?_
  rw [List.mem_range] at hj
  omega

variable (bad : List KeccakState → Prop)

/-- A bad prefix of a prefix is a bad prefix. -/
theorem anyBad_of_take (h : List KeccakState) (j : ℕ) (hb : anyBad bad (h.take j)) : anyBad bad h := by
  obtain ⟨i, hi, hb⟩ := hb
  rw [List.take_take] at hb
  refine ⟨_, ?_, hb⟩
  simp only [List.length_take] at hi
  omega

theorem not_bad_of_not_anyBad (h : List KeccakState) (hb : ¬ anyBad bad h) : ¬ bad h :=
  fun b ↦ hb ⟨h.length, le_rfl, by rw [List.take_length]; exact b⟩

/-- **Off a bad prefix the frozen moves are the moves**, along the whole history. -/
theorem movesAlong_frz {Out : Type} (n0 n : List KeccakState → KeccakState ⊕ Out) (h : List KeccakState)
    (hb : ¬ anyBad bad h) : movesAlong (frz bad n0 n) h = movesAlong n h := by
  classical
  refine movesAlong_congr _ _ h fun j _ ↦ ?_
  have hj : ¬ anyBad bad (h.take j) := fun hj ↦ hb (anyBad_of_take bad h j hj)
  simp [frz, hj]

/-- **After a bad prefix the frozen move is the fallback's.** -/
theorem frz_of_anyBad {Out : Type} (n0 n : List KeccakState → KeccakState ⊕ Out) (h : List KeccakState)
    (hb : anyBad bad h) : frz bad n0 n h = n0 h := by
  classical
  simp [frz, hb]

/-- **Off a bad prefix the frozen move is the move.** -/
theorem frz_of_not_anyBad {Out : Type} (n0 n : List KeccakState → KeccakState ⊕ Out) (h : List KeccakState)
    (hb : ¬ anyBad bad h) : frz bad n0 n h = n h := by
  classical
  simp [frz, hb]

end Along

/-! ### The generic relation: frozen classes on two fibres -/

section Generic

variable {Out Ω : Type} (bad : List KeccakState → Prop) (n0 : List KeccakState → KeccakState ⊕ Out)
  (nD nD' : Ω → List KeccakState → KeccakState ⊕ Out) (F F' : Finset Ω)

/-- **The coupling relation of the frozen opening** (`frzRel` on fibres): both sets are the masks of their fibre
whose frozen classes lie in one set of class values. -/
def frzRelO (H H' : Finset Ω) (h : List KeccakState) : Prop :=
  ∃ Sv : Set (List (KeccakState ⊕ Out)),
    (∀ r, r ∈ H ↔ r ∈ F ∧ movesAlong (frz bad n0 (nD r)) h ∈ Sv) ∧
    (∀ r, r ∈ H' ↔ r ∈ F' ∧ movesAlong (frz bad n0 (nD' r)) h ∈ Sv)

theorem frzRelO_start : frzRelO bad n0 nD nD' F F' F F' [] :=
  ⟨Set.univ, fun r ↦ by simp, fun r ↦ by simp⟩

/-- **A move refines both sets.** -/
theorem frzRelO_filter (H H' H₁ H₁' : Finset Ω) (h : List KeccakState) (a : KeccakState ⊕ Out)
    (hR : frzRelO bad n0 nD nD' F F' H H' h) (h1 : ∀ r, r ∈ H₁ ↔ r ∈ H ∧ frz bad n0 (nD r) h = a)
    (h1' : ∀ r, r ∈ H₁' ↔ r ∈ H' ∧ frz bad n0 (nD' r) h = a) : frzRelO bad n0 nD nD' F F' H₁ H₁' h := by
  obtain ⟨Sv, hH, hH'⟩ := hR
  refine ⟨{v | v ∈ Sv ∧ v.getLast? = some a}, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [h1, hH]
    simp only [Set.mem_setOf_eq]
    rw [getLast?_movesAlong, Option.some_inj]
    exact and_assoc
  · rw [h1', hH']
    simp only [Set.mem_setOf_eq]
    rw [getLast?_movesAlong, Option.some_inj]
    exact and_assoc

/-- **An answer keeps both sets.** -/
theorem frzRelO_append (H H' : Finset Ω) (h : List KeccakState) (y : KeccakState)
    (hR : frzRelO bad n0 nD nD' F F' H H' h) : frzRelO bad n0 nD nD' F F' H H' (h ++ [y]) := by
  obtain ⟨Sv, hH, hH'⟩ := hR
  refine ⟨{v | v.dropLast ∈ Sv}, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [hH]
    simp only [Set.mem_setOf_eq]
    rw [dropLast_movesAlong_concat]
  · rw [hH']
    simp only [Set.mem_setOf_eq]
    rw [dropLast_movesAlong_concat]

variable [AddCommGroup Ω] (keeps : Ω → Prop)

/-- **The frozen classes have a shift** keeping the fibres: off a bad prefix the given one, after it the last good
prefix's, at a bad empty history any shift keeping the fibres. -/
theorem frz_shift (h0 : ∃ ρ, keeps ρ)
    (hgood : ∀ h, ¬ anyBad bad h → ∃ ρ, keeps ρ ∧ ∀ r, movesAlong (nD' (r + ρ)) h = movesAlong (nD r) h) :
    ∀ h, ∃ ρ, keeps ρ ∧ ∀ r, movesAlong (frz bad n0 (nD' (r + ρ))) h = movesAlong (frz bad n0 (nD r)) h := by
  have hg : ∀ h, ¬ anyBad bad h →
      ∃ ρ, keeps ρ ∧ ∀ r, movesAlong (frz bad n0 (nD' (r + ρ))) h = movesAlong (frz bad n0 (nD r)) h := by
    intro h hb
    obtain ⟨ρ, hρ, hcl⟩ := hgood h hb
    exact ⟨ρ, hρ, fun r ↦ by rw [movesAlong_frz _ _ _ h hb, movesAlong_frz _ _ _ h hb, hcl r]⟩
  intro h
  induction h using List.reverseRecOn with
  | nil =>
    by_cases hb : anyBad bad []
    · obtain ⟨ρ, hρ⟩ := h0
      refine ⟨ρ, hρ, fun r ↦ movesAlong_congr _ _ [] fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := by simpa using hj
      rw [List.take_zero, frz_of_anyBad _ _ _ _ hb, frz_of_anyBad _ _ _ _ hb]
    · exact hg [] hb
  | append_singleton h y ih =>
    by_cases hb : anyBad bad (h ++ [y])
    · obtain ⟨ρ, hρ, hcl⟩ := ih
      refine ⟨ρ, hρ, fun r ↦ ?_⟩
      rw [movesAlong_concat, movesAlong_concat, hcl r, frz_of_anyBad _ _ _ _ hb, frz_of_anyBad _ _ _ _ hb]
    · exact hg _ hb

/-- **The masses are equal**: the shift carries one set onto the other. -/
theorem frzRelO_mass (μ : Ω → ℝ≥0∞) (hμ : ∀ r r', μ r = μ r') (hF : ∀ ρ, keeps ρ → ∀ r, r + ρ ∈ F' ↔ r ∈ F)
    (h0 : ∃ ρ, keeps ρ)
    (hgood : ∀ h, ¬ anyBad bad h → ∃ ρ, keeps ρ ∧ ∀ r, movesAlong (nD' (r + ρ)) h = movesAlong (nD r) h)
    (H H' : Finset Ω) (h : List KeccakState) (hR : frzRelO bad n0 nD nD' F F' H H' h) :
    ∑ r ∈ H, μ r = ∑ r ∈ H', μ r := by
  obtain ⟨Sv, hH, hH'⟩ := hR
  obtain ⟨ρ, hρ, hcl⟩ := frz_shift bad n0 nD nD' keeps h0 hgood h
  refine Finset.sum_nbij' (· + ρ) (· - ρ) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    (fun r _ ↦ add_sub_cancel_right r ρ) (fun r _ ↦ sub_add_cancel r ρ) (fun r _ ↦ hμ r (r + ρ))
  · obtain ⟨h1, h2⟩ := (hH r).1 hr
    exact (hH' _).2 ⟨(hF ρ hρ r).2 h1, by rw [hcl r]; exact h2⟩
  · obtain ⟨h1, h2⟩ := (hH' r).1 hr
    have e := hcl (r - ρ)
    rw [sub_add_cancel] at e
    refine (hH _).2 ⟨(hF ρ hρ (r - ρ)).1 (by rw [sub_add_cancel]; exact h1), ?_⟩
    rw [← e]
    exact h2

omit [AddCommGroup Ω] in
/-- **The opened rows off a bad prefix**: from the moves' rows. -/
theorem frzRelO_rows (P : Out → Ω → Ω → Prop)
    (hrows : ∀ h, ¬ anyBad bad h → ∀ pr r r', nD r h = .inr pr → nD' r' h = .inr pr → P pr r r')
    (H H' : Finset Ω) (h : List KeccakState) (pr : Out) (hb : ¬ anyBad bad h)
    (hH : ∀ r ∈ H, frz bad n0 (nD r) h = .inr pr) (hH' : ∀ r ∈ H', frz bad n0 (nD' r) h = .inr pr) :
    ∀ r ∈ H, ∀ r' ∈ H', P pr r r' := by
  intro r hr r' hr'
  refine hrows h hb pr r r' ?_ ?_
  · rw [← frz_of_not_anyBad bad n0 (nD r) h hb]
    exact hH r hr
  · rw [← frz_of_not_anyBad bad n0 (nD' r') h hb]
    exact hH' r' hr'

end Generic


variable (L : V5zCore.Layout)

/-! ### The opening's history view -/

/-- **The class of a table at the answers `h`**: the opening's moves along `h` (the heads of `openC` on the stream
`h`, the committed levels of `w` given). -/
def clsO (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K) (h : List KeccakState) :
    List (KeccakState ⊕ Option Compile.Proof) :=
  movesAlong (nxtT L w c claim t) h

/-- **Lemma 2's shift at the answers `h`**, the out-of-domain answer kept: data with equal values at the claim's
point have a mask shift with the answers' difference at `z` carrying the first data's classes onto the second's. -/
def ShiftAt (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState) : Prop :=
  ∀ D D' : Fin L.dataDim → K,
    tableEval (L.dataOf D).toArray claim.point = tableEval (L.dataOf D').toArray claim.point →
    ∃ ρ : Fin L.maskDim → K,
      tableEval (L.maskOf ρ).toArray w.z = tableEval (L.dataOf D).toArray w.z - tableEval (L.dataOf D').toArray w.z ∧
      ∀ r, clsO L w c claim (L.table D' (r + ρ)).toArray h = clsO L w c claim (L.table D r).toArray h

/-- **The opened rows at the answers `h`**: two tables whose opening outputs the same proof after `h` agree on the
leaves `rev` reveals of it. -/
def RowsAt (rev : RevF L) (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState) : Prop :=
  ∀ (pr : Option Compile.Proof) (d d' : Fin L.dataDim → K) (r r' : Fin L.maskDim → K),
    nxtT L w c claim (L.table d r).toArray h = .inr pr → nxtT L w c claim (L.table d' r').toArray h = .inr pr →
    ∀ i ∈ revList L (rev w.levels.toArray (c, claim) pr),
      stackWordFast L.n logInvRate (L.table d r).toArray i = stackWordFast L.n logInvRate (L.table d' r').toArray i

/-- **The good histories** of the opening (`histView.good`'s analogue): where the commitment's point has `Surj`,
Lemma 2's shift and the opened rows. -/
def GoodO (rev : RevF L) (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState) : Prop :=
  Surj L w.z → ShiftAt L w c claim h ∧ RowsAt L rev w c claim h

/-- **The bad histories** of the opening (`histView.bad`'s analogue): those not good. -/
def badO (rev : RevF L) (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState) : Prop :=
  ¬ GoodO L rev w c claim h

/-- **The zero table**, the frozen opening's fallback. -/
def zeroT : Array K := (L.table 0 0).toArray

/-! ### The fibres under a shift keeping the answer -/

theorem mem_fib_shift (D D' : Fin L.dataDim → K) (z : List E) (o : E) (ρ : Fin L.maskDim → K)
    (hρ : tableEval (L.maskOf ρ).toArray z = tableEval (L.dataOf D).toArray z - tableEval (L.dataOf D').toArray z)
    (r : Fin L.maskDim → K) : r + ρ ∈ fib L D' z o ↔ r ∈ fib L D z o := by
  simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [ansOf_eq, ansOf_eq, maskEval_add, hρ]
  have e : tableEval (L.dataOf D').toArray z + (tableEval (L.maskOf r).toArray z +
      (tableEval (L.dataOf D).toArray z - tableEval (L.dataOf D').toArray z)) =
      tableEval (L.dataOf D).toArray z + tableEval (L.maskOf r).toArray z := by ring
  rw [e]

theorem table_zero_mask (d : Fin L.dataDim → K) : L.table d 0 = L.dataOf d := by
  simp [V5zCore.Layout.table]

/-! ### `FrozenRel` -/

/-- **Lemma 2 along the frozen opening, at any bad histories off which the history is good**: for every layout,
good points, revealed leaves, data and fallback table. -/
theorem frozenRel_of_good (good : List E → Prop) (rev : RevF L) (D : Fin L.dataDim → K) (t₀ : Array K)
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop)
    (hbad : ∀ w c claim h, Surj L w.z → ¬ bad w c claim h → ShiftAt L w c claim h ∧ RowsAt L rev w c claim h) :
    FrozenRel L good rev D bad t₀ := by
  classical
  intro w o c claim hs _ _ _ hv
  -- the fake data has the data's value at the claim's point
  have hD' : tableEval (L.dataOf D).toArray claim.point =
      tableEval (L.dataOf (fakeData L claim.point claim.value)).toArray claim.point := by
    have h1 := fakeData_spec L claim.point claim.value ⟨D, by rw [table_zero_mask]; exact hv.symm⟩
    rw [table_zero_mask] at h1
    rw [h1, hv]
  -- off a bad prefix the history is good
  have hgood : ∀ h, ¬ anyBad (bad w c claim) h → ShiftAt L w c claim h ∧ RowsAt L rev w c claim h :=
    fun h hb ↦ hbad w c claim h hs (not_bad_of_not_anyBad _ h hb)
  have hmass := frzRelO_mass (bad w c claim) (nxtT L w c claim t₀)
    (fun r ↦ nxtT L w c claim (L.table D r).toArray)
    (fun r ↦ nxtT L w c claim (L.table (fakeData L claim.point claim.value) r).toArray)
    (fib L D w.z o) (fib L (fakeData L claim.point claim.value) w.z o)
    (fun ρ ↦ tableEval (L.maskOf ρ).toArray w.z = tableEval (L.dataOf D).toArray w.z -
      tableEval (L.dataOf (fakeData L claim.point claim.value)).toArray w.z)
    (μm L) (fun r r' ↦ μm_const L r r')
    (fun ρ hρ r ↦ mem_fib_shift L D _ w.z o ρ hρ r)
    ⟨_, shift0_spec L D (fakeData L claim.point claim.value) w.z hs⟩
    (fun h hb ↦ (hgood h hb).1 D _ hD')
  exact ⟨frzRelO (bad w c claim) (nxtT L w c claim t₀) (fun r ↦ nxtT L w c claim (L.table D r).toArray)
      (fun r ↦ nxtT L w c claim (L.table (fakeData L claim.point claim.value) r).toArray)
      (fib L D w.z o) (fib L (fakeData L claim.point claim.value) w.z o),
    frzRelO_start _ _ _ _ _ _,
    hmass,
    fun H H' h hR a ↦ frzRelO_filter _ _ _ _ _ _ H H' _ _ h a hR (fun _ ↦ Finset.mem_filter)
      (fun _ ↦ Finset.mem_filter),
    fun H H' h _ y hR _ _ ↦ frzRelO_append _ _ _ _ _ _ H H' h y hR,
    fun H H' h pr _ hb hH hH' ↦ frzRelO_rows _ _ _ _ _
      (fun h hb pr r r' e e' ↦ (hgood h hb).2 pr D _ r r' e e') H H' h pr hb hH hH'⟩

/-- **Lemma 2 along the frozen opening, at the bad histories `badO`**: for every layout, good points, revealed
leaves, data and fallback table. -/
theorem frozenRel_badO (good : List E → Prop) (rev : RevF L) (D : Fin L.dataDim → K) (t₀ : Array K) :
    FrozenRel L good rev D (badO L rev) t₀ :=
  frozenRel_of_good L good rev D t₀ (badO L rev) fun _ _ _ _ hs hb ↦ (not_not.1 hb) hs

/-! ### C1 ≈ C2 at `W` and `T` -/

/-- **`FrozenRel` at `W`**, the deployed good points, the zero table. -/
theorem frozenRel_W (rev : RevF wLayout) (D : Fin wLayout.dataDim → K) :
    FrozenRel wLayout goodW rev D (badO wLayout rev) (zeroT wLayout) :=
  frozenRel_badO wLayout goodW rev D _

/-- **`FrozenRel` at `T`**, the deployed good points, the zero table. -/
theorem frozenRel_T (rev : RevF tLayout) (D : Fin tLayout.dataDim → K) :
    FrozenRel tLayout goodT rev D (badO tLayout rev) (zeroT tLayout) :=
  frozenRel_badO tLayout goodT rev D _

/-- **C1 ≈ C2 at `W`**, no relational hypothesis: within the two hybrids' flags of the opening's bad histories
(`badO`) and the commitment's point's bound, from `E₀` of at most `Qpre` edges. -/
theorem cutSwapO_W (rev : RevF wLayout) {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (E₀ : Edges) (Qpre : ℕ) (hE : E₀.length ≤ Qpre) :
    Within (adaptHyb wLayout false goodW rev D mid post E₀) (adaptHyb wLayout true goodW rev D mid post E₀)
      (Pr{let b ← (preOne wLayout true D mid >>= badCont wLayout false goodW D
          (flagOpen wLayout (badO wLayout rev) (V5zCore.PlainZkTable.qpo wLayout.n) (σ := σ))).run'
            (E₀, [])}[b = true] +
        Pr{let b ← (preOne wLayout true D mid >>= badCont wLayout true goodW D
          (flagOpen wLayout (badO wLayout rev) (V5zCore.PlainZkTable.qpo wLayout.n) (σ := σ))).run'
            (E₀, [])}[b = true] +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre)) :=
  cutSwap_W rev D mid post (badO wLayout rev) (zeroT wLayout) (frozenRel_W rev D) E₀ Qpre hE

/-- **C1 ≈ C2 at `T`**, no relational hypothesis: within the two hybrids' flags of the opening's bad histories
(`badO`) and the commitment's point's bound, from `E₀` of at most `Qpre` edges. -/
theorem cutSwapO_T (rev : RevF tLayout) {σ : Type} (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (E₀ : Edges) (Qpre : ℕ) (hE : E₀.length ≤ Qpre) :
    Within (adaptHyb tLayout false goodT rev D mid post E₀) (adaptHyb tLayout true goodT rev D mid post E₀)
      (Pr{let b ← (preOne tLayout true D mid >>= badCont tLayout false goodT D
          (flagOpen tLayout (badO tLayout rev) (V5zCore.PlainZkTable.qpo tLayout.n) (σ := σ))).run'
            (E₀, [])}[b = true] +
        Pr{let b ← (preOne tLayout true D mid >>= badCont tLayout true goodT D
          (flagOpen tLayout (badO tLayout rev) (V5zCore.PlainZkTable.qpo tLayout.n) (σ := σ))).run'
            (E₀, [])}[b = true] +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre)) :=
  cutSwap_T rev D mid post (badO tLayout rev) (zeroT tLayout) (frozenRel_T rev D) E₀ Qpre hE

end

end V5z.StepWT

/-- info: 'V5z.StepWT.frozenRel_badO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.frozenRel_badO

/-- info: 'V5z.StepWT.cutSwapO_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwapO_W

/-- info: 'V5z.StepWT.cutSwapO_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwapO_T
