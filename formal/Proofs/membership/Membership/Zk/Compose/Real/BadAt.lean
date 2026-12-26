-- New here: the deployed prover's second report (`α ∈ alphaBad`, `t = 1`) is rare, by a union over the game's calls.
module

public import Membership.Zk.Compose.Real.Causes
public import Membership.Zk.Compose.Real.BadHit
public import Membership.Zk.Compose.Real.BadCost
public import Membership.Zk.Compose.Real.Hides
public import LeanPcs.Sound.Rpm.Experiment

/-!
# The second report by a union over the game's calls

The second report of `proveCellsHFG2` (`Causes.lean`) is `T`'s data missing or a coordinate `1` in the witness claim's
data point: `α ∈ alphaBad` or `t = 1`, SHAKE256-320 challenges of the transcript in `atSet` (at most `2^24 + 7`
values, `(2^24 + 7) · 2^128` digests of `2^320`), so a union over the game's calls bounds it:

* `EvAt`, `hit_of_evAt`: a challenge of the transcript in `atSet` is a capacity collision or a fresh answer in
  `fixedBad atSet`;
* `GoodAt`, `good_proveCellsHFG2`: every run's second report is such an event (given that `T`'s data is missing only at
  `alphaBad`, and that a claim at `t ≠ 1` has no coordinate `1` in its witness data point, `tOneOf_eq_false`);
* **`atBad_le`**: the second report of `deployedGameF2` within `atError N`, given `wiringCheck`.
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Protocol Spec Spec.Membership
open PcsUse (Always FwdAgree mem_commitQueries_append_left mem_commitQueries_append_right)
open Security.Frame (recorded)
open LeanPcs (PermutationTranscript)
open Spec.LeanPcs (Digest320 inK)
open Spec.LeanPcs.Prover (Committed)
open PcsUse.TranscriptChain (ChainRun chalOf)
open Membership.Zk.W (wHides)

-- The deployed index is a large computation: never unfold it.
attribute [local irreducible] deployedIndex

/-! ## The second report's challenges -/

/-- **The challenges of the second report**: `alphaBad` and `1`. -/
noncomputable def atSet : Finset E := Completeness.alphaBad ∪ {1}

theorem card_atSet_le : atSet.card ≤ 2 ^ 24 + 7 := by
  have hA : Completeness.alphaBad.card ≤ 2 ^ 24 + 6 :=
    (Finset.card_le_card Finset.subset_union_left).trans Completeness.card_alphaBadC_le
  have h1 := Finset.card_union_le Completeness.alphaBad ({1} : Finset E)
  rw [Finset.card_singleton] at h1
  unfold atSet
  omega

/-- **A second report's event of a transcript**: at every function its forward queries agree with, a SHAKE256-320
run of it whose challenge lies in `atSet`. -/
def EvAt (T : LeanPcs.PermutationTranscript) : Prop :=
  ∀ f, FwdAgree f T → ∃ x d, ChainRun T x d ∧ chalOf d ∈ atSet

theorem EvAt.mono {T T' : LeanPcs.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') (hT : EvAt T) : EvAt T' :=
  fun f hf ↦ (hT f (hf.mono h)).imp fun _ ⟨d, hr, hd⟩ ↦ ⟨d, hr.mono h, hd⟩

theorem evAt_of_sRun {T : LeanPcs.PermutationTranscript} {x : Bytes} {d : Digest320} (hr : ChainRun T x d)
    (hd : chalOf d ∈ atSet) : EvAt T := fun _ _ ↦ ⟨x, d, hr, hd⟩

/-- **Such an event is a capacity collision or a fresh answer in `fixedBad atSet`.** -/
theorem hit_of_evAt {T : LeanPcs.PermutationTranscript} (h : EvAt T) :
    PcsUse.CapBad T ∨ PcsUse.FreshBad (fixedBad atSet) T := by
  by_cases hc : PcsUse.CapBad T
  · exact Or.inl hc
  obtain ⟨f, hf⟩ := PcsUse.exists_fwdAgree hc
  obtain ⟨x, d, hr, hd⟩ := h f hf
  exact sRun_bad hr hd

/-! ## Runs whose second report is such an event -/

/-- **A run whose second report is such an event** of the transcript so far (`L`) and its own. -/
def GoodAt {α : Type} (L : Rpm.Log) (c : Rpm.Comp (α × Bool)) : Prop :=
  Always (recorded c) fun p ↦ p.1.2 = true → EvAt (LeanPcs.commitQueries (L ++ p.2))

theorem goodAt_bind {α β : Type} {L : Rpm.Log} {c : Rpm.Comp α} {f : α → Rpm.Comp (β × Bool)}
    {P : α × Rpm.Log → Prop} (hc : Always (recorded c) P) (hf : ∀ p, P p → GoodAt (L ++ p.2) (f p.1)) :
    GoodAt L (c >>= f) :=
  PcsUse.always_recorded_bind hc fun p hp ↦ (hf p hp).mono fun p' h hr ↦ by
    rw [← List.append_assoc]; exact h hr

theorem goodAt_bind' {α β : Type} {L : Rpm.Log} {c : Rpm.Comp α} {f : α → Rpm.Comp (β × Bool)}
    (hf : ∀ p : α × Rpm.Log, GoodAt (L ++ p.2) (f p.1)) : GoodAt L (c >>= f) :=
  goodAt_bind (P := fun _ ↦ True) (PcsUse.Chain.always_true _) fun p _ ↦ hf p

theorem goodAt_pure {α : Type} {L : Rpm.Log} (a : α) (b : Bool) (h : b = true → EvAt (LeanPcs.commitQueries L)) :
    GoodAt L (pure (a, b)) := by
  unfold GoodAt
  rw [PcsUse.recorded_pure]
  intro hb
  rw [List.append_nil]
  exact h hb

/-- A map of the first output keeps the second report. -/
theorem goodAt_map_fst {α β : Type} {L : Rpm.Log} (g : α → β) {c : Rpm.Comp (α × Bool)} (hc : GoodAt L c) :
    GoodAt L ((fun r ↦ (g r.1, r.2)) <$> c) := by
  unfold GoodAt at *
  rw [PcsUse.recorded_map]
  exact PcsUse.always_map (hc.mono fun _ h hr ↦ h hr)

/-- A second report fixed before a computation is an event of the transcript before it. -/
theorem goodAt_const {α : Type} {L : Rpm.Log} {b : Bool} (hb : b = true → EvAt (LeanPcs.commitQueries L))
    (c : Rpm.Comp α) : GoodAt L ((fun r ↦ (r, b)) <$> c) := by
  unfold GoodAt
  rw [PcsUse.recorded_map]
  exact PcsUse.always_map ((PcsUse.Chain.always_true _).mono fun _ _ hr ↦
    (hb hr).mono fun _ he ↦ mem_commitQueries_append_left he)

/-! ## `t = 1` -/

/-- **A claim at `t ≠ 1` has no coordinate `1` in its witness data point.** -/
theorem tOneOf_eq_false {words : List K} {α s t r x c sum nU nV : E} {cl : Claims}
    (hcl : claimsAt logRows words α s t r x c sum nU nV = some cl) (ht : t ≠ 1) : tOneOf cl = false := by
  obtain ⟨hw, -⟩ := claimsAt_points hcl
  unfold tOneOf
  rw [hw, wPointOf_embed, Bool.not_eq_false', List.all_eq_true]
  intro y hy
  rcases mem_toPoint hy with h | h
  · exact bne_iff_ne.mpr (witness_ne_one ht y h)
  · rw [h]
    decide

/-! ## The second reporting prover -/

section Prover

variable (draw : UInt64 → Nat → Rpm.Comp (List K)) (wTbl : Array K → Rpm.Comp (Array K))
  (tTbl : TData → Rpm.Comp (Array K)) (mv : Nat) (index : Index) (statement : Statement) (cells : Array K)

/-- **The second reporting prover's second reports are such events**, at an index whose rows are `logRows` and
whose `T` data is missing only at `alphaBad`. -/
theorem good_proveCellsHFG2 (hlog : index.circuit.logRows = logRows) (htd : TDataOnlyBad mv index statement)
    (L : Rpm.Log) :
    GoodAt L (proveCellsHFG2 (Spec.LeanPcs.shake256_320With Rpm.queryPermutation) Rpm.queryPermutation draw wTbl
      tTbl mv index statement cells) := by
  unfold proveCellsHFG2 tailHFG2
  -- the index's commitment
  refine goodAt_bind' fun p1 ↦ ?_
  obtain ⟨_ | ic, L1⟩ := p1
  · exact goodAt_pure _ _ fun h ↦ by cases h
  dsimp only
  -- the padding and `W`'s table
  refine goodAt_bind' fun p2 ↦ ?_
  refine goodAt_bind' fun p3 ↦ ?_
  -- `W`'s commitment
  refine goodAt_bind' fun p4 ↦ ?_
  obtain ⟨_ | wc, L4⟩ := p4
  · exact goodAt_pure _ _ fun h ↦ by cases h
  dsimp only
  -- `W`'s out-of-domain point
  refine goodAt_bind' fun p5 ↦ ?_
  refine goodAt_map_fst (fun x : Option Proof × Bool ↦ (x.1, p5.1 || x.2)) ?_
  -- `α`
  refine goodAt_bind (Completeness.always_recorded_initWith _) fun p6 ⟨_, _, hch0⟩ ↦ ?_
  rw [hch0]
  refine goodAt_bind (always_recorded_sampleWith' _) fun p7 ⟨_, hα, hch7⟩ ↦ ?_
  rw [hch7]
  dsimp only
  split
  rotate_left
  · -- `T`'s data missing: `α ∈ alphaBad`
    next _ hnone =>
    exact goodAt_pure _ _ fun _ ↦ evAt_of_sRun (hα.mono (fun _ ↦ mem_commitQueries_append_right))
      (Finset.mem_union_left _ (htd _ _ _ (Option.eq_none_iff_forall_ne_some.mpr fun d h ↦ hnone d h)))
  next data htdd =>
  refine goodAt_bind' fun p8 ↦ ?_
  -- `T`'s commitment
  refine goodAt_bind' fun p9 ↦ ?_
  obtain ⟨_ | tc, L9⟩ := p9
  · exact goodAt_pure _ _ fun h ↦ by cases h
  dsimp only
  refine goodAt_bind' fun p10 ↦ ?_
  refine goodAt_map_fst (fun x : Option Proof × Bool ↦ (x.1, p10.1 || x.2)) ?_
  -- `s`, the revealed values and the verifier's claims
  refine goodAt_bind' fun p11 ↦ ?_
  obtain ⟨⟨s, chain'⟩, L11⟩ := p11
  dsimp only
  obtain ⟨x, c, sum, nU, nV, hrev⟩ := Completeness.revealedAt_five index
    (coefficients (mv - 1) 0 (columnsOf index cells p2.1.toArray).1)
    (coefficients (mv - 1) 0 (columnsOf index cells p2.1.toArray).2) s
  rw [hrev, hlog]
  simp only [List.cons_append, List.nil_append]
  refine goodAt_bind (always_recorded_verifyWith_some _ _ _ _ _ _ _ _ _ _ _ _ _) fun p12 hp12 ↦ ?_
  obtain ⟨_ | ⟨commitments, claims⟩, L12⟩ := p12
  · exact goodAt_pure _ _ fun h ↦ by cases h
  obtain ⟨α', s', t', rr, ys, yt, ds, dt, hcl, hs, hss, ht, htt⟩ := hp12 _ rfl
  dsimp only
  -- the openings, under `tOneOf` of the claims: `t = 1`
  refine goodAt_const (fun hb ↦ ?_) _
  by_cases ht1 : t' = 1
  · exact evAt_of_sRun (ht.mono fun _ ↦ mem_commitQueries_append_right)
      (Finset.mem_union_right _ (by rw [← htt, ht1]; exact Finset.mem_singleton_self _))
  · rw [tOneOf_eq_false hcl ht1] at hb
    cases hb

end Prover

/-! ## The game -/

/-- **The deployed prover's second reports are such events**, given `wiringCheck`. -/
theorem good_deployedF2 (hW : Completeness.wiringCheck = true) (st : Statement) (w : Witness) :
    GoodAt [] (deployedF2 st w) := by
  unfold deployedF2
  refine good_proveCellsHFG2 _ _ _ _ _ _ _ Completeness.logRows_circuit ?_ []
  intro u v α h
  simp only [Completeness.vars_sub_one] at h
  exact tData_none_mem hW (st := st) (u := u) (v := v) h

/-- **The game's second reports are such events of its transcript**, given `wiringCheck`. -/
theorem always_recorded_deployedGameF2 (hW : Completeness.wiringCheck = true) {γ : Type} (pre : Rpm.Comp γ)
    (sel : γ → Option (Statement × Witness)) (dec : γ → Option Proof → Rpm.Comp Bool) :
    Always (recorded (deployedGameF2 pre sel dec)) fun p ↦ p.1.2 = true → EvAt (LeanPcs.commitQueries p.2) := by
  unfold deployedGameF2
  refine PcsUse.always_recorded_bind (PcsUse.Chain.always_true _) fun p _ ↦ ?_
  rcases hs : sel p.1 with _ | ⟨st, w⟩
  · simp only [PcsUse.recorded_pure]
    intro h
    cases h
  · refine PcsUse.always_recorded_bind (good_deployedF2 hW st w) fun q hq ↦ ?_
    rw [PcsUse.recorded_map]
    refine PcsUse.always_map ((PcsUse.Chain.always_true _).mono fun r _ h ↦ ?_)
    exact (hq h).mono fun e he ↦ by
      simp only [List.nil_append] at he
      exact mem_commitQueries_append_right (mem_commitQueries_append_left he)

/-- **The error of the second report**: a fresh answer in `fixedBad atSet`, `(2^24 + 7) / 2^192` a call, and the
capacity collisions. -/
def atError (N : Nat) : Rat :=
  ((N : Rat) + Security.Membership.proofCalls) * (2 ^ 24 + 7) / 2 ^ 192 +
    ((N : Rat) + Security.Membership.proofCalls) ^ 2 / 2 ^ 505

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- The bound's arithmetic. -/
theorem at_arith (q : ℚ) :
    q * (2 * q) / 2 ^ 512 + q ^ 2 / 2 ^ 508 + (q * ((2 ^ 24 + 7) * 2 ^ 128) / 2 ^ 320 + q ^ 2 / 2 ^ 508) ≤
      q * (2 ^ 24 + 7) / 2 ^ 192 + q ^ 2 / 2 ^ 505 := by
  have e : q * (2 * q) / 2 ^ 512 + q ^ 2 / 2 ^ 508 + (q * ((2 ^ 24 + 7) * 2 ^ 128) / 2 ^ 320 + q ^ 2 / 2 ^ 508) =
      q * (2 ^ 24 + 7) / 2 ^ 192 + q ^ 2 * (2 / 2 ^ 512 + 2 / 2 ^ 508) := by ring
  rw [e]
  have h2 : q ^ 2 * (2 / 2 ^ 512 + 2 / 2 ^ 508) ≤ q ^ 2 / 2 ^ 505 := by
    rw [div_eq_mul_one_div (q ^ 2) (2 ^ 505)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg q)
  linarith

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- **The second report is rare**, given `wiringCheck`: for a first phase and a decision of at most `N` calls, and
well-formed statements, within `atError N`. -/
theorem atBad_le (hW : Completeness.wiringCheck = true) {γ : Type} (pre : Rpm.Comp γ)
    (sel : γ → Option (Statement × Witness)) (dec : γ → Option Proof → Rpm.Comp Bool) (N : Nat)
    (hN : pre.QueryCostWithin Rpm.permutationCallCost N
      (fun c rest ↦ ∀ proof, (dec c proof).QueryCostAtMost Rpm.permutationCallCost rest))
    (hwf : ∀ c st w, sel c = some (st, w) → st.wellFormed = true) :
    Rpm.Pr (Rpm.run (deployedGameF2 pre sel dec)) (fun z ↦ z.2 = true) ≤ atError N := by
  have hc : (deployedGameF2 pre sel dec).QueryCostAtMost Rpm.permutationCallCost
      (N + Security.Membership.proofCalls) := by
    refine (LeanPcs.queryCostAtMost_map _ Prod.fst _ _).mp ?_
    rw [fst_deployedGameF2]
    exact deployedGameF_cost pre sel dec N hN hwf
  rw [PcsUse.Pr_run_recorded]
  refine (PcsUse.Pr_run_le_of_always (always_recorded_deployedGameF2 hW pre sel dec)
    (q := fun p ↦ PcsUse.CapBad (LeanPcs.commitQueries p.2) ∨
      PcsUse.FreshBad (fixedBad atSet) (LeanPcs.commitQueries p.2))
    fun p hp hm ↦ hit_of_evAt (hp hm)).trans ?_
  refine (PcsUse.Pr_run_or_le _ _ _).trans ((add_le_add (PcsUse.capBad_le _ hc)
    (PcsUse.fresh_le _ hc (fixedBad atSet) (b := (2 ^ 24 + 7) * 2 ^ 128) fun L m _ ↦
      (card_fixedBad_le atSet L m).trans (Nat.mul_le_mul_right _ card_atSet_le))).trans ?_)
  refine le_of_eq_of_le ?_ ((at_arith ((N : ℚ) + Security.Membership.proofCalls)).trans (le_of_eq ?_))
  · push_cast
    ring
  · unfold atError
    ring

end Membership.Zk.Compose

end
