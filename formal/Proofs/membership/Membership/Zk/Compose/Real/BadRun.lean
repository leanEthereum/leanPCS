-- New here: the reporting deployed prover's reports are degenerate events of its transcript.
module

public import Membership.Zk.Compose.Real.BadHit
public import Membership.Zk.Compose.Real.Hides
public import PcsUse.FoldChal

/-!
# The reports of the deployed prover in the transcript

**`Ev T`**: at every function its forward queries agree with (`PcsUse.FwdAgree`), the transcript `T` has a
Keccak-256 run whose challenge lies in `K`, a SHAKE256-320 run whose challenge lies in `fixedSet` (`alphaBad`, `sNear`
and `1`) or a duplex challenge in `K` (`PcsUse.DuplexChal`). **`good_proveCellsHFG`**: every run of the reporting
prover reports such an event (given `wiringCheck`; on the games, `always_recorded_deployedGameF` in `Bad.lean`). Case
by case:

* a commitment not made: none at a function (`PcsUse.commitH_id_isSome`), so no function agrees;
* an out-of-domain coordinate in `K`: a Keccak-256 answer in `K` (`always_recorded_oodBad`);
* `T`'s data missing: `α ∈ alphaBad` (`tData_none_mem`);
* a data point not hiding: `s ∈ sNear` or `t = 1` (`hides_of_claimsAt`), SHAKE256-320 answers of the verifier's chain;
* the honest opening rejected: impossible at a function (`PcsUse.verifyFoldsH_id_proveH`);
* a fold challenge of level `0` in `K`: a duplex challenge in `K` (`PcsUse.always_recorded_verifyFoldsH`).

**`hit_of_ev`**: such an event is a capacity collision, a fresh answer in `fixedBad fixedSet` or a fresh duplex
answer in `PcsUse.foldBad`.
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open LeanPcs Spec.LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Protocol Spec Spec.Membership
open PcsUse (Always FwdAgree DuplexChal mem_commitQueries_append_left mem_commitQueries_append_right)
open Security.Frame (recorded)
open LeanPcs (PermutationTranscript)
open Spec.LeanPcs (Digest320 inK)
open Spec.LeanPcs.Prover (Committed)
open Spec.Prover (grindTries)
open PcsUse.Chain (KRun)
open PcsUse.ShakeChain (SRun)
open Membership.Zk.W (wHides)

-- The deployed index is a large computation: never unfold it.
attribute [local irreducible] deployedIndex

/-! ## The degenerate events -/

/-- **The chain's fixed degenerate challenges**: `alphaBad`, `sNear` and `1`. -/
noncomputable def fixedSet : Finset E := Completeness.alphaBad ∪ sNear ∪ {1}

/-- **A degenerate event of a transcript**: at every function its forward queries agree with, a Keccak-256 run of it
whose challenge lies in `K`, a SHAKE256-320 run whose challenge lies in `fixedSet`, or a duplex challenge of it in
`K`. -/
def Ev (T : LeanPcs.PermutationTranscript) : Prop :=
  ∀ f, FwdAgree f T → (∃ x d, KRun T x d ∧ inK (PcsUse.Chain.chalOf d) = true) ∨
    (∃ x d, SRun T x d ∧ PcsUse.ShakeChain.chalOf d ∈ fixedSet) ∨ ∃ c, DuplexChal T c ∧ inK c = true

theorem Ev.mono {T T' : LeanPcs.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') (hT : Ev T) : Ev T' := fun f hf ↦
  (hT f (hf.mono h)).imp (fun ⟨x, d, hr, hd⟩ ↦ ⟨x, d, hr.mono h, hd⟩) fun h' ↦
    h'.imp (fun ⟨x, d, hr, hd⟩ ↦ ⟨x, d, hr.mono h, hd⟩) fun ⟨c, hc, hk⟩ ↦ ⟨c, PcsUse.DuplexChal.mono h hc, hk⟩

theorem ev_of_kRun {T : LeanPcs.PermutationTranscript} {x : Bytes} {d : Digest320} (hr : KRun T x d)
    (hd : inK (PcsUse.Chain.chalOf d) = true) : Ev T := fun _ _ ↦ Or.inl ⟨x, d, hr, hd⟩

theorem ev_of_sRun {T : LeanPcs.PermutationTranscript} {x : Bytes} {d : Digest320} (hr : SRun T x d)
    (hd : PcsUse.ShakeChain.chalOf d ∈ fixedSet) : Ev T := fun _ _ ↦ Or.inr (Or.inl ⟨x, d, hr, hd⟩)

theorem ev_of_false {T : LeanPcs.PermutationTranscript} (h : ∀ f, FwdAgree f T → False) : Ev T := fun f hf ↦ (h f
    hf).elim

theorem mem_fixedSet_alpha {e : E} (h : e ∈ Completeness.alphaBad) : e ∈ fixedSet := by
  unfold fixedSet; simp [h]

theorem mem_fixedSet_s {e : E} (h : e ∈ sNear) : e ∈ fixedSet := by
  unfold fixedSet; simp [h]

theorem mem_fixedSet_one : (1 : E) ∈ fixedSet := by
  unfold fixedSet; simp

/-- **A degenerate event is a capacity collision, a fresh answer in `fixedBad fixedSet` or a fresh duplex answer in
`foldBad`.** -/
theorem hit_of_ev {T : LeanPcs.PermutationTranscript} (h : Ev T) :
    PcsUse.CapBad T ∨ PcsUse.FreshBad (fixedBad fixedSet) T ∨ PcsUse.RawFreshBad PcsUse.foldBad T := by
  by_cases hc : PcsUse.CapBad T
  · exact Or.inl hc
  obtain ⟨f, hf⟩ := PcsUse.exists_fwdAgree hc
  rcases h f hf with ⟨x, d, hr, hd⟩ | ⟨x, d, hr, hd⟩ | ⟨c, ⟨bs, t, hr, hne, hnf, rfl⟩, hk⟩
  · rcases kRun_bad fixedSet hr hd with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · rcases sRun_bad hr hd with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr (PcsUse.rawFreshBad_of_run hc hr hne hnf ((PcsUse.inK_challengeOf_iff t).mp hk)))

/-! ## Runs whose reports are degenerate events -/

/-- **A run whose report is a degenerate event** of the transcript so far (`L`) and its own. -/
def Good {α : Type} (L : Rpm.Log) (c : Rpm.Comp (α × Bool)) : Prop :=
  Always (recorded c) fun p ↦ p.1.2 = true → Ev (LeanPcs.commitQueries (L ++ p.2))

theorem good_bind {α β : Type} {L : Rpm.Log} {c : Rpm.Comp α} {f : α → Rpm.Comp (β × Bool)}
    {P : α × Rpm.Log → Prop} (hc : Always (recorded c) P) (hf : ∀ p, P p → Good (L ++ p.2) (f p.1)) :
    Good L (c >>= f) :=
  PcsUse.always_recorded_bind hc fun p hp ↦ (hf p hp).mono fun p' h hr ↦ by
    rw [← List.append_assoc]; exact h hr

theorem good_bind' {α β : Type} {L : Rpm.Log} {c : Rpm.Comp α} {f : α → Rpm.Comp (β × Bool)}
    (hf : ∀ p : α × Rpm.Log, Good (L ++ p.2) (f p.1)) : Good L (c >>= f) :=
  good_bind (P := fun _ ↦ True) (PcsUse.Chain.always_true _) fun p _ ↦ hf p

theorem good_pure {α : Type} {L : Rpm.Log} (a : α) (b : Bool) (h : b = true → Ev (LeanPcs.commitQueries L)) :
    Good L (pure (a, b)) := by
  unfold Good
  rw [PcsUse.recorded_pure]
  intro hb
  rw [List.append_nil]
  exact h hb

theorem good_or {α : Type} {L : Rpm.Log} {b : Bool} (hb : b = true → Ev (LeanPcs.commitQueries L))
    {c : Rpm.Comp (α × Bool)} (hc : Good L c) : Good L ((fun r ↦ (r.1, b || r.2)) <$> c) := by
  unfold Good at *
  rw [PcsUse.recorded_map]
  refine PcsUse.always_map (hc.mono fun p h hr ↦ ?_)
  rcases Bool.or_eq_true_iff.mp hr with h1 | h1
  · exact (hb h1).mono fun e he ↦ mem_commitQueries_append_left he
  · exact h h1

/-! ## An opening's report -/

/-- **An opening's report computed in a game**: its data point does not hide the data, or no function agreeing
with the transcript accepts the opening, or a duplex challenge of the transcript is in `K`. -/
theorem always_recorded_openBad {shape : Spec.LeanPcs.Shape} (hs : shape.Valid) {k : Nat} (c : Committed shape)
    (point : Vector E shape.n) (dataPoint : Vector E k) (proof : Spec.Bytes) :
    Always (recorded (openBad (Spec.LeanPcs.shake256_320With Rpm.queryPermutation) Rpm.queryPermutation c point
      dataPoint
        proof)) fun p ↦ p.1 = true → wHides dataPoint = false ∨
      (∀ f, FwdAgree f (LeanPcs.commitQueries p.2) →
        (LeanPcs.verifyFoldsH (M := Id) (Spec.LeanPcs.shake256_320With (M := Id) f) f shape c.commitment
          (c.claimAt point) proof).run = none) ∨
      ∃ c', DuplexChal (LeanPcs.commitQueries p.2) c' ∧ inK c' = true := by
  unfold openBad
  refine PcsUse.always_recorded_bind (PcsUse.Honest.always_and
    (PcsUse.always_recorded_verifyFoldsH_agree _ _ _ _) (PcsUse.always_recorded_verifyFoldsH hs _ _ _))
    fun p hp ↦ ?_
  obtain ⟨hag, hdup⟩ := hp
  rw [PcsUse.recorded_pure]
  intro h
  rcases hw : wHides dataPoint
  · exact Or.inl rfl
  rw [hw] at h
  rcases hf : p.1 with _ | folds
  · refine Or.inr (Or.inl fun f hf' ↦ ?_)
    rw [← hag f (hf'.mono (fun _ ↦ mem_commitQueries_append_left)), hf]
  · rw [hf] at h
    have h1 : ((folds.take Spec.Verifier.Whir.initialFold).all fun x ↦ !inK x) = false := by simpa using h
    obtain ⟨z, hz, hk⟩ := List.all_eq_false.mp h1
    exact Or.inr (Or.inr ⟨z,
      PcsUse.DuplexChal.mono (fun _ ↦ mem_commitQueries_append_left) (hdup folds hf z hz), by simpa using hk⟩)

/-! ## The reports' degenerate events -/

/-- **A commitment not made is a degenerate event**: at every function agreeing with the transcript
it is made (`PcsUse.commitH_id_isSome`), so no function agrees. -/
theorem ev_of_commitH_none {shape : Spec.LeanPcs.Shape} (hv : shape.Valid)
    (words : Vector K (2 ^ shape.n)) {L L' : Rpm.Log}
    (hp : ∀ f, FwdAgree f (LeanPcs.commitQueries L') →
      none = (LeanPcs.Prover.commitH (M := Id) (Spec.LeanPcs.shake256_320With (M := Id) f) f shape
        words).run) :
    Ev (LeanPcs.commitQueries (L ++ L')) :=
  ev_of_false fun f hf ↦ by
    have h := PcsUse.commitH_id_isSome hv f words
    rw [← hp f (hf.mono (fun _ ↦ mem_commitQueries_append_right))] at h
    cases h

/-- **An out-of-domain coordinate in `K` is a degenerate event**: a Keccak-256 challenge in `K`. -/
theorem ev_of_oodBad {L L' : Rpm.Log}
    (h : ∃ x d, KRun (LeanPcs.commitQueries L') x d ∧ inK (PcsUse.Chain.chalOf d) = true) :
    Ev (LeanPcs.commitQueries (L ++ L')) := by
  obtain ⟨x, d, hr, hk⟩ := h
  exact ev_of_kRun (hr.mono (fun _ ↦ mem_commitQueries_append_right)) hk

/-- **The claim points hide the data off `sNear` and `t = 1`**: at claims of `claimsAt` whose `s` is not in `sNear`
and whose `t` is not `1`, both data points hide the data. -/
abbrev HidesOff : Prop :=
  ∀ {words : List K} {α s t r x c sum nU nV : E} {cl : Claims},
    claimsAt logRows words α s t r x c sum nU nV = some cl → s ∉ sNear → t ≠ 1 →
      wHides (wPointOf cl.witness.point) = true ∧ wHides (tPointOf cl.copy.point) = true

/-- **`T`'s data is missing only at `alphaBad`**: at the index and statement, the quotient's table data of any
columns at `α` exists unless `α ∈ Completeness.alphaBad`. -/
abbrev TDataOnlyBad (mv : Nat) (index : Index) (statement : Statement) : Prop :=
  ∀ (u v : Array K) (α : E),
    tableData (2 ^ (mv - 1))
      (quotientCoefficients index statement.words (coefficients (mv - 1) 0 u) (coefficients (mv - 1) 0 v)
        (hCoefficients index u v α) α).1
      (quotientCoefficients index statement.words (coefficients (mv - 1) 0 u) (coefficients (mv - 1) 0 v)
        (hCoefficients index u v α) α).2 (hCoefficients index u v α)
      (index.sigmaU.getD (2 ^ (mv - 1) - 1) 0 * index.sigmaV.getD (2 ^ (mv - 1) - 1) 0) = none →
    α ∈ Completeness.alphaBad

/-- **A claim point that does not hide the data is a degenerate event**: by `hhide`, the verifier's
`s` is in `sNear` or its `t` is `1`, both SHAKE256-320 challenges of the transcript. -/
theorem ev_of_not_hides
    (hhide : HidesOff)
    {T : LeanPcs.PermutationTranscript} {words : List K} {α s t r x c sum nU nV : E} {cl : Claims}
    {ys yt : Bytes} {ds dt : Digest320}
    (hcl : claimsAt logRows words α s t r x c sum nU nV = some cl)
    (hs : SRun T ys ds) (hss : s = PcsUse.ShakeChain.chalOf ds) (ht : SRun T yt dt)
    (htt : t = PcsUse.ShakeChain.chalOf dt)
    (hn : wHides (wPointOf cl.witness.point) = false ∨ wHides (tPointOf cl.copy.point) = false) :
    Ev T := by
  by_cases hs' : s ∈ sNear
  · exact ev_of_sRun hs (hss ▸ mem_fixedSet_s hs')
  by_cases ht' : t = 1
  · exact ev_of_sRun ht (by rw [← htt, ht']; exact mem_fixedSet_one)
  obtain ⟨h1, h2⟩ := hhide hcl hs' ht'
  rcases hn with hn | hn
  · rw [h1] at hn; cases hn
  · rw [h2] at hn; cases hn

/-- **An opening's report is a degenerate event** (`always_recorded_openBad`), in a transcript `T`
holding the commitment's (`Tc`), the opening's (`Tp`) and the report's (`To`): a data point that
does not hide is one by `hide`; the honest opening is accepted at every function agreeing with `T`
(`PcsUse.verifyFoldsH_id_proveH`); a duplex challenge in `K` is one. -/
theorem ev_of_openReport {shape : Spec.LeanPcs.Shape} (hv : shape.Valid)
    {words : Vector K (2 ^ shape.n)} {c : Committed shape} {point : Vector E shape.n}
    {proof : Spec.Bytes} {k : Nat} {dataPoint : Vector E k} {T Tc Tp To : LeanPcs.PermutationTranscript}
    (hTc : ∀ e ∈ Tc, e ∈ T) (hTp : ∀ e ∈ Tp, e ∈ T) (hTo : ∀ e ∈ To, e ∈ T)
    (hc : ∀ f, FwdAgree f Tc →
      some c = (LeanPcs.Prover.commitH (M := Id) (Spec.LeanPcs.shake256_320With (M := Id) f) f shape
        words).run)
    (hp : ∀ f, FwdAgree f Tp →
      some proof = (LeanPcs.Prover.proveH (M := Id) (Spec.LeanPcs.shake256_320With (M := Id) f) f c
        point grindTries).run)
    (hide : wHides dataPoint = false → Ev T)
    (hrep : wHides dataPoint = false ∨
      (∀ f, FwdAgree f To →
        (LeanPcs.verifyFoldsH (M := Id) (Spec.LeanPcs.shake256_320With (M := Id) f) f shape c.commitment
          (c.claimAt point) proof).run = none) ∨
      ∃ c', DuplexChal To c' ∧ inK c' = true) :
    Ev T := by
  rcases hrep with hn | hn | ⟨c', hd, hk⟩
  · exact hide hn
  · refine ev_of_false fun f hf ↦ ?_
    obtain ⟨folds, hfo⟩ := PcsUse.verifyFoldsH_id_proveH hv f _ (hc f (hf.mono hTc)).symm _
      (hp f (hf.mono hTp)).symm
    rw [hn f (hf.mono hTo)] at hfo
    cases hfo
  · exact fun f _ ↦ Or.inr (Or.inr ⟨c', PcsUse.DuplexChal.mono hTo hd, hk⟩)

/-! ## The reporting prover -/

section Prover

variable (draw : UInt64 → Nat → Rpm.Comp (List K)) (wTbl : Array K → Rpm.Comp (Array K))
  (tTbl : TData → Rpm.Comp (Array K)) (mv : Nat) (index : Index) (statement : Statement) (cells : Array K)

/-- **An opening of the run reports a degenerate event**: its report (`ev_of_openReport`), where its data point does
not hide the data a claim point that does not hide either (`ev_of_not_hides`), each transcript met a part of the
final one. -/
theorem ev_of_opening
    (hhide : HidesOff)
    {shape : Spec.LeanPcs.Shape} (hv : shape.Valid)
    {words : Vector K (2 ^ shape.n)} {c : Committed shape} {point : Vector E shape.n}
    {proof : Spec.Bytes} {k : Nat} {dataPoint : Vector E k} {T Tc Tp To Tk : LeanPcs.PermutationTranscript}
    (hTc : ∀ e ∈ Tc, e ∈ T) (hTp : ∀ e ∈ Tp, e ∈ T) (hTo : ∀ e ∈ To, e ∈ T) (hTk : ∀ e ∈ Tk, e ∈ T)
    (hc : ∀ f, FwdAgree f Tc →
      some c = (LeanPcs.Prover.commitH (M := Id) (Spec.LeanPcs.shake256_320With (M := Id) f) f shape
        words).run)
    (hp : ∀ f, FwdAgree f Tp →
      some proof = (LeanPcs.Prover.proveH (M := Id) (Spec.LeanPcs.shake256_320With (M := Id) f) f c
        point grindTries).run)
    {words' : List K} {α s t r x c' sum nU nV : E} {cl : Claims} {ys yt : Bytes} {ds dt : Digest320}
    (hcl : claimsAt logRows words' α s t r x c' sum nU nV = some cl)
    (hs : SRun Tk ys ds) (hss : s = PcsUse.ShakeChain.chalOf ds) (ht : SRun Tk yt dt)
    (htt : t = PcsUse.ShakeChain.chalOf dt)
    (hdp : wHides dataPoint = false →
      wHides (wPointOf cl.witness.point) = false ∨ wHides (tPointOf cl.copy.point) = false)
    (hrep : wHides dataPoint = false ∨
      (∀ f, FwdAgree f To →
        (LeanPcs.verifyFoldsH (M := Id) (Spec.LeanPcs.shake256_320With (M := Id) f) f shape c.commitment
          (c.claimAt point) proof).run = none) ∨
      ∃ c', DuplexChal To c' ∧ inK c' = true) :
    Ev T :=
  ev_of_openReport hv hTc hTp hTo hc hp
    (fun hn ↦ ev_of_not_hides hhide hcl (hs.mono hTk) hss (ht.mono hTk) htt (hdp hn)) hrep

/-- **The openings' reports are degenerate events** (`ev_of_opening`): after a transcript `L` holding `Tw` and `Tt`,
at every function agreeing with which `W`'s and `T`'s commitments are made, and `Tk`, holding the SHAKE256-320 runs of
the claims' challenges `s` and `t`, every report of `openingsHFG` is a degenerate event. -/
theorem good_openingsHFG (hhide : HidesOff) {nI nW nT : Nat}
    (hvW : (⟨nW, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid)
    (hvT : (⟨nT, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid) {L : Rpm.Log} {Tw Tt Tk :
      LeanPcs.PermutationTranscript}
    (hTw : ∀ e ∈ Tw, e ∈ LeanPcs.commitQueries L) (hTt : ∀ e ∈ Tt, e ∈ LeanPcs.commitQueries L)
    (hTk : ∀ e ∈ Tk, e ∈ LeanPcs.commitQueries L) (ic : Committed ⟨nI, Spec.Frame.logInvRate⟩)
    {wc : Committed ⟨nW, Spec.Frame.logInvRate⟩} {tc : Committed ⟨nT, Spec.Frame.logInvRate⟩}
    {wordsW : Vector K (2 ^ nW)} {wordsT : Vector K (2 ^ nT)}
    (hwc : ∀ f, FwdAgree f Tw →
      some wc = (LeanPcs.Prover.commitH (M := Id) (Spec.LeanPcs.shake256_320With (M := Id) f) f _ wordsW).run)
    (htc : ∀ f, FwdAgree f Tt →
      some tc = (LeanPcs.Prover.commitH (M := Id) (Spec.LeanPcs.shake256_320With (M := Id) f) f _ wordsT).run)
    (commitments : Commitments) {claims : Claims} (transcript : Bytes) {words : List K} {α s t r x c sum nU nV : E}
    {ys yt : Bytes} {ds dt : Digest320} (hcl : claimsAt logRows words α s t r x c sum nU nV = some claims)
    (hs : SRun Tk ys ds) (hss : s = PcsUse.ShakeChain.chalOf ds) (ht : SRun Tk yt dt)
    (htt : t = PcsUse.ShakeChain.chalOf dt) :
    Good L (openingsHFG (Spec.LeanPcs.shake256_320With Rpm.queryPermutation) Rpm.queryPermutation ic wc tc commitments
      claims transcript) := by
  unfold openingsHFG
  -- `W`'s opening
  refine good_bind (PcsUse.always_recorded_proveH_agree _ _ _) fun p1 hp1 ↦ ?_
  obtain ⟨_ | wO, L1⟩ := p1
  · exact good_pure _ _ fun h ↦ by cases h
  dsimp only
  refine good_bind (always_recorded_openBad hvW _ _ _ _) fun p2 hp2 ↦ good_or (fun hb ↦
    ev_of_opening hhide hvW (fun e he ↦ by simp [PcsUse.commitQueries_append, hTw e he])
      (fun e he ↦ by simp [PcsUse.commitQueries_append, he]) (fun _ ↦ mem_commitQueries_append_right)
      (fun e he ↦ by simp [PcsUse.commitQueries_append, hTk e he]) hwc hp1 hcl hs hss ht htt .inl (hp2 hb)) ?_
  -- the index's opening
  refine good_bind' fun p3 ↦ ?_
  obtain ⟨_ | iO, L3⟩ := p3
  · exact good_pure _ _ fun h ↦ by cases h
  dsimp only
  -- `T`'s opening
  refine good_bind (PcsUse.always_recorded_proveH_agree _ _ _) fun p4 hp4 ↦ ?_
  obtain ⟨_ | tO, L4⟩ := p4
  · exact good_pure _ _ fun h ↦ by cases h
  dsimp only
  refine good_bind (always_recorded_openBad hvT _ _ _ _) fun p5 hp5 ↦ good_pure _ _ fun hb ↦
    ev_of_opening hhide hvT (fun e he ↦ by simp [PcsUse.commitQueries_append, hTt e he])
      (fun e he ↦ by simp [PcsUse.commitQueries_append, he]) (fun _ ↦ mem_commitQueries_append_right)
      (fun e he ↦ by simp [PcsUse.commitQueries_append, hTk e he]) htc hp4 hcl hs hss ht htt .inr (hp5 hb)

/-- **The reporting prover's reports are degenerate events**, at an index whose shapes are valid, whose rows are
`logRows`, whose `T` data is missing only at `alphaBad` and whose claim points hide the data off `sNear` and `t = 1`. -/
theorem good_proveCellsHFG (hv0 : (⟨index.vars, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid)
    (hv2 : (⟨mv + 2, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid)
    (hv4 : (⟨mv + 4, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid) (hlog : index.circuit.logRows = logRows)
    (htd : TDataOnlyBad mv index statement) (hhide : HidesOff) (L : Rpm.Log) :
    Good L (proveCellsHFG (Spec.LeanPcs.shake256_320With Rpm.queryPermutation) Rpm.queryPermutation draw wTbl tTbl mv
      index statement cells) := by
  unfold proveCellsHFG
  -- the index's commitment
  refine good_bind (PcsUse.always_recorded_commitH_agree _ _) fun p1 hp1 ↦ ?_
  obtain ⟨_ | ic, L1⟩ := p1
  · exact good_pure _ _ fun _ ↦ ev_of_commitH_none hv0 (toWords index.vars index.table) hp1
  dsimp only
  -- the padding and `W`'s table
  refine good_bind' fun p2 ↦ ?_
  refine good_bind' fun p3 ↦ ?_
  -- `W`'s commitment
  refine good_bind (PcsUse.always_recorded_commitH_agree _ _) fun p4 hp4 ↦ ?_
  obtain ⟨_ | wc, L4⟩ := p4
  · exact good_pure _ _ fun _ ↦ ev_of_commitH_none hv2 (toWords (mv + 2) p3.1) hp4
  dsimp only
  -- `W`'s out-of-domain point
  refine good_bind (always_recorded_oodBad wc) fun p5 hp5 ↦ ?_
  refine good_or (fun hb ↦ ev_of_oodBad (hp5 hb)) ?_
  -- `α`
  refine good_bind (Completeness.always_recorded_initWith _) fun p6 ⟨_, _, hch0⟩ ↦ ?_
  rw [hch0]
  refine good_bind (always_recorded_sampleWith' _) fun p7 ⟨_, hα, hch7⟩ ↦ ?_
  rw [hch7]
  dsimp only
  split
  rotate_left
  · -- `T`'s data missing: `α ∈ alphaBad`
    next _ hnone =>
    exact good_pure _ _ fun _ ↦ ev_of_sRun (hα.mono (fun _ ↦ mem_commitQueries_append_right))
      (mem_fixedSet_alpha (htd _ _ _ (Option.eq_none_iff_forall_ne_some.mpr fun d h ↦ hnone d h)))
  next data htdd =>
  refine good_bind' fun p8 ↦ ?_
  -- `T`'s commitment
  refine good_bind (PcsUse.always_recorded_commitH_agree _ _) fun p9 hp9 ↦ ?_
  obtain ⟨_ | tc, L9⟩ := p9
  · exact good_pure _ _ fun _ ↦ ev_of_commitH_none hv4 (toWords (mv + 4) p8.1) hp9
  dsimp only
  refine good_bind (always_recorded_oodBad tc) fun p10 hp10 ↦ ?_
  refine good_or (fun hb ↦ ev_of_oodBad (hp10 hb)) ?_
  -- `s`, the revealed values and the verifier's claims
  refine good_bind' fun p11 ↦ ?_
  obtain ⟨⟨s, chain'⟩, L11⟩ := p11
  dsimp only
  obtain ⟨x, c, sum, nU, nV, hrev⟩ := Completeness.revealedAt_five index
    (coefficients (mv - 1) 0 (columnsOf index cells p2.1.toArray).1)
    (coefficients (mv - 1) 0 (columnsOf index cells p2.1.toArray).2) s
  rw [hrev, hlog]
  simp only [List.cons_append, List.nil_append]
  refine good_bind (always_recorded_verifyWith_some _ _ _ _ _ _ _ _ _ _ _ _ _) fun p12 hp12 ↦ ?_
  obtain ⟨_ | ⟨commitments, claims⟩, L12⟩ := p12
  · exact good_pure _ _ fun h ↦ by cases h
  obtain ⟨α', s', t', rr, ys, yt, ds, dt, hcl, hs, hss, ht, htt⟩ := hp12 _ rfl
  dsimp only
  -- the openings
  exact good_openingsHFG hhide hv2 hv4 (fun e he ↦ by simp [PcsUse.commitQueries_append, he])
    (fun e he ↦ by simp [PcsUse.commitQueries_append, he]) (fun _ ↦ mem_commitQueries_append_right) ic hp4 hp9
    commitments _ hcl hs hss ht htt

end Prover

end Membership.Zk.Compose

end
