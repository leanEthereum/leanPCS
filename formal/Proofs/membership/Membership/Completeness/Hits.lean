-- New here: what the honest run's degenerate stops leave in the transcript.
module

public import Membership.Completeness.Games
public import Membership.Completeness.Chain
public import Membership.Completeness.Quotient
public import Membership.Completeness.Cells
public import PcsUse.Honest

/-!
# The honest run's degenerate stops in the transcript

Recorded, the guarded experiment's log holds, as SHAKE256-320 runs (`PcsUse.TranscriptChain.ChainRun`), the chains whose
challenges stopped it (**`always_hit`**): `T`'s data missing at the prover's `α`, which for a choice in scope puts
`α` in `alphaBad` (`ConsistentHonest`), a hit `HitA`; the verifier refusing the prover's stream, a hit `HitV` (the
prover's chain and the verifier's on the same messages, `next_u, next_v` the prover's `σ_u(s), σ_v(s)`); the frame
check's `α` in `alphaBad`, a hit `HitA`.
-/

@[expose] public section

open Security

namespace Membership.Completeness

open PcsUse.Honest

attribute [local irreducible] Spec.Membership.deployedIndex Spec.Membership.membership
  Spec.Membership.membershipBuilder

open LeanPcs Spec.Keccak
open Spec.LeanPcs hiding verifyWith
open Spec.Field Spec.LeanIsa LeanPcs.Protocol Spec Spec.Membership
open PcsUse (Always)
open Security.Frame (recorded)
open LeanPcs (PermutationTranscript)
open Spec.LeanPcs (Digest320)
open Membership.Soundness (pend)
open PcsUse.TranscriptChain (ChainRun stateOf chalOf)
open Security.Membership (proofCalls)

/-- A transcript's part is in the transcript. -/
theorem sub_right (T T' : LeanPcs.PermutationTranscript) : ∀ e ∈ T', e ∈ T ++ T' := fun _ h ↦ List.mem_append_right _ h

/-! ## The chain's draws -/

/-- A chain hash computed in a game is the state of a SHAKE256-320 run of its transcript. -/
theorem always_recorded_chainHash (x : Bytes) :
    Always (recorded (chainHashWith Rpm.queryPermutation x)) fun p ↦
      ∃ d, ChainRun (LeanPcs.commitQueries p.2) x d ∧ p.1 = stateOf d :=
  PcsUse.TranscriptChain.always_recorded_stateOf x

/-- A recorded `initWith` logs a SHAKE256-320 run of the label, whose digest is the chain's state. -/
theorem always_recorded_initWith (lab : Bytes) :
    Always (recorded (Chain.initWith Rpm.queryPermutation lab)) fun p ↦
      ∃ d, ChainRun (LeanPcs.commitQueries p.2) lab d ∧ p.1 = ⟨stateOf d, []⟩ := by
  rw [initWith_eq, PcsUse.recorded_map]
  exact PcsUse.always_map ((always_recorded_chainHash lab).mono fun p ⟨d, hd, he⟩ ↦
    ⟨d, hd, by rw [he]⟩)

theorem always_recorded_sampleWith (st : Bytes) (xs : List E) :
    Always (recorded (((⟨st, []⟩ : Chain).absorbAll xs).sampleWith Rpm.queryPermutation)) fun p ↦
      ∃ d, ChainRun (LeanPcs.commitQueries p.2) (st ++ pend xs) d ∧ p.1 = (chalOf d, ⟨stateOf d, []⟩) := by
  rw [absorbAll_eq, sampleWith_eq, PcsUse.recorded_map]
  exact PcsUse.always_map ((always_recorded_chainHash _).mono fun p ⟨d, hd, he⟩ ↦
    ⟨d, by simpa using hd, by rw [he]; rfl⟩)

/-! ## `α` and `T`'s data -/

/-- **What `stageA` leaves**: the label's and the first draw's runs; `α` their challenge; the chain after them; at a
stop, `T`'s data missing at `α`. -/
theorem alwaysR_stageA {ε : Type} (err : Fail → ε) (index : Index) (st : Statement) (cells : Array K)
    (icom : Spec.LeanPcs.Commitment) (padding : List K) (wcom : Spec.LeanPcs.Commitment) :
    AlwaysR (stageA Rpm.queryPermutation Security.Membership.uniformDraw err index st cells icom padding wcom)
      fun r T ↦ ∃ d0 dα, ChainRun T (label icom st) d0 ∧ ChainRun T (stateOf d0 ++ pend (sentOf wcom)) dα ∧
        (∀ e, r = .error e → tdAt index st cells padding (chalOf dα) = none) ∧
        (∀ a, r = .ok a → a.1 = ⟨stateOf dα, []⟩) := by
  unfold stageA
  refine alwaysR_lift_bind (R := fun ch T ↦ ∃ d, ChainRun T (label icom st) d ∧ ch = ⟨stateOf d, []⟩) _
    (always_recorded_initWith _) fun chain T hc ↦ ?_
  obtain ⟨d0, h0, hch⟩ := hc
  cases hch
  refine alwaysR_lift_bind (R := fun p T ↦ ∃ d, ChainRun T (stateOf d0 ++ pend (sentOf wcom)) d ∧
    p = (chalOf d, ⟨stateOf d, []⟩)) _ (always_recorded_sampleWith _ _) fun p T' hp ↦ ?_
  obtain ⟨dα, hα, hp⟩ := hp
  cases hp
  dsimp only
  rcases hd : tdAt index st cells padding (chalOf dα) with _ | data
  · refine alwaysR_throw _ ⟨d0, dα, h0.mono fun e he ↦ by simp [he], hα.mono fun e he ↦ by simp [he],
      fun _ _ ↦ hd, fun _ h ↦ (by cases h)⟩
  · refine alwaysR_lift_bind (R := fun _ _ ↦ True) _ ((PcsUse.Chain.always_true _).mono fun _ _ ↦ trivial)
      fun tm T'' _ ↦ alwaysR_pure _ ?_
    refine ⟨d0, dα, h0.mono fun e he ↦ by simp [he], hα.mono fun e he ↦ by simp [he], fun _ h ↦ (by cases h),
      fun a ha ↦ (by cases ha; rfl)⟩

/-! ## The verifier's reduction -/

section Reduce

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

/-- **The reduction past its checks is the five calls, then `claimsAt`.** -/
theorem reduceWith_body (index : Spec.LeanPcs.Commitment) (st : Statement) (w0 w1 wOod t0 t1 tOod x c sum nU nV : E)
    (h3 : (!supported logRows || w0.c2 != 0 || t0.c2 != 0) = false) :
    reduceWith π index st [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV] logRows =
      (fun o ↦ o.bind fun ch ↦ (claimsAt logRows st.words ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 x c sum nU nV).map
        fun claims ↦ (⟨((w0, w1), (t0, t1)), (wOod, tOod), claims, (x, c, sum)⟩ : Reduced)) <$>
        Membership.Soundness.chalsBody π (label index st) [w0, w1, wOod] [t0, t1, tOod] [x, c, sum, nU, nV] := by
  unfold reduceWith
  simp [h3, Chain.initWith, Chain.sampleWith, Chain.absorbAll, Chain.absorb, Membership.Soundness.chalsBody,
    Membership.Soundness.pend, chainHashWith, PcsUse.TranscriptChain.stateOf, PcsUse.TranscriptChain.chalOf, map_bind]

end Reduce

/-- **The five calls computed in a game return challenges, runs of its transcript.** -/
theorem always_recorded_chalsBody' (lab : Bytes) (ws ts xs : List E) :
    Always (recorded (Membership.Soundness.chalsBody Rpm.queryPermutation lab ws ts xs)) fun p ↦
      ∃ ch, p.1 = some ch ∧ Membership.Soundness.BodyRuns (LeanPcs.commitQueries p.2) lab ws ts xs ch := by
  have h1 := Membership.Soundness.always_recorded_chalsBody lab ws ts xs
  have h2 : Always (Membership.Soundness.chalsBody Rpm.queryPermutation lab ws ts xs) fun o ↦ o.isSome := by
    unfold Membership.Soundness.chalsBody
    refine PcsUse.always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ ?_
    refine PcsUse.always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ ?_
    refine PcsUse.always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ ?_
    refine PcsUse.always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ ?_
    exact PcsUse.always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ rfl
  have h2' : Always (recorded (Membership.Soundness.chalsBody Rpm.queryPermutation lab ws ts xs))
      fun p ↦ p.1.isSome := by
    rw [← PcsUse.fst_recorded (Membership.Soundness.chalsBody Rpm.queryPermutation lab ws ts xs)] at h2
    exact PcsUse.always_of_map h2
  refine (always_and h1 h2').mono fun p ⟨hb, hs⟩ ↦ ?_
  obtain ⟨ch, hch⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨ch, hch, hb ch hch⟩

theorem rootHalves_c2 {r : Bytes} (h : r.length = 40) : (rootHalves r).1.c2 = 0 := by
  have := Base.Evm.halvesRoot_rootHalves h
  unfold halvesRoot at this
  split at this
  · assumption
  · cases this

/-- **The verifier refusing an honest-shaped stream refuses its challenges**, runs of the transcript. -/
theorem always_recorded_verifyWith (index : Spec.LeanPcs.Commitment) {st : Statement} (hwf : st.wellFormed = true)
    {wR tR : Bytes} (hw : wR.length = 40) (ht : tR.length = 40) (wOod tOod x c sum nU nV : E) :
    Always (recorded (verifyWith Rpm.queryPermutation index st
        [(rootHalves wR).1, (rootHalves wR).2, wOod, (rootHalves tR).1, (rootHalves tR).2, tOod, x, c, sum, nU, nV]
        logRows)) fun p ↦ p.1 = none → ∃ ch,
      Membership.Soundness.BodyRuns (LeanPcs.commitQueries p.2) (label index st)
        [(rootHalves wR).1, (rootHalves wR).2, wOod] [(rootHalves tR).1, (rootHalves tR).2, tOod] [x, c, sum, nU, nV]
        ch ∧ claimsAt logRows st.words ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 x c sum nU nV = none := by
  have h3 : (!supported logRows || (rootHalves wR).1.c2 != 0 || (rootHalves tR).1.c2 != 0) = false := by
    simp [rootHalves_c2 hw, rootHalves_c2 ht, supported, Spec.Membership.minLogRows,
        Spec.Membership.maxLogRows, logRows]
  unfold verifyWith
  simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [reduceWith_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3, bind_map_left]
  refine PcsUse.always_recorded_bind (always_recorded_chalsBody' _ _ _ _) fun p hp ↦ ?_
  obtain ⟨ch, hch, hb⟩ := hp
  rw [hch]
  simp only [Option.bind_some]
  rcases hcl : claimsAt logRows st.words ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 x c sum nU nV with _ | cl
  · intro _
    refine ⟨ch, ?_, hcl⟩
    simpa [PcsUse.recorded_pure] using hb
  · simp only [Option.map_some, Base.Evm.halvesRoot_rootHalves hw,
      Base.Evm.halvesRoot_rootHalves ht]
    intro h
    cases h

/-! ## `s` and the verifier -/

/-- `revealedAt` returns five values. -/
theorem revealedAt_five (index : Index) (uC vC : Array K) (s : E) :
    ∃ x c sum nU nV, revealedAt index uC vC s = [x, c, sum, nU, nV] :=
  ⟨_, _, _, _, _, rfl⟩

/-- **What `stageS` leaves**: `s`'s run, after the chain's state; at a stop, the verifier's challenges, runs of the
transcript, refused on the stream. -/
theorem alwaysR_stageS {ε : Type} (err : Fail → ε) (index : Index) (hl : index.circuit.logRows = logRows)
    {st : Statement} (hwf : st.wellFormed = true) (cells : Array K) (padding : List K) (icom wcom :
      Spec.LeanPcs.Commitment)
    (dα : Digest320) (tcom : Spec.LeanPcs.Commitment) :
    AlwaysR (stageS Rpm.queryPermutation err index st cells padding icom wcom ⟨stateOf dα, []⟩ tcom) fun r T ↦
      ∃ ds, ChainRun T (stateOf dα ++ pend (sentOf tcom)) ds ∧ ∀ e, r = .error e →
        ∃ x c sum nU nV, revAt index cells padding (chalOf ds) = [x, c, sum, nU, nV] ∧ ∃ ch,
          Membership.Soundness.BodyRuns T (label icom st) (sentOf wcom) (sentOf tcom) [x, c, sum, nU, nV] ch ∧
          claimsAt logRows st.words ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 x c sum nU nV = none := by
  unfold stageS
  refine alwaysR_lift_bind (R := fun q T ↦ ∃ ds, ChainRun T (stateOf dα ++ pend (sentOf tcom)) ds ∧
    q = (chalOf ds, ⟨stateOf ds, []⟩)) _ (always_recorded_sampleWith _ _) fun q T hq ↦ ?_
  obtain ⟨ds, hs, rfl⟩ := hq
  obtain ⟨x, c, sum, nU, nV, hrev⟩ := revealedAt_five index (coeffsOf index cells padding).1
    (coeffsOf index cells padding).2 (chalOf ds)
  have hrev' : revAt index cells padding (chalOf ds) = [x, c, sum, nU, nV] := hrev
  dsimp only
  rw [hrev', hl]
  refine alwaysR_lift_bind (R := fun o T' ↦ o = none → ∃ ch, Membership.Soundness.BodyRuns T' (label icom st)
    (sentOf wcom) (sentOf tcom) [x, c, sum, nU, nV] ch ∧
    claimsAt logRows st.words ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 x c sum nU nV = none) _ ?_ fun o T' ho ↦ ?_
  · have := always_recorded_verifyWith icom hwf (LeanPcs.digestBytes_length wcom.root)
      (LeanPcs.digestBytes_length tcom.root) wcom.oodValue tcom.oodValue x c sum nU nV
    simpa [sentOf] using this
  · rcases o with _ | r
    · refine alwaysR_throw _ ⟨ds, hs.mono fun e he ↦ by simp [he], fun e _ ↦ ⟨x, c, sum, nU, nV, hrev', ?_⟩⟩
      obtain ⟨ch, hb, hcl⟩ := ho rfl
      exact ⟨ch, hb.mono fun e he ↦ by simp [he], hcl⟩
    · exact alwaysR_pure _ ⟨ds, hs.mono fun e he ↦ by simp [he], fun e h ↦ (by cases h)⟩

/-! ## The honest prover's degenerate stops -/

/-- A hit of the honest chain. -/
def Hit (T : LeanPcs.PermutationTranscript) : Prop := HitA T ∨ HitV T

theorem Hit.mono {T T' : LeanPcs.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') : Hit T → Hit T'
  | .inl hA => .inl (hA.mono h)
  | .inr hV => .inr (hV.mono h)

theorem alwaysR_of_alwaysE {ε α : Type} {x : ExceptT ε Rpm.Comp α} {P : ε → Prop} (h : AlwaysE x P) :
    AlwaysR x fun r _ ↦ ∀ e, r = .error e → P e := by
  unfold AlwaysR
  unfold AlwaysE at h
  rw [← PcsUse.fst_recorded x.run] at h
  exact PcsUse.always_of_map h

/-- `T`'s data at the deployed index is `tData`'s. -/
theorem tdAt_eq (st : Statement) (cs : Array K) (padding : List K) (α : E) :
    tdAt (deployedIndex ()) st cs padding α = tData st (cols cs padding.toArray).1 (cols cs padding.toArray).2 α := by
  simp only [tdAt, tData, colsOf, cols, vars_sub_one, sigmaTop]

/-- The revealed values at the deployed index. -/
theorem revAt_eq (cs : Array K) (padding : List K) (s : E) :
    revAt (deployedIndex ()) cs padding s =
      [(Membership.F1.mapE (msg₁ (cols cs padding.toArray).1 (cols cs padding.toArray).2).u).eval s,
        (Membership.F1.mapE (msg₁ (cols cs padding.toArray).1 (cols cs padding.toArray).2).v).eval (s + 1),
        (Membership.F1.mapE (msg₁ (cols cs padding.toArray).1 (cols cs padding.toArray).2).u).eval (s + 1) +
          (Membership.F1.mapE (msg₁ (cols cs padding.toArray).1 (cols cs padding.toArray).2).v).eval s,
        sigmaUE.eval s, sigmaVE.eval s] := by
  simp only [revAt, colsOf, cols, vars_sub_one]
  rw [revealedAt_eq]
  rfl

/-- **A choice in scope makes `T`'s data at every `α` off `alphaBad`.** -/
theorem tdAt_some (hW : wiringCheck = true) {choice : Security.Membership.CompletenessChoice} (hv : choice.Valid)
    (padding : List K) {α : E} (hα : α ∉ alphaBad) :
    tdAt (deployedIndex ()) choice.statement (cells (deployedIndex ()).circuit choice.witness) padding α ≠ none := by
  rw [tdAt_eq, deployedIndex_circuit]
  obtain ⟨data, hd, -⟩ := consistentHonest hW choice.statement _ _ (cols_fst_size _ _) (cols_snd_size _ _)
    (sat_msg₁ sat_honest hv.1 padding.toArray) α hα
  rw [hd]
  simp

/-- What a stop of the honest prover leaves, for `alwaysR_proveOf`. -/
def StopHit {α : Type} (r : Except IOut α) (T : LeanPcs.PermutationTranscript) : Prop :=
  ∀ e, r = .error e → e.fail = some .tData ∨ e.fail = some .verify → Hit T

theorem StopHit.up {α : Type} {r : Except IOut α} {T T' : LeanPcs.PermutationTranscript} (h : ∀ x ∈ T', x ∈ T)
    (hs : StopHit r T') : StopHit r T :=
  fun e he hf ↦ (hs e he hf).mono h

theorem StopHit.cast {α β : Type} {e : IOut} {T : LeanPcs.PermutationTranscript} (h : StopHit (.error e : Except IOut α)
    T) :
    StopHit (.error e : Except IOut β) T :=
  fun e' he' hf ↦ by cases he'; exact h e rfl hf

/-- **The honest prover's degenerate stops are hits of the transcript**: for a choice in scope, a stop at `T`'s data
or at the verifier's refusal leaves a hit of its record. -/
theorem alwaysR_proveOf (hW : wiringCheck = true) {choice : Security.Membership.CompletenessChoice}
    (hv : choice.Valid) : AlwaysR (proveOf choice) StopHit := by
  have hwf := wellFormed_of_valid hv
  -- a stop that is neither, any record
  have other : ∀ {α : Type} (x : ExceptT IOut Rpm.Comp α) (f : Fail), f ≠ .tData → f ≠ .verify →
      AlwaysE x (fun e ↦ e = failOut choice f) → AlwaysR x StopHit :=
    fun x f h1 h2 hx ↦ (alwaysR_of_alwaysE hx).mono fun r T h e he hf ↦ by
      rw [h e he] at hf
      rcases hf with hf | hf
      · exact (h1 (Option.some.inj hf)).elim
      · exact (h2 (Option.some.inj hf)).elim
  unfold proveOf proveAll
  refine alwaysR_bind (other _ .commit (by decide) (by decide) (alwaysE_commitS _ _ _ _))
    (fun e T h ↦ h.cast) fun ic T _ ↦ PcsUse.Honest.AlwaysR.mono ?_ fun r T' h ↦ StopHit.up (sub_right T T') h
  refine alwaysR_lift_bind (R := fun _ _ ↦ True) _ ((PcsUse.Chain.always_true _).mono fun _ _ ↦ trivial)
    fun d T₁ _ ↦ PcsUse.Honest.AlwaysR.mono ?_ fun r T' h ↦ StopHit.up (sub_right T₁ T') h
  refine alwaysR_bind (other _ .commit (by decide) (by decide) (alwaysE_commitS _ _ _ _))
    (fun e T h ↦ h.cast) fun wc T₂ _ ↦ PcsUse.Honest.AlwaysR.mono ?_ fun r T' h ↦ StopHit.up (sub_right T₂ T') h
  refine alwaysR_bind (alwaysR_stageA _ _ _ _ _ _ _) (fun e T₃ h ↦ ?_) fun a T₃ ha ↦ ?_
  · -- the stop at `T`'s data: a degenerate `α`
    intro e' _ _
    obtain ⟨d0, dα, -, hα, hnone, -⟩ := h
    have hbad : chalOf dα ∈ alphaBad := by
      by_contra hn
      exact tdAt_some hW hv d.1 hn (hnone e rfl)
    exact Or.inl ⟨_, dα, hα, Finset.mem_union_left _ hbad⟩
  obtain ⟨d0, dα, h0, hα, -, hach⟩ := ha
  obtain ⟨chain, data, tm⟩ := a
  have hc : chain = ⟨stateOf dα, []⟩ := hach _ rfl
  subst hc
  refine alwaysR_bind (other _ .commit (by decide) (by decide) (alwaysE_commitS _ _ _ _))
    (fun e T h ↦ (h.cast).up fun x hx ↦ by simp [hx]) fun tc T₄ _ ↦ ?_
  refine alwaysR_bind (alwaysR_stageS _ _ logRows_circuit hwf _ _ _ _ _ _) (fun e T₅ h ↦ ?_) fun v T₅ hvs ↦ ?_
  · -- the verifier's stop: a hit `HitV`
    intro e' _ _
    obtain ⟨ds, hs, herr⟩ := h
    obtain ⟨x, c, sum, nU, nV, hrev, ch, hb, hcl⟩ := herr e rfl
    rw [revAt_eq] at hrev
    simp only [List.cons.injEq] at hrev
    obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hrev
    obtain ⟨d0', dα', ds', dt', dr', g0, gα, gs, gt, gr, rfl⟩ := hb
    right
    refine ⟨label ic.commitment choice.statement, sentOf wc.commitment, sentOf tc.commitment, _, _, _, d0, dα, ds,
      d0', dα', ds', dt', dr', choice.statement.words, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, hcl⟩
    · exact h0.mono fun e he ↦ by simp [he]
    · exact hα.mono fun e he ↦ by simp [he]
    · exact hs.mono fun e he ↦ by simp [he]
    · exact g0.mono fun e he ↦ by simp [he]
    · exact gα.mono fun e he ↦ by simp [he]
    · exact gs.mono fun e he ↦ by simp [he]
    · exact gt.mono fun e he ↦ by simp [he]
    · exact gr.mono fun e he ↦ by simp [he]
  refine PcsUse.Honest.AlwaysR.mono (P := StopHit) ?_ fun r T' h ↦ StopHit.up (fun x hx ↦ by simp [hx]) h
  refine alwaysR_bind (other _ .wProve (by decide) (by decide) (alwaysE_proveS _ _ _ _))
    (fun e T h ↦ h.cast) fun _ T₇ _ ↦ PcsUse.Honest.AlwaysR.mono ?_ fun r T' h ↦ StopHit.up (sub_right T₇ T') h
  refine alwaysR_bind (other _ .iProve (by decide) (by decide) (alwaysE_proveS _ _ _ _))
    (fun e T h ↦ h.cast) fun _ T₈ _ ↦ PcsUse.Honest.AlwaysR.mono ?_ fun r T' h ↦ StopHit.up (sub_right T₈ T') h
  refine alwaysR_bind (other _ .tProve (by decide) (by decide) (alwaysE_proveS _ _ _ _))
    (fun e T h ↦ h.cast) fun _ T₉ _ ↦ PcsUse.Honest.AlwaysR.mono ?_ fun r T' h ↦ StopHit.up (sub_right T₉ T') h
  exact alwaysR_pure _ fun e he ↦ by cases he

/-! ## The frame check's `α` -/

theorem always_recorded_of {α : Type} {c : Rpm.Comp α} {P : α → Prop} (h : Always c P) :
    Always (recorded c) fun p ↦ P p.1 := by
  rw [← PcsUse.fst_recorded c] at h
  exact PcsUse.always_of_map h

theorem always_recorded_checkTWith (index : Spec.LeanPcs.Commitment) (att : Security.Frame.Attempt) :
    Always (recorded (checkTWith Rpm.queryPermutation index att)) fun p ↦
      ∀ ch, p.1.1 = some ch → ∃ x d, ChainRun (LeanPcs.commitQueries p.2) x d ∧ chalOf d = ch.1 := by
  unfold checkTWith
  split
  · refine PcsUse.always_recorded_bind (Membership.Soundness.always_recorded_chalsWith _ _) fun p hp ↦ ?_
    obtain ⟨o, L⟩ := p
    rcases o with _ | chals
    · intro ch h
      cases h
    · obtain ⟨st, w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV, -, d0, dα, ds, dt, dr, -, hα, -, -, -, hch⟩ :=
        hp chals rfl
      dsimp only
      refine (always_recorded_of (P := fun r ↦ r.1 = some chals) ?_).mono fun p' hp' ch hch' ↦ ?_
      · split
        · rfl
        · refine PcsUse.always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ ?_
          split
          · exact PcsUse.always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ rfl
          · rfl
      · rw [hp'] at hch'
        cases hch'
        exact ⟨_, dα, hα.mono fun e he ↦ PcsUse.mem_commitQueries_append_left he, by rw [hch]⟩
  · intro ch h
    cases h

/-- **The frame check's degenerate `α` is a hit.** -/
theorem alwaysR_frameS (index : Spec.LeanPcs.Commitment) (choice : Security.Membership.CompletenessChoice) (proof :
    Proof) :
    AlwaysR (frameS index choice proof) fun r T ↦ (mergeE r).fail = none ∧
      ∀ ch, (mergeE r).chals = some ch → ch.1 ∈ alphaBad → HitA T := by
  unfold frameS
  refine alwaysR_lift_bind (R := fun _ _ ↦ True) _ ((PcsUse.Chain.always_true _).mono fun _ _ ↦ trivial)
    fun att T _ ↦ ?_
  refine alwaysR_lift_bind (R := fun r T' ↦ ∀ ch, r.1 = some ch → ∃ x d, ChainRun T' x d ∧ chalOf d = ch.1) _
    (always_recorded_checkTWith _ _) fun r T' hr ↦ alwaysR_pure _ ⟨rfl, fun ch hch hb ↦ ?_⟩
  obtain ⟨x, d, hd, he⟩ := hr ch hch
  exact ⟨x, d, hd.mono fun e he' ↦ by simp [he'], he ▸ Finset.mem_union_left _ hb⟩

/-! ## The guarded experiment -/

/-- **The chain's degenerate events**: a choice in scope, and a stop at `T`'s data or at the verifier's refusal, or
the frame check's `α` degenerate. -/
def ChainEv (o : IOut) : Prop :=
  o.choice.Valid ∧ (o.fail = some .tData ∨ o.fail = some .verify ∨
    (o.fail = none ∧ ∃ ch, o.chals = some ch ∧ ch.1 ∈ alphaBad))

theorem alwaysR_of_always {ε α : Type} {x : ExceptT ε Rpm.Comp α} {P : Except ε α → Prop} (h : Always x.run P) :
    AlwaysR x fun r _ ↦ P r := by
  unfold AlwaysR
  rw [← PcsUse.fst_recorded x.run] at h
  exact PcsUse.always_of_map h

theorem alwaysR_and {ε α : Type} {x : ExceptT ε Rpm.Comp α} {P Q : Except ε α → LeanPcs.PermutationTranscript → Prop}
    (h1 : AlwaysR x P) (h2 : AlwaysR x Q) : AlwaysR x fun r T ↦ P r T ∧ Q r T :=
  always_and h1 h2

/-- **The guarded experiment's degenerate events are hits of its record.** -/
theorem always_hit (hW : wiringCheck = true) (adversary : Security.Membership.CompletenessAdversary) :
    Always (recorded (mergeE <$> (expG adversary).run)) fun p ↦ ChainEv p.1 → Hit (LeanPcs.commitQueries p.2) := by
  rw [PcsUse.recorded_map]
  refine PcsUse.always_map ?_
  show AlwaysR (expG adversary) fun r T ↦ ChainEv (mergeE r) → Hit T
  unfold expG
  have h0 : AlwaysE (stage0 adversary) fun z ↦ z.fail = some .setup := by
    unfold stage0
    refine alwaysE_bind (alwaysE_lift _ _) fun i ↦ ?_
    rcases i with _ | index
    · exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_throw rfl
    · exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_pure _ _
  refine alwaysR_bind (alwaysR_of_alwaysE h0) (fun e T h hc ↦ ?_) fun b T _ ↦ ?_
  · rcases hc.2 with h' | h' | h' <;> simp [mergeE, h e rfl] at h'
  split
  · rename_i hwf
    by_cases hv : b.2.Valid
    · refine alwaysR_bind (alwaysR_and (alwaysR_proveOf hW hv)
        (alwaysR_of_alwaysE (alwaysE_proveAll (failOut b.2) Security.Membership.uniformDraw _ _ _)))
        (fun e T' h hc ↦ ?_) fun proof T' _ ↦ ?_
      · obtain ⟨hs, hf⟩ := h
        obtain ⟨f, rfl⟩ := hf _ rfl
        rcases hc.2 with h' | h' | h'
        · exact (hs _ rfl (Or.inl h')).mono (sub_right _ _)
        · exact (hs _ rfl (Or.inr h')).mono (sub_right _ _)
        · exact absurd h'.1 (by simp [mergeE, failOut])
      · refine (alwaysR_frameS b.1 b.2 proof).mono fun r T'' h hc ↦ ?_
        obtain ⟨hn, ha⟩ := h
        rcases hc.2 with h' | h' | h'
        · rw [hn] at h'; cases h'
        · rw [hn] at h'; cases h'
        · obtain ⟨-, ch, hch, hb⟩ := h'
          exact Or.inl ((ha ch hch hb).mono fun e he ↦ by simp [he])
    · refine (alwaysR_of_always (always_choice b.1 b.2)).mono fun r T' h hc ↦ ?_
      exact absurd (h ▸ hc.1) hv
  · exact alwaysR_throw _ fun hc ↦ by
      rcases hc.2 with h' | h' | h' <;> simp [mergeE, failOut] at h'

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- The chain's arithmetic. -/
theorem chain_arith (q : ℚ) (hq : 0 ≤ q) :
    q * (2 * q) / 2 ^ 512 + q ^ 2 / 2 ^ 508 + (q * (2 ^ 154 + (2 * q + 1)) / 2 ^ 320 + q ^ 2 / 2 ^ 508) ≤
      q / 2 ^ 165 + q ^ 2 / 2 ^ 318 := by
  have e : q * (2 * q) / 2 ^ 512 + q ^ 2 / 2 ^ 508 + (q * (2 ^ 154 + (2 * q + 1)) / 2 ^ 320 + q ^ 2 / 2 ^ 508) =
      q * ((2 ^ 154 + 1) / 2 ^ 320) + q ^ 2 * (2 / 2 ^ 512 + 2 / 2 ^ 508 + 2 / 2 ^ 320) := by
    ring
  rw [e]
  have h1 : q * ((2 ^ 154 + 1) / 2 ^ 320) ≤ q / 2 ^ 165 := by
    rw [div_eq_mul_one_div q (2 ^ 165)]
    exact mul_le_mul_of_nonneg_left (by norm_num) hq
  have h2 : q ^ 2 * (2 / 2 ^ 512 + 2 / 2 ^ 508 + 2 / 2 ^ 320) ≤ q ^ 2 / 2 ^ 318 := by
    rw [div_eq_mul_one_div (q ^ 2) (2 ^ 318)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg q)
  linarith

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
open Classical in
/-- **The chain's degenerate events**, in the guarded experiment: at most `(Q + 2^33) / 2^165 + (Q + 2^33)² / 2^318`
(`PcsUse.fresh_le` on `cBad`, `PcsUse.capBad_le`, the experiment's `Q + 2^33` calls). -/
theorem Pr_chain_le (hW : wiringCheck = true) (adversary : Security.Membership.CompletenessAdversary) {Q : ℕ}
    (hQ : ∀ index, (adversary index).QueryCostAtMost Rpm.permutationCallCost Q) :
    Rpm.Pr (Rpm.run (mergeE <$> (expG adversary).run)) ChainEv ≤
      ((Q : ℚ) + proofCalls) / 2 ^ 165 + ((Q : ℚ) + proofCalls) ^ 2 / 2 ^ 318 := by
  rw [PcsUse.Pr_run_recorded]
  refine (PcsUse.Pr_run_le_of_always (always_hit hW adversary)
    (q := fun p ↦ PcsUse.CapBad (LeanPcs.commitQueries p.2) ∨ PcsUse.FreshBad cBad (LeanPcs.commitQueries p.2))
    fun p hp hm ↦ hit_bad (hp hm)).trans ?_
  have hc : (mergeE <$> (expG adversary).run).QueryCostAtMost Rpm.permutationCallCost (Q + proofCalls) :=
    PcsUse.Chain.cost_map _ (expG_cost hQ)
  refine (PcsUse.Pr_run_or_le _ _ _).trans ((add_le_add (PcsUse.capBad_le _ hc)
    (PcsUse.fresh_le _ hc cBad (b := 2 ^ 154 + (2 * (Q + proofCalls) + 1)) fun L m hL ↦ ?_)).trans ?_)
  · exact (card_cBad_le L m).trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hL.le) 1) _)
  · refine le_of_eq_of_le ?_ (chain_arith ((Q : ℚ) + proofCalls) (by positivity))
    push_cast
    ring

end Membership.Completeness

end
