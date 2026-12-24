module

public import Pi2.Complete.Algebra.Claims
import Pi1.Complete.Sync
import Base.Facts

/-!
# π2's algebra: `AlgebraFacts .values`

D8t. The honest stream is the prover's chain of Keccak states (`Alg.streamWith_eq`), which the verifier replays
(`Alg.headOf_honest`, `Alg.verifyWith_honest`) up to one check, passed off `alphaBad` and `Alg.tBad`
(`Alg.valuesAll_ne`). Any reduction of it names the commitments and the reads, and its claims hold on the committed
words: `W`'s and the setup's at the true fold values and `σ(t)` (`Alg.witness_claim_honest`,
`Alg.setup_claim_honest`), `Q`'s because the identity is zero on the honest slots (`Alg.iPoly_slots_honest`, with
`h`'s top coefficient `c(α)` by the copy argument with every public term, `Alg.sum_hValues_all`), read through
`Alg.d8t_value`.
-/

@[expose] public section

namespace Pi2.Complete

open Finset Polynomial LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier Spec Spec.Pi2 Pi2.Piop Pi2.Sound

namespace Alg

/-- **The balanced copy, with every public term, sums `h` to `c(α)`**, off the poles of the positions and their
tags (the public side's terms left out are zero, `Pi2.Sound.cOf_all`). -/
theorem sum_hValues_all {c : Circuit} (S : Shape c) (w : Array K) (hw : w.size = 2 ^ c.logN) (scalars : List E)
    (hsat : SatAll c (fun i ↦ c.sigma.getD i 0) scalars (wPoly c.logN w))
    (hσ : ∀ i < 2 ^ c.logN, c.sigma.getD i 0 ∈ tags (2 ^ c.logN) (pubJ c) (tauAll c))
    {α : E} (h1 : ∀ i < 2 ^ c.logN, α + omega i ≠ 0) (h2 : ∀ i < 2 ^ c.logN, α + omega (c.sigma.getD i 0) ≠ 0)
    (γ : E) :
    ∑ i ∈ range (2 ^ c.logN), (hValues c w α (gammasOf (VerifierSpec.of c) γ)).getD i 0 =
      cOf omega (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))
        (pubOf (VerifierSpec.of c) scalars.toArray (gammasOf (VerifierSpec.of c) γ)) α := by
  have h2' : (2 : E) = 0 := CharTwo.two_eq_zero
  rw [cOf_all]
  have hsum := lcSum_add_cOf omega hσ (fun i ↦ (wPoly c.logN w).eval (omega i)) (pushesAt c (wPoly c.logN w) γ)
    (pubAll c scalars γ) α
  rw [Finset.sum_eq_zero fun k hk ↦ by rw [hsat γ k hk, zero_div]] at hsum
  have hl : lcSum omega (2 ^ c.logN) (fun i ↦ c.sigma.getD i 0) (fun i ↦ (wPoly c.logN w).eval (omega i))
      (pushesAt c (wPoly c.logN w) γ) α =
      ∑ i ∈ range (2 ^ c.logN), (hValues c w α (gammasOf (VerifierSpec.of c) γ)).getD i 0 := by
    unfold lcSum
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    rw [hValues_getD_eq S w hw _ hi' (h1 i hi') (h2 i hi')]
    rfl
  rw [← hl]
  linear_combination hsum - (cOf omega (pubJ c) (tauAll c) (pubAll c scalars γ) α) * h2'

/-- On a satisfying witness, `h`'s top coefficient is the public side's `c(α)`. -/
theorem hCOf_top_all {c : Circuit} (S : Shape c) (w : Array K) (hw : w.size = 2 ^ c.logN) (scalars : List E)
    (hsat : SatAll c (fun i ↦ c.sigma.getD i 0) scalars (wPoly c.logN w))
    (hσ : ∀ i < 2 ^ c.logN, c.sigma.getD i 0 ∈ tags (2 ^ c.logN) (pubJ c) (tauAll c))
    {α : E} (h1 : ∀ i < 2 ^ c.logN, α + omega i ≠ 0) (h2 : ∀ i < 2 ^ c.logN, α + omega (c.sigma.getD i 0) ≠ 0)
    (γ : E) :
    (hCOf c w α γ).getD (2 ^ c.logN - 1) 0 =
      cOf omega (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))
        (pubOf (VerifierSpec.of c) scalars.toArray (gammasOf (VerifierSpec.of c) γ)) α := by
  rw [← sum_novE_top (vanishing_omega S), ← sum_hValues_all S w hw scalars hsat hσ h1 h2 γ]
  exact sum_congr rfl fun i hi ↦ hPoly_eval_omega S w α γ (mem_range.mp hi)

/-- **Off `alphaBad`, `α` is no pole**: `α + ω_i ≠ 0` and `α + ω_σ(i) ≠ 0` for every position `i < 2^m`. -/
theorem poles_of_not_mem_alphaBad {c : Circuit} {α : E} (hα : α ∉ alphaBad c) :
    (∀ i < 2 ^ c.logN, α + omega i ≠ 0) ∧ (∀ i < 2 ^ c.logN, α + omega (c.sigma.getD i 0) ≠ 0) := by
  refine ⟨fun i hi h0 ↦ hα (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨i, mem_range.mpr hi, ?_⟩))),
    fun i hi h0 ↦ hα (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i, mem_range.mpr hi, ?_⟩)))⟩ <;>
  · rw [CharTwo.add_eq_zero.mp h0]; rfl

/-- **`σ` maps every position to a tag** on a shaped instance (`Pi2.Sound.Facts`) whose `σ` values are below
`2^36`: `σ(i)` is a position or a public term's tag (`omega` is injective below `2^36`). -/
theorem sigma_mem_tags {inst : Instance} (hF : Facts inst)
    (hσb : ∀ i < 2 ^ inst.circuit.logN, inst.circuit.sigma.getD i 0 < 2 ^ extBasis) :
    ∀ i < 2 ^ inst.circuit.logN,
      inst.circuit.sigma.getD i 0 ∈ tags (2 ^ inst.circuit.logN) (pubJ inst.circuit) (tauAll inst.circuit) := by
  have h16 : minLogStack ≤ inst.circuit.logN := hF.logN_ge
  have h36 : inst.circuit.logN ≤ extBasis := by have := hF.logN_le; unfold extBasis; omega
  intro i hi
  obtain ⟨hlt, he⟩ := sigmaOf_spec inst (hF.sigma i hi)
  rw [← omega_injOn cantorOK hlt (hσb i hi) (he.symm.trans (sigmaPoly_eval_omega h16 h36 hi))]
  exact hF.tags i hi

/-- **On the honest witness, off `alphaBad`, `h`'s top coefficient is `c(α)`** (`hCOf_top_all`): the witness holds
π2's relation with every public term, on a shaped instance whose `σ` values are below `2^36`. -/
theorem hCOf_top_honest {inst : Instance} (hF : Facts inst)
    (hσb : ∀ i < 2 ^ inst.circuit.logN, inst.circuit.sigma.getD i 0 < 2 ^ extBasis) {w : Array K} {scalars : List E}
    (hH : Holds inst.circuit w scalars)
    (hsat : SatAll inst.circuit (fun i ↦ inst.circuit.sigma.getD i 0) scalars (wPoly inst.circuit.logN w))
    {α : E} (hα : α ∉ alphaBad inst.circuit) (γ : E) :
    (hCOf inst.circuit w α γ).getD (2 ^ inst.circuit.logN - 1) 0 =
      cOf omega (VerifierSpec.of inst.circuit).portTerms.length (tauOf (VerifierSpec.of inst.circuit))
        (pubOf (VerifierSpec.of inst.circuit) scalars.toArray (gammasOf (VerifierSpec.of inst.circuit) γ)) α :=
  hCOf_top_all hF.shape w hH.1 scalars hsat (sigma_mem_tags hF hσb) (poles_of_not_mem_alphaBad hα).1
    (poles_of_not_mem_alphaBad hα).2 γ

variable (g : KeccakState → KeccakState)

/-- An honest commitment holds the words it was given. -/
theorem commit_words {shape : LeanPcs.Shape} {W : Vector K (2 ^ shape.n)} {com : LeanPcs.Prover.Committed shape}
    (h : Id.run (LeanPcs.Prover.commit (pg g) shape W) = some com) : com.words = W := by
  unfold LeanPcs.Prover.commit at h
  split at h
  · have := Option.some.inj h
    rw [← this]
  · cases h

/-- **The honest stream's parts**: the committed words, and the stream the reads, the two commitments, the tail. -/
theorem streamOf_some {inst : Instance} {claim reads : Bytes} {w : Array K} {stream : Bytes}
    {wCom : LeanPcs.Prover.Committed inst.circuit.witnessShape}
    {qCom : LeanPcs.Prover.Committed ⟨(stackVars inst.circuit.logN).2.1, Frame.logInvRate⟩}
    (h : streamOf g inst claim reads w = some (stream, wCom, qCom)) :
    let st1 := kg g (kg g (inst.spec.fold.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wCom.commitment))
    let st2 := kg g (st1 ++ [])
    let st3 := kg g (st2 ++ comBytes qCom.commitment)
    wCom.words = stackOf _ (wWordsOf inst.circuit w) ∧
      qCom.words = stackOf _ (qWordsOf inst.circuit w (Pi1.challengeOf st1) (Pi1.challengeOf st2)) ∧
      stream = reads ++ comBytes wCom.commitment ++ comBytes qCom.commitment ++
        tailBytes (foldInputsOf inst.circuit w (Pi1.challengeOf st3)) := by
  unfold streamOf at h
  dsimp only at h
  split at h
  · cases h
  · rename_i wc hwc
    split at h
    · cases h
    · rename_i qc hqc
      obtain ⟨rfl, rfl, rfl⟩ : _ ∧ wc = wCom ∧ qc = qCom := by
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.1, h.2.1, h.2.2⟩
      exact ⟨commit_words g hwc, commit_words g hqc, rfl⟩

/-- The verifier's public scalars on 120 bytes of reads are the honest head's. -/
theorem scalarsOf_honest (spec : VerifierSpec) (hr : spec.reads = [.hash, .hash, .hash]) (publicInput reads : Bytes)
    (hreads : reads.length = 120) (wc qc : LeanPcs.Commitment) (α γ t : E) :
    scalarsOf spec publicInput reads = (honestHead publicInput reads wc qc α γ t).scalars := by
  unfold scalarsOf
  simp only [hr, readPublic, List.foldlM_cons, List.foldlM_nil, StateT.run']
  have hrc' : ∀ (α : Type) (x : ChanM Id α) (c : Chan), OptionT.run (x c) = runC x c := fun _ _ _ ↦ rfl
  simp only [OptionT.run_map, hrc', runC_bind, runC_take, runC_pure, Chan.init, Base.id_bind, id_map, Base.id_pure]
  simp [Spec.Pi2.slice, hreads, honestHead, Pi2.Sound.headOf, hashLimbs]

/-- A claim at a point of the right length has the committed words' value there. -/
theorem claimAt_value {shape : LeanPcs.Shape} (com : LeanPcs.Prover.Committed shape) (pt : List E)
    (h : pt.length = shape.n) :
    (com.claimAt (Membership.toPoint _ pt)).value = multilinearEval (com.words.toList.map ofK) pt := by
  have hp : (Membership.toPoint shape.n pt).toList = pt := by
    refine List.ext_getElem (by simp [h]) fun i h1 h2 ↦ ?_
    simp [Membership.toPoint, List.getD_eq_getElem?_getD, h2]
  simp only [LeanPcs.Prover.Committed.claimAt, hp]

/-- The three 40-byte slices of 120 bytes of reads concatenate to them. -/
theorem slices_flatten (reads : Bytes) (h : reads.length = 120) :
    [Spec.Pi2.slice reads 0 40, Spec.Pi2.slice reads 40 80, Spec.Pi2.slice reads 80 120].flatten =
      reads.take (40 * 3) := by
  have h80 : (reads.drop 80).take 40 = reads.drop 80 := List.take_of_length_le (by simp; omega)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, Spec.Pi2.slice, List.drop_zero, h80]
  rw [show reads.drop 80 = (reads.drop 40).drop 40 by simp [List.drop_drop], List.take_append_drop,
    List.take_append_drop, List.take_of_length_le (by omega)]

/-- **Off `alphaBad`, `α` is no pole** of `h`'s denominators: `α + ω_i ≠ 0` and `α + ω_(σ(i)) ≠ 0` at every
position. -/
theorem poles_of_not_alphaBad {c : Circuit} {α : E} (hα : α ∉ alphaBad c) :
    (∀ i < 2 ^ c.logN, α + omega i ≠ 0) ∧ ∀ i < 2 ^ c.logN, α + omega (c.sigma.getD i 0) ≠ 0 :=
  ⟨fun i hi h0 ↦ hα (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨i, mem_range.mpr hi, by
      rw [CharTwo.add_eq_zero.mp h0]; rfl⟩))),
    fun i hi h0 ↦ hα (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i, mem_range.mpr hi, by
      rw [CharTwo.add_eq_zero.mp h0]; rfl⟩)))⟩

/-- **Every position's `σ(i)` is a tag of the copy argument** (`tags`), for a shaped instance whose `σ` stays below
`2^36`. -/
theorem sigma_mem_tags {inst : Instance} (hF : Facts inst)
    (hσb : ∀ i < 2 ^ inst.circuit.logN, inst.circuit.sigma.getD i 0 < 2 ^ extBasis) :
    ∀ i < 2 ^ inst.circuit.logN,
      inst.circuit.sigma.getD i 0 ∈ tags (2 ^ inst.circuit.logN) (pubJ inst.circuit) (tauAll inst.circuit) := by
  intro i hi
  have h16 : minLogStack ≤ inst.circuit.logN := hF.logN_ge
  have h36 : inst.circuit.logN ≤ extBasis := by have := hF.logN_le; unfold extBasis; omega
  obtain ⟨hlt, he⟩ := sigmaOf_spec inst (hF.sigma i hi)
  have e := omega_injOn cantorOK hlt (hσb i hi) (he.symm.trans (sigmaPoly_eval_omega h16 h36 hi))
  rw [← e]
  exact hF.tags i hi

/-- **D8t's claims hold on the committed words**: `W` and `Q` committed honestly (`Q` at `α, γ`), `α` off `alphaBad`,
and the check passed at the honest head and the honest fold values at `t`: the reduction, at any `ρ`, gives
`HonestClaims`. -/
theorem values_honestClaims {inst : Instance} (hF : Facts inst) (hr : inst.spec.reads = [.hash, .hash, .hash])
    (hl : inst.spec.logRow = 3) {reads : Bytes} (hreads : reads.length = 120) (publicInput : Bytes)
    (hσb : ∀ i < 2 ^ inst.circuit.logN, inst.circuit.sigma.getD i 0 < 2 ^ extBasis) {w : Array K}
    (hH : Holds inst.circuit w (scalarsOf inst.spec publicInput reads))
    (hsat : SatAll inst.circuit (fun i ↦ inst.circuit.sigma.getD i 0) (scalarsOf inst.spec publicInput reads)
      (wPoly inst.circuit.logN w))
    {wCom : LeanPcs.Prover.Committed inst.circuit.witnessShape}
    {qCom : LeanPcs.Prover.Committed ⟨(stackVars inst.circuit.logN).2.1, Frame.logInvRate⟩} {α γ t : E}
    (hwW : wCom.words = stackOf _ (wWordsOf inst.circuit w))
    (hqW : qCom.words = stackOf _ (qWordsOf inst.circuit w α γ)) (hα : α ∉ alphaBad inst.circuit)
    (hall : valuesAll inst.spec (honestHead publicInput reads wCom.commitment qCom.commitment α γ t)
      (Spec.Pi2.foldValues (foldInputsOf inst.circuit w t)).toArray (sigmaAt (foldInputsOf inst.circuit w t)) ≠ 0)
    (rho : E) :
    HonestClaims inst reads wCom qCom (valuesReduced inst.spec
      (honestHead publicInput reads wCom.commitment qCom.commitment α γ t)
      (Spec.Pi2.foldValues (foldInputsOf inst.circuit w t)).toArray (sigmaAt (foldInputsOf inst.circuit w t)) rho) := by
  have S := hF.shape
  have h16 : minLogStack ≤ inst.circuit.logN := hF.logN_ge
  have hm16 : 16 ≤ inst.circuit.logN := h16
  have hrow3 : inst.circuit.logRow = 3 := hl
  have hrm : inst.circuit.logRow ≤ inst.circuit.logN := by omega
  have hm : inst.circuit.logN + 2 ≤ extBasis := by have := hF.logN_le; unfold extBasis; omega
  have h36 : inst.circuit.logN ≤ extBasis := by omega
  set head := honestHead publicInput reads wCom.commitment qCom.commitment α γ t
  set x := foldInputsOf inst.circuit w t
  have ha : ∀ k < 2 ^ inst.circuit.logRow, at! (Spec.Pi2.foldValues x).toArray k =
      Pi2.Sound.foldValues inst.circuit.logN inst.circuit.logRow (tableOf (wTable inst.circuit w)) t k :=
    fun k hk ↦ foldValues_honest hrm h16 w t hk
  obtain ⟨hlw, hls, hlq⟩ :=
    valuesReduced_lengths inst.spec head (Spec.Pi2.foldValues x).toArray (sigmaAt x) rho hrm hm16
  obtain ⟨h1, h2⟩ := poles_of_not_alphaBad hα
  have hqn : (stackVars inst.circuit.logN).2.1 = inst.circuit.logN + 4 := by
    show max _ _ = _; unfold minLogStack; omega
  refine ⟨List.take_append_drop _ _, Pi1.Complete.scalarOfBytes_scalarBytes _, List.take_append_drop _ _,
    Pi1.Complete.scalarOfBytes_scalarBytes _, slices_flatten reads hreads, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [witnessShape_n h16]; exact hlw
  · rw [claimAt_value _ _ (by rw [witnessShape_n h16]; exact hlw), hwW]
    exact witness_claim_honest hrm h16 w _ _ t ha
  · rw [Pi2.Sound.setupShape_n h16]; exact hls
  · exact setup_claim_honest inst.circuit h16 w t
  · exact hlq.trans hqn.symm
  · rw [claimAt_value _ _ (by rw [hlq]; exact hqn.symm), hqW]
    have hQ := quotient_claim_slots_of hqn (num1 := valuesNum1 inst.spec head (Spec.Pi2.foldValues x).toArray)
      (by omega) hall (stackOf _ (qWordsOf inst.circuit w α γ))
    have htop := hCOf_top_all S w hH.1 _ hsat (sigma_mem_tags hF hσb) h1 h2 γ
    rw [scalarsOf_honest inst.spec hr publicInput reads hreads wCom.commitment qCom.commitment α γ t] at htop
    have hI := iPoly_slots_honest S hrm h16 hm w hH.1 _ h1 h2 γ htop
    rw [wPoly_eq_table h16 w] at hI
    have hd := d8t_value S (by omega) head (Spec.Pi2.foldValues x).toArray (sigmaAt x) rho
      (mlePoly inst.circuit.logN (tableOf (wTable inst.circuit w))) (sigmaPoly inst.circuit) _ _ _ _ hall
      (fun y hy ↦ valuesCells_eq hrm h36 _ head _ ha hy) (sigmaAt_honest inst.circuit w t)
      (by have e := congrArg (Polynomial.eval head.t) hI; rw [Polynomial.eval_zero] at e; exact e)
    exact hd.trans hQ.symm

end Alg

open Alg

/-- **(B) The algebra at D8t.** -/
theorem algebraFacts_values : AlgebraFacts .values := by
  refine ⟨tBad, card_tBad, ?_⟩
  intro inst g claim reads w publicInput stream wCom qCom head hf hF hp hr hl hreads hσb hH hsat hs hh hα
  have h16 : minLogStack ≤ inst.circuit.logN := hF.logN_ge
  have hl3 : inst.spec.logRow = 3 := hl
  have hrow3 : inst.circuit.logRow = 3 := hl
  have hfn : inst.spec.fold.name = Fold.values.name := by rw [hf]
  -- the stream
  have hs' : streamOf g inst claim reads w = some (stream, wCom, qCom) := by
    rw [← streamWith_eq g inst hf claim reads w]; exact hs
  obtain ⟨hwW, hqW, rfl⟩ := streamOf_some g hs'
  set st1 := kg g (kg g (inst.spec.fold.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wCom.commitment))
  set st2 := kg g (st1 ++ [])
  set st3 := kg g (st2 ++ comBytes qCom.commitment)
  set α := Pi1.challengeOf st1
  set γ := Pi1.challengeOf st2
  set t := Pi1.challengeOf st3
  set x := foldInputsOf inst.circuit w t
  -- the head
  have ehd : headOf (fun x ↦ pure (g x)) inst claim
      (reads ++ comBytes wCom.commitment ++ comBytes qCom.commitment ++ tailBytes x) =
      some (honestHead publicInput reads wCom.commitment qCom.commitment α γ t) :=
    headOf_honest g inst hr claim reads hreads wCom.commitment qCom.commitment (tailBytes x) publicInput hp
  rw [ehd] at hh
  obtain rfl := Option.some.inj hh
  set head := honestHead publicInput reads wCom.commitment qCom.commitment α γ t
  -- the verifier
  have hx : (Spec.Pi2.foldValues x).length = 8 := by simp [Spec.Pi2.foldValues, x, foldInputsOf, hrow3]
  have ev : Id.run (inst.verifyWith (fun x ↦ pure (g x)) claim
      (reads ++ comBytes wCom.commitment ++ comBytes qCom.commitment ++ tailBytes x)) =
      if valuesAll inst.spec head (Spec.Pi2.foldValues x).toArray (sigmaAt x) = 0 then none
      else some (valuesReduced inst.spec head (Spec.Pi2.foldValues x).toArray (sigmaAt x)
        (Pi1.challengeOf (kg g (st3 ++ tailBytes x)))) := by
    have e := verifyWith_honest g inst hr hf hl3 claim reads hreads wCom.commitment qCom.commitment x hx
    rw [hp, ← hfn] at e
    exact e
  refine ⟨fun ht ↦ ?_, fun reduced hred ↦ ?_⟩
  · rw [ev]
    split
    · rename_i h0
      rw [sigmaAt_honest inst.circuit w t] at h0
      exact absurd h0 (valuesAll_ne hF.shape h16 hF.logN_le head _ hα ht)
    · exact ⟨_, rfl⟩
  rw [ev] at hred
  split at hred
  · cases hred
  rename_i hall
  obtain rfl := Option.some.inj hred
  exact values_honestClaims (α := α) (γ := γ) (t := t) hF hr hl hreads publicInput hσb hH hsat hwW hqW hα hall _

end Pi2.Complete

/-- info: 'Pi2.Complete.algebraFacts_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Complete.algebraFacts_values

end
