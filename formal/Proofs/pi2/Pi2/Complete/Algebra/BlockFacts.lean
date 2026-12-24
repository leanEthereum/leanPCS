module

public import Pi2.Complete.Algebra.BlockBad
public import Pi2.Complete.Algebra
public import Pi2.Sound.Claims
import Pi1.Complete.Sync
import Base.Facts

/-!
# π2's algebra on the block fold: `AlgebraFactsBlock`

`block_claims`: the second half of `AlgebraFactsBlock`. The honest stream is the prover's chain of states
(`streamWith_eq_block`), which the verifier replays (`headOf_honest`, `verifyWith_honest_block`) up to the deployed
tail on the honest coefficients (the true cubic's, `blockCoefficients_cubic`) and half row (the line,
`blockHalf_eq`); any reduction names the commitments and the reads, and its claims hold on the committed words
(`blockTail_claims_honest`). `block_exists`: the first half, off `tBadBlock` (`tBad` and the roots of `W`) and
`xBadBlock` (`1` and the root of the line's first cell), by `blockTail_exists_honest`; `algebraFactsBlock`: both.
-/

@[expose] public section

namespace Pi2.Complete

open Finset Polynomial LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier Spec Spec.Pi2 Pi2.Piop Pi2.Sound

namespace Alg

variable (g : KeccakState → KeccakState)

/-- **The honest block stream's parts**: the committed words, and the stream the reads, the two commitments, the
coefficients, the half row. -/
theorem streamBlockOf_some {inst : Instance} {claim reads : Bytes} {w : Array K} {stream : Bytes}
    {wCom : LeanPcs.Prover.Committed inst.circuit.witnessShape}
    {qCom : LeanPcs.Prover.Committed ⟨(stackVars inst.circuit.logN).2.1, Frame.logInvRate⟩}
    (h : streamBlockOf g inst claim reads w = some (stream, wCom, qCom)) :
    let st1 := kg g (kg g (inst.spec.fold.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wCom.commitment))
    let st2 := kg g (st1 ++ [])
    let st3 := kg g (st2 ++ comBytes qCom.commitment)
    let x := foldInputsOf inst.circuit w (Pi1.challengeOf st3)
    let y := blockInputsOf inst claim reads (Pi1.challengeOf st1) (Pi1.challengeOf st2) (Pi1.challengeOf st3)
    let st4 := kg g (st3 ++ coefBytes x y)
    wCom.words = stackOf _ (wWordsOf inst.circuit w) ∧
      qCom.words = stackOf _ (qWordsOf inst.circuit w (Pi1.challengeOf st1) (Pi1.challengeOf st2)) ∧
      stream = reads ++ comBytes wCom.commitment ++ comBytes qCom.commitment ++ coefBytes x y ++
        halfBytes x y (Pi1.challengeOf st4) := by
  unfold streamBlockOf at h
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

/-- **The tail names the head's commitments and hashes.** -/
theorem blockTail_head {spec : VerifierSpec} {head : Head} {c : List E} {x : E} {b : Array E} {rho : E}
    {red : Reduced} (h : blockTail spec head c x b rho = some red) :
    red.witnessRoot = head.witnessRoot ∧ red.witnessOod = head.witnessOod ∧ red.quotientRoot = head.quotientRoot ∧
      red.quotientOod = head.quotientOod ∧ red.hashes = head.hashes := by
  unfold blockTail at h
  dsimp only at h
  split at h
  · cases h
  unfold blockFinish at h
  obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The prover sends `4` coefficients of `P`. -/
theorem blockCoefficients_length (x : FoldInputs) (y : BlockInputs) : (blockCoefficients x y).length = 4 := by
  rw [blockCoefficients_eq_fold]; rfl

/-- The prover's half row has `2^(r−1)` values. -/
theorem blockHalf_length (x : FoldInputs) (y : BlockInputs) (μ : E) :
    (blockHalf x y μ).toList.length = 2 ^ (x.logRow - 1) := by
  rw [blockHalf_eq]; simp [bArray]

/-- **What the block fold draws after `P`'s coefficients**, on the honest stream: the prover's `x`. -/
theorem blockXOf_honest (inst : Instance) (hr : inst.spec.reads = [.hash, .hash, .hash]) (claim reads : Bytes)
    (hreads : reads.length = 120) (wc qc : LeanPcs.Commitment) (C T : Bytes) (hC : C.length = 96)
    (publicInput : Bytes) (hp : publicInputOf claim = some publicInput) :
    blockXOf (pg g) inst claim (reads ++ comBytes wc ++ comBytes qc ++ C ++ T) =
      some (Pi1.challengeOf (kg g (kg g (kg g (kg g (kg g (inst.spec.fold.name ++ inst.iv ++ claim) ++
        (reads ++ comBytes wc)) ++ []) ++ comBytes qc) ++ C))) := by
  unfold blockXOf
  simp only [hp, hr, readPublic, List.foldlM_cons, List.foldlM_nil, nextRoot, nextScalar, nextScalars, StateT.run',
    show List.range 4 = [0, 1, 2, 3] from rfl, List.mapM_cons, List.mapM_nil]
  have hrc' : ∀ (α : Type) (x : ChanM Id α) (c : Chan), OptionT.run (x c) = runC x c := fun _ _ _ ↦ rfl
  simp only [OptionT.run_map, hrc', runC_bind, runC_take, runC_sample, runC_pure, Chan.init, Base.id_bind, id_map,
    Base.id_pure]
  have hD := LeanPcs.digestBytes_length wc.root
  have hO := Pi1.Bytes.length_scalarBytes wc.oodValue
  have hD' := LeanPcs.digestBytes_length qc.root
  have hO' := Pi1.Bytes.length_scalarBytes qc.oodValue
  simp (disch := omega) [comBytes, Pi2.slice, List.drop_append, List.take_append, hreads, hD, hO, hD', hO', hC,
    List.take_of_length_le, List.drop_of_length_le, kg, ite_eq_left]
  rfl

/-- **The degenerate `t`** of the block fold: `tBad` and, past nothing above `2^24` positions, the roots of `W`
(there `p₀` is `(1 + x) u₀(x)` with `u₀(0) = W(t)`). -/
noncomputable def tBadBlock (c : Circuit) (w : Array K) (α : E) : Finset E :=
  tBad c α ∪ (if c.logN ≤ 24 then (wPoly c.logN w).roots.toFinset else ∅)

/-- There are at most `2^29` degenerate `t` for the block fold. -/
theorem card_tBadBlock (c : Circuit) (w : Array K) (α : E) : (tBadBlock c w α).card ≤ 2 ^ 29 := by
  unfold tBadBlock
  refine (card_union_le _ _).trans ?_
  have h1 := card_tBad c α
  have h2 : (if c.logN ≤ 24 then (wPoly c.logN w).roots.toFinset else ∅).card ≤ 2 ^ 24 := by
    split
    · rename_i h24
      have hd : (wPoly c.logN w).natDegree < 2 ^ c.logN := by unfold wPoly; exact natDegree_mlePoly_lt _ _
      have hb : 2 ^ c.logN ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) h24
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by omega))
    · simp
  have : (2 : Nat) ^ 28 + 2 ^ 24 ≤ 2 ^ 29 := by norm_num
  omega

/-- **The degenerate `x`** of the block fold at `t`: `1` (the weight `1 + x`) and the root of the line's first cell
`u₀` (`p₀ = (1 + x) u₀(x)`). -/
noncomputable def xBadBlock (c : Circuit) (w : Array K) (α γ t : E) : Finset E :=
  insert 1 (lineCellPoly (VerifierSpec.of c) (tailHeadOf [] α γ t) (at! (foldValues (foldInputsOf c w t)).toArray)
    0).roots.toFinset

/-- There are at most `2` degenerate `x` for the block fold. -/
theorem card_xBadBlock (c : Circuit) (w : Array K) (α γ t : E) : (xBadBlock c w α γ t).card ≤ 2 := by
  unfold xBadBlock
  refine (card_insert_le _ _).trans ?_
  have := (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (lineCellPoly_natDegree (VerifierSpec.of c)
    (tailHeadOf [] α γ t) (at! (foldValues (foldInputsOf c w t)).toArray) 0))
  omega

end Alg

open Alg

/-- **(B), the block fold's claims**: any reduction of the honest block stream names the commitments and the reads,
and its claims hold on the committed words (`AlgebraFactsBlock`'s second half). -/
theorem block_claims (inst : Instance) (g : KeccakState → KeccakState) (claim reads : Bytes) (w : Array K)
    (publicInput : Bytes) (stream : Bytes) (wCom : LeanPcs.Prover.Committed inst.circuit.witnessShape)
    (qCom : LeanPcs.Prover.Committed ⟨(stackVars inst.circuit.logN).2.1, Frame.logInvRate⟩) (head : Head)
    (hf : inst.spec.fold = .block) (hF : Facts inst) (hp : publicInputOf claim = some publicInput)
    (hr : inst.spec.reads = [.hash, .hash, .hash]) (hl : inst.spec.logRow = foldLogRow .block)
    (hreads : reads.length = 120) (hσb : ∀ i < 2 ^ inst.circuit.logN, inst.circuit.sigma.getD i 0 < 2 ^ extBasis)
    (hH : Holds inst.circuit w (scalarsOf inst.spec publicInput reads))
    (hsat : SatAll inst.circuit (fun i ↦ inst.circuit.sigma.getD i 0) (scalarsOf inst.spec publicInput reads)
      (wPoly inst.circuit.logN w))
    (hd : (VerifierSpec.of inst.circuit).blockDiagonal = true)
    (hs : Id.run (streamWith (fun x ↦ pure (g x)) inst claim reads w) = some (stream, wCom, qCom))
    (hh : headOf (fun x ↦ pure (g x)) inst claim stream = some head) (hα : head.alpha ∉ alphaBad inst.circuit) :
    ∀ reduced, Id.run (inst.verifyWith (fun x ↦ pure (g x)) claim stream) = some reduced →
      reduced.witnessRoot = LeanPcs.digestBytes wCom.commitment.root ∧
      reduced.witnessOod = wCom.commitment.oodValue ∧
      reduced.quotientRoot = LeanPcs.digestBytes qCom.commitment.root ∧
      reduced.quotientOod = qCom.commitment.oodValue ∧
      reduced.hashes.flatten = reads.take (40 * reduced.hashes.length) ∧
      reduced.witness.1.length = inst.circuit.witnessShape.n ∧
      reduced.witness.2 = (wCom.claimAt (Membership.toPoint _ reduced.witness.1)).value ∧
      reduced.setup.1.length = inst.circuit.setupShape.n ∧
      reduced.setup.2 = multilinearEval ((setupWords inst.circuit).toList.map ofK) reduced.setup.1 ∧
      reduced.quotient.1.length = (stackVars inst.circuit.logN).2.1 ∧
      reduced.quotient.2 = (qCom.claimAt (Membership.toPoint _ reduced.quotient.1)).value := by
  intro reduced hred
  have S := hF.shape
  have h16 : minLogStack ≤ inst.circuit.logN := hF.logN_ge
  have h24 : inst.circuit.logN ≤ 24 := hF.logN_le
  have hrow5 : inst.circuit.logRow = 5 := hl
  have hm16 : 16 ≤ inst.circuit.logN := h16
  have hrm : inst.circuit.logRow ≤ inst.circuit.logN := by omega
  have hm : inst.circuit.logN + 2 ≤ extBasis := by unfold extBasis; omega
  have h36 : inst.circuit.logN ≤ extBasis := by omega
  have hfn : inst.spec.fold.name = Fold.block.name := by rw [hf]
  -- the stream
  have hs' : streamBlockOf g inst claim reads w = some (stream, wCom, qCom) := by
    rw [← streamWith_eq_block g inst hf claim reads w]; exact hs
  obtain ⟨hwW, hqW, rfl⟩ := streamBlockOf_some g hs'
  set st1 := kg g (kg g (inst.spec.fold.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wCom.commitment))
  set st2 := kg g (st1 ++ [])
  set st3 := kg g (st2 ++ comBytes qCom.commitment)
  set α := Pi1.challengeOf st1
  set γ := Pi1.challengeOf st2
  set t := Pi1.challengeOf st3
  set x := foldInputsOf inst.circuit w t
  set y := blockInputsOf inst claim reads α γ t
  set μ := Pi1.challengeOf (kg g (st3 ++ coefBytes x y))
  -- the head
  have ehd : headOf (fun x ↦ pure (g x)) inst claim
      (reads ++ comBytes wCom.commitment ++ comBytes qCom.commitment ++ (coefBytes x y ++ halfBytes x y μ)) =
      some (honestHead publicInput reads wCom.commitment qCom.commitment α γ t) :=
    headOf_honest g inst hr claim reads hreads wCom.commitment qCom.commitment _ publicInput hp
  rw [← List.append_assoc] at ehd
  rw [ehd] at hh
  obtain rfl := Option.some.inj hh
  set head := honestHead publicInput reads wCom.commitment qCom.commitment α γ t
  -- the verifier
  have hc4 := blockCoefficients_length x y
  have hb16 : (blockHalf x y μ).toList.length = 16 := by rw [blockHalf_length]; simp [x, foldInputsOf, hrow5]
  have ev := verifyWith_honest_block g inst hr hf (by rw [hl]; rfl) claim reads hreads wCom.commitment
    qCom.commitment (blockCoefficients x y) (blockHalf x y μ).toList hc4 hb16
  rw [hp, ← hfn] at ev
  have ev' : Id.run (inst.verifyWith (fun x ↦ pure (g x)) claim
      (reads ++ comBytes wCom.commitment ++ comBytes qCom.commitment ++ coefBytes x y ++ halfBytes x y μ)) =
      blockTail inst.spec head (blockCoefficients x y) μ (blockHalf x y μ).toList.toArray
        (Pi1.challengeOf (kg g (kg g (st3 ++ coefBytes x y) ++ halfBytes x y μ))) := ev
  rw [ev'] at hred
  rw [Array.toArray_toList] at hred
  -- the scalars, the line, the cubic
  have hscal := scalarsOf_honest inst.spec hr publicInput reads hreads wCom.commitment qCom.commitment α γ t
  have hys : y.scalars.toList = head.scalars := by
    show (publicScalars inst.spec claim reads).toList = head.scalars
    rw [← hscal]
    unfold publicScalars scalarsOf
    rw [hp]
    simp
  have hbh : blockHalf x y μ = bArray (at! (foldValues x).toArray) (2 ^ (inst.circuit.logRow - 1))
      (at! (digits t inst.circuit.logN) (inst.circuit.logRow - 1) + μ) := blockHalf_eq x y μ
  have hhead : blockHead y = tailHeadOf head.scalars head.alpha head.gamma head.t := by
    unfold blockHead tailHeadOf
    rw [hys]
    rfl
  have hspec : y.spec = VerifierSpec.of inst.circuit := rfl
  have hrole : ∀ gr ∈ (VerifierSpec.of inst.circuit).groups, gr.role = 0 := groupsOf_role _ (by omega)
  have hr1 : 1 ≤ (VerifierSpec.of inst.circuit).logRow := by show 1 ≤ inst.circuit.logRow; omega
  have hP : cubicOf (blockCoefficients x y) = blockPoly (VerifierSpec.of inst.circuit)
      (tailHeadOf head.scalars head.alpha head.gamma head.t) (at! (foldValues x).toArray) (sigmaAt x) :=
    blockCoefficients_cubic x y (blockPoly_natDegree _ _ _) fun ν ↦ by
      rw [blockCubicAt_eq x y rfl ν, hspec, hhead, (blockPoly_spec _ _ _ hd hrole hr1).2]
  -- the poles
  have h1 : ∀ i < 2 ^ inst.circuit.logN, α + omega i ≠ 0 := fun i hi h0 ↦ by
    refine hα (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨i, mem_range.mpr hi, ?_⟩)))
    rw [show head.alpha = α from rfl, CharTwo.add_eq_zero.mp h0]; rfl
  have h2 : ∀ i < 2 ^ inst.circuit.logN, α + omega (inst.circuit.sigma.getD i 0) ≠ 0 := fun i hi h0 ↦ by
    refine hα (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i, mem_range.mpr hi, ?_⟩)))
    rw [show head.alpha = α from rfl, CharTwo.add_eq_zero.mp h0]; rfl
  have hσ : ∀ i < 2 ^ inst.circuit.logN,
      inst.circuit.sigma.getD i 0 ∈ tags (2 ^ inst.circuit.logN) (pubJ inst.circuit) (tauAll inst.circuit) := by
    intro i hi
    obtain ⟨hlt, he⟩ := sigmaOf_spec inst (hF.sigma i hi)
    have e := omega_injOn cantorOK hlt (hσb i hi) (he.symm.trans (sigmaPoly_eval_omega h16 h36 hi))
    rw [← e]
    exact hF.tags i hi
  have htop := hCOf_top_all S w hH.1 _ hsat hσ h1 h2 γ
  rw [hscal] at htop
  obtain ⟨hset, hwv, hqv⟩ := blockTail_claims_honest S (by omega) hrm h16 hm hd hF.groupsInRow w hH.1 head
    (blockCoefficients x y) μ _ reduced hP (by rw [hbh] at hred; exact hred) h1 h2 htop
  obtain ⟨hlw, hls, hlq⟩ := blockTail_lengths hred hrm hm16
  obtain ⟨ewr, ewo, eqr, eqo, ehs⟩ := Alg.blockTail_head hred
  have hqn : (stackVars inst.circuit.logN).2.1 = inst.circuit.logN + 4 := by
    show max _ _ = _; unfold minLogStack; omega
  refine ⟨ewr.trans (List.take_append_drop _ _), ewo.trans (Pi1.Complete.scalarOfBytes_scalarBytes _),
    eqr.trans (List.take_append_drop _ _), eqo.trans (Pi1.Complete.scalarOfBytes_scalarBytes _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ehs]; exact slices_flatten reads hreads
  · rw [witnessShape_n h16]; exact hlw
  · rw [claimAt_value _ _ (by rw [witnessShape_n h16]; exact hlw), hwW]
    exact hwv
  · rw [Pi2.Sound.setupShape_n h16]; exact hls
  · rw [hset]
    exact setup_claim_honest inst.circuit h16 w t
  · exact hlq.trans hqn.symm
  · rw [claimAt_value _ _ (by rw [hlq]; exact hqn.symm), hqW]
    exact hqv

/-- **(B), the block fold's reduction exists** off the degenerate `t` and `x`: the honest stream is reduced. -/
theorem block_exists (inst : Instance) (g : KeccakState → KeccakState) (claim reads : Bytes) (w : Array K)
    (publicInput : Bytes) (stream : Bytes) (wCom : LeanPcs.Prover.Committed inst.circuit.witnessShape)
    (qCom : LeanPcs.Prover.Committed ⟨(stackVars inst.circuit.logN).2.1, Frame.logInvRate⟩) (head : Head)
    (hf : inst.spec.fold = .block) (hF : Facts inst) (hp : publicInputOf claim = some publicInput)
    (hr : inst.spec.reads = [.hash, .hash, .hash]) (hl : inst.spec.logRow = foldLogRow .block)
    (hreads : reads.length = 120) (hd : (VerifierSpec.of inst.circuit).blockDiagonal = true)
    (hw0 : wPoly inst.circuit.logN w ≠ 0)
    (hs : Id.run (streamWith (fun x ↦ pure (g x)) inst claim reads w) = some (stream, wCom, qCom))
    (hh : headOf (fun x ↦ pure (g x)) inst claim stream = some head) (hα : head.alpha ∉ alphaBad inst.circuit)
    (ht : head.t ∉ tBadBlock inst.circuit w head.alpha)
    (hx : ∀ x, blockXOf (fun x ↦ pure (g x)) inst claim stream = some x →
      x ∉ xBadBlock inst.circuit w head.alpha head.gamma head.t) :
    ∃ reduced, Id.run (inst.verifyWith (fun x ↦ pure (g x)) claim stream) = some reduced := by
  have S := hF.shape
  have h16 : minLogStack ≤ inst.circuit.logN := hF.logN_ge
  have h24 : inst.circuit.logN ≤ 24 := hF.logN_le
  have hrow5 : inst.circuit.logRow = 5 := hl
  have hm16 : 16 ≤ inst.circuit.logN := h16
  have hrm : inst.circuit.logRow ≤ inst.circuit.logN := by omega
  have h36 : inst.circuit.logN ≤ extBasis := by unfold extBasis; omega
  have hfn : inst.spec.fold.name = Fold.block.name := by rw [hf]
  -- the stream
  have hs' : streamBlockOf g inst claim reads w = some (stream, wCom, qCom) := by
    rw [← streamWith_eq_block g inst hf claim reads w]; exact hs
  obtain ⟨-, -, rfl⟩ := streamBlockOf_some g hs'
  set st1 := kg g (kg g (inst.spec.fold.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wCom.commitment))
  set st2 := kg g (st1 ++ [])
  set st3 := kg g (st2 ++ comBytes qCom.commitment)
  set α := Pi1.challengeOf st1
  set γ := Pi1.challengeOf st2
  set t := Pi1.challengeOf st3
  set x := foldInputsOf inst.circuit w t
  set y := blockInputsOf inst claim reads α γ t
  set μ := Pi1.challengeOf (kg g (st3 ++ coefBytes x y))
  -- the head
  have ehd : headOf (fun x ↦ pure (g x)) inst claim
      (reads ++ comBytes wCom.commitment ++ comBytes qCom.commitment ++ (coefBytes x y ++ halfBytes x y μ)) =
      some (honestHead publicInput reads wCom.commitment qCom.commitment α γ t) :=
    headOf_honest g inst hr claim reads hreads wCom.commitment qCom.commitment _ publicInput hp
  rw [← List.append_assoc] at ehd
  rw [ehd] at hh
  obtain rfl := Option.some.inj hh
  set head := honestHead publicInput reads wCom.commitment qCom.commitment α γ t
  -- `x` drawn
  have hc4 := blockCoefficients_length x y
  have hC : (coefBytes x y).length = 96 := by
    simp [coefBytes, Pi1.Bytes.length_scalarBytes, List.length_flatMap, hc4]
  have hμx := blockXOf_honest g inst hr claim reads hreads wCom.commitment qCom.commitment (coefBytes x y)
    (halfBytes x y μ) hC publicInput hp
  have hxb := hx μ hμx
  -- the verifier
  have hb16 : (blockHalf x y μ).toList.length = 16 := by rw [blockHalf_length]; simp [x, foldInputsOf, hrow5]
  have ev := verifyWith_honest_block g inst hr hf (by rw [hl]; rfl) claim reads hreads wCom.commitment
    qCom.commitment (blockCoefficients x y) (blockHalf x y μ).toList hc4 hb16
  rw [hp, ← hfn] at ev
  have ev' : Id.run (inst.verifyWith (fun x ↦ pure (g x)) claim
      (reads ++ comBytes wCom.commitment ++ comBytes qCom.commitment ++ coefBytes x y ++ halfBytes x y μ)) =
      blockTail inst.spec head (blockCoefficients x y) μ (blockHalf x y μ).toList.toArray
        (Pi1.challengeOf (kg g (kg g (st3 ++ coefBytes x y) ++ halfBytes x y μ))) := ev
  rw [ev', Array.toArray_toList]
  -- the cubic
  have hscal := scalarsOf_honest inst.spec hr publicInput reads hreads wCom.commitment qCom.commitment α γ t
  have hys : y.scalars.toList = head.scalars := by
    show (publicScalars inst.spec claim reads).toList = head.scalars
    rw [← hscal]
    unfold publicScalars scalarsOf
    rw [hp]
    simp
  have hbh : blockHalf x y μ = bArray (at! (foldValues x).toArray) (2 ^ (inst.circuit.logRow - 1))
      (at! (digits t inst.circuit.logN) (inst.circuit.logRow - 1) + μ) := blockHalf_eq x y μ
  have hhead : blockHead y = tailHeadOf head.scalars head.alpha head.gamma head.t := by
    unfold blockHead tailHeadOf
    rw [hys]
    rfl
  have hspec : y.spec = VerifierSpec.of inst.circuit := rfl
  have hrole : ∀ gr ∈ (VerifierSpec.of inst.circuit).groups, gr.role = 0 := groupsOf_role _ (by omega)
  have hr1 : 1 ≤ (VerifierSpec.of inst.circuit).logRow := by show 1 ≤ inst.circuit.logRow; omega
  have hP : cubicOf (blockCoefficients x y) = blockPoly (VerifierSpec.of inst.circuit)
      (tailHeadOf head.scalars head.alpha head.gamma head.t) (at! (foldValues x).toArray) (sigmaAt x) :=
    blockCoefficients_cubic x y (blockPoly_natDegree _ _ _) fun ν ↦ by
      rw [blockCubicAt_eq x y rfl ν, hspec, hhead, (blockPoly_spec _ _ _ hd hrole hr1).2]
  -- the degenerate challenges
  have ht1 : head.t ∉ tBad inst.circuit head.alpha := fun h ↦ ht (mem_union_left _ h)
  have hW : (wPoly inst.circuit.logN w).eval head.t ≠ 0 := by
    intro h0
    refine ht (mem_union_right _ ?_)
    simp only [h24, ↓reduceIte]
    rw [Multiset.mem_toFinset, mem_roots hw0]
    exact h0
  have hμ1 : μ ≠ 1 := fun h ↦ hxb (by rw [h]; exact mem_insert_self _ _)
  set L := lineCellPoly (VerifierSpec.of inst.circuit) head (at! (foldValues x).toArray) 0 with hL
  have hL0 : L ≠ 0 := by
    intro h0
    have : L.eval 0 = (wPoly inst.circuit.logN w).eval head.t := lineCell0_eval_zero hrm h16 h36 (by omega) w head
    rw [h0, Polynomial.eval_zero] at this
    exact hW this.symm
  have hu : L.eval μ ≠ 0 := by
    intro h0
    refine hxb (mem_insert_of_mem ?_)
    rw [Multiset.mem_toFinset]
    exact (mem_roots hL0).mpr h0
  obtain ⟨red, hred⟩ := blockTail_exists_honest S (by omega) h16 h24 hd w head (blockCoefficients x y) μ
    (Pi1.challengeOf (kg g (kg g (st3 ++ coefBytes x y) ++ halfBytes x y μ))) hP hα ht1 hμ1 hu
  rw [hbh]
  exact ⟨red, hred⟩

/-- **(B) on the block fold** (`AlgebraFactsBlock`): off `alphaBad`, `tBadBlock` and `xBadBlock` the honest stream
is reduced, and any reduction names the commitments and the reads, its claims holding on the committed words. -/
theorem algebraFactsBlock : AlgebraFactsBlock := by
  refine ⟨tBadBlock, xBadBlock, card_tBadBlock, card_xBadBlock, ?_⟩
  intro inst g claim reads w publicInput stream wCom qCom head hf hF hp hr hl hd hreads hσb hH hsat hw0 hs hh hα
  exact ⟨fun ht hx ↦ block_exists inst g claim reads w publicInput stream wCom qCom head hf hF hp hr hl hreads hd
      hw0 hs hh hα ht hx,
    block_claims inst g claim reads w publicInput stream wCom qCom head hf hF hp hr hl hreads hσb hH hsat hd hs hh hα⟩

end Pi2.Complete

/-- info: 'Pi2.Complete.algebraFactsBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.algebraFactsBlock

/-- info: 'Pi2.Complete.block_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.block_exists

/-- info: 'Pi2.Complete.block_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.block_claims

end
