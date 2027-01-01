module

public import Chain.Complete.Needs.Never
import Pi2.Sound.ChainMain
import Pi2.Sound.Frame
import Pi2.Sound.View
import Chain.Sound.View
public import Chain.Complete.Needs.Calls
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import PcsUse.Chain
public import Pi2.Sound.Openings
public import PcsUse.Honest
import Pi2.Complete.Algebra.BlockFacts
import Pi2.Bytes
import Base.Evm.Words
import LeanPcs.OpenPruned
public import LeanPcs.Sound.Calls
public import Chain.Complete.Needs.Staged
public import Chain.Complete.Needs.Stream

/-!
# The honest run's calls

The channel's steps and their calls (`ChanCost`: a challenge hashes the 40-byte state and the bytes sent since,
`midWQ_cost`, `tailQ_cost`). The run before π2's prover makes at most `2^31 + Q + 2^34` calls (`pre0_cost`).
-/

@[expose] public section

open Security

namespace Chain.Complete

section

open Security

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open Security.Recursion
open PcsUse (Always always_bind always_pure always_map)
open PcsUse.Honest (someOr mergeE AlwaysE AlwaysOk CostE costE_bind costE_lift costE_pure costE_throw
  costE_mono costE_bind_always alwaysOk_bind alwaysOk_lift alwaysOk_pure alwaysOk_throw)
open PcsUse.Chain (cost_bind cost_pure cost_map cost_mono cost_bind_always)
open Pi2.Complete.Alg (wWordsOf comBytes)

/-! ## The channel's calls -/

/-- A channel's state with a 40-byte state and at most `p` bytes sent since the last challenge. -/
def ChanOk (p : ℕ) (s : Chan) : Prop := s.state.length = 40 ∧ s.cursor - s.absorbed ≤ p

/-- **A channel computation's calls**: from a state with at most `pin` bytes pending, at most `n` calls, and every
state it ends in has at most `pout` pending. -/
def ChanCost {α : Type} (x : ChanM Rpm.Comp α) (pin pout n : ℕ) : Prop :=
  ∀ s, ChanOk pin s → ((x.run s).run).QueryCostAtMost Rpm.permutationCallCost n ∧
    Always (x.run s).run fun o ↦ ∀ p, o = some p → ChanOk pout p.2

theorem chanCost_bind {α β : Type} {x : ChanM Rpm.Comp α} {f : α → ChanM Rpm.Comp β} {pin pmid pout a b : ℕ}
    (hx : ChanCost x pin pmid a) (hf : ∀ v, ChanCost (f v) pmid pout b) : ChanCost (x >>= f) pin pout (a + b) :=
  fun s hs ↦ by
    rw [run_bind']
    obtain ⟨c1, a1⟩ := hx s hs
    refine ⟨cost_bind_always c1 a1 fun o ho ↦ ?_, always_bind a1 fun o ho ↦ ?_⟩
    · rcases o with _ | ⟨v, s'⟩
      · exact trivial
      · exact (hf v s' (ho _ rfl)).1
    · rcases o with _ | ⟨v, s'⟩
      · exact fun p hp ↦ by cases hp
      · exact (hf v s' (ho _ rfl)).2

theorem chanCost_pure {α : Type} (a : α) {pin pout : ℕ} (h : pin ≤ pout) : ChanCost (pure a) pin pout 0 :=
  fun _ hs ↦ ⟨trivial, fun p hp ↦ by cases hp; exact ⟨hs.1, hs.2.trans h⟩⟩

theorem chanCost_send (b : Bytes) (pin : ℕ) : ChanCost (send (m := Rpm.Comp) b) pin (pin + b.length) 0 :=
  fun s hs ↦ ⟨trivial, fun p hp ↦ by
    cases hp
    exact ⟨hs.1, by have := hs.2; dsimp only; omega⟩⟩

theorem chanCost_mono {α : Type} {x : ChanM Rpm.Comp α} {pin pout n pout' n' : ℕ} (h : ChanCost x pin pout n)
    (hp : pout ≤ pout') (hn : n ≤ n') : ChanCost x pin pout' n' := fun s hs ↦
  ⟨cost_mono (h s hs).1 hn, PcsUse.Always.mono (fun _ ho p hp' ↦ ⟨(ho p hp').1, (ho p hp').2.trans hp⟩) (h s hs).2⟩

/-- **A challenge** hashes the state and the bytes pending: one call a block of at most `40 + pin` bytes. -/
theorem chanCost_sampleWith (pin : ℕ) :
    ChanCost (sampleWith (m := Rpm.Comp) Rpm.queryPermutation) pin 0 (LeanPcs.Sound.Calls.blocks (40 + pin)) :=
  fun s hs ↦ by
    have e : sampleWith (m := Rpm.Comp) Rpm.queryPermutation =
        get >>= fun c ↦
          liftChan (Spec.Chain.chainStateWith Rpm.queryPermutation (c.state ++ slice c.data c.absorbed c.cursor))
          >>= fun state ↦ set { c with absorbed := c.cursor, state }
          >>= fun _ ↦ pure (Spec.Chain.challengeOf state) := rfl
    rw [e, run_bind']
    simp only [StateT.run_get, OptionT.run_pure, pure_bind]
    rw [run_liftChan_bind]
    have hl : (s.state ++ slice s.data s.absorbed s.cursor).length ≤ 40 + pin := by
      rw [List.length_append, hs.1]
      have := Pi2.Sound.length_slice_le s.data s.absorbed s.cursor
      have := hs.2
      omega
    refine ⟨?_, always_bind (Pi2.Sound.always_chainStateWith_length _) fun st hst ↦ ?_⟩
    · rw [← Nat.add_zero (LeanPcs.Sound.Calls.blocks (40 + pin))]
      exact cost_bind (Pi2.Sound.chain_cost _ hl) fun _ ↦ trivial
    · exact fun p hp ↦ by cases hp; exact ⟨hst, by simp⟩

/-- **A wide draw of two** hashes the state and the bytes pending: one call a block of at most `40 + pin` bytes. -/
theorem chanCost_samplePairWith (pin : ℕ) :
    ChanCost (samplePairWith (m := Rpm.Comp) Rpm.queryPermutation) pin 0 (LeanPcs.Sound.Calls.blocks (40 + pin)) :=
  fun s hs ↦ by
    have e : samplePairWith (m := Rpm.Comp) Rpm.queryPermutation =
        get >>= fun c ↦
          liftChan (Spec.Chain.chainRateWith Rpm.queryPermutation (c.state ++ slice c.data c.absorbed c.cursor))
          >>= fun out ↦ set { c with absorbed := c.cursor, state := out.take Spec.Chain.stateBytes } >>= fun _ ↦
            pure (Spec.Chain.challengeOf (out.take Spec.Chain.stateBytes), Spec.Chain.challengeAt out 1) := rfl
    rw [e, run_bind']
    simp only [StateT.run_get, OptionT.run_pure, pure_bind]
    rw [run_liftChan_bind]
    have hl : (s.state ++ slice s.data s.absorbed s.cursor).length ≤ 40 + pin := by
      rw [List.length_append, hs.1]
      have := Pi2.Sound.length_slice_le s.data s.absorbed s.cursor
      have := hs.2
      omega
    refine ⟨?_, always_bind (Pi2.Sound.always_rate_take_length _) fun out hout ↦ ?_⟩
    · rw [← Nat.add_zero (LeanPcs.Sound.Calls.blocks (40 + pin))]
      exact cost_bind (Pi2.Sound.rate_cost _ hl) fun _ ↦ trivial
    · exact fun p hp ↦ by cases hp; exact ⟨hout, by simp⟩

/-- **A loop of sends** of `k` bytes each. -/
theorem chanCost_forIn_send {α : Type} (g : α → Bytes) {k : ℕ} (hg : ∀ a, (g a).length = k) :
    ∀ (l : List α) (pin : ℕ),
      ChanCost (forIn l PUnit.unit fun a _ ↦ do send (m := Rpm.Comp) (g a); pure (ForInStep.yield PUnit.unit))
        pin (pin + k * l.length) 0
  | [], pin => by
    rw [List.forIn_nil]
    exact chanCost_pure _ (by simp)
  | a :: l, pin => by
    rw [List.forIn_cons]
    have h := chanCost_forIn_send g hg l (pin + k)
    refine chanCost_mono (pout := pin + k + k * l.length) ?_ (by rw [List.length_cons, Nat.mul_succ]; omega) le_rfl
    refine chanCost_bind (pmid := pin + k) (a := 0) (b := 0) (chanCost_bind (chanCost_send (g a) pin) fun _ ↦
      chanCost_pure (ForInStep.yield PUnit.unit) (le_of_eq (by rw [hg a]))) fun r ↦ ?_
    rcases r with b | b
    · exact chanCost_pure b (Nat.le_add_right _ _)
    · exact h

/-- **Between `W`'s and `Q`'s commitments**, from at most `p` bytes pending: one hash, `α, γ`. -/
theorem midWQ_cost (wc : Spec.LeanPcs.Commitment) (p : ℕ) :
    ChanCost (midWQ Rpm.queryPermutation wc) p 0 (LeanPcs.Sound.Calls.blocks (40 + (p + 40))) := by
  have hc : (comBytes wc).length = 40 := by
    rw [comBytes, LeanPcs.digestBytes_length _]
  have h : ChanCost (midWQ Rpm.queryPermutation wc) p 0
      (0 + LeanPcs.Sound.Calls.blocks (40 + (p + (comBytes wc).length))) := by
    unfold midWQ
    exact chanCost_bind (pmid := p + (comBytes wc).length) (chanCost_send _ p) fun _ ↦ chanCost_samplePairWith _
  exact chanCost_mono h le_rfl (le_of_eq (by simp [hc]))

/-- **After `Q`'s commitment**, the fold values of rows of `8`, from a state with nothing pending: two challenges. -/
theorem tailQ_cost {inst : Instance} (hf : inst.spec.fold = .values) (hr : inst.circuit.logRow = 3) (w : Array K)
    (claim reads : Bytes) (alpha gamma : E) (qc : Spec.LeanPcs.Commitment) :
    ChanCost (tailQ Rpm.queryPermutation inst w claim reads alpha gamma qc) 0 0
      (LeanPcs.Sound.Calls.blocks 80 + LeanPcs.Sound.Calls.blocks 256) := by
  have hc : (comBytes qc).length = 40 := by
    rw [comBytes, LeanPcs.digestBytes_length _]
  have hfv : ∀ t : E, (foldValues ⟨inst.circuit.logN, inst.circuit.logRow, wWordsOf inst.circuit w,
      (setupWords inst.circuit).toArray, digits t inst.circuit.logN⟩).length = 8 := fun _ ↦ by
    simp [foldValues, hr]
  have h : ChanCost (tailQ Rpm.queryPermutation inst w claim reads alpha gamma qc) 0 0
      (0 + (LeanPcs.Sound.Calls.blocks (40 + (0 + (comBytes qc).length)) +
        (0 + (0 + (LeanPcs.Sound.Calls.blocks (40 + (0 + 24 * 8 + 24)) + 0))))) := by
    unfold tailQ
    rw [hf]
    simp only [foldStage, valuesStage]
    refine chanCost_bind (pmid := 0 + (comBytes qc).length)
      (b := LeanPcs.Sound.Calls.blocks (40 + (0 + (comBytes qc).length)) +
        (0 + (0 + (LeanPcs.Sound.Calls.blocks (40 + (0 + 24 * 8 + 24)) + 0)))) (chanCost_send _ 0) fun _ ↦ ?_
    refine chanCost_bind (pmid := 0) (b := 0 + (0 + (LeanPcs.Sound.Calls.blocks (40 + (0 + 24 * 8 + 24)) + 0)))
      (chanCost_sampleWith _) fun t ↦ ?_
    have h1 := chanCost_forIn_send (fun a ↦ Spec.Chain.scalarBytes a)
      (fun a ↦ Pi2.Bytes.length_scalarBytes a) (foldValues ⟨inst.circuit.logN, inst.circuit.logRow,
        wWordsOf inst.circuit w, (setupWords inst.circuit).toArray, digits t inst.circuit.logN⟩) 0
    rw [hfv t] at h1
    refine chanCost_bind (pmid := 0 + 24 * 8) (b := 0 + (LeanPcs.Sound.Calls.blocks (40 + (0 + 24 * 8 + 24)) + 0)) h1
      fun _ ↦ ?_
    refine chanCost_bind (pmid := 0 + 24 * 8 + 24) (b := LeanPcs.Sound.Calls.blocks (40 + (0 + 24 * 8 + 24)) + 0) ?_
      fun _ ↦ ?_
    · have := chanCost_send (Spec.Chain.scalarBytes (sigmaAt ⟨inst.circuit.logN, inst.circuit.logRow,
        wWordsOf inst.circuit w, (setupWords inst.circuit).toArray, digits t inst.circuit.logN⟩)) (0 + 24 * 8)
      rwa [Pi2.Bytes.length_scalarBytes] at this
    refine chanCost_bind (pmid := 0) (b := 0) (chanCost_sampleWith _) fun _ ↦ ?_
    exact chanCost_pure _ le_rfl
  exact chanCost_mono h le_rfl (le_of_eq (by simp [hc]))

/-- **The calls after `Q`'s commitment**, with either fold: at most `2^6` (`tailQ_costF`). -/
abbrev tailCalls : ℕ := 2 ^ 6

/-- **After `Q`'s commitment**, with either fold, from a state with nothing pending: two or three challenges, at
most `tailCalls`. -/
theorem tailQ_costF {F : Fold} {inst : Instance} (hf : inst.spec.fold = F)
    (hr : inst.circuit.logRow = Pi2.Sound.foldLogRow F) (w : Array K) (claim reads : Bytes) (alpha gamma : E)
    (qc : Spec.LeanPcs.Commitment) :
    ChanCost (tailQ Rpm.queryPermutation inst w claim reads alpha gamma qc) 0 0 tailCalls := by
  cases F
  · exact chanCost_mono (tailQ_cost hf hr w claim reads alpha gamma qc) le_rfl
      (by simp [LeanPcs.Sound.Calls.blocks, tailCalls])
  · have hc : (comBytes qc).length = 40 := by
      rw [comBytes, LeanPcs.digestBytes_length _]
    have hr5 : inst.circuit.logRow = 5 := hr
    have h : ChanCost (tailQ Rpm.queryPermutation inst w claim reads alpha gamma qc) 0 0
        (0 + (LeanPcs.Sound.Calls.blocks (40 + (0 + 40)) + (0 + (LeanPcs.Sound.Calls.blocks (40 + (0 + 24 * 4)) +
          (0 + (LeanPcs.Sound.Calls.blocks (40 + (0 + 24 * 16)) + 0)))))) := by
      unfold tailQ
      rw [hf]
      simp only [foldStage, blockStage]
      refine chanCost_bind (pmid := 0 + 40) (chanCost_mono (chanCost_send _ 0) (by rw [hc]) le_rfl) fun _ ↦ ?_
      refine chanCost_bind (pmid := 0) (chanCost_sampleWith _) fun t ↦ ?_
      have h1 := chanCost_forIn_send (fun a ↦ Spec.Chain.scalarBytes a) (fun a ↦ Pi2.Bytes.length_scalarBytes a)
        (blockCoefficients ⟨inst.circuit.logN, inst.circuit.logRow, wWordsOf inst.circuit w,
          (setupWords inst.circuit).toArray, digits t inst.circuit.logN⟩
          ⟨inst.spec, publicScalars inst.spec claim reads, alpha, gamma, t⟩) 0
      rw [Pi2.Complete.Alg.blockCoefficients_length] at h1
      refine chanCost_bind (pmid := 0 + 24 * 4) h1 fun _ ↦ ?_
      refine chanCost_bind (pmid := 0) (chanCost_sampleWith _) fun mu ↦ ?_
      have h2 := chanCost_forIn_send (fun a ↦ Spec.Chain.scalarBytes a) (fun a ↦ Pi2.Bytes.length_scalarBytes a)
        (blockHalf ⟨inst.circuit.logN, inst.circuit.logRow, wWordsOf inst.circuit w,
          (setupWords inst.circuit).toArray, digits t inst.circuit.logN⟩
          ⟨inst.spec, publicScalars inst.spec claim reads, alpha, gamma, t⟩ mu).toList 0
      have hl : (blockHalf ⟨inst.circuit.logN, inst.circuit.logRow, wWordsOf inst.circuit w,
          (setupWords inst.circuit).toArray, digits t inst.circuit.logN⟩
          ⟨inst.spec, publicScalars inst.spec claim reads, alpha, gamma, t⟩ mu).toList.length = 16 := by
        simp [blockHalf, hr5]
      rw [hl] at h2
      refine chanCost_bind (pmid := 0 + 24 * 16) h2 fun _ ↦ ?_
      refine chanCost_bind (pmid := 0) (chanCost_sampleWith _) fun _ ↦ ?_
      exact chanCost_pure _ le_rfl
    exact chanCost_mono h le_rfl (by simp [LeanPcs.Sound.Calls.blocks, tailCalls])

/-! ## The public reads -/

theorem length_flatMap_range_le {β : Type} (f : ℕ → List β) {c : ℕ} (h : ∀ i, (f i).length ≤ c) :
    ∀ n, ((List.range n).flatMap f).length ≤ n * c
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, Nat.succ_mul]
    have := length_flatMap_range_le f h n
    have := h n
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega

theorem limbBytes_length_le (p : Plan) (w : Array K) (src : Layout.Source) (h : src.limbs ≤ 5) :
    ((p.portLimbs w src).flatMap fun k ↦ beBytes 8 k.lane.toNat).length ≤ 40 := by
  rw [List.length_flatMap]
  simp only [Base.Evm.length_beBytes, List.map_const', List.sum_replicate, smul_eq_mul, portLimbs_length]
  omega

/-- **The public reads are at most `40` bytes a read** of the circuit's. -/
theorem reads_length_le (p : Plan) (w : Array K) : (p.reads w).length ≤ 40 * (adapt p.layout).reads.length := by
  unfold Plan.reads
  simp only [adapt, List.length_append, List.length_replicate]
  have h1 := length_flatMap_range_le (fun i ↦ (p.portLimbs w (.claimHash i)).flatMap fun k ↦ beBytes 8 k.lane.toNat)
    (c := 40) (fun i ↦ limbBytes_length_le p w _ (by simp [Layout.Source.limbs])) p.layout.hashed.length
  have h2 := length_flatMap_range_le (fun i ↦ (p.portLimbs w (.root i)).reverse.flatMap fun k ↦ beBytes 8 k.lane.toNat)
    (c := 40) (fun i ↦ by
      rw [List.length_flatMap]
      simp only [Base.Evm.length_beBytes, List.map_const', List.sum_replicate, smul_eq_mul, List.length_reverse,
        portLimbs_length]
      simp [Layout.Source.limbs]) p.layout.publicCounts.1
  have h3 := length_flatMap_range_le (c := 40) (fun i ↦
    let l := p.portLimbs w (.element i)
    beBytes 8 (l.getD 2 0).lane.toNat ++ beBytes 8 (l.getD 1 0).lane.toNat ++ beBytes 8 (l.getD 0 0).lane.toNat)
    (fun i ↦ by simp) p.layout.publicCounts.2
  dsimp only at h1 h2 h3 ⊢
  omega

end

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Security.Pi1
open Security.Recursion (Setup)
open PcsUse (Always always_bind always_pure always_map)
open PcsUse.Honest (someOr mergeE AlwaysE AlwaysOk CostE costE_bind costE_lift costE_pure costE_throw
  costE_mono costE_bind_always alwaysOk_bind alwaysOk_lift alwaysOk_pure alwaysOk_throw)
open PcsUse.Chain (cost_bind cost_pure cost_map cost_mono cost_bind_always)

/-- The target's reads are at most `120` bytes, given `Deployed`. -/
theorem readsOf_length {T : Target} (hd : Deployed T) (b : B0) : (readsOf T b).length ≤ 120 := by
  have h := reads_length_le (T.planAt b.setup.fixed) (wOf T b)
  have hr : (adapt (T.planAt b.setup.fixed).layout).reads = List.replicate 3 .hash := hd.reads b.setup.fixed
  rw [hr] at h
  simpa using h

/-! ## The verifier's calls -/

/-- The target's instances are of its fold's shape, given `Deployed`. -/
theorem shaped_of {T : Target} (hd : Deployed T) (st : Setup) : Pi2.Sound.Shaped T.fold (T.instanceAt st) :=
  ⟨hd.reads st.fixed, hd.fold st.fixed, hd.logRow st.fixed⟩

/-- π2's verifier on a claim of π2's form makes at most `2^6` calls, given `Deployed`. -/
theorem verify_cost {T : Target} (hd : Deployed T) (st : Setup) {claim stream : Bytes}
    (hc : claim.length = claimBytesLen) :
    ((T.instanceAt st).verifyWith Rpm.queryPermutation claim stream).QueryCostAtMost Rpm.permutationCallCost
      (2 ^ 6) := by
  have e := Target.reduceFrame_eq (shaped_of hd st) (claim ++ stream)
  unfold Security.Pi1.reduceFrame at e
  rw [List.take_left' hc, List.drop_left' hc] at e
  rw [e]
  exact cost_map _ (Pi2.Sound.reduceF_cost _ _ _)

/-! ## Before π2's prover -/

/-- The setups make at most `2^31` calls, given a first shape valid at leanPCS's rate and `Deployed`. -/
theorem setup_cost {T : Target} (hv : T.shape.Valid ∧ T.shape.logInvRate = LeanPcs.logInvRate) (hd : Deployed T) :
    T.setup.QueryCostAtMost Rpm.permutationCallCost (commitMax + commitMax) := by
  unfold Target.setup
  refine cost_bind (honestCommitment_costM hv.1 _) fun r ↦ ?_
  match r with
  | (none, _) => exact trivial
  | (some root, l1) =>
    rw [← Nat.add_zero commitMax]
    exact cost_bind (honestCommitment_costM (pi2Shapes_valid (hd.facts ⟨root, default, []⟩)).2.2
      (Spec.Pi2.setupWords (T.circuitAt root))) fun _ ↦ trivial

/-- π1's check over the random permutation verifies three openings. -/
theorem checkedWith_cost (d : Deployment) (r : Reading) (root : Root) (a : Attempt) :
    (checkedWith Rpm.queryPermutation d r root a).QueryCostAtMost Rpm.permutationCallCost
      (3 * LeanPcs.verifierCallBound + 0) := by
  unfold checkedWith
  split
  · exact trivial
  · split
    · exact trivial
    · refine cost_bind (cost_mono (PcsUse.Chain.cost_mapM _ _ fun o _ ↦ PcsUse.verifyBytesWith_cost _ _ _)
        (by simp)) fun _ ↦ cost_pure _ _

/-- Before π2's prover, at most `2^31 + Q + 2^34` calls. -/
theorem pre0_cost {T : Target} (hv : T.shape.Valid ∧ T.shape.logInvRate = LeanPcs.logInvRate) (hd : Deployed T)
    {d : Deployment} (hm : Pi1Honest d) (base : StockProver) {a : Setup → Rpm.Comp (Input × Execution)} {Q : ℕ}
    (hQ : Budget a Q) : CostE (pre0 d T base a) (commitMax + commitMax + (Q + (2 ^ 34 + 0))) := by
  unfold pre0
  refine costE_bind (costE_lift (setup_cost hv hd)) fun s ↦ ?_
  match s with
  | none =>
    refine costE_mono (costE_bind (costE_lift (hQ default)) fun _ ↦ costE_throw _ 0) (by omega)
  | some st =>
    refine costE_bind (costE_lift (hQ st)) fun c ↦ costE_mono (a := 9 * 2 ^ 30 + (3 * LeanPcs.verifierCallBound + 0 +
      (3 * LeanPcs.verifierCallBound + 0 + 0))) ?_ (by simp only [LeanPcs.verifierCallBound]; omega)
    split
    · exact costE_throw _ _
    · split
      · exact costE_throw _ _
      · refine costE_bind (costE_lift (hm.cost _ _ _)) fun o ↦ ?_
        match o with
        | none => exact costE_throw _ _
        | some proof =>
          refine costE_bind (costE_lift (checkedWith_cost _ _ _ _)) fun _ ↦
            costE_bind (costE_lift (checkedWith_cost _ _ _ _)) fun _ ↦ ?_
          split
          · exact costE_throw _ _
          · split
            · exact costE_throw _ _
            · exact costE_pure _ _

/-- Every result of the stages before π2's prover satisfies `PreOk`. -/
theorem alwaysOk_pre0 (d : Deployment) (T : Target) (base : StockProver) (a : Setup → Rpm.Comp (Input × Execution)) :
    AlwaysOk (pre0 d T base a) PreOk := by
  unfold pre0
  refine alwaysOk_bind (alwaysOk_lift _ (PcsUse.Chain.always_true _)) fun s _ ↦ ?_
  match s with
  | none => exact alwaysOk_bind (alwaysOk_lift _ (PcsUse.Chain.always_true _)) fun _ _ ↦ alwaysOk_throw _ _
  | some st =>
    refine alwaysOk_bind (alwaysOk_lift _ (PcsUse.Chain.always_true _)) fun c _ ↦ ?_
    split
    · exact alwaysOk_throw _ _
    · split
      · exact alwaysOk_throw _ _
      · refine alwaysOk_bind (alwaysOk_lift _ (PcsUse.Chain.always_true _)) fun o _ ↦ ?_
        match o with
        | none => exact alwaysOk_throw _ _
        | some proof =>
          refine alwaysOk_bind (alwaysOk_lift _ (PcsUse.Chain.always_true _)) fun _ _ ↦
            alwaysOk_bind (alwaysOk_lift _ (PcsUse.Chain.always_true _)) fun _ _ ↦ ?_
          split
          · exact alwaysOk_throw _ _
          · split
            · exact alwaysOk_throw _ _
            · next publicInput hpi => exact alwaysOk_pure hpi

/-- The label's hash on a claim of π2's form, one block of at most `132` bytes. -/
theorem seed_cost {T : Target} {b : B0} (h : PreOk b) :
    (seedOf T b).QueryCostAtMost Rpm.permutationCallCost (LeanPcs.Sound.Calls.blocks 132) := by
  refine Pi2.Sound.chain_cost _ ?_
  have hc := (Pi2.Sound.publicInputOf_spec h).1
  have hn : (instOf T b).spec.fold.name.length ≤ 26 := by cases (instOf T b).spec.fold <;> decide
  rw [List.length_append, List.length_append, Pi2.Sound.length_iv, hc, Spec.Chain.stateBytes]
  simp only [claimBytesLen, keyBytes, msgBytes]
  omega

end Chain.Complete

end
