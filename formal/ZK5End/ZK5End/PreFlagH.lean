-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the bad openings behind a pre-proof phase in the world where both tables are simulated, bounded by the
-- hybrid's challenge phase (`ZK5End.StepRevealProg`'s program), WP-Q's honest algebra (`Completeness5`:
-- `honestClaims5_end`, `reduce5_core`) and the simulator's recorded answers (`simImpl_val`).
import ZK5End.PreEnv
import ZK5End.StepWTFlagW
import ZK5End.AdaptCutOodInv
import ZK5End.SimBridge

/-!
# The bad openings in the world `true, true`

`flagWF goodW goodT true A D` (`PreEnv`) is raised where `W`'s claim or `T`'s is bad, both tables simulated (the
plain simulator's commitments, the tables' own answers). Here it is bounded by the hybrid's **challenge phase**:

* **`flagFinH`**: after the phase's output `o` (`phaseProg5`, the reveal queries answered by the prover's scalars
  `revG5`), the prover's reduction and the flag (`badWT`).
* **`badWT_false`** (the algebra, over any hash function): at `α ∉ alphaBad`, `s ∉ badS alphaBad α`, `s ∉ K` the
  reduction's claims are the honest tables' (`honestClaims5_end`, `reduce5_core`) at good points (`GoodW goodW`,
  `GoodT goodT`), so the flag is `false`.
* **`flagFinH_false`** (the support): every run of the phase answered by the prover's scalars, then `flagFinH`,
  computes its challenges and its reduction over one function, any function agreeing with the final state's recorded
  forward answers (`simImpl_val`), so at such challenges its flag is `false`.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open LeanVM.Protocol.Compile (Bytes)
open PcsQuotient5.C5 (alphaBad badS)
open E2ECompleteness.Pcs (in3 startWithH squeezeWithH)
open PcsQuotient.EndToEnd (StateIndep RProg)
open scoped ENNReal

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder

namespace V5z.StepWT

noncomputable section

/-! ### The hybrid prover's tables and the flag at the reduction -/

/-- The cells with the padding rows filled (the hybrid prover's). -/
def cellsH (w : Secret) (coins : Coins5) : Array K := padCells circuit5 (cells5 w) (RunCoins.ofCoins5 coins)

/-- The columns' coefficients. -/
def uvH (w : Secret) (coins : Coins5) : Array K × Array K := columnCoeffs circuit5 (cellsH w coins)

/-- `W`'s table. -/
def wTabH (w : Secret) (coins : Coins5) : Array K :=
  witnessTable5 (uvH w coins).1 (uvH w coins).2 (RunCoins.ofCoins5 coins)

/-- `T`'s data at `α` (`none` where the prover stops). -/
def tDataH (stmt : Statement) (w : Secret) (coins : Coins5) (α : E) : Option MaskKer.TData :=
  tableData (2 ^ (circuit5.cellVars - 1))
    (quotientRaw circuit5 stmt (cellsH w coins) (uvH w coins).1 (uvH w coins).2
      (hCoeffs circuit5 (cellsH w coins) α) α).1
    (quotientRaw circuit5 stmt (cellsH w coins) (uvH w coins).1 (uvH w coins).2
      (hCoeffs circuit5 (cellsH w coins) α) α).2
    (hCoeffs circuit5 (cellsH w coins) α) (bTop circuit5)

/-- **The flag at the reduction's output** `r`: `W`'s claim bad, its commitment `bumpC cw` where `T`'s claim is bad
(`midWF₂`'s encoding). -/
def badWT (goodW' goodT' : List E → Prop) (stmt : Statement) (w : Secret) (coins : Coins5) (α : E)
    (cw ct : Commitment) (r : Reduced) : Bool :=
  (tDataH stmt w coins α).elim false fun dt ↦
    BadOpen goodW' (wTabH w coins) cw
      (if BadOne tLayout goodT' (MaskKer.embed circuit5.cellVars dt (RunCoins.ofCoins5 coins)) ct
          r.commitments.table (clampN 28 r.claims.copy) = true then bumpC cw else r.commitments.witness)
      (clampN 26 r.claims.witness)

/-- **After the phase**: the prover's reduction on the phase's output, then the flag. -/
def flagFinH (goodW' goodT' : List E → Prop) (stmt : Statement) (w : Secret) (coins : Coins5) (o : PhaseOut5) :
    StateT SimState ProbComp Bool :=
  o.rest.elim (pure false) fun x ↦
    reduceWith5 simPerm circuit5.logRows o.index stmt
        ⟨.of ⟨o.pW.root, o.oW⟩, .of ⟨x.1.root, x.2.1⟩, x.2.2.2, (valuesAt5 circuit5 #[] #[] x.2.2.1).2.1,
          (valuesAt5 circuit5 #[] #[] x.2.2.1).2.2⟩ >>= fun r ↦
      r.elim (pure false) fun r ↦ pure (badWT goodW' goodT' stmt w coins o.α ⟨o.pW.root, o.oW⟩ ⟨x.1.root, x.2.1⟩ r)

/-! ### The algebra, over a hash function -/

theorem circuit5_eq_hc5 : circuit5 = hc5 := rfl

theorem wTabH_eq (w : Secret) (coins : Coins5) : wTabH w coins = honestW w coins := rfl

theorem tDataH_eq (stmt : Statement) (w : Secret) (coins : Coins5) (α : E) :
    tDataH stmt w coins α = honestTData stmt w coins α := by
  have h : bTop circuit5 = sigmaTop := by
    unfold bTop sigmaTop
    rw [circuit5_eq_hc5, Accept5.hc5_cellVars]
  unfold tDataH honestTData honestRaw honestH
  rw [h]
  rw [circuit5_eq_hc5, Accept5.hc5_cellVars]
  rfl

theorem embed_eq_honestT (dt : MaskKer.TData) (coins : Coins5) :
    MaskKer.embed circuit5.cellVars dt (RunCoins.ofCoins5 coins) = honestT coins dt := by
  rw [circuit5_eq_hc5, Accept5.hc5_cellVars]
  rfl

theorem revG5_value (stmt : Statement) (w : Secret) (coins : Coins5) (j : Fin 3) (s : E) :
    revG5 stmt w coins (.value j s) = (honestVals w coins s).1 j := rfl

theorem valuesAt5_pub (w : Secret) (coins : Coins5) (s : E) :
    (valuesAt5 circuit5 #[] #[] s).2 = (honestVals w coins s).2 := by
  rw [← valuesAt5_snd circuit5 (uvH w coins).1 (uvH w coins).2 s]
  rfl

/-- **At non-degenerate challenges the flag is `false`**: over any hash function `H`, the reduction on the honest
values at the chain's `α`, `s` (off `alphaBad`, `badS`, `K`) returns the honest tables' claims at good points. -/
theorem badWT_false (hW : C5.WiringCheck5) {stmt : Statement} {w : Secret} (hrel : Relation stmt w)
    (coins : Coins5) (H : Bytes → Digest) (index cw ct : Commitment) (s₀ s₁ s₂ : Digest)
    (h₀ : H (label5 index stmt) = s₀) (h₁ : H (in3 s₀ (.of cw)) = s₁) (h₂ : H (in3 s₁ (.of ct)) = s₂)
    (hα : challengeOf s₁ ∉ alphaBad) (hs : challengeOf s₂ ∉ badS alphaBad (challengeOf s₁))
    (hK : challengeOf s₂ ∉ Set.range (algebraMap K E)) {r : Reduced}
    (hr : reduceWith5H (m := Id) H hc5.logRows index stmt
      ⟨.of cw, .of ct, (honestVals w coins (challengeOf s₂)).1, (honestVals w coins (challengeOf s₂)).2.1,
        (honestVals w coins (challengeOf s₂)).2.2⟩ = some r) :
    badWT goodW goodT stmt w coins (challengeOf s₁) cw ct r = false := by
  obtain ⟨t, r', hred⟩ := reduce5_core' H stmt index cw ct s₀ s₁ s₂
    (honestVals w coins (challengeOf s₂)).1 (honestVals w coins (challengeOf s₂)).2.1
    (honestVals w coins (challengeOf s₂)).2.2 h₀ h₁ h₂
  obtain ⟨dt, hdt, hcl⟩ := honestClaims5_end hW stmt w hrel coins _ hα
  have hne : 1 + t + challengeOf s₂ ≠ 0 := by
    intro h1
    rw [hred, claimsAt5_eq_none_of h1, Option.map_none] at hr
    exact Option.noConfusion hr
  obtain ⟨cl, hcl', hWc, -, hTc⟩ := hcl _ hs t r' hne
  have hlen := Accept5.claimsAt5_lengths hcl'
  rw [hred, hcl', Option.map_some] at hr
  have hr' : r = ⟨⟨cw, ct⟩, cl⟩ := (Option.some.inj hr).symm
  have hrW : r.commitments.witness = cw := by rw [hr']
  have hrT : r.commitments.table = ct := by rw [hr']
  have hcW : r.claims.witness = cl.witness := by rw [hr']
  have hcT : r.claims.copy = cl.copy := by rw [hr']
  have hK' : ¬ MaskBad.InK K (challengeOf s₂) := hK
  have hgW : goodW cl.witness.point := goodW_goodW stmt _ _ _ _ _ _ _ _ cl hcl' hK'
  have hgT : goodT cl.copy.point := goodT_goodT stmt _ _ _ _ _ _ _ _ cl hcl' hK'
  have hcpW : clampN 26 cl.witness = cl.witness := clampN_of_le (by rw [hlen.1, Accept5.hc5_cellVars])
  have hcpT : clampN 28 cl.copy = cl.copy := clampN_of_le (by rw [hlen.2.2, Accept5.hc5_cellVars])
  have hl : ¬ V5zCore.tLayout.n < cl.copy.point.length := by
    rw [hlen.2.2, Accept5.hc5_cellVars, V5zCore.tLayout_n]; omega
  have hT : BadOne tLayout goodT (honestT coins dt) ct ct cl.copy = false := by
    unfold BadOne BadOpen
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨fun h ↦ h.elim (fun h ↦ h rfl) (fun h ↦ h.elim (fun h ↦ h hTc.symm) (fun h ↦ h hgT)), hl⟩
  unfold badWT
  rw [tDataH_eq, hdt, Option.elim_some, embed_eq_honestT, hrT, hcT, hcpT, hT, if_neg Bool.false_ne_true,
    hrW, hcW, hcpW, wTabH_eq]
  unfold BadOpen
  simp only [decide_eq_false_iff_not]
  exact fun h ↦ h.elim (fun h ↦ h rfl) (fun h ↦ h.elim (fun h ↦ h hWc.symm) (fun h ↦ h hgW))

/-! ### The phase's runs over one function -/

theorem startWith_simImpl (lbl : List UInt8) :
    Chain.startWith simPerm lbl = simulateQ simImpl (Chain.startWith callS lbl) := by
  rw [← simImpl_fun, ← startWith_hom]
  rfl

theorem squeezeWith_simImpl (c : Chain) :
    c.squeezeWith simPerm = simulateQ simImpl (c.squeezeWith callS) := by
  rw [← simImpl_fun, ← squeezeWith_hom]
  rfl

theorem reduceWith5_simImpl (lr : ℕ) (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) :
    reduceWith5 simPerm lr index stmt p = simulateQ simImpl (reduceWith5 callS lr index stmt p) := by
  rw [← simImpl_fun, ← reduceWith5_hom]
  rfl

theorem levelsM_simImpl (k : ℕ) (l : Array Digest) :
    levelsM simPerm k l = simulateQ simImpl (levelsM callS k l) := by
  rw [← simImpl_fun, ← levelsM_hom]
  rfl

theorem valF_startWith (F : KeccakState → KeccakState) (lbl : List UInt8) :
    PlainZkTable.valF F (Chain.startWith callS lbl) = Chain.startWith (m := Id) F lbl := by
  rw [PlainZkTable.valF_eq]
  show (simHom (PlainZkTable.idImpl F)).app (Chain.startWith callS lbl) = _
  simp only [startWith_hom, idImpl_callS_fun]

theorem valF_squeezeWith (F : KeccakState → KeccakState) (c : Chain) :
    PlainZkTable.valF F (c.squeezeWith callS) = c.squeezeWith (m := Id) F := by
  rw [PlainZkTable.valF_eq]
  show (simHom (PlainZkTable.idImpl F)).app (c.squeezeWith callS) = _
  simp only [squeezeWith_hom, idImpl_callS_fun]

theorem valF_reduceWith5 (F : KeccakState → KeccakState) (lr : ℕ) (index : Commitment) (stmt : Statement)
    (p : V5zCore.ReductionProof5) :
    PlainZkTable.valF F (reduceWith5 callS lr index stmt p) = reduceWith5 (m := Id) F lr index stmt p := by
  rw [PlainZkTable.valF_eq]
  show (simHom (PlainZkTable.idImpl F)).app (reduceWith5 callS lr index stmt p) = _
  simp only [reduceWith5_hom, idImpl_callS_fun]

/-- **A simulated commitment keeps the recorded answers.** -/
theorem simCommitPre_keeps (μ : ℕ) (s : SimState) : ∀ w ∈ support ((simCommitPre μ).run s), Keeps s w.2 := by
  intro w hw
  unfold simCommitPre at hw
  simp only [StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hw
  have ha2 : a.2 = s := by
    rw [show (liftSim (sampleYs (2 ^ height μ))).run s = _ from indep_sampleYs _ s, support_map] at ha
    obtain ⟨_, -, rfl⟩ := ha
    rfl
  rw [levelsM_simImpl] at hb
  rw [oodPointWith_simImpl] at hc
  rw [← ha2]
  exact (keeps_simImpl _ _ b hb).trans (keeps_simImpl _ _ c hc)

/-- The chain at `⟨s, []⟩` absorbing a commitment's scalars, then a challenge, over a function. -/
theorem squeeze_absorb_id (F : KeccakState → KeccakState) (s : Digest) (cs : CommitmentScalars) :
    ((⟨s, []⟩ : Chain).absorbCommitment cs).squeezeWith (m := Id) F =
      (challengeOf (keccak256With (m := Id) F (in3 s cs)), ⟨keccak256With (m := Id) F (in3 s cs), []⟩) := by
  simp only [Chain.squeezeWith, Chain.absorbCommitment, Chain.absorb, List.nil_append, List.cons_append,
    in3, CommitmentScalars.stream, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.singleton_append]
  rfl

theorem startWith_id (F : KeccakState → KeccakState) (lbl : List UInt8) :
    Chain.startWith (m := Id) F lbl = ⟨keccak256With (m := Id) F lbl, []⟩ := rfl

theorem vals_honest (stmt : Statement) (w : Secret) (coins : Coins5) (s : E) :
    ![revG5 stmt w coins (.value 0 s), revG5 stmt w coins (.value 1 s), revG5 stmt w coins (.value 2 s)] =
      (honestVals w coins s).1 := by
  rw [revG5_value, revG5_value, revG5_value]
  exact vals_eta _

/-- **The phase's runs, step by step** (any circuit `c`, any answers `g`): where the prover goes on past `α`, the run
is the index's commitment, `W`'s simulated commitment, the chain's seed, `α`, `T`'s simulated commitment, `s`, and
the output carries the answers. Stated for a free `c`, so that nothing of the deployed circuit is unfolded. -/
theorem phase_support (c : HalfCircuit) (stmt : Statement) (g : Rev5 → E) (s : SimState) (z : PhaseOut5 × SimState)
    (hz : z ∈ support ((RProg.interp (fun q ↦ (pure (g q) : StateT SimState ProbComp E)) (phaseProg5 c stmt)).run s))
    (hsome : z.1.rest.isSome) :
    ∃ (ix : Tree × Commitment) (s1 : SimState) (pW : SimPre) (s2 : SimState) (ch : Chain) (s3 : SimState)
      (pα : E × Chain) (s4 : SimState) (pT : SimPre) (s5 : SimState) (ps : E × Chain),
      (ix, s1) ∈ support ((commitmentWith simPerm c.cellVars c.wiringTable5).run s) ∧
      (pW, s2) ∈ support ((simCommitPre (c.cellVars + 2)).run s1) ∧
      (ch, s3) ∈ support ((Chain.startWith simPerm (label5 ix.2 stmt)).run s2) ∧
      (pα, s4) ∈ support (((ch.absorbCommitment (CommitmentScalars.of ⟨pW.root, g (.oodW pW.z)⟩)).squeezeWith
        simPerm).run s3) ∧
      Keeps s4 s5 ∧
      (ps, z.2) ∈ support (((pα.2.absorbCommitment (CommitmentScalars.of ⟨pT.root, g (.oodT pα.1 pT.z)⟩)).squeezeWith
        simPerm).run s5) ∧
      z.1 = ⟨ix.1, ix.2, pW, g (.oodW pW.z), pα.1, some (pT, g (.oodT pα.1 pT.z), ps.1,
        ![g (.value 0 ps.1), g (.value 1 ps.1), g (.value 2 ps.1)])⟩ := by
  simp only [phaseProg5, RProg.interp, interp_ite, pure_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨ix, s1⟩, h1, ⟨pW, s2⟩, h2, ⟨ch, s3⟩, h3, ⟨pα, s4⟩, h4, hz⟩ := hz
  split_ifs at hz with hd
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp at hsome
  simp only [StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨⟨pT, s5⟩, h5, ⟨ps, s6⟩, h6, rfl⟩ := hz
  exact ⟨ix, s1, pW, s2, ch, s3, pα, s4, pT, s5, ps, h1, h2, h3, h4, simCommitPre_keeps _ s4 _ h5, h6, rfl⟩

/-- **The flag after the hybrid's phase is `false` at non-degenerate challenges**: on every run of the phase
answered by the prover's scalars, then `flagFinH`, off `α ∈ alphaBad`, `s ∈ badS alphaBad α` and `s ∈ K`. -/
theorem flagFinH_false (hW : C5.WiringCheck5) {stmt : Statement} {w : Secret} (hrel : Relation stmt w)
    (coins : Coins5) (s : SimState) (z : PhaseOut5 × SimState)
    (hz : z ∈ support ((RProg.interp (fun q ↦ (pure (revG5 stmt w coins q) : StateT SimState ProbComp E))
      (phaseProg5 circuit5 stmt)).run s))
    (hα : z.1.α ∉ alphaBad)
    (hr : ∀ r ∈ z.1.rest, r.2.2.1 ∉ badS alphaBad z.1.α ∧ r.2.2.1 ∉ Set.range (algebraMap K E)) :
    ∀ b ∈ support ((flagFinH goodW goodT stmt w coins z.1).run' z.2), b = false := by
  intro b hb
  rcases hrest : z.1.rest with _ | x
  · unfold flagFinH at hb
    rw [hrest, Option.elim_none, StateT.run'_eq, StateT.run_pure, map_pure, support_pure,
      Set.mem_singleton_iff] at hb
    exact hb
  obtain ⟨ix, s1, pW, s2, ch, s3, pα, s4, pT, s5, ps, -, -, h3, h4, k5, h6, hz1⟩ :=
    phase_support circuit5 stmt (revG5 stmt w coins) s z hz (by rw [hrest]; rfl)
  rw [hz1] at hb hα hr
  unfold flagFinH at hb
  dsimp only at hb hα hr
  rw [Option.elim_some, StateT.run'_eq, support_map] at hb
  obtain ⟨⟨b', s8⟩, hmem, rfl⟩ := hb
  rw [StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨ro, s7⟩, h7, hmem⟩ := hmem
  rcases ro with _ | r
  · rw [Option.elim_none, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    exact (Prod.mk.inj hmem).1
  rw [Option.elim_some, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
  obtain ⟨rfl, -⟩ := Prod.mk.inj hmem
  -- one function for the whole run
  set F : KeccakState → KeccakState := PlainZkTable.edgeF (s7.1 ++ s7.2) with hFdef
  have hF7 : ∀ x y, forwardLookup (s7.1 ++ s7.2) x = some y → F x = y := agrees_edgeF s7
  rw [startWith_simImpl] at h3
  rw [squeezeWith_simImpl] at h4 h6
  rw [reduceWith5_simImpl] at h7
  obtain ⟨k3, v3⟩ := simImpl_val _ s2 _ h3
  obtain ⟨k4, v4⟩ := simImpl_val _ s3 _ h4
  obtain ⟨k6, v6⟩ := simImpl_val _ s5 _ h6
  obtain ⟨k7, v7⟩ := simImpl_val _ z.2 _ h7
  have hF6 : ∀ x y, forwardLookup (z.2.1 ++ z.2.2) x = some y → F x = y := fun x y h ↦ hF7 x y (k7 x y h)
  have hF5 : ∀ x y, forwardLookup (s5.1 ++ s5.2) x = some y → F x = y := fun x y h ↦ hF6 x y (k6 x y h)
  have hF4 : ∀ x y, forwardLookup (s4.1 ++ s4.2) x = some y → F x = y := fun x y h ↦ hF5 x y (k5 x y h)
  have hF3 : ∀ x y, forwardLookup (s3.1 ++ s3.2) x = some y → F x = y := fun x y h ↦ hF4 x y (k4 x y h)
  have ech := v3 F hF3
  have eα := v4 F hF4
  have es := v6 F hF6
  have er := v7 F hF7
  rw [valF_startWith, startWith_id] at ech
  rw [valF_squeezeWith] at eα es
  rw [valF_reduceWith5] at er
  subst ech
  rw [squeeze_absorb_id] at eα
  subst eα
  rw [squeeze_absorb_id] at es
  subst es
  have hr' := hr _ rfl
  refine badWT_false hW hrel coins (keccak256With (m := Id) F) ix.2 _ _ _ _ _ rfl rfl rfl hα hr'.1 hr'.2 ?_
  rw [← vals_honest stmt w coins, ← valuesAt5_pub w coins]
  exact er

end

end V5z.StepWT
