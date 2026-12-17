-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` §2(e), WP-P, `PhaseGood5`), after `formal/Zk5FS/Zk5FS/Bad.lean`
-- (`phase_bound5_bind`: the challenge phase's tracked queries, each `δq L`) and `Closed.lean`.
import ZK5End.PhaseGoodTree
import ZK5End.PhaseGoodIdeal

/-!
# `PhaseGood5`, proved

* **`badB_simPreF`**: a simulated commitment of `2^μ` words costs at most `(height μ + μ) · δq L`: the tree's
  right spine (`height μ` calls, `badB_gapR` then `badB_spine`), the out-of-domain point (`μ` calls,
  `badB_oodAfter`).
* **`badB_phaseSimF`**: the simulator's phase costs at most `εfsSim = 100 · δq 2^24 ≤ 2^-160` (`εfsSim_le`): `W`'s
  commitment `21 + 26`, `α` one (its input injective in `W`'s answer, drawn before the chain's seed),
  `T`'s `23 + 28`, `s` one; the edges stay below `5 · 2^19 + 2^21 + 2^23 + 80 < 2^24`.
* **`phaseGood5`**: `PhaseGood5 (εW + εT + 2^-128 + εfsSim) (Good5 GW GT)` for any `GW`, `GT` with
  `Pr[z ∉ GW] ≤ εW`, `Pr[z ∉ GT] ≤ εT` at uniform points: the simulator's phase is the real run of
  `phaseSimF` (`phase_run_eq`), within `badB` of its ideal run (`close`), whose bad mass is at most
  `εW + εT + 2^-128` (`ideal_bad_le`).
* **`zeroKnowledge_plain_phase`**: `zeroKnowledge_plain_parts` with `PhaseGood5` discharged.
-/

namespace V5z

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd
open PcsQuotient.EndToEnd.FProg (interpWith interpWith_bind)
open scoped ENNReal

noncomputable section

variable {A α : Type}

/-! ### Coins and supports -/

theorem indep_coinState : StateIndep (simulateQ (edgeOracle (A := A)) coinState) csDist := by
  simp only [coinState, csDist, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure]
  exact (StateIndep.mapM' _ _ (fun _ ↦ indep_coinWord _ edge_coin) _).bind' fun _ ↦ StateIndep.pure' _

theorem indep_leafStates : StateIndep (simulateQ (edgeOracle (A := A)) leafStates) uDist := by
  simp only [leafStates, uDist, simulateQ_list_mapM]
  exact StateIndep.mapM' _ _ (fun _ ↦ indep_coinState) _

theorem indep_leafList (n : ℕ) :
    StateIndep (simulateQ (edgeOracle (A := A)) (leafList n)) (simulateQ coinsOf (leafList n)) := by
  simp only [leafList, simulateQ_list_mapM]
  exact StateIndep.mapM' _ _ (fun _ ↦ indep_leafStates) _

theorem length_mem_mapM {τ : Type} (f : ℕ → ProbComp τ) :
    ∀ (l : List ℕ) (r : List τ), r ∈ support (l.mapM f) → r.length = l.length
  | [], r, hr => by
    simp only [List.mapM_nil, support_pure, Set.mem_singleton_iff] at hr
    simp [hr]
  | a :: l, r, hr => by
    simp only [List.mapM_cons, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨b, -, rs, hrs, rfl⟩ := hr
    simp [length_mem_mapM f l rs hrs]

theorem mem_leafList {n : ℕ} {s : Edges × A} {p : List (List KeccakState) × (Edges × A)}
    (hp : p ∈ support ((simulateQ (edgeOracle (A := A)) (leafList n)).run s)) : p.2 = s ∧ p.1.length = n := by
  rw [indep_leafList n s, support_map] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  refine ⟨rfl, ?_⟩
  simp only [leafList, simulateQ_list_mapM] at ha
  simpa using length_mem_mapM _ _ _ ha

theorem mem_indep {β : Type} {m : StateT (Edges × A) ProbComp β} {D : ProbComp β} (hm : StateIndep m D)
    {s : Edges × A} {p : β × (Edges × A)} (hp : p ∈ support (m.run s)) : p.2 = s := by
  rw [hm s, support_map] at hp
  obtain ⟨a, -, rfl⟩ := hp
  rfl

/-! ### The level-0 digests -/

theorem digestsOf_getD (pre : List (List KeccakState)) (u : List KeccakState) (i : ℕ) (hi : i < pre.length) :
    (digestsOf ((pre ++ [u]).map List.toArray).toArray).getD i default =
      (digestsOf (pre.map List.toArray).toArray).getD i default := by
  simp [digestsOf, Array.getD_eq_getD_getElem?, List.getElem?_append, hi]

theorem digestsOf_getD_last (pre : List (List KeccakState)) (u : List KeccakState) :
    (digestsOf ((pre ++ [u]).map List.toArray).toArray).getD pre.length default =
      MerkleHide.KeccakLeaf.keccakChain.out (u.toArray.getD 3 default) := by
  simp [digestsOf, Array.getD_eq_getD_getElem?]

theorem rootOf_snoc (μ : ℕ) (pre : List (Array Digest)) (d : Digest) (h : pre.length = height μ) :
    rootOf μ (pre ++ [#[d]]) = d := by
  simp [rootOf, Array.getD_eq_getD_getElem?, h]

/-! ### A simulated commitment -/

/-- **A simulated commitment of `2^μ` words costs at most `(height μ + μ) · δq L`**, then its continuation's. -/
theorem badB_simPreF (L μ : ℕ) (hh : 1 ≤ height μ) (hn : μ ≤ 256) (REST : SimPre → FProg A α)
    (s : Edges × A) (hs : s.1.length + 2 ^ height μ + μ ≤ L) (B : ℝ≥0∞)
    (hk : ∀ p (s' : Edges × A), s'.1.length ≤ s.1.length + (2 ^ height μ - 1) + μ → badB (REST p) s' ≤ B) :
    badB ((simPreF μ).bind REST) s ≤ (height μ + μ) * δq L + B := by
  classical
  obtain ⟨h', hh'⟩ : ∃ h', height μ = h' + 1 := ⟨height μ - 1, by omega⟩
  have hp2 : 2 ^ height μ = 2 * 2 ^ h' := by rw [hh', pow_succ]; ring
  have hk1 := Nat.one_le_two_pow (n := h')
  simp only [simPreF, FProg.bind, FProg.bind_assoc]
  refine badB_step_le _ _ _ _ fun pp hpp ↦ ?_
  obtain ⟨hs0, hlen⟩ := mem_leafList hpp
  set pre := pp.1
  rw [hs0]
  set D₀ := digestsOf (pre.map List.toArray).toArray
  set Kf : Array (Array KeccakState) → List (Array Digest) → FProg A α := fun ys levels ↦
    (oodF μ (rootOf μ levels)).bind fun z ↦ REST ⟨ys, levels, rootOf μ levels, z⟩
  set Fu : List KeccakState → KeccakState := fun u ↦ blockIn zeroSt (padBlock
    (digestBytes (D₀.getD (2 ^ height μ - 2) default) ++
      digestBytes (MerkleHide.KeccakLeaf.keccakChain.out (u.toArray.getD 3 default))))
  have hshape : ∀ u : List KeccakState,
      (treeF (height μ) (digestsOf ((pre ++ [u]).map List.toArray).toArray)).bind
        (fun levels ↦ (oodF μ (rootOf μ levels)).bind fun z ↦
          REST ⟨((pre ++ [u]).map List.toArray).toArray, levels, rootOf μ levels, z⟩) =
      .step (parentsM edgePerm D₀ (2 ^ h' - 1)) fun g ↦ .q (Fu u) fun y ↦
        (treeF h' (g.push (digestOf y))).bind fun rest ↦
          Kf ((pre ++ [u]).map List.toArray).toArray
            ([digestsOf ((pre ++ [u]).map List.toArray).toArray] ++ rest) := by
    intro u
    rw [hh', treeF_succ_bind, parentsM_congr _ _ fun i hi ↦ digestsOf_getD pre u i (by omega)]
    have hx : pairX (digestsOf ((pre ++ [u]).map List.toArray).toArray) (2 ^ h' - 1) = Fu u := by
      have e1 : 2 * (2 ^ h' - 1) = 2 ^ height μ - 2 := by omega
      have e2 : 2 * (2 ^ h' - 1) + 1 = pre.length := by omega
      simp only [pairX, pairBytes, Fu]
      rw [e2, digestsOf_getD_last, e1, digestsOf_getD pre u _ (by omega)]
    rw [hx]
    rfl
  simp only [hshape]
  have hI : ((List.range (2 ^ h' - 1)).map (pairX D₀)).length = 2 ^ h' - 1 := by simp
  refine (badB_gapR L _ uDist indep_leafStates (parentsM edgePerm D₀ (2 ^ h' - 1)) _ (domIn_parentsM D₀ _)
    (fun u _ ↦ Fu u) _ s (fun p _ z ↦ prEvent_uDist _ (spineX_inj _) z) (by rw [hI]; omega)
    (h' * δq L + (μ * δq L + B)) fun u p hp ↦ ?_).trans (le_of_eq (by rw [hh']; push_cast; ring))
  obtain ⟨-, hl⟩ := domIn_parentsM (A := A) D₀ (2 ^ h' - 1) _ p hp
  rw [hI] at hl
  refine badB_q_le _ _ _ _ ?_
  refine badB_spine L (height μ) (Kf ((pre ++ [u]).map List.toArray).toArray) _ h' p.1
    [digestsOf ((pre ++ [u]).map List.toArray).toArray] _ p.2 (by rw [size_parentsM D₀ _ _ p hp]; omega)
    (by simp [hh']; omega) (by omega) fun pre' x' s' hpre' hs' ↦ ?_
  have hroot : ∀ y : KeccakState, Kf ((pre ++ [u]).map List.toArray).toArray
      (pre' ++ [#[digestOf y]]) = (oodF μ (digestOf y)).bind fun z ↦
        REST ⟨((pre ++ [u]).map List.toArray).toArray, pre' ++ [#[digestOf y]], digestOf y, z⟩ := by
    intro y
    simp only [Kf, rootOf_snoc μ pre' _ hpre']
  simp only [hroot]
  exact badB_oodAfter L μ hn x' (fun r zs ↦ REST ⟨((pre ++ [u]).map List.toArray).toArray, pre' ++ [#[r]], r, zs⟩)
    s' (by omega) B fun r zs s'' hs'' ↦ hk _ s'' (by omega)

/-! ### The phase -/

theorem badB_r_zero (k : E → FProg A α) (s : Edges × A) (h : ∀ e s', badB (k e) s' = 0) : badB (.r k) s = 0 := by
  simp [badB, h]

theorem badB_ret (a : α) (s : Edges × A) : badB (.ret a : FProg A α) s = 0 := rfl

theorem startWith_edge (label : List UInt8) (h : label.length < 136) :
    Chain.startWith (edgePerm (A := A)) label =
      edgePerm (blockIn zeroSt (padBlock label)) >>= fun y ↦ pure ⟨digestOf y, []⟩ := by
  have hk : keccak256With (edgePerm (A := A)) label = edgePerm (blockIn zeroSt (padBlock label)) >>=
      fun y ↦ pure (digestOf y) := by
    rw [← interpR_keccakF, ← Zk5FS.FProg.bind_ret' (keccakF label),
      keccakF_bind_one _ (by rw [Nat.div_eq_of_lt (by simpa [rate] using h)])]
    rfl
  simp only [Chain.startWith, hk, LawfulMonad.bind_assoc, pure_bind]

theorem squeezeF_one (c : Chain) (hc : c.pending.length ≤ 3) (f : E × Chain → FProg A α) :
    (squeezeF c).bind f = .q (blockIn zeroSt (padBlock (chainMsg c))) fun y ↦
      f (challengeOf (digestOf y), ⟨digestOf y, []⟩) := by
  rw [squeezeF_bind, keccakF_bind_one _ (by rw [chainMsg_length]; simp [rate]; omega)]

/-- The phase's per-query bound. -/
def Lph : ℕ := 2 ^ 24

/-- **The simulator's phase: `100` tracked queries.** -/
noncomputable def εfsSim : ℝ≥0∞ := 100 * δq Lph

theorem εfsSim_le : εfsSim ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  calc εfsSim = 100 * (Lph * pmax + Lph * nInv) := rfl
    _ ≤ 100 * (2 ^ 24 * pmax + 2 ^ 24 * pmax) := by
        gcongr
        · exact le_of_eq (by norm_num [Lph])
        · exact le_of_eq (by norm_num [Lph])
        · exact nInv_le_pmax
    _ ≤ 2 ^ 32 * pmax := by
        rw [← two_mul, ← mul_assoc, ← mul_assoc]
        gcongr
        norm_num
    _ = ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
        rw [pmax_eq, show (2 : ℝ≥0∞) ^ 192 = 2 ^ 32 * 2 ^ 160 by rw [← pow_add],
          ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

theorem height_W : height (circuit5.cellVars + 2) = 21 := rfl
theorem height_T : height (circuit5.cellVars + 4) = 23 := rfl

/-- **The simulator's phase costs at most `εfsSim`**, from no edge. -/
theorem badB_phaseSimF (stmt : Statement) (a₀ : A) :
    badB (phaseSimF (A := A) circuit5 stmt) ([], a₀) ≤ εfsSim := by
  classical
  have hcv : circuit5.cellVars = 24 := rfl
  unfold phaseSimF
  refine badB_step_le _ _ _ _ fun ix hix ↦ ?_
  have h0 : ix.2.1.length ≤ 5 * 2 ^ 19 + 24 := by
    have := addsS_setup (A := A) circuit5.wiringTable5 ([], a₀) ix (by rwa [hcv] at hix)
    simpa using this
  -- `W`'s commitment
  refine (badB_simPreF Lph (circuit5.cellVars + 2) (by rw [height_W]; omega) (by rw [hcv]; omega) _ ix.2
    (by rw [height_W, hcv]; simp only [Lph]; omega) (1 * δq Lph + (51 * δq Lph + 1 * δq Lph))
    fun pW s1 hs1 ↦ ?_).trans (le_of_eq (by rw [height_W, hcv, εfsSim]; push_cast; ring))
  rw [height_W, hcv] at hs1
  -- `α`: `W`'s answer drawn, the chain's seed, `α`
  rw [badB_r]
  have hlab : (label5 ix.1.2 stmt).length < 136 := by rw [Zk5FS.label5_length]; omega
  have hdom : DomIn (A := A) (Chain.startWith edgePerm (label5 ix.1.2 stmt))
      [blockIn zeroSt (padBlock (label5 ix.1.2 stmt))] := by
    rw [startWith_edge _ hlab]
    exact ((domIn_edgePerm _).bind fun y ↦ domIn_pure _).append_nil
  have hsupp : ∀ p ∈ support ((Chain.startWith (edgePerm (A := A)) (label5 ix.1.2 stmt)).run s1),
      ∃ d, p.1 = ⟨d, []⟩ := fun p hp ↦ by
    rw [startWith_edge _ hlab] at hp
    simp only [StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact ⟨_, rfl⟩
  refine (badB_gapR Lph rDraw eDist rDraw_indep _ _ hdom
    (fun oW ch ↦ blockIn zeroSt (padBlock (chainMsg (ch.absorbCommitment (CommitmentScalars.of ⟨pW.root, oW⟩)))))
    _ s1 (fun p hp z ↦ ?_) (by simp only [List.length_singleton, Lph]; omega) (51 * δq Lph + 1 * δq Lph)
    fun oW p hp ↦ ?_).trans (le_of_eq (by ring))
  · obtain ⟨d, hd⟩ := hsupp p hp
    rw [hd]
    exact prEvent_eDist_inj _ (inj_alpha d pW.root) z
  · obtain ⟨d, hd⟩ := hsupp p hp
    obtain ⟨-, hl⟩ := hdom _ p hp
    simp only [List.length_singleton] at hl
    rw [hd, squeezeF_one _ (by simp [Chain.absorbCommitment, Chain.absorb])]
    refine badB_q_le _ _ _ _ (badB_last _ _ _ _ fun y ↦ ?_)
    split_ifs
    · exact (le_of_eq (badB_ret _ _)).trans zero_le
    -- `T`'s commitment
    refine (badB_simPreF Lph (circuit5.cellVars + 4) (by rw [height_T]; omega) (by rw [hcv]; omega) _ _
      (by rw [height_T, hcv]; simp only [List.length_cons, Lph]; omega) (1 * δq Lph) fun pT s2 hs2 ↦ ?_).trans
      (le_of_eq (by rw [height_T, hcv]; push_cast; ring))
    rw [height_T, hcv] at hs2
    simp only [List.length_cons] at hs2
    -- `s`: `T`'s answer drawn last
    rw [badB_r]
    simp only [squeezeF_one _ (by simp [Chain.absorbCommitment, Chain.absorb] :
      (({ state := digestOf y, pending := [] } : Chain).absorbCommitment
        (CommitmentScalars.of ⟨pT.root, _⟩)).pending.length ≤ 3)]
    refine (badB_ent Lph rDraw eDist rDraw_indep _ (prEvent_eDist_inj _ (inj_alpha _ pT.root)) _ s2
      (by simp only [Lph]; omega) 0 fun oT ↦ ?_).trans (by rw [one_mul, add_zero])
    refine badB_last _ _ _ _ fun y' ↦ ?_
    refine le_of_eq (badB_r_zero _ _ fun _ _ ↦ badB_r_zero _ _ fun _ _ ↦ badB_r_zero _ _ fun _ _ ↦
      badB_r_zero _ _ fun _ _ ↦ badB_ret _ _)

/-! ### `PhaseGood5` -/

/-- **`PhaseGood5`, discharged**: the simulator's challenge phase leaves `Good5 GW GT` with probability at most
`εW + εT + 2^-128 + εfsSim`, for any `GW`, `GT` whose complements have mass at most `εW`, `εT` at uniform points. -/
theorem phaseGood5 {GW GT : List E → Prop} {εW εT : ℝ≥0∞}
    (hGW : Pr{let z ← iidE (circuit5.cellVars + 2)}[¬ GW z] ≤ εW)
    (hGT : Pr{let z ← iidE (circuit5.cellVars + 4)}[¬ GT z] ≤ εT) :
    PhaseGood5 (εW + εT + ((2 : ℝ≥0∞) ^ 128)⁻¹ + εfsSim) (Good5 GW GT) := by
  intro stmt
  rw [phase_run_eq]
  set P := phaseSimF (A := PermutationEdges KeccakState) circuit5 stmt
  have h1 : Pr{let o ← (interpR P).run' ([], [])}[¬ Good5 GW GT stmt o] =
      Pr{let o ← (interpR P).run ([], [])}[¬ Good5 GW GT stmt o.1] := by
    rw [show (interpR P).run' ([], []) = Prod.fst <$> (interpR P).run ([], []) from rfl, prEvent_map]
  rw [h1]
  refine ((close P ([], [])).prEvent_le _).trans ?_
  gcongr
  · exact ideal_bad_le stmt hGW hGT _
  · exact badB_phaseSimF stmt []

/-- **v5z is zero knowledge over plain WHIR, `PhaseGood5` discharged**: `zeroKnowledge_plain_parts` at
`εph = εW + εT + 2^-128 + εfsSim` (`εfsSim ≤ 2^-160`), `εW`, `εT` the masses of the bad out-of-domain points. -/
theorem zeroKnowledge_plain_phase {QpW QpT : ℕ} {εW εT : ℝ≥0∞} {GW GT : List E → Prop}
    (hWs : StepW fun Q ↦ εMerkle QpW Q + εBad + εSinK) (hTs : StepT fun Q ↦ εMerkle QpT Q + εBad + εSinK)
    (hW : MaskWUniform GW) (hT : MaskTUniform GT) (hV : ValuesClose εRevealBad)
    (hGW : Pr{let z ← iidE (circuit5.cellVars + 2)}[¬ GW z] ≤ εW)
    (hGT : Pr{let z ← iidE (circuit5.cellVars + 4)}[¬ GT z] ≤ εT) :
    ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Q ↦ (εMerkle QpW Q + εBad + εSinK) + (εMerkle QpT Q + εBad + εSinK) +
        (εRevealBad + (εW + εT + ((2 : ℝ≥0∞) ^ 128)⁻¹ + εfsSim))) :=
  zeroKnowledge_plain_parts hWs hTs hW hT hV (phaseGood5 hGW hGT)

end

/-! ### Axioms -/

/-- info: 'V5z.phaseGood5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phaseGood5

/-- info: 'V5z.zeroKnowledge_plain_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroKnowledge_plain_phase

/-- info: 'V5z.εfsSim_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms εfsSim_le

end V5z
