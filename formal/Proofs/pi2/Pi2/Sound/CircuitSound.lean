module

public import Pi2.Sound.Holds
public import Pi2.Sound.Circuit.Public
public import Pi2.Sound.Circuit.Stream

/-!
# π2's circuit part, from the evaluated checks

`circuit_sound`: on an instance whose circuit is `adapt` of the layout π2's compiler makes of π1's recorded graph,
given the compiled circuit's check (`Pi2.Circuit.acceptsCheck`) and the layout's (`layoutCheck`), and `σ`'s
polynomial taking the layout's tags on `V_m` (the setup's words, `Pi2.Sound.sigmaPolyOf_eval_omega`): π2's relation
with every public term (`SatAll`) at the public scalars of a 32-byte public input and three 40-byte claim hashes makes
π1's recorded graph accept that public input and the stream π2's witness holds at its cells, with three claims whose
hashes are those. The steps:

* the setup's tags are the layout's `σ`, a valid copy (`sigmaOk`), so the relation is the copy argument's clauses
  (`Pi2.Piop.balanced_iff`);
* the pulls equal the pushes, read in `K`, so the positions' words satisfy the compiled circuit (`Lay.Satisfied`,
  `pushesAt_eq`);
* the ports' fingerprints are the public values (`port_eq`): zero ports carry zeros, the statement port the public
  input, the claim hashes' ports the hashes;
* the compiled circuit computes π1's graph (`Pi2.Circuit.pi2CircuitAccepts_of_check`), on the stream the witness
  holds at its cells (`streamOf_eq`); its hashed claims' ports give the hashes.
-/

@[expose] public section

namespace Pi2.Sound

open Polynomial LeanVM.Parameters Spec Spec.Pi2 Pi2.Circuit
open Spec.Pi2.Compile (Trace)
open Pi2.Piop (pushesAt Shape omega cantorOK gammasOf CopyValid)

/-- A recorded graph's run returns one claim a call. -/
theorem run_length {graph : Spec.Pi1.Graph} {iv P S : Bytes} {claims : List Bytes}
    (h : graph.run iv P S = some claims) : claims.length = graph.calls.length := by
  unfold Spec.Pi1.Graph.run Spec.Pi1.Graph.runWith at h
  simp only [ne_eq, ite_not] at h
  split at h
  · rw [runWith_values graph iv P S] at h
    simp only [Id.run_bind] at h
    split at h
    · have := Option.some.inj h
      rw [← this, List.length_map]
    · cases h
  · cases h

/-- The verifier's view keeps the circuit's highest power of `γ`. -/
theorem specOf_maxGamma (c : Circuit) : (VerifierSpec.of c).maxGamma = c.maxGamma := rfl

/-- A claim hash has `40` bytes. -/
theorem claimHash_length (c : Bytes) : (Spec.Frame.claimHash c).length = 40 := by
  show (Spec.Frame.k320 _).length = 40
  rw [Pi2.Circuit.k320_eq]
  simp [Pi2.Circuit.keccak256_length]

/-- A passing `acceptsCheck` implies `circuitCheck`. -/
theorem acceptsCheck_circuit {rows : Rows} {graph : Spec.Pi1.Graph} {iv : Bytes} (h : acceptsCheck rows graph iv = true) :
    circuitCheck rows graph iv = true := by
  unfold acceptsCheck at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1

/-- The layout's checks, field by field. -/
theorem layoutCheck_spec {fold : Fold} {graph : Spec.Pi1.Graph} {L : Layout.Circuit} {F : Flow} {tr : Trace}
    (h : layoutCheck fold graph L F tr = true) :
    L.logN = foldLogN fold ∧ L.logWidth = foldLogRow fold ∧ (VerifierSpec.of (adapt L)).fold = fold ∧
      (adapt L).reads = [.hash, .hash, .hash] ∧ L.calls = [] ∧ L.hashed = [0, 1, 2] ∧ graph.calls.length = 3 ∧
      L.kappa.all (·.2 == 0) = true ∧ blocksOk L = true ∧ pairsOk L (adapt L) = true ∧ shapeOk (adapt L) = true ∧
      sigmaOk L = true ∧ portsOk L = true ∧ streamOk L F tr = true := by
  unfold layoutCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- **The setup's tags are the layout's `σ`**, below `N + J`, when `σ`'s polynomial takes the layout's tags on
`V_m`. -/
theorem sigmaOf_eq {L : Layout.Circuit} {inst : Instance} (hinst : inst.circuit = adapt L)
    (hS : shapeOk (adapt L) = true) (hsig : sigmaOk L = true)
    (hσ : ∀ i < 2 ^ inst.circuit.logN, (sigmaPolyOf inst).eval (omega i) = omega (inst.circuit.sigma.getD i 0))
    {i : Nat} (hi : i < 2 ^ L.logN) :
    sigmaOf inst i = L.sigma.getD i 0 ∧ L.sigma.getD i 0 < 2 ^ L.logN + L.ports.length ∧
      L.sigma.getD i 0 < 2 ^ extBasis := by
  obtain ⟨-, h24, -, -, -, -, -, hJ, -, -, -⟩ := shapeOk_spec hS
  rw [adapt_logN] at h24
  rw [pubJ_adapt] at hJ
  have hlt := (sigmaOk_spec hsig).1 i hi
  have hN24 : 2 ^ L.logN ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) h24
  have hext : L.sigma.getD i 0 < 2 ^ extBasis := by
    have : 2 ^ 24 + 2 ^ 24 < 2 ^ extBasis := by unfold extBasis; norm_num
    omega
  have e := hσ i (by rw [hinst, adapt_logN]; exact hi)
  rw [hinst, adapt_sigma] at e
  obtain ⟨hlt', he⟩ := sigmaOf_spec inst ⟨_, hext, e⟩
  exact ⟨Pi2.Piop.omega_injOn cantorOK hlt' hext (he.symm.trans e), hlt, hext⟩

/-- **π2's circuit part, on a layout**: from what the compiled circuit's check gives (`hacc`, its end fact
`Pi2.Circuit.Pi2CircuitAccepts` on the layout `L`, its flow `F` and trace `tr`) and the layout's check. -/
theorem circuit_sound_of {L : Layout.Circuit} {F : Flow} {tr : Trace} {fold : Fold} {graph : Spec.Pi1.Graph}
    {iv : Bytes} {inst : Instance} (hinst : inst.circuit = adapt L) (hok : F.ok L = true)
    (hacc : ∀ w, Lay.Satisfied L w →
      (∀ J < L.ports.length, ∀ l < 3, ((L.ports.getD J default).source = .zero ∨
        (L.ports.getD J default).source = .pad) → portLimb L w J l = 0) →
      ∃ claims, graph.run iv (statementBytes L w) (streamOf L F tr w) = some claims ∧
        ∀ i < L.hashed.length, ∀ l < 5, portLimb L w (portOf L (.claimHash i)) l =
          K.ofBits (Spec.beNat (((Spec.Frame.claimHash (claims.getD (L.hashed.getD i 0) [])).drop (8 * l)).take 8)))
    (hlay : layoutCheck fold graph L F tr = true)
    (hσ : ∀ i < 2 ^ inst.circuit.logN, (sigmaPolyOf inst).eval (omega i) = omega (inst.circuit.sigma.getD i 0))
    (W : WWords inst) (P : Bytes) (hashes : List Bytes) (hP : P.length = 32) (hlen : hashes.length = 3)
    (h40 : ∀ h ∈ hashes, h.length = 40)
    (hsat : SatAll inst.circuit (sigmaOf inst) (statementWords P ++ hashes.flatMap hashLimbs) (wPolyOf inst W)) :
    ∃ claims, graph.run iv P (pi1StreamOf (cellsOf F tr) (positionValues inst.circuit.logN W.toList)) = some claims ∧
      claims.length = 3 ∧ hashes = claims.map Spec.Frame.claimHash := by
  obtain ⟨-, -, -, -, -, hhashed, hcalls, hK, hB, hP', hS, hsig, hPo, hst⟩ := layoutCheck_spec hlay
  obtain ⟨-, h24, -, -, -, -, -, -, hmg, -, -⟩ := shapeOk_spec hS
  rw [adapt_logN] at h24
  have hS' : Shape (adapt L) := shape_of hS hK
  have hm : inst.circuit.logN = L.logN := by rw [hinst, adapt_logN]
  have hN24 : 2 ^ L.logN ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) h24
  have hJ24 : L.ports.length ≤ 2 ^ 24 := by
    have := (shapeOk_spec hS).2.2.2.2.2.2.2.1
    rwa [pubJ_adapt] at this
  have hext : ∀ x < 2 ^ L.logN + L.ports.length, x < 2 ^ extBasis := fun x hx ↦ by
    have : 2 ^ 24 + 2 ^ 24 < 2 ^ extBasis := by unfold extBasis; norm_num
    omega
  -- The words on `V_m`.
  have hw : ∀ x < 2 ^ L.logN, (wPolyOf inst W).eval (omega x) = kE (valueAt L.logN W.toList x) := fun x hx ↦ by
    unfold wPolyOf
    rw [hm, eval_mlePoly_omega _ _ (hext x (by omega))]
  -- The setup's tags are the layout's `σ`.
  obtain ⟨hσlt, hσinj, hσhit⟩ := sigmaOk_spec hsig
  have hσ' : ∀ i < 2 ^ L.logN, sigmaOf inst i = L.sigma.getD i 0 := fun i hi ↦ (sigmaOf_eq hinst hS hsig hσ hi).1
  -- The copy is valid.
  have hV : CopyValid (2 ^ L.logN) (sigmaOf inst) L.ports.length (tauAll (adapt L)) := by
    refine ⟨fun i hi i' hi' he ↦ hσinj i hi i' hi' (by rw [← hσ' i hi, ← hσ' i' hi', he]), fun i hi ↦ ?_,
      fun j hj j' hj' he ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hσ' i hi]
      by_cases hlt : L.sigma.getD i 0 < 2 ^ L.logN
      · exact Or.inl hlt
      · have := hσlt i hi
        refine Or.inr ⟨L.sigma.getD i 0 - 2 ^ L.logN, by omega, ?_⟩
        rw [tauAll_adapt (by omega)]
        omega
    · rw [tauAll_adapt hj, tauAll_adapt hj'] at he; omega
    · rw [tauAll_adapt hj]; omega
    · obtain ⟨i, hi, e⟩ := hσhit j hj
      exact ⟨i, hi, by rw [hσ' i hi, e, tauAll_adapt hj]⟩
  rw [hinst] at hsat
  unfold SatAll at hsat
  rw [adapt_logN, pubJ_adapt] at hsat
  have hcl := fun γ ↦ (Pi2.Piop.balanced_iff _ _ _ hV).mp (hsat γ)
  -- The positions' words satisfy the compiled circuit.
  have hsat' : Lay.Satisfied L (valueAt L.logN W.toList) := by
    intro i hi hnp hs
    have hs' : sigmaOf inst i < 2 ^ L.logN := by rw [hσ' i hi]; exact hs
    have e := (hcl 0).1 i hi hs'
    rw [hw _ hs', pushesAt_eq hB hP' hS hK hS' hw 0 hi hnp, hσ' i hi] at e
    exact kE_injective e
  -- The ports.
  have hpub : ∀ γ : E, ∀ i < 2 ^ L.logN, ∀ j < L.ports.length, L.sigma.getD i 0 = 2 ^ L.logN + j →
      pushesAt (adapt L) (wPolyOf inst W) γ i = pubAll (adapt L) (statementWords P ++ hashes.flatMap hashLimbs) γ j :=
    fun γ i hi j hj he ↦ (hcl γ).2.2 i hi j hj (by rw [hσ' i hi, he, tauAll_adapt hj])
  have hport := fun J hJ γ ↦ port_eq hB hP' hS hPo hS' hw hpub (J := J) hJ γ
  rw [scalars_eq] at hport
  have hmg' : 1 ≤ (VerifierSpec.of (adapt L)).maxGamma := by rw [specOf_maxGamma]; exact hmg
  have hzero : ∀ J < L.ports.length, ∀ l < 3, ((L.ports.getD J default).source = .zero ∨
      (L.ports.getD J default).source = .pad) → portLimb L (valueAt L.logN W.toList) J l = 0 := by
    intro J hJ l hl hsrc
    obtain ⟨e0, e1, e2⟩ := zero_limbs (cell := fun x ↦ kE (portLimb L (valueAt L.logN W.toList) J x))
      (a := portLimb L (valueAt L.logN W.toList) J) hsrc _ L (fun _ ↦ rfl) (hport J hJ 0)
    interval_cases l
    exacts [e0, e1, e2]
  have hsc : ∀ l, at! ((scalarsK P hashes).map ofK).toArray l = kE ((scalarsK P hashes).getD l 0) :=
    at_map_ofK _
  -- The compiled circuit computes π1's graph.
  obtain ⟨claims, hrun, hports⟩ := hacc _ hsat' hzero
  -- The statement port spells the public input.
  obtain ⟨hJs, hsrcs⟩ := portsOk_named hPo (src := .statement) (by simp [namedSources])
  have hstmt := statement_limbs (cell := fun x ↦ kE (portLimb L (valueAt L.logN W.toList) (portOf L .statement) x))
    (a := portLimb L (valueAt L.logN W.toList) (portOf L .statement)) hmg' _ L (fun _ ↦ rfl) hsc
    (by have h := hport _ hJs; rw [hsrcs] at h; exact h)
  have hPb : statementBytes L (valueAt L.logN W.toList) = P :=
    statementBytes_eq L _ hP fun l hl ↦ by rw [hstmt l hl, scalarsK_statement P hashes hl]
  -- The stream at its cells.
  have hS2 : streamOf L F tr (valueAt L.logN W.toList) =
      pi1StreamOf (cellsOf F tr) (positionValues inst.circuit.logN W.toList) := by
    refine streamOf_eq hok hsat' hst fun q hq ↦ ?_
    unfold positionValues
    rw [hm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq, Option.map_some,
      Option.getD_some, ← valueAt_eq_positionValue]
  rw [hPb, hS2] at hrun
  have hclen : claims.length = 3 := by rw [run_length hrun, hcalls]
  refine ⟨claims, hrun, hclen, ?_⟩
  -- The claim hashes.
  refine List.ext_getElem (by rw [List.length_map, hclen, hlen]) fun i hi _ ↦ ?_
  have hi3 : i < 3 := by rw [hlen] at hi; exact hi
  obtain ⟨hJi, hsrci⟩ := portsOk_named hPo (src := .claimHash i) (by
    simp only [namedSources, List.mem_cons, Layout.Source.claimHash.injEq, List.not_mem_nil, or_false]
    omega)
  have hlimb := claimHash_limbs
    (cell := fun x ↦ kE (portLimb L (valueAt L.logN W.toList) (portOf L (.claimHash i)) x))
    (a := portLimb L (valueAt L.logN W.toList) (portOf L (.claimHash i))) hmg' _ L i (fun _ ↦ rfl) hsc
    (by have h := hport _ hJi; rw [hsrci] at h; exact h)
  have hhi : L.hashed.getD i 0 = i := by rw [hhashed]; interval_cases i <;> rfl
  rw [List.getElem_map]
  refine bytes_eq_of_limbs 5 (h40 _ (List.getElem_mem hi)) (by rw [claimHash_length]) fun l hl ↦ ?_
  rw [← scalarsK_hash P (by rw [hlen]; exact hi3) hl, ← hlimb l hl,
    hports i (by rw [hhashed]; simpa using hi3) l hl, hhi, List.getD_eq_getElem _ _ (by rw [hclen]; exact hi3),
    slice_eight]
  rfl

/-- **π2's circuit part, from the checks**: the compiled circuit's (`Pi2.Circuit.acceptsCheck`) and the layout's
(`layoutCheck`), on an instance whose circuit is `adapt` of the compiler's layout. -/
theorem circuit_sound {rows : Rows} {graph : Spec.Pi1.Graph} {iv : Bytes} {fold : Fold} {inst : Instance}
    (hinst : inst.circuit = adapt (compileLayout rows graph iv)) (hacc : acceptsCheck rows graph iv = true)
    (hlay : layoutCheck fold graph (compileLayout rows graph iv) (runFlow rows graph iv) (runTrace rows graph iv) = true)
    (hσ : ∀ i < 2 ^ inst.circuit.logN, (sigmaPolyOf inst).eval (omega i) = omega (inst.circuit.sigma.getD i 0))
    (W : WWords inst) (P : Bytes) (hashes : List Bytes) (hP : P.length = 32) (hlen : hashes.length = 3)
    (h40 : ∀ h ∈ hashes, h.length = 40)
    (hsat : SatAll inst.circuit (sigmaOf inst) (statementWords P ++ hashes.flatMap hashLimbs) (wPolyOf inst W)) :
    ∃ claims, graph.run iv P (pi1StreamOf (cellsOf (runFlow rows graph iv) (runTrace rows graph iv))
        (positionValues inst.circuit.logN W.toList)) = some claims ∧
      claims.length = 3 ∧ hashes = claims.map Spec.Frame.claimHash :=
  circuit_sound_of hinst (circuitCheck_flow (acceptsCheck_circuit hacc)) (pi2CircuitAccepts_of_check hacc) hlay hσ W P
    hashes hP hlen h40 hsat

end Pi2.Sound

/-- info: 'Pi2.Sound.sigmaOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Sound.sigmaOf_eq

/-- info: 'Pi2.Sound.circuit_sound_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Sound.circuit_sound_of

/-- info: 'Pi2.Sound.circuit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Sound.circuit_sound

end
