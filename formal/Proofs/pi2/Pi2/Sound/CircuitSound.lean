module

public import Pi2.Sound.S32
public import Pi2.Sound.Circuit.Public
public import Pi2.Sound.Circuit.Stream
import Pi2.Sound.Circuit.PortLimbs
import Pi2.Sound.Circuit.Pairs
public import Pi2.Sound.Circuit.Check
public import Pi2.Sound.Good
import PcsUse.Frame
public import Pi2.Circuit.Accepts

/-!
# π2's circuit part, from the evaluated checks

`circuit_sound`: on an instance whose circuit is `adapt` of the layout π2's compiler makes of the recorded graph,
given the compiled circuit's check (`Pi2.Circuit.acceptsCheck`) and the layout's (`layoutCheck`), and `σ`'s
polynomial taking the layout's tags on `V_m` (the setup's words, `Pi2.Sound.sigmaPolyOf_eval_omega`): π2's relation
with every public term (`SatAll`) at the public scalars of a 32-byte public input and three 40-byte claim hashes makes
the recorded graph accept that public input and the stream π2's witness holds at its cells, with three claims whose
hashes are those. The steps:

* the setup's tags are the layout's `σ`, a valid copy (`sigmaOk`, `copyValid_of_layout`), so the relation is the
  copy argument's clauses (`clauses_of_satAll`);
* the pulls equal the pushes, read in `K`, so the positions' words satisfy the compiled circuit (`Lay.Satisfied`,
  `satisfied_of_pulls`);
* the ports' fingerprints are the public values (`PortsPublic`): zero ports carry zeros, the statement port the public
  input, the claim hashes' ports the hashes;
* the compiled circuit computes the graph (`Pi2.Circuit.pi2CircuitAccepts_of_check`), on the stream the witness
  holds at its cells (`streamOf_eq`); its hashed claims' ports give the hashes.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Sound

open Polynomial Spec.Field Spec Spec.Pi2 Pi2.Circuit
open LeanPCS.Spec.Pi2.Compile (Trace)
open Pi2.Piop (pushesAt Shape omega cantorOK gammasOf CopyValid)

/-- A recorded graph's run returns one claim a call. -/
theorem run_length {graph : Spec.Record.Graph} {iv P S : Bytes} {claims : List Bytes}
    (h : graph.run iv P S = some claims) : claims.length = graph.calls.length := by
  unfold Spec.Record.Graph.run Spec.Record.Graph.runWith at h
  simp only [ne_eq, ite_not] at h
  split at h
  · rw [runWith_values graph (graph.name ++ iv) P S] at h
    simp only [Id.run_bind] at h
    split at h
    · have := Option.some.inj h
      rw [← this, List.length_map]
    · cases h
  · cases h

/-- The verifier's view keeps the circuit's highest power of `γ`. -/
theorem specOf_maxGamma (c : Circuit) : (VerifierSpec.of c).maxGamma = c.maxGamma := rfl

/-- A passing `acceptsCheck` implies `circuitCheck`. -/
theorem acceptsCheck_circuit {rows : Rows} {graph : Spec.Record.Graph} {iv : Bytes}
    (h : acceptsCheck rows graph iv = true) :
    circuitCheck rows graph iv = true := by
  unfold acceptsCheck at h
  simp only [Bool.and_eq_true, and_assoc] at h
  exact h.1

/-- **The layout's checks, field by field** (`layoutCheck_spec`). -/
structure LayoutChecked (fold : Fold) (graph : Spec.Record.Graph) (L : Layout.Circuit) (F : Flow) (tr : Trace) :
    Prop where
  logN : L.logN = foldLogN fold
  logWidth : L.logWidth = foldLogRow fold
  fold : (VerifierSpec.of (adapt L)).fold = fold
  reads : (adapt L).reads = [.hash, .hash, .hash]
  calls : L.calls = []
  hashed : L.hashed = [0, 1, 2]
  graphCalls : graph.calls.length = 3
  kappa : L.kappa.all (·.2 == 0) = true
  blocks : blocksOk L = true
  pairs : pairsOk L (adapt L) = true
  shape : shapeOk (adapt L) = true
  sigma : sigmaOk L = true
  ports : portsOk L = true
  stream : streamOk L F tr = true

/-- A passing `layoutCheck` gives its checks, named. -/
theorem layoutCheck_spec {fold : Fold} {graph : Spec.Record.Graph} {L : Layout.Circuit} {F : Flow} {tr : Trace}
    (h : layoutCheck fold graph L F tr = true) : LayoutChecked fold graph L F tr := by
  unfold layoutCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, and_assoc] at h
  obtain ⟨hlogN, hlogWidth, hfold, hreads, hcalls, hhashed, hgraphCalls, hkappa, hblocks, hpairs, hshape, hsigma,
    hports, hstream⟩ := h
  exact ⟨hlogN, hlogWidth, hfold, hreads, hcalls, hhashed, hgraphCalls, hkappa, hblocks, hpairs, hshape, hsigma,
    hports, hstream⟩

/-- **Positions and public tags are below `2 ^ extBasis`**: the layout has at most `2 ^ 24` of each. -/
theorem lt_extBasis {L : Layout.Circuit} (hS : shapeOk (adapt L) = true) {x : Nat}
    (hx : x < 2 ^ L.logN + L.ports.length) : x < 2 ^ extBasis := by
  have h24 := (shapeOk_spec hS).logN_le
  have hJ := (shapeOk_spec hS).pubJ_le
  rw [adapt_logN] at h24
  rw [pubJ_adapt] at hJ
  have hN24 : 2 ^ L.logN ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) h24
  have : 2 ^ 24 + 2 ^ 24 < 2 ^ extBasis := by unfold extBasis; norm_num
  omega

/-- **The setup's tags are the layout's `σ`**, below `N + J`, when `σ`'s polynomial takes the layout's tags on
`V_m`. -/
theorem sigmaOf_eq {L : Layout.Circuit} {inst : Instance} (hinst : inst.circuit = adapt L)
    (hS : shapeOk (adapt L) = true) (hsig : sigmaOk L = true)
    (hσ : ∀ i < 2 ^ inst.circuit.logN, (sigmaPolyOf inst).eval (omega i) = omega (inst.circuit.sigma.getD i 0))
    {i : Nat} (hi : i < 2 ^ L.logN) :
    sigmaOf inst i = L.sigma.getD i 0 ∧ L.sigma.getD i 0 < 2 ^ L.logN + L.ports.length ∧
      L.sigma.getD i 0 < 2 ^ extBasis := by
  have hlt := (sigmaOk_spec hsig).1 i hi
  have hext := lt_extBasis hS hlt
  have e := hσ i (by rw [hinst, adapt_logN]; exact hi)
  rw [hinst, adapt_sigma] at e
  obtain ⟨hlt', he⟩ := sigmaOf_spec inst ⟨_, hext, e⟩
  exact ⟨Pi2.Piop.omega_injOn cantorOK hlt' hext (he.symm.trans e), hlt, hext⟩

/-- **The setup's tags make a valid copy** with the layout's public tags (`CopyValid`), when they are the layout's
`σ` (`sigmaOf_eq`) and the layout's `σ` passes its check (`sigmaOk`). -/
theorem copyValid_of_layout {L : Layout.Circuit} {inst : Instance} (hinst : inst.circuit = adapt L)
    (hS : shapeOk (adapt L) = true) (hsig : sigmaOk L = true)
    (hσ : ∀ i < 2 ^ inst.circuit.logN, (sigmaPolyOf inst).eval (omega i) = omega (inst.circuit.sigma.getD i 0)) :
    CopyValid (2 ^ L.logN) (sigmaOf inst) L.ports.length (tauAll (adapt L)) := by
  obtain ⟨hσlt, hσinj, hσhit⟩ := sigmaOk_spec hsig
  have hσ' : ∀ i < 2 ^ L.logN, sigmaOf inst i = L.sigma.getD i 0 := fun i hi ↦ (sigmaOf_eq hinst hS hsig hσ hi).1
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

/-- **The copy's clauses on a layout** (`Pi2.Piop.balanced_iff`): under `SatAll`, at every `γ`, a position's word
pulled below `N` is its push, and the push to the public tag `N + j` is the public term `j`. -/
theorem clauses_of_satAll {L : Layout.Circuit} {inst : Instance} (hinst : inst.circuit = adapt L)
    (hS : shapeOk (adapt L) = true) (hsig : sigmaOk L = true)
    (hσ : ∀ i < 2 ^ inst.circuit.logN, (sigmaPolyOf inst).eval (omega i) = omega (inst.circuit.sigma.getD i 0))
    {scalars : List E} {wP : E[X]} (hsat : SatAll inst.circuit (sigmaOf inst) scalars wP) (γ : E) :
    (∀ i < 2 ^ L.logN, L.sigma.getD i 0 < 2 ^ L.logN →
        wP.eval (omega (L.sigma.getD i 0)) = pushesAt (adapt L) wP γ i) ∧
      ∀ i < 2 ^ L.logN, ∀ j < L.ports.length, L.sigma.getD i 0 = 2 ^ L.logN + j →
        pushesAt (adapt L) wP γ i = pubAll (adapt L) scalars γ j := by
  have hσ' : ∀ i < 2 ^ L.logN, sigmaOf inst i = L.sigma.getD i 0 := fun i hi ↦ (sigmaOf_eq hinst hS hsig hσ hi).1
  rw [hinst] at hsat
  unfold SatAll at hsat
  rw [adapt_logN, pubJ_adapt] at hsat
  have hcl := (Pi2.Piop.balanced_iff _ _ _ (copyValid_of_layout hinst hS hsig hσ)).mp (hsat γ)
  refine ⟨fun i hi hs ↦ ?_, fun i hi j hj he ↦ hcl.2.2 i hi j hj (by rw [hσ' i hi, he, tauAll_adapt hj])⟩
  have e := hcl.1 i hi (by rw [hσ' i hi]; exact hs)
  rwa [hσ' i hi] at e

/-- **The positions' words satisfy the compiled circuit** (`Lay.Satisfied`) when every word pulled below `N` is its
push (`pushesAt_eq`, read in `K`). -/
theorem satisfied_of_pulls {L : Layout.Circuit} (hB : blocksOk L = true) (hP : pairsOk L (adapt L) = true)
    (hS : shapeOk (adapt L) = true) (hK : L.kappa.all (·.2 == 0) = true) {wP : E[X]} {w : Nat → K}
    (hw : ∀ x < 2 ^ L.logN, wP.eval (omega x) = kE (w x))
    (hpull : ∀ i < 2 ^ L.logN, L.sigma.getD i 0 < 2 ^ L.logN →
      wP.eval (omega (L.sigma.getD i 0)) = pushesAt (adapt L) wP 0 i) :
    Lay.Satisfied L w := by
  intro i hi hnp hs
  have e : wP.eval (omega (Lay.sigmaAt L i)) = pushesAt (adapt L) wP 0 i := hpull i hi hs
  rw [hw _ hs, pushesAt_eq hB hP hS hK (shape_of hS hK) hw 0 hi hnp] at e
  exact kE_injective e

/-- **The ports' fingerprints are the public values** of the public input `P` and the claim hashes, at every `γ`. -/
def PortsPublic (L : Layout.Circuit) (w : Nat → K) (P : Bytes) (hashes : List Bytes) : Prop :=
  ∀ J < L.ports.length, ∀ γ : E,
    (portFormula (List.range (L.ports.getD J default).source.limbs)).eval (fun x ↦ kE (portLimb L w J x))
        (gammasOf (VerifierSpec.of (adapt L)) γ) =
      (L.portValue L.publicCounts.1 (L.ports.getD J default).source).eval
        (at! ((scalarsK P hashes).map ofK).toArray) (gammasOf (VerifierSpec.of (adapt L)) γ)

/-- **The pushes to the public tags make the ports' fingerprints the public values** (`port_eq`). -/
theorem portsPublic_of {L : Layout.Circuit} (hB : blocksOk L = true) (hP : pairsOk L (adapt L) = true)
    (hS : shapeOk (adapt L) = true) (hK : L.kappa.all (·.2 == 0) = true) (hPo : portsOk L = true) {wP : E[X]}
    {w : Nat → K} (hw : ∀ x < 2 ^ L.logN, wP.eval (omega x) = kE (w x)) {P : Bytes} {hashes : List Bytes}
    (hpub : ∀ γ : E, ∀ i < 2 ^ L.logN, ∀ j < L.ports.length, L.sigma.getD i 0 = 2 ^ L.logN + j →
      pushesAt (adapt L) wP γ i = pubAll (adapt L) (statementWords P ++ hashes.flatMap hashLimbs) γ j) :
    PortsPublic L w P hashes := fun J hJ γ ↦ by
  rw [← scalars_eq]
  exact port_eq hB hP hS hPo (shape_of hS hK) hw hpub hJ γ

namespace PortsPublic

variable {L : Layout.Circuit} {w : Nat → K} {P : Bytes} {hashes : List Bytes}

/-- **Zero and padding ports carry zeros.** -/
theorem zero (h : PortsPublic L w P hashes) : ∀ J < L.ports.length, ∀ l < 3,
    ((L.ports.getD J default).source = .zero ∨ (L.ports.getD J default).source = .pad) → portLimb L w J l = 0 := by
  intro J hJ l hl hsrc
  obtain ⟨e0, e1, e2⟩ := zero_limbs (cell := fun x ↦ kE (portLimb L w J x)) (a := portLimb L w J) hsrc _ L
    (fun _ ↦ rfl) (h J hJ 0)
  interval_cases l
  exacts [e0, e1, e2]

/-- **The statement port spells the public input.** -/
theorem statementBytes_eq (h : PortsPublic L w P hashes) (hP : P.length = 32) (hPo : portsOk L = true)
    (hmg : 1 ≤ (VerifierSpec.of (adapt L)).maxGamma) : statementBytes L w = P := by
  obtain ⟨hJs, hsrcs⟩ := portsOk_named hPo (src := .statement) (by simp [namedSources])
  have hstmt := statement_limbs (cell := fun x ↦ kE (portLimb L w (portOf L .statement) x))
    (a := portLimb L w (portOf L .statement)) hmg _ L (fun _ ↦ rfl) (at_map_ofK _)
    (by have h' := h _ hJs; rw [hsrcs] at h'; exact h')
  exact Pi2.Sound.statementBytes_eq L _ hP fun l hl ↦ by rw [hstmt l hl, scalarsK_statement P hashes hl]

/-- **The claim hashes' ports spell the claims' hashes**, when they carry the hashes of the graph's claims (`hports`,
what the compiled circuit gives) and the layout hashes claims `0, 1, 2`. -/
theorem hashes_eq (h : PortsPublic L w P hashes) (hlen : hashes.length = 3) (h40 : ∀ h ∈ hashes, h.length = 40)
    (hPo : portsOk L = true) (hmg : 1 ≤ (VerifierSpec.of (adapt L)).maxGamma) (hhashed : L.hashed = [0, 1, 2])
    {claims : List Bytes} (hclen : claims.length = 3)
    (hports : ∀ i < L.hashed.length, ∀ l < 5, portLimb L w (portOf L (.claimHash i)) l =
      K.ofBits (Spec.beNat (((Spec.Frame.claimHash (claims.getD (L.hashed.getD i 0) [])).drop (8 * l)).take 8))) :
    hashes = claims.map Spec.Frame.claimHash := by
  refine List.ext_getElem (by rw [List.length_map, hclen, hlen]) fun i hi _ ↦ ?_
  have hi3 : i < 3 := by rw [hlen] at hi; exact hi
  obtain ⟨hJi, hsrci⟩ := portsOk_named hPo (src := .claimHash i) (by
    simp only [namedSources, List.mem_cons, Layout.Source.claimHash.injEq, List.not_mem_nil, or_false]
    omega)
  have hlimb := claimHash_limbs (cell := fun x ↦ kE (portLimb L w (portOf L (.claimHash i)) x))
    (a := portLimb L w (portOf L (.claimHash i))) hmg _ L i (fun _ ↦ rfl) (at_map_ofK _)
    (by have h' := h _ hJi; rw [hsrci] at h'; exact h')
  have hhi : L.hashed.getD i 0 = i := by rw [hhashed]; interval_cases i <;> rfl
  rw [List.getElem_map]
  refine bytes_eq_of_limbs 5 (h40 _ (List.getElem_mem hi)) (by rw [PcsUse.length_claimHash]) fun l hl ↦ ?_
  rw [← scalarsK_hash P (by rw [hlen]; exact hi3) hl, ← hlimb l hl,
    hports i (by rw [hhashed]; simpa using hi3) l hl, hhi, List.getD_eq_getElem _ _ (by rw [hclen]; exact hi3),
    slice_eight]
  rfl

end PortsPublic

/-- **π2's circuit part, on a layout**: from what the compiled circuit's check gives (`hacc`, its end fact
`Pi2.Circuit.Pi2CircuitAccepts` on the layout `L`, its flow `F` and trace `tr`) and the layout's check. -/
theorem circuit_sound_of {L : Layout.Circuit} {F : Flow} {tr : Trace} {fold : Fold} {graph : Spec.Record.Graph}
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
    ∃ claims, graph.run iv P (innerStreamOf (cellsOf F tr) (positionValues inst.circuit.logN W.toList)) = some claims ∧
      claims.length = 3 ∧ hashes = claims.map Spec.Frame.claimHash := by
  have hl := layoutCheck_spec hlay
  have hhashed := hl.hashed
  have hcalls := hl.graphCalls
  have hK := hl.kappa
  have hB := hl.blocks
  have hP' := hl.pairs
  have hS := hl.shape
  have hsig := hl.sigma
  have hPo := hl.ports
  have hst := hl.stream
  have hmg : 1 ≤ (VerifierSpec.of (adapt L)).maxGamma := by
    rw [specOf_maxGamma]
    exact (shapeOk_spec hS).maxGamma_pos
  have hm : inst.circuit.logN = L.logN := by rw [hinst, adapt_logN]
  -- The words on `V_m`.
  have hw : ∀ x < 2 ^ L.logN, (wPolyOf inst W).eval (omega x) = kE (valueAt L.logN W.toList x) := fun x hx ↦ by
    unfold wPolyOf
    rw [hm, eval_mlePoly_omega _ _ (lt_extBasis hS (by omega))]
  -- The copy's clauses: the positions' words satisfy the compiled circuit, the ports carry the public values.
  have hcl := clauses_of_satAll hinst hS hsig hσ hsat
  have hsat' : Lay.Satisfied L (valueAt L.logN W.toList) := satisfied_of_pulls hB hP' hS hK hw (hcl 0).1
  have hport : PortsPublic L (valueAt L.logN W.toList) P hashes :=
    portsPublic_of hB hP' hS hK hPo hw fun γ ↦ (hcl γ).2
  -- The compiled circuit computes the graph, at the public input and on the stream the witness holds at its cells.
  obtain ⟨claims, hrun, hports⟩ := hacc _ hsat' hport.zero
  have hS2 : streamOf L F tr (valueAt L.logN W.toList) =
      innerStreamOf (cellsOf F tr) (positionValues inst.circuit.logN W.toList) := by
    refine streamOf_eq hok hsat' hst fun q hq ↦ ?_
    unfold positionValues
    rw [hm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq, Option.map_some,
      Option.getD_some, ← valueAt_eq_positionValue]
  rw [hport.statementBytes_eq hP hPo hmg, hS2] at hrun
  have hclen : claims.length = 3 := by rw [run_length hrun, hcalls]
  exact ⟨claims, hrun, hclen, hport.hashes_eq hlen h40 hPo hmg hhashed hclen hports⟩

/-- **π2's circuit part, from the checks**: the compiled circuit's (`Pi2.Circuit.acceptsCheck`) and the layout's
(`layoutCheck`), on an instance whose circuit is `adapt` of the compiler's layout. -/
theorem circuit_sound {rows : Rows} {graph : Spec.Record.Graph} {iv : Bytes} {fold : Fold} {inst : Instance}
    (hinst : inst.circuit = adapt (compileLayout rows graph iv)) (hacc : acceptsCheck rows graph iv = true)
    (hlay : layoutCheck fold graph (compileLayout rows graph iv) (runFlow rows graph iv)
        (runTrace rows graph iv) = true)
    (hσ : ∀ i < 2 ^ inst.circuit.logN, (sigmaPolyOf inst).eval (omega i) = omega (inst.circuit.sigma.getD i 0))
    (W : WWords inst) (P : Bytes) (hashes : List Bytes) (hP : P.length = 32) (hlen : hashes.length = 3)
    (h40 : ∀ h ∈ hashes, h.length = 40)
    (hsat : SatAll inst.circuit (sigmaOf inst) (statementWords P ++ hashes.flatMap hashLimbs) (wPolyOf inst W)) :
    ∃ claims, graph.run iv P (innerStreamOf (cellsOf (runFlow rows graph iv) (runTrace rows graph iv))
        (positionValues inst.circuit.logN W.toList)) = some claims ∧
      claims.length = 3 ∧ hashes = claims.map Spec.Frame.claimHash :=
  circuit_sound_of hinst (circuitCheck_flow (acceptsCheck_circuit hacc)) (pi2CircuitAccepts_of_check hacc) hlay hσ W P
    hashes hP hlen h40 hsat

end Pi2.Sound

end
