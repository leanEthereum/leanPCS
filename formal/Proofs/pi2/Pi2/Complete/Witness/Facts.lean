module

public import Pi2.Complete.Witness.Fp
import Pi2.Complete.Witness.Reads
import Pi2.Complete.Witness.Piop
import Pi2.Complete.Witness.Poly
import Pi2.Complete.Witness.Zero
public import Pi2.Complete.Witness.Honest
public import Pi2.Complete.Iface
import Pi2.Sound.CircuitSound
import Pi2.Circuit.Words
import Base.Evm.Words
import PcsUse.Frame

/-!
# π2's honest witness: its facts

Where the evaluated checks hold (the compiled circuit's, `acceptsCheck`, and the plan's, `planCheck`), whenever the
recorded graph accepts a 32-byte public input and a stream with claims `claims`, the plan's witness satisfies the
compiled circuit (`satisfied`) and carries zeros at its zero ports (`zeroPorts_honest`); so the compiled circuit's end
fact (`Pi2.Circuit.pi2CircuitAccepts_of_check`) puts the claims' hashes at their ports (`hashPorts`), the reads are
those hashes (`reads_honest`), and π2's relation holds (`satAll_honest`). The plan's witness is not zero
(`wPoly_ne_zero_of_facts`: a final position pulls a `one`, `oneOk`).
-/

open LeanPCS

@[expose] public section

namespace Pi2.Complete

open Finset Polynomial Spec.Field Spec Spec.Pi2 Spec.Pi2.Compile Pi2.Piop Pi2.Circuit Pi2.Sound
  LeanPcs.Common

/-! ## Bytes -/

theorem slice_flatMap (g : Nat → Bytes) (hg : ∀ l, (g l).length = 8) {n l : Nat} (hl : l < n) :
    slice ((List.range n).flatMap g) (8 * l) (8 * l + 8) = g l := by
  have hlen : ((List.range n).flatMap g).length = 8 * n := by
    rw [List.length_flatMap, List.map_congr_left fun l _ ↦ hg l]; simp [Nat.mul_comm]
  refine List.ext_getElem (by rw [slice_eight_length (by rw [hlen]; omega), hg]) fun j h1 h2 ↦ ?_
  have hj : j < 8 := by rw [hg] at h2; exact h2
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, slice_eight, getD_take_drop' _ hj]
  have := flatMap_getD_block g 8 hg 0 (List.range n) l j (by simpa using hl) hj
  rw [List.getElem_range] at this
  rw [this]

theorem beK_beBytes (x : K) : beK (Spec.beBytes 8 x.lane.toNat) = x := by
  unfold beK
  rw [Base.Evm.beNat_beBytes, Nat.mod_eq_of_lt (by have := x.lane.toNat_lt; simpa using this)]
  exact K.ext (by simp [K.ofBits, K.toBitVec])

/-! ## The checks, read -/

theorem acceptsCheck_parts {rows : Rows} {graph : Spec.Record.Graph} {iv : Bytes}
    (h : acceptsCheck rows graph iv = true) :
    bitsCheck (compileLayout rows graph iv) (runFlow rows graph iv) (runTrace rows graph iv) = true ∧
      stmtPortOk (compileLayout rows graph iv) (runFlow rows graph iv) (runTrace rows graph iv) = true ∧
      (runTrace rows graph iv).hashed.size = graph.streamLen := by
  unfold acceptsCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', and_assoc] at h
  obtain ⟨-, -, -, -, -, -, hlen, -, -, hbits, -, hstmt, -, -, -⟩ := h
  exact ⟨hbits, hstmt, hlen⟩

/-- A port's kind, as `portsKindOk` checks it. -/
theorem portsKindOk_spec {p : Plan} {F : Flow} {tr : Trace} {graph : Spec.Record.Graph}
    (h : portsKindOk p F tr graph = true) {J : Nat} (hJ : J < p.layout.ports.length) :
    ((p.layout.ports.getD J default).source = .statement ∧ portOf p.layout .statement = J) ∨
      (∃ i, (p.layout.ports.getD J default).source = .claimHash i ∧ i < p.layout.hashed.length ∧
        portOf p.layout (.claimHash i) = J) ∨
      (p.layout.ports.getD J default).source = .zero ∨ (p.layout.ports.getD J default).source = .pad := by
  have hk := List.all_eq_true.mp h J (List.mem_range.mpr hJ)
  change (match (p.layout.ports.getD J default).source with
    | .statement => _
    | .claimHash _ => _
    | .zero => _
    | .pad => _
    | _ => false) = true at hk
  generalize hs : (p.layout.ports.getD J default).source = src at hk
  cases src with
  | statement => exact Or.inl ⟨rfl, by simpa using hk⟩
  | claimHash i =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
    exact Or.inr (Or.inl ⟨i, rfl, hk⟩)
  | zero => exact Or.inr (Or.inr (Or.inl rfl))
  | pad => exact Or.inr (Or.inr (Or.inr rfl))
  | root _ => cases hk
  | element _ => cases hk

theorem planOf_layout (rows : Rows) (graph : Spec.Record.Graph) (iv : Bytes) :
    (planOf rows graph iv).layout = compileLayout rows graph iv := rfl

section At

variable {rows : Rows} {graph : Spec.Record.Graph} {iv : Bytes}

/-- **The claims' hashes at their ports**, on the honest witness of a public input and stream the graph accepts. -/
theorem hashPorts (hacc : acceptsCheck rows graph iv = true)
    (hf : PlanFacts (planOf rows graph iv) (runFlow rows graph iv) (runTrace rows graph iv) graph)
    {P S : Bytes} {claims : List Bytes} (hP : P.length = 32) (hrun : graph.run iv P S = some claims) :
    ∀ i < (compileLayout rows graph iv).hashed.length, ∀ l < 5,
      portLimb (compileLayout rows graph iv) (hwOf (planOf rows graph iv) P S)
          (portOf (compileLayout rows graph iv) (.claimHash i)) l =
        K.ofBits (beNat (((Spec.Frame.claimHash (claims.getD ((compileLayout rows graph iv).hashed.getD i 0) []))
          |>.drop (8 * l)).take 8)) := by
  obtain ⟨hb, hstmt, hlen⟩ := acceptsCheck_parts hacc
  have hok := circuitCheck_flow (acceptsCheck_circuit hacc)
  have hsat : Lay.Satisfied (compileLayout rows graph iv) (hwOf (planOf rows graph iv) P S) :=
    satisfied hf.rows hf.words hf.slots
  obtain ⟨claims', hrun', hports⟩ := pi2CircuitAccepts_of_check hacc _ hsat (zeroPorts_honest hacc hf hP hrun)
  have e1 : statementBytes (compileLayout rows graph iv) (hwOf (planOf rows graph iv) P S) = P :=
    statementBytes_honest hf hok hb hstmt hP
  have e2 : Pi2.Circuit.streamOf (compileLayout rows graph iv) (runFlow rows graph iv) (runTrace rows graph iv)
      (hwOf (planOf rows graph iv) P S) = S := streamOf_honest hf hok (by rw [run_streamLen hrun, ← hlen])
  rw [e1, e2] at hrun'
  rw [hrun] at hrun'
  cases hrun'
  exact hports

/-- The layout's facts the witness's proof reads (soundness's `layoutCheck`). -/
structure LayoutFacts (L : Layout.Circuit) (graph : Spec.Record.Graph) : Prop where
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

theorem layoutFacts_of {fold : Fold} {F : Flow} {tr : Trace} {L : Layout.Circuit}
    (h : layoutCheck fold graph L F tr = true) : LayoutFacts L graph := by
  have hl := layoutCheck_spec h
  exact ⟨hl.reads, hl.calls, hl.hashed, hl.graphCalls, hl.kappa, hl.blocks, hl.pairs, hl.shape, hl.sigma, hl.ports⟩

/-- **The honest reads are the claims' hashes.** -/
theorem reads_honest (hacc : acceptsCheck rows graph iv = true)
    (hf : PlanFacts (planOf rows graph iv) (runFlow rows graph iv) (runTrace rows graph iv) graph)
    (hl : LayoutFacts (compileLayout rows graph iv) graph)
    {P S : Bytes} {claims : List Bytes} (hP : P.length = 32) (hrun : graph.run iv P S = some claims) :
    (planOf rows graph iv).reads ((planOf rows graph iv).witness ((planOf rows graph iv).words P S)) =
      (claims.map Spec.Frame.claimHash).flatten := by
  set p := planOf rows graph iv
  have hp := hashPorts hacc hf hP hrun
  have h3 : claims.length = 3 := by rw [run_length hrun, hl.graphCalls]
  have hpc : p.layout.publicCounts = (0, 0) := publicCounts_zero hl.calls fun J hJ i ↦ by
    rcases portsKindOk_spec hf.ports hJ with ⟨h, -⟩ | ⟨i', h, -⟩ | h | h <;> rw [h] <;> simp
  have hblock : ∀ i < 3, (p.portLimbs (p.witness (p.words P S)) (.claimHash i)).flatMap
      (fun k ↦ Spec.beBytes 8 k.lane.toNat) = Spec.Frame.claimHash (claims.getD i []) := by
    intro i hi
    obtain ⟨hJ, hs⟩ := portsOk_named hl.ports (src := .claimHash i) (by
      simp only [namedSources, List.mem_cons, Layout.Source.claimHash.injEq, List.not_mem_nil, or_false]; omega)
    rw [portLimbs_eq p _ hJ hs, List.flatMap_map]
    conv_rhs => rw [← chunks_flatMap 5 (Spec.Frame.claimHash (claims.getD i [])) (by rw [PcsUse.length_claimHash])]
    refine List.flatMap_congr fun l hlm ↦ ?_
    have hl5 : l < 5 := List.mem_range.mp hlm
    have e := hp i (by rw [hl.hashed]; simpa using hi) l hl5
    rw [hl.hashed, show [0, 1, 2].getD i 0 = i by interval_cases i <;> rfl] at e
    change Spec.beBytes 8 (portLimb (compileLayout rows graph iv) (hwOf p P S)
      (portOf (compileLayout rows graph iv) (.claimHash i)) l).lane.toNat = _
    rw [e, be_limb (by rw [List.length_take, List.length_drop, PcsUse.length_claimHash]; omega), take_drop_eight]
  unfold Plan.reads
  dsimp only
  rw [hpc]
  simp only [List.range_zero, List.flatMap_nil, List.append_nil]
  rw [show p.layout.hashed.length = 3 by rw [show p.layout = compileLayout rows graph iv from rfl, hl.hashed]; rfl]
  rw [List.range_succ, List.range_succ, List.range_succ, List.range_zero]
  simp only [List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hblock 0 (by decide), hblock 1 (by decide), hblock 2 (by decide)]
  match claims, h3 with
  | [c0, c1, c2], _ => simp

/-- **π2's relation with every public term on the honest witness**, the scalars the public input's words and the
claims' hashes' limbs. -/
theorem satAll_honest (hacc : acceptsCheck rows graph iv = true)
    (hf : PlanFacts (planOf rows graph iv) (runFlow rows graph iv) (runTrace rows graph iv) graph)
    (hl : LayoutFacts (compileLayout rows graph iv) graph)
    {P S : Bytes} {claims : List Bytes} (hP : P.length = 32) (hrun : graph.run iv P S = some claims) :
    SatAll (adapt (compileLayout rows graph iv)) (fun i ↦ (compileLayout rows graph iv).sigma.getD i 0)
      (statementWords P ++ (claims.map Spec.Frame.claimHash).flatMap hashLimbs)
      (Pi2.Complete.wPoly (compileLayout rows graph iv).logN
        ((planOf rows graph iv).witness ((planOf rows graph iv).words P S))) := by
  obtain ⟨hb, hstmt, -⟩ := acceptsCheck_parts hacc
  have hok := circuitCheck_flow (acceptsCheck_circuit hacc)
  have h24 : (compileLayout rows graph iv).logN ≤ 24 := (shapeOk_spec hl.shape).logN_le
  have hsat : Lay.Satisfied (planOf rows graph iv).layout (hwOf (planOf rows graph iv) P S) :=
    satisfied hf.rows hf.words hf.slots
  have hzp : ZeroPorts (compileLayout rows graph iv) (hwOf (planOf rows graph iv) P S) :=
    zeroPorts_honest hacc hf hP hrun
  have hhp := hashPorts hacc hf hP hrun
  have h3 : claims.length = 3 := by rw [run_length hrun, hl.graphCalls]
  have hPeq : statementBytes (planOf rows graph iv).layout (hwOf (planOf rows graph iv) P S) = P :=
    statementBytes_honest hf hok hb hstmt hP
  rw [planOf_layout] at hsat hPeq
  have hsc : ∀ k, at! (statementWords P ++ (claims.map Spec.Frame.claimHash).flatMap hashLimbs).toArray k =
      kE ((scalarsK P (claims.map Spec.Frame.claimHash)).getD k 0) := fun k ↦ by rw [scalars_eq, at_map_ofK]
  refine satAll_of (w := hwOf (planOf rows graph iv) P S) hl.blocks hl.pairs hl.shape hl.kappa hl.sigma hl.ports
    (fun x hx ↦ wPoly_eval_omega (by unfold extBasis; omega) _ hx) hsat
    (fun i hi ⟨limbs, hf'⟩ ↦ slotOk_port (slotsOk_spec hf.slots hi) hf')
    (fun k hk hno ↦ unreached_zero hf.rows hf.reach hk hno) fun J hJ γ ↦ ?_
  have hJ0 : J < (planOf rows graph iv).layout.ports.length := hJ
  rcases portsKindOk_spec hf.ports hJ0 with ⟨hs, hJ'⟩ | ⟨i, hs, hi, hJ'⟩ | hs | hs
  · rw [planOf_layout] at hs hJ'
    refine fp_statement _ _ hs fun l hl4 ↦ ?_
    have hsl : slice P (8 * l) (8 * l + 8) = Spec.beBytes 8
        (portLimb (compileLayout rows graph iv) (hwOf (planOf rows graph iv) P S) J l).lane.toNat := by
      conv_lhs => rw [← hPeq]
      unfold statementBytes
      rw [slice_flatMap _ (fun _ ↦ beBytes8_length _) hl4, hJ']
    rw [hsc, scalarsK_statement _ _ hl4, hsl, beK_beBytes]
  · rw [planOf_layout] at hs hJ' hi
    refine fp_claimHash _ _ hs fun l hl5 ↦ ?_
    have hi3 : i < 3 := by rw [hl.hashed] at hi; simpa using hi
    rw [hsc, scalarsK_hash P (by rw [List.length_map, h3]; exact hi3) hl5]
    have e := hhp i hi l hl5
    rw [hl.hashed, show [0, 1, 2].getD i 0 = i by interval_cases i <;> rfl, hJ'] at e
    rw [e, List.getElem_map, List.getD_eq_getElem _ _ (by rw [h3]; exact hi3), take_drop_eight]
    rfl
  · rw [planOf_layout] at hs
    exact fp_zero _ _ (Or.inl hs) fun l hl3 ↦ hzp J hJ l hl3 (Or.inl hs)
  · rw [planOf_layout] at hs
    exact fp_zero _ _ (Or.inr hs) fun l hl3 ↦ hzp J hJ l hl3 (Or.inr hs)

end At

/-! ## `W` is not zero -/

/-- **The plan's witness is not zero**: a final position pulls a `one` (`oneOk`), whose word is `1`. -/
theorem wPoly_ne_zero_of_facts {p : Plan} {F : Flow} {tr : Trace} {graph : Spec.Record.Graph}
    (hf : PlanFacts p F tr graph) (h36 : p.layout.logN ≤ extBasis) (Pb Sb : Bytes) :
    wPoly p.layout.logN (p.witness (p.words Pb Sb)) ≠ 0 := by
  obtain ⟨k, hk, hone⟩ : ∃ k, k < 2 ^ p.layout.logN ∧ oneAt p (invRowP p) (endsP p) (givenMap p) k = true := by
    have h := hf.one
    unfold oneOk at h
    by_contra hall
    have hall' : allFrom (fun k ↦ !oneAt p (invRowP p) (endsP p) (givenMap p) k) 0 (2 ^ p.layout.logN) = true :=
      (allFrom_iff _ _ _).mpr fun k _ hk ↦ by
        cases h1 : oneAt p (invRowP p) (endsP p) (givenMap p) k
        · rfl
        · exact absurd ⟨k, hk, h1⟩ hall
    rw [hall'] at h
    exact absurd h (by decide)
  unfold oneAt at hone
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at hone
  obtain ⟨⟨⟨hv, hvs⟩, hg⟩, hfo⟩ := hone
  generalize hfa : p.state.formulaAt (p.state.producer.getD (pullF p.state (endsP p) (invRowP p) k) noneV) = fa
    at hfo
  cases fa with
  | forward => cases hfo
  | port l => cases hfo
  | expr Pl =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hfo
    obtain ⟨hreads, hconst⟩ := hfo
    have hw1 : (p.witness (p.words Pb Sb)).getD k 0 = 1 := by
      have e := hwOf_some (P := Pb) (S := Sb) hf.rows hk (v := pullP p k) rfl hv
      unfold hwOf at e
      rw [e, words_getD p Pb Sb hvs, stepWord_expr hg hfa, kappaMap_empty (wordsOk_spec hf.words).1, add_zero,
        poly_eval_zero Pl (fun r hr ↦ by simp [hreads] at hr)]
      exact hconst
    intro h0
    have e := wPoly_eval_omega h36 (p.witness (p.words Pb Sb)) hk
    rw [h0, Polynomial.eval_zero, hw1] at e
    exact zero_ne_one (e.trans (map_one ofKHom))

end Pi2.Complete

end
