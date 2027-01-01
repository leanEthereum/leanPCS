module

public import Pi2.Complete.Witness.Honest

/-!
# π2's honest witness: its zero ports carry zeros

On a public input and stream that the recorded graph accepts, the honest witness's zero and padding ports carry zero
limbs (`zeroPorts_honest`, `Pi2.Circuit.ZeroPorts`): a zero check's port holds its node's value (`nodes_ok`, which needs
no zero port), zero since the graph accepts; a free element's port holds its limbs plus the packing of its free bits,
which the plan made the limbs' bits (`pack_bits`); a padding's limbs are zero values.
-/

@[expose] public section

namespace Pi2.Complete

open LeanVM.Parameters Spec Spec.Pi2 Spec.Pi2.Compile Spec.Pi1 Spec.Record Pi2.Circuit Lay LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Parameters Spec Spec.Pi2 Spec.Pi2.Compile Spec.Pi1 Pi2.Circuit Lay LeanPcs.Field

/-- **An accepted run's zero checks hold.** -/
theorem graph_zero_of_run {graph : Spec.Record.Graph} {iv P S : Bytes} {claims : List Bytes}
    (h : graph.run iv P S = some claims) :
    ∀ i ∈ graph.zero, ((valuesOf graph graph.nodes (graph.name ++ iv) P S)[i]!).toE = 0 := by
  unfold Spec.Record.Graph.run Spec.Record.Graph.runWith at h
  simp only [ne_eq, ite_not] at h
  split at h
  · rw [runWith_values graph (graph.name ++ iv) P S] at h
    simp only [Id.run_bind] at h
    split at h
    next hz =>
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hz
      exact hz.1
    · cases h
  · cases h

/-- An accepted run's stream has the graph's length. -/
theorem run_streamLen {graph : Spec.Record.Graph} {iv P S : Bytes} {claims : List Bytes}
    (h : graph.run iv P S = some claims) : S.length = graph.streamLen := by
  unfold Spec.Record.Graph.run Spec.Record.Graph.runWith at h
  simp only [ne_eq, ite_not] at h
  split at h
  · assumption
  · cases h

/-! ## A limb's bits packed back -/

theorem freeExp_inv {li j : Nat} (hli : li < 3) (hj : j < 64) :
    let q := 64 * (2 - li) + 8 * (7 - j / 8) + j % 8
    q < 192 ∧ 2 - q / 64 = li ∧ freeExp q = j := by
  unfold freeExp
  omega

/-- **A limb's 64 free bits, packed, are the limb.** -/
theorem pack_bits (y : K) {li : Nat} (hli : li < 3) :
    (((List.range 192).filter fun q ↦ 2 - q / 64 = li).map fun q ↦
      mono (freeExp q) * ofBool (y.lane.toNat.testBit (freeExp q))).sum = y := by
  refine K.eq_of_bits fun j hj ↦ ?_
  obtain ⟨hq, hql, hqe⟩ := freeExp_inv hli hj
  have := freePack_bit (fun q ↦ y.lane.toNat.testBit (freeExp q)) hq
  rw [hql, hqe] at this
  rw [this]
  show _ = y.lane.toBitVec.getLsbD j
  rw [← BitVec.testBit_toNat, UInt64.toNat_toBitVec]

/-! ## The free elements' checks, read -/

theorem givensFreeOk_spec {p : Plan} {F : Flow} {tr : Trace}
    (h : givensFreeOk p (rowsP p) (invRowP p) (endsP p) (givenMap p) F tr = true) :
    ∀ cr ∈ tr.claims, ∀ fe ∈ cr.free, fe.limbs.size = 3 ∧ fe.bits.size = 192 ∧
      (∀ l < 3, placedHere p (invRowP p) (endsP p) F (fe.limbs.getD l 0) = true ∨
        producedHere p (rowsP p) (invRowP p) (endsP p) (givenMap p) F (fe.limbs.getD l 0) = true) ∧
      ∀ q < 192, (givenMap p).get? (fe.bits.getD q 0) = some (.bit (fe.limbs.getD (2 - q / 64) 0) (freeExp q)) ∧
        placedHere p (invRowP p) (endsP p) F (fe.bits.getD q 0) = true := by
  unfold givensFreeOk at h
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_range, Bool.or_eq_true] at h
  intro cr hcr fe hfe
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h cr hcr fe hfe
  exact ⟨h1, h2, h3, h4⟩

/-- **A checked claim's free elements are checked** (`claimOk`'s `freeOk`). -/
theorem claimOk_free {c : Layout.Circuit} {F : Flow} {tr : Trace} {insts : Array InstIO} {stop : Nat → Bool}
    {graph : Spec.Record.Graph} {i : Nat} {cr : ClaimRec} (h : claimOk c F tr insts stop graph i cr = true) :
    ∀ fe ∈ cr.free, ∃ x, freeOk c F tr stop fe x = true := by
  unfold claimOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, h⟩ := h
  split at h
  · cases h
  next chunks _ =>
    generalize chunksBits tr chunks 0 = bf at h
    obtain ⟨bits, frees⟩ := bf
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, and_assoc] at h
    obtain ⟨-, hfl, -, hfr, -, -⟩ := h
    intro fe hfe
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hfe
    have hz : k < (cr.free.zip frees).length := by rw [List.length_zip, ← hfl, Nat.min_self]; exact hk
    have hm := List.getElem_mem hz
    rw [List.getElem_zip, hke] at hm
    have := hfr _ hm
    dsimp only at this
    exact ⟨_, this⟩

section Honest

variable {p : Plan} {P S : Bytes} {F : Flow} {tr : Trace} {graph : Spec.Record.Graph}

/-- A given bit's plan word: the bit of the earlier value it names. -/
theorem givenBit_word (hf : PlanFacts p F tr graph) {u v e : Nat} (hg : (givenMap p).get? u = some (.bit v e))
    (hu : u < p.state.producer.size) :
    (p.words P S).getD u 0 = ofBool (((p.words P S).getD v 0).lane.toNat.testBit e) := by
  have hwo := (wordsOk_spec hf.words).2.2 u hu
  unfold wordOk at hwo
  rw [hg] at hwo
  simp only [decide_eq_true_eq] at hwo
  rw [given_word hg hu]
  change K.ofBits (((pushFold (stepWord p P.toArray S.toArray) u).getD v 0).lane.toNat / 2 ^ e % 2) = _
  rw [words_prefix p P S hu.le hwo, ofBits_div_mod]

/-- A placed or produced value's flow word is its plan word. -/
theorem valHere_val (hf : PlanFacts p F tr graph) (hok : F.ok p.layout = true) {u : Nat}
    (h : placedHere p (invRowP p) (endsP p) F u = true ∨
      producedHere p (rowsP p) (invRowP p) (endsP p) (givenMap p) F u = true) :
    F.val p.layout (hwOf p P S) u = (p.words P S).getD u 0 :=
  h.elim (placed_val hf hok) (produced_val hf)

/-- **A free element's sum is zero** on the honest witness: its free bits pack back its limbs. -/
theorem free_sum_zero (hf : PlanFacts p F tr graph) (hok : F.ok p.layout = true) {stop : Nat → Bool}
    {cr : ClaimRec} (hcr : cr ∈ tr.claims) {fe : FreeElem} (hfe : fe ∈ cr.free) {x : Nat}
    (h : freeOk p.layout F tr stop fe x = true) {li : Nat} (hli : li < 3) :
    F.val p.layout (hwOf p P S) (fe.sum.getD li 0) = 0 := by
  have hsat := satisfied (P := P) (S := S) hf.rows hf.words hf.slots
  obtain ⟨-, -, hlimb, hbits⟩ := givensFreeOk_spec hf.free cr hcr fe hfe
  unfold freeOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.any_eq_true, and_assoc] at h
  obtain ⟨hL, -, -, -, -, -, -, -, hsum, -⟩ := h
  have e := linEq_eval (hsum li hli) (F.val p.layout (hwOf p P S))
  rw [linE_val hok hsat, LinForm.eval_add, LinForm.eval_atom, LinForm.eval_sum, List.map_map] at e
  rw [e, ← hL, valHere_val hf hok (hlimb li hli)]
  set y := (p.words P S).getD (fe.limbs.getD li 0) 0
  have hmap : (((List.range 192).filter fun q ↦ 2 - q / 64 = li).map
      (LinForm.eval (F.val p.layout (hwOf p P S)) ∘
        fun q ↦ (LinForm.atom (fe.bits.getD q 0)).scale (mono (freeExp q)))) =
      ((List.range 192).filter fun q ↦ 2 - q / 64 = li).map fun q ↦
        mono (freeExp q) * ofBool (y.lane.toNat.testBit (freeExp q)) := by
    apply List.map_congr_left
    intro q hq
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
    obtain ⟨hg, hpl⟩ := hbits q hq.1
    have hu : fe.bits.getD q 0 < p.state.producer.size := by
      unfold placedHere at hpl; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpl; exact hpl.1.1
    simp only [Function.comp_apply, LinForm.eval_scale, LinForm.eval_atom]
    rw [placed_val hf hok hpl, givenBit_word hf hg hu, hq.2]
  rw [hmap, pack_bits y hli]
  exact CharTwo.add_self_eq_zero y

/-- **A zero node's limbs at a port are zero**: a live element node (no hash node) whose value is zero, its limbs
placed at port `J` (`portLimbsOk`), puts zero limbs there (`NodeOk`'s `ElemOk`, `portLimbsOk_val`). -/
theorem zeroNode_limbs {L : Layout.Circuit} {w : Nat → K} (hok : F.ok L = true) (hsat : Satisfied L w)
    {X : Array Value} {x : Nat} (hnode : NodeOk (F.val L w) tr X x)
    (hnh : isHashNode (tr.nodes.getD x default) = false) (h0 : (X[x]!).toE = 0) {J : Nat}
    (hpl : portLimbsOk L F J (limbsOf tr x).toList = true) {l : Nat} (hl : l < 3) : portLimb L w J l = 0 := by
  unfold NodeOk at hnode
  rw [hnh] at hnode
  simp only [Bool.false_eq_true, ↓reduceIte] at hnode
  obtain ⟨hLs, hE⟩ := hnode
  rw [h0] at hE
  have hv := portLimbsOk_val hok hsat hpl l (by rw [Array.length_toList, hLs]; exact hl)
  rw [← arr_getD_toList] at hv
  rw [hv]
  have h0 := congrArg E.c0 hE
  have h1 := congrArg E.c1 hE
  have h2 := congrArg E.c2 hE
  interval_cases l
  exacts [h0, h1, h2]

/-- **A padding port's limbs are zero**: each sits at a row the flow reads as a zero value (`zeroVal`). -/
theorem padPort_limbs {L : Layout.Circuit} {w : Nat → K} (hok : F.ok L = true) (hsat : Satisfied L w) {J : Nat}
    (hk : ∀ x < 3, (portRow L J + x < 2 ^ L.logN ∧ ¬ F.cellAt (portRow L J + x) = noneV) ∧
      zeroVal L F (F.cellAt (portRow L J + x)) = true)
    {l : Nat} (hl : l < 3) : portLimb L w J l = 0 := by
  obtain ⟨⟨hlt, hne⟩, hzv⟩ := hk l hl
  unfold portLimb
  change w (portRow L J + l) = 0
  rw [F.val_holds L hok hsat (portRow L J + l) hlt hne]
  exact zeroVal_val hok hsat hzv

/-- **The honest witness's zero and padding ports carry zero limbs**, on a public input and stream the recorded
graph accepts, given the compiled circuit's check and the plan's. -/
theorem zeroPorts_honest {rows : Rows} {graph : Spec.Record.Graph} {iv : Bytes}
    (hacc : acceptsCheck rows graph iv = true)
    (hf : PlanFacts (planOf rows graph iv) (runFlow rows graph iv) (runTrace rows graph iv) graph)
    {P S : Bytes} {claims : List Bytes} (hP : P.length = 32) (hrun : graph.run iv P S = some claims) :
    ZeroPorts (compileLayout rows graph iv) (hwOf (planOf rows graph iv) P S) := by
  unfold acceptsCheck at hacc
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', and_assoc] at hacc
  obtain ⟨hcc, hty, -, -, htn, htm, hlen, -, -, hbits, hnodes, hstmt, -, -, hclaims⟩ := hacc
  have hok := circuitCheck_flow hcc
  set p := planOf rows graph iv
  set L := compileLayout rows graph iv
  set F := runFlow rows graph iv
  set tr := runTrace rows graph iv
  have hsat : Satisfied L (hwOf p P S) := satisfied hf.rows hf.words hf.slots
  have hI := runInsts_sound hcc hsat
  have hPeq : statementBytes L (hwOf p P S) = P := statementBytes_honest hf hok hbits hstmt hP
  have hSeq : streamOf L F tr (hwOf p P S) = S := streamOf_honest hf hok (by rw [run_streamLen hrun, ← hlen])
  have hPO := stmtPort_public hok hsat hbits hstmt
  rw [hPeq] at hPO
  have hnodes' : ∀ id < tr.nodes.size, tr.live.getD id false = true →
      nodeCheck L F tr (runInsts rows (deployedRun rows graph iv).2) (runStop (limbSet tr))
        (graph.name ++ iv) id = true :=
    fun id hid hl ↦ (hnodes id hid).resolve_left (by rw [hl]; decide)
  have hNode := nodes_ok hok hsat hI hbits hPO hnodes'
  rw [hSeq] at hNode
  have hexp := expand_sound (graph.name ++ iv) P S graph (Recording.ofGraph graph iv) rfl rfl hty
  rw [← htn, ← htm] at hexp
  have hz := graph_zero_of_run hrun
  intro J hJ l hl hsrc
  have hk := List.all_eq_true.mp hf.ports J (List.mem_range.mpr hJ)
  change (match (L.ports.getD J default).source with
    | .statement => _
    | .claimHash _ => _
    | .zero => _
    | .pad => _
    | _ => false) = true at hk
  rcases hsrc with hs | hs
  · -- a zero port: a zero node's limbs, or a claim's free sum
    rw [hs] at hk
    simp only [Bool.or_eq_true, List.any_eq_true] at hk
    rcases hk with ⟨id, hid, hk⟩ | ⟨cr, hcr, fe, hfe, hpl⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨hidn, hk⟩ := hk
      split at hk
      · cases hk
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hk
        obtain ⟨⟨⟨hnh, hlive⟩, hxs⟩, hpl⟩ := hk
        refine zeroNode_limbs hok hsat (hNode _ hxs hlive) hnh ?_ hpl hl
        rw [(hexp id hidn).2, hz id hid]
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcr
      have hco := hclaims (tr.claims[k], k) (List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hk]))
      obtain ⟨x, hfo⟩ := claimOk_free hco fe hfe
      have hs3 : fe.sum.size = 3 := by
        unfold freeOk at hfo
        simp only [Bool.and_eq_true, beq_iff_eq] at hfo
        exact hfo.1.1.1.2
      have hv := portLimbsOk_val hok hsat hpl l (by rw [Array.length_toList, hs3]; exact hl)
      rw [← arr_getD_toList] at hv
      rw [hv]
      exact free_sum_zero hf hok hcr hfe hfo hl
  · -- a padding port
    rw [hs] at hk
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hk
    exact padPort_limbs hok hsat hk hl

end Honest

end Pi2.Complete

end
