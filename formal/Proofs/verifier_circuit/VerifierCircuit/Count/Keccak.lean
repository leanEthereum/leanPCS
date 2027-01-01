module

public import VerifierCircuit.Count.Library
public import Spec.VerifierCircuit.Universal.Keccak
public import Spec.VerifierCircuit.Universal.RingSwitch
import VerifierCircuit.Proof.KeccakUGrouped

/-! # The sizes of the Keccak reduction and the ring switch -/

@[expose] public section

namespace VerifierCircuit.Count

open Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.Verifier (Window keccakInputWords keccakSegments keccakDepth)
open Proof

/-! ## The word windows -/

theorem weightsOf_costs (windows : Nat → List Window) (ws : List Val) (len : Nat) {k : Nat}
    (hw : ws.length ≤ k) (bounds : ∀ j ∈ List.range k, (windows j).length ≤ 2 ∧ ∀ w ∈ windows j, w.len ≤ 64) :
    Costs (weightsOf windows ws len) (k • ⟨512, 0, 0⟩) := by
  simp only [weightsOf, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  refine costs_le (costs_bind (costs_forIn_le (n := ⟨512, 0, 0⟩) _ _ (k := k) (by simpa using hw)
    fun ⟨_, j⟩ hj _ ↦ ?_) fun _ ↦ costs_pure _) (by sizes_le)
  have lt : j < ws.length := by simpa using List.snd_lt_of_mem_zipIdx hj
  obtain ⟨n, bits⟩ := bounds j (List.mem_range.mpr (Nat.lt_of_lt_of_le lt hw))
  refine costs_le (costs_bind (costs_forIn_le (n := ⟨256, 0, 0⟩) _ _ n fun w h _ ↦ ?_)
    fun _ ↦ costs_pure _) (by sizes_le)
  have := bits w h
  count_auto

theorem outputWeights_costs (ws : List Val) (hw : ws.length ≤ LeanVM.Protocol.Verifier.keccakOutputWords) :
    Costs (outputWeights ws) ⟨18432, 0, 0⟩ :=
  weightsOf_costs LeanVM.Protocol.Verifier.outputWordWindows ws _ hw (by decide)

private theorem inputWeights_costs (ws : List Val) (len : Nat) (hw : ws.length ≤ keccakInputWords) :
    Costs (weightsOf LeanVM.Protocol.Verifier.inputWordWindows ws len) ⟨13824, 0, 0⟩ :=
  weightsOf_costs _ ws len hw (by decide)

/-! ## Rows and local weights -/

private theorem shifts_costs (lanes scale : List Val) :
    costs (shifts lanes scale) ⟨200, 0, 0⟩ fun ts ↦ ts.length = 50 := by
  rw [shifts_grouped]
  refine costs_le (costs_bind (costs_mapM_le (List.range 5) (k := 5) (n := ⟨5, 0, 0⟩)
    (by simp) fun _ _ ↦ by count_auto) fun _ ↦ Counted.bind
    (costs_foldlM_index (List.range 25) (I := fun i (a : Array (Val × Nat)) ↦ a.size = 2 * i)
      (n := ⟨7, 0, 0⟩) (fun i a _ _ _ ha ↦ ?_) rfl) fun _ h ↦ Counted.pure (by simp [h])) (by sizes_le)
  unfold shiftStep
  exact costs_le (costs_bind (add_costs _ _) fun _ ↦ costs_bind (mul_costs _ _) fun _ ↦
    costs_bind (mul_costs _ _) fun _ ↦ Counted.pure (by simp [ha, Nat.mul_add])) (by sizes_le)

/-- A dense row uses at most one product per scale and bit. A transposed row uses fifty shifts. -/
def rowGates (w : Weights) (k : Nat) : Nat :=
  match w with
  | .dense _ => 256 * k
  | .transposed .. => 13000

private theorem rowMap_costs {f : Nat → Build Val} {k : Nat} (body : ∀ z, Costs (f z) ⟨k, 0, 0⟩) :
    costs ((List.range 64).mapM f) ⟨64 * k, 0, 0⟩ fun row ↦ row.length = 64 :=
  Counted.mono (costs_mapM (List.range 64) fun z _ ↦ body z) (by sizes_le) fun _ h ↦ by simpa using h.1

theorem row_costs (w : Weights) (scale : List Val) {k : Nat} (hk : scale.length ≤ k) :
    costs (w.row scale) ⟨rowGates w k, 0, 0⟩ fun row ↦ row.length = 64 := by
  cases w with
  | dense ws =>
    simp only [Weights.row, rowGates]
    exact costs_le (rowMap_costs (k := 4 * k) fun _ ↦ by count_auto) (by sizes_le)
  | transposed lanes p z =>
    simp only [Weights.row, rowGates]
    exact costs_le (Counted.bind (shifts_costs lanes scale) fun _ ht ↦
      rowMap_costs (k := 200) fun _ ↦ by count_auto) (by sizes_le)

private theorem correlation_costs (fs : List (Array Val)) (s : Nat) (hf : fs.length ≤ 6) :
    Costs (correlation fs s) ⟨97, 0, 0⟩ := by
  simp only [correlation, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  count_auto

/-- Each of the fifty shifts can miss the cache and require a correlation. -/
def pointGates (w : Weights) : Nat :=
  match w with
  | .dense _ => 8448
  | .transposed .. => 5370

theorem atPoint_costs (w : Weights) (pt laneEq zEq : List Val) (hl : laneEq.length ≤ 32) (hz : zEq.length ≤ 64) :
    Costs (w.atPoint pt laneEq zEq) ⟨pointGates w, 0, 0⟩ := by
  cases w with
  | dense ws =>
    simp only [Weights.atPoint, pointGates]
    exact costs_le (costs_bind (row_costs (.dense ws) laneEq hl) fun _ ↦ dot_costs zEq _ hz)
      (by simp only [rowGates]; sizes_le)
  | transposed lanes p z =>
    simp only [Weights.atPoint, pointGates]
    refine costs_le (Counted.bind (costs_mapM (n := ⟨20, 0, 0⟩) (Q := fun _ ↦ True)
      _ fun _ _ ↦ by count_auto) fun fs hf ↦ Counted.bind (shifts_costs lanes laneEq) fun ts ht ↦
      costs_bind (costs_forIn_le (n := ⟨101, 0, 0⟩) _ _ (Nat.le_of_eq ht) fun ⟨_, s⟩ _ _ ↦ ?_)
        fun _ ↦ costs_pure _) (by sizes_le)
    have := correlation_costs fs s (by rw [hf.1, List.length_zip, List.length_take]; omega)
    count_auto

private theorem mask_size_costs (o : OneHot) :
    costs o.mask ⟨o.high + 1, 0, 0⟩ fun m ↦ m.length ≤ o.high + 1 := by
  intro s x t hs run
  obtain ⟨le, ht, -⟩ := oneHot_mask_costs o hs run
  have len := (mask_length o).run run
  unfold OneHot.high
  exact ⟨by sizes_le, ht, by omega⟩

/-! ## A layer of the reduction -/

private theorem powers_length_costs (base : Val) (count : Nat) :
    costs (powers base count) (count • ⟨3, 0, 0⟩) fun xs ↦ xs.length = count := by
  simp only [powers, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  refine costs_le (Counted.bind (costs_forIn_index _ (n := ⟨3, 0, 0⟩)
    (I := fun i (b : Val × Array Val) ↦ b.2.size = i)
    (fun _ _ _ _ _ hb ↦ ?_) rfl) fun _ h ↦ Counted.pure (by simpa using h)) (by sizes_le)
  exact costs_le (costs_bind (mul_costs _ _) fun _ ↦ Counted.pure ⟨_, rfl, by simp [hb]⟩) (by sizes_le)

private theorem sumFilterMap_costs {α : Type} (xs : List α) (f : α → Option Val) {k : Nat}
    (hk : xs.length ≤ k) : Costs (sum (xs.filterMap f)) (k • ⟨1, 0, 0⟩) :=
  sum_costs _ ((List.length_filterMap_le ..).trans hk)

private theorem instanceWeights_costs (s : Val) :
    costs (instanceWeights s) ⟨456, 0, 0⟩ fun xs ↦ xs.length = 16 := by
  unfold instanceWeights
  refine Counted.mono (Counted.bind (powers_length_costs s LeanVM.Protocol.Verifier.embedBits) fun ps hp ↦
    costs_mapM (n := 24 • ⟨1, 0, 0⟩) (Q := fun _ ↦ True) _ fun _ _ ↦
      sumFilterMap_costs _ _ ?_) ?_ fun _ h ↦ h.1
  · rw [List.length_zipIdx, hp]; exact Nat.le_refl _
  · exact Sizes.le_refl _

private theorem projection_costs (mu prod : List Val) (hm : mu.length ≤ 16) (hp : prod.length = 47) :
    Costs (projectionCells mu prod) ⟨940, 0, 0⟩ := by
  unfold projectionCells projectedCoeffs
  refine costs_le (costs_foldlM_le (n := ⟨20, 0, 0⟩) _ _ (k := 47) (by simp [hp]) fun _ _ _ ↦ ?_) (by sizes_le)
  exact costs_le (costs_bind (sumFilterMap_costs _ _ (k := 16) (by rw [List.length_zip]; omega))
    fun _ ↦ costs_bind (mul_costs _ _) fun _ ↦ add_costs _ _) (by sizes_le)

private theorem iota_costs (step : Nat) (seg lane : List Val) (hl : lane.length = 64) :
    Costs (iotaCells step seg lane) ⟨136, 0, 0⟩ := by
  unfold iotaCells laneBits
  refine costs_le (costs_foldlM_le (n := ⟨68, 0, 0⟩) _ _ (k := 2)
    (by rw [List.length_zipIdx]; exact List.length_take_le ..) fun _ _ _ ↦ ?_) (by sizes_le)
  exact costs_le (costs_bind (sumFilterMap_costs _ _ (k := 64) (by rw [List.length_zipIdx, hl]))
    fun _ ↦ costs_bind (mul_costs _ _) fun _ ↦ add_costs _ _) (by sizes_le)

/-- The layer loop keeps at most sixteen instance weights and one segment coordinate. -/
def LayerShape (h : Nat) (c : Claim) : Prop := c.mu.length ≤ 16 ∧ c.point.length ≤ h - 4 + 1

private theorem segment_costs (h : Nat) (c : Claim) (hc : LayerShape h c) :
    Costs (eqKernel (c.point.drop (h - 4))) ⟨8, 0, 0⟩ :=
  costs_forget (eqKernel_costs _ (k := 1) (by rw [List.length_drop]; have := hc.2; omega))

private theorem layerHead_costs (h step : Nat) (c : Claim) (prod : List Val) (hc : LayerShape h c)
    (hp : prod.length = 47) : Costs (layerHead h step c prod) ⟨1104 + rowGates c.weights 25, 0, 0⟩ := by
  unfold layerHead
  exact costs_le (costs_bind (projection_costs c.mu prod hc.1 hp) fun _ ↦ costs_bind (segment_costs h c hc) fun _ ↦
    Counted.bind (row_costs c.weights laneZero (k := 25) (by simp [laneZero])) fun _ hl ↦
    costs_bind (iota_costs step _ _ hl) fun _ ↦ costs_bind (sum_costs _ hc.1) fun _ ↦
    costs_bind (mul_costs _ _) fun _ ↦ add_costs _ _) (by sizes_le)

private theorem localCells_costs (ws : Weights) (p ts : List Val) (k : Val) (hp : p.length = 11) :
    Costs (localCells ws p ts k) ⟨395 + pointGates ws, 0, 0⟩ := by
  unfold localCells
  refine costs_le (Counted.bind (eqKernel_costs (p.take 6) (List.length_take_le ..)) fun z hz ↦
    Counted.bind (eqKernel_costs (p.drop 6) (k := 5) (by simp [hp])) fun l hl ↦
    costs_bind (atPoint_costs ws p l z ?_ ?_) fun _ ↦
    (?_ : Costs _ ⟨11, 0, 0⟩)) (by sizes_le)
  · simp [hl, hp]
  · simp [hz, hp]
  · unfold chiCells; count_auto

private theorem combine_costs (r a b c : Val) : Costs (layerCombine r a b c) ⟨8, 0, 0⟩ := by
  unfold layerCombine
  count_auto

private theorem localLayer_costs (h : Nat) (ws : Weights) (mu pt lp : List Val) (k target : Val)
    (hm : mu.length = 16) (hp : pt.length ≤ h - 4 + 1) (hl : lp.length = 11) :
    costs (localLayerWalk ws mu pt lp k target) ⟨621 + pointGates ws, 4, 0⟩ (LayerShape h) := by
  unfold localLayerWalk layerOutput nextLanes
  exact costs_le (costs_bind (nextScalars_costs 3) fun _ ↦ costs_bind (lift_costs (localCells_costs ws lp _ k hl))
    fun _ ↦ costs_bind (lift_costs (assertEq_costs _ _)) fun _ ↦ costs_bind sample_costs fun _ ↦
    lift_costs (costs_bind (costs_mapM_le (List.range 25) (k := 25) (by simp) fun _ _ ↦ combine_costs _ _ _ _)
      fun _ ↦ costs_bind (combine_costs _ _ _ _) fun _ ↦ Counted.pure ⟨Nat.le_of_eq hm, hp⟩)) (by sizes_le)

private theorem activeRounds_costs (height : OneHot) (start tail : Nat) :
    costs (Universal.KeccakGkr.activeRounds height start tail) ⟨height.high + 1, 0, 0⟩
      fun sels ↦ sels.length ≤ height.high + 1 - start + tail := by
  unfold Universal.KeccakGkr.activeRounds
  exact costs_le (Counted.bind (mask_size_costs height) fun _ hm ↦
    Counted.pure (by simp only [List.length_append, List.length_drop, List.length_replicate]; omega)) (by sizes_le)

private theorem switchedThree_costs (claim : Val) (rounds : List (Val × Option Val)) {k : Nat}
    (hk : rounds.length ≤ k) :
    costs (Universal.switchedSumcheck claim 3 rounds) (k • ⟨138, 5, 0⟩) fun r ↦ r.1.length ≤ k :=
  Counted.mono (switchedSumcheck_costs claim 3 rounds) (Sizes.smul_le_smul_right _ hk)
    fun _ h ↦ Nat.le_trans (Nat.le_of_eq h) hk

private theorem switchedRoundLayer_costs (height : OneHot) (h : Nat) (c : Claim) (mu : List Val) (k start : Val)
    (hh : height.high = h) (hc : LayerShape h c) (hm : mu.length = 16) (h4 : 4 ≤ h) :
    costs (switchedRoundLayer height c mu k start)
      ⟨1260 + 139 * h + pointGates c.weights, 70 + 5 * h, 0⟩ (LayerShape h) := by
  unfold switchedRoundLayer
  refine costs_le (costs_bind (lift_costs (activeRounds_costs height 4 _)) fun _ ↦
    Counted.bind (switchedThree_costs start _ (k := h - 4 + 1) ?_) fun _ hp ↦
    Counted.bind (sumcheck_costs _ 4 _) fun _ hl ↦ localLayer_costs h _ _ _ _ _ _ hm hp ?_) ?_
  · rw [List.length_zip, List.length_map]
    exact Nat.le_trans (Nat.min_le_right ..) hc.2
  · rw [hl, List.length_replicate]; rfl
  · simp only [roundCost, LeanVM.Protocol.Verifier.keccakLocalBits]; sizes_le

theorem verifyLayer_costs (height : OneHot) (h step : Nat) (c : Claim) (hh : height.high = h)
    (hc : LayerShape h c) (h4 : 4 ≤ h) :
    costs (Universal.KeccakGkr.verifyLayer height h step c) ⟨22000 + 140 * h, 120 + 5 * h, 0⟩ (LayerShape h) := by
  rw [verifyLayerU_grouped]
  unfold groupedLayerU
  have point (v : Val) : Costs (layerPoint v) ⟨8, 0, 0⟩ := by unfold layerPoint; count_auto
  refine costs_le (Counted.bind (nextScalars_costs LeanVM.Protocol.Verifier.productBits) fun prod hp ↦
    costs_bind (lift_costs (layerHead_costs h step c prod hc hp)) fun _ ↦
    costs_bind (lift_costs (assertEq_costs _ _)) fun _ ↦ costs_bind sample_costs fun _ ↦
    costs_bind (lift_costs (point _)) fun s ↦ Counted.bind (lift_costs (instanceWeights_costs s)) fun mu hm ↦
    costs_bind (lift_costs (sum_costs mu (Nat.le_of_eq hm))) fun _ ↦
    costs_bind (lift_costs (polyEval_costs prod s (Nat.le_of_eq hp))) fun _ ↦
    switchedRoundLayer_costs height h c mu _ _ hh hc hm h4) ?_
  cases c.weights <;> simp only [rowGates, pointGates, LeanVM.Protocol.Verifier.productBits,
                                  LeanVM.Protocol.Verifier.embedBits] <;> sizes_le

/-! ## The opening of the slices -/

theorem slotRow_costs (h : Nat) (c : Claim) (first count : Nat) (slots : List Val) (hc : LayerShape h c)
    (hn : count ≤ 2) : Costs (slotRow h c first count slots) ⟨13208, 0, 0⟩ := by
  unfold slotRow
  refine costs_le (costs_bind (segment_costs h c hc) fun _ ↦
    Counted.bind (costs_mapM (List.range 25) (n := ⟨8, 0, 0⟩) (Q := fun _ ↦ True) fun _ _ ↦ by count_auto)
      fun scale hs ↦ costs_forget (row_costs c.weights scale (k := 25) (by simp [hs.1]))) ?_
  cases c.weights <;> simp only [rowGates] <;> sizes_le

private theorem sliceProducts_costs (u v g : Val) (a b words slices : List Val) :
    Costs (sliceProducts u v g a b words slices) ⟨1152, 0, 0⟩ := by
  unfold sliceProducts
  exact costs_le (Counted.bind (costs_mapM (List.range 64) (n := ⟨14, 0, 0⟩) (Q := fun _ ↦ True)
    fun _ _ ↦ by unfold sliceTerm; count_auto) fun ws hw ↦ dot_costs ws slices (Nat.le_of_eq hw.1)) (by sizes_le)

private theorem sliceTerminal_costs (h : Nat) (c first : Claim) (inst ins : List Val) (g : Val) (pt slices : List Val)
    (hc : LayerShape h c) (hf : LayerShape h first) (hi : inst.length = h) (hw : ins.length ≤ keccakInputWords)
    (hp : pt.length ≤ h + 7) : Costs (sliceTerminal h c first inst ins g pt slices) ⟨75000 + 10 * h, 0, 0⟩ := by
  simp only [sliceTerminal, List.splitAt_eq]
  have len : (pt.drop h).length ≤ 7 := by rw [List.length_drop]; omega
  refine costs_le (Counted.bind (eqKernel_costs _ len) fun slots hs ↦
    costs_bind (multilinearEval_costs c.mu _ hc.1 (List.length_take_le ..)) fun _ ↦
    costs_bind (eqEval_costs (c.point.take (h - 4)) _ (List.length_take_le ..)) fun _ ↦
    costs_bind (mul_costs _ _) fun _ ↦ costs_bind (eqEval_costs inst _ (Nat.le_of_eq hi)) fun _ ↦
    costs_bind (slotRow_costs h c 0 keccakSegments slots hc (by decide)) fun _ ↦
    costs_bind (slotRow_costs h first 1 (keccakSegments - 1) slots hf (by decide)) fun _ ↦
    costs_bind (inputWeights_costs ins _ hw) fun ws ↦
    costs_bind (n := ⟨32768, 0, 0⟩) (row_costs (.dense ws) slots (k := 128) ?_) fun _ ↦
      sliceProducts_costs _ _ _ _ _ _ _) (by sizes_le)
  rw [hs]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) len

private theorem slotWalk_costs (height : OneHot) (h : Nat) (c first : Claim) (inst ins : List Val) (committed iv : Val)
    (hc : LayerShape h c) (hf : LayerShape h first) (hi : inst.length = h) (hw : ins.length ≤ keccakInputWords)
    (hh : height.high = h) :
    costs (slotWalkU height h c first inst ins committed iv) ⟨77000 + 149 * h, 100 + 5 * h, 0⟩
      fun r ↦ height.high = h ∧ r.1.length ≤ h + 7 ∧ r.2.length = 64 := by
  unfold slotWalkU
  refine costs_le (costs_bind sample_costs fun _ ↦ costs_bind (lift_costs (combine_costs _ _ _ _)) fun _ ↦
    Counted.bind (lift_costs (activeRounds_costs height 0 LeanVM.Protocol.Verifier.qkeccakSlotBits)) fun sels hs ↦
    Counted.bind (switchedThree_costs _ _ (k := h + 7) ?_) fun _ hp ↦
    Counted.bind (nextScalars_costs 64) fun _ h64 ↦
    costs_bind (lift_costs (sliceTerminal_costs h c first inst ins _ _ _ hc hf hi hw hp)) fun _ ↦
    costs_bind (lift_costs (assertEq_costs _ _)) fun _ ↦ Counted.pure ⟨hh, hp, h64⟩) (by sizes_le)
  rw [List.length_map]
  change sels.length ≤ height.high + 1 - 0 + 6 at hs
  omega

private theorem firstCells_costs (inst out seg : List Val) (ov committed : Val) (h : Nat)
    (hi : inst.length = h) (hs : seg.length = 1) :
    costs (firstCells inst out seg ov committed) ⟨76, 0, 0⟩ (LayerShape h) := by
  unfold firstCells
  refine costs_le (costs_bind (eqKernel_costs seg (Nat.le_of_eq hs)) fun _ ↦
    costs_bind (mul_costs _ _) fun _ ↦ costs_bind (add_costs _ _) fun _ ↦
    Counted.bind (eqKernel_costs (inst.take 4) (List.length_take_le ..)) fun _ hm ↦
      Counted.pure ⟨?_, ?_⟩) (by sizes_le)
  · rw [hm]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (List.length_take_le ..)
  · simp [hi, hs]

/-- The Keccak reduction includes twelve layers and the final sumcheck over the step and slot coordinates. -/
def keccakCost (h : Nat) : Sizes := ⟨350000 + 1850 * h, 1650 + 65 * h, 0⟩

theorem verifyKeccak_costs (height : OneHot) (h : Nat) (inst out : List Val) (ov : Val) (inputs : List Val) (iv : Val) :
    costs (Universal.KeccakGkr.verifyKeccak height h inst out ov inputs iv) (keccakCost h)
      fun r ↦ height.high = h ∧ r.1.length ≤ h + 7 ∧ r.2.length = 64 := by
  rw [verifyKeccakU_grouped]
  unfold groupedKeccakU
  refine costs_le (Counted.bind (guard_walk _) fun _ ⟨hi, _, hw, h4, hh⟩ ↦
    Counted.bind (samples_costs LeanVM.Protocol.Verifier.keccakSegmentBits) fun seg hs ↦
    costs_bind nextScalar_costs fun committed ↦
    Counted.bind (lift_costs (firstCells_costs inst out seg ov committed h hi hs)) fun first hf ↦
    Counted.bind (costs_foldlM (List.range keccakDepth) (I := LayerShape h)
      (fun c hc step _ ↦ verifyLayer_costs height h step c hh hc h4) hf) fun c hc ↦
    slotWalk_costs height h c first inst inputs committed iv hc hf hi hw hh) ?_
  rw [show LeanVM.Protocol.Verifier.keccakSegmentBits = 1 by decide, show keccakDepth = 12 by rfl]
  unfold keccakCost
  sizes_le

/-! ## The ring switch -/

private theorem frobenius8_costs (v : Val) (p : Nat) : Costs (frobenius8 v p) ⟨24 * p, 0, 0⟩ := by
  unfold frobenius8
  count_auto

theorem ringCoefficients_costs (f g : List Val) (hf : f.length = 8) (hg : g.length = 8) :
    costs (ringCoefficients f g) ⟨1728, 0, 0⟩ fun cs ↦ cs.length = 64 := by
  unfold ringCoefficients
  refine costs_le (Counted.bind (costs_forIn_index f (n := ⟨216, 0, 0⟩)
    (I := fun i (b : List Val × List Val) ↦ b.1.length = i * 8 ∧ b.2.length = 8)
    (fun i x b _ _ hb ↦ ?_) ⟨rfl, hg⟩) fun _ h ↦ Counted.pure (by rw [h.1, hf])) (by sizes_le)
  exact costs_le (Counted.bind (costs_mapM_length _ hb.2 fun _ _ ↦ mul_costs x _) fun _ hm ↦
    Counted.bind (costs_mapM_length _ hb.2 fun _ _ ↦ frobenius8_costs _ 1) fun _ hn ↦
    Counted.pure ⟨_, rfl, by rw [List.length_append, hb.1, hm.1, Nat.add_mul], hn.1⟩) (by sizes_le)

private theorem ringTarget_costs (s f g : List Val) (hs : s.length = 64) (hf : f.length = 8) (hg : g.length = 8) :
    Costs (ringTarget s f g) ⟨7200, 0, 0⟩ := by
  unfold ringTarget
  refine costs_le (Counted.bind (costs_mapM_length _ hs (n := ⟨56, 0, 0⟩) (Q := fun _ ↦ True)
    fun _ _ ↦ by unfold ringPsi; count_auto) fun images hi ↦
    costs_bind (costs_forIn_le (n := ⟨452, 0, 0⟩) (k := 8) _ _ (by simp [hf]) fun ⟨_, p⟩ hp _ ↦ ?_)
      fun _ ↦ costs_pure _) (by sizes_le)
  have lt : p < 8 := by simpa [hf] using List.snd_lt_of_mem_zipIdx (List.mem_reverse.mp hp)
  exact costs_le (costs_bind (polyEval_costs images _ (Nat.le_of_eq hi.1)) fun _ ↦
    costs_bind (frobenius8_costs _ p) fun _ ↦ costs_bind (mul_costs _ _) fun _ ↦
    costs_bind (add_costs _ _) fun _ ↦ costs_pure _) (by sizes_le)

private theorem window_costs (x : List Val) (height : OneHot) (slots : Nat) (hs : slots ≤ 7) :
    Costs (Universal.window x height slots) ⟨39 * (height.high + 1), 0, 0⟩ := by
  unfold Universal.window
  have entries : height.entries.length ≤ height.high + 1 := by unfold OneHot.high; omega
  refine costs_le (Counted.bind (mask_size_costs height) fun m hm ↦
    costs_bind (costs_mapM_le (m.zip x) (k := height.high + 1) (by rw [List.length_zip]; omega)
      fun _ _ ↦ mul_costs _ _) fun _ ↦ costs_bind (costs_mapM_le (List.range slots) (k := 7) (by simpa using hs)
      fun _ _ ↦ oneHot_select_costs height _) fun _ ↦ costs_pure _) (by sizes_le)

private theorem ringWeight_costs (r point cs : List Val) (h : Nat) (hr : r.length ≤ h + 7) (hc : cs.length = 64) :
    Costs (ringWeight r point cs) ⟨64 * (8 * (h + 7) + 1), 0, 0⟩ := by
  unfold ringWeight
  refine costs_le (Counted.bind (guard_costs _) fun _ len ↦
    costs_bind (costs_forIn_le (n := ⟨8 * (h + 7) + 1, 0, 0⟩) _ _ (Nat.le_of_eq hc) fun _ _ _ ↦ ?_)
      fun _ ↦ costs_pure _) (by sizes_le)
  count_auto

/-- The weight reads a window of the stack point and evaluates all 64 coefficients. -/
def ringWeightCost (h : Nat) : Sizes := ⟨3700 + 552 * h, 0, 0⟩

theorem ringSwitch_costs (point s : List Val) (height : OneHot)
    (hp : point.length ≤ height.high + 7) (hs : s.length = 64) :
    costs (Universal.ringSwitch point s height) ⟨9200, 16, 0⟩ fun r ↦
      ∀ x, Costs (r.2 x) (ringWeightCost height.high) := by
  simp only [Universal.ringSwitch, List.splitAt_eq]
  refine costs_le (Counted.bind (samples_costs 16) fun ch hch ↦
    have hf : (ch.take 8).length = 8 := by simp [hch]
    have hg : (ch.drop 8).length = 8 := by simp [hch]
    Counted.bind (lift_costs (ringCoefficients_costs _ _ hf hg)) fun cs hc ↦
    costs_bind (lift_costs (ringTarget_costs _ _ _ hs hf hg)) fun _ ↦ Counted.pure fun x ↦ ?_) (by sizes_le)
  exact costs_le (costs_bind (window_costs x height _ (by omega)) fun _ ↦
    ringWeight_costs point _ cs _ hp hc) (by unfold ringWeightCost; sizes_le)

end VerifierCircuit.Count

end
