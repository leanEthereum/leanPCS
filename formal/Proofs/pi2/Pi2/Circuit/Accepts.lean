module

public import Pi2.Circuit.ClaimHash
import PcsUse.Frame

/-!
# π2's compiled circuit computes π1's recorded graph

`acceptsCheck rows graph iv`, a part of `Pi2.Sound.setupCheck` (evaluated by `lake exe pi2-witness-check`), gathers
the checks the end fact takes: the circuit's (`circuitCheck`: the flow and the Keccak-f instances), the trace's (it
replays the expansion, every live node, the free bits, the ports, the hashed claims) and π1's graph's (`typedOk`, no
nonzero check, the stream's length).
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi2 Spec.Pi2.Compile Lay

/-- The compiler's trace of the deployed run. -/
def runTrace (rows : Rows) (graph : Spec.Pi1.Graph) (iv : Spec.Bytes) : Trace :=
  let pi1 := Pi1Record.ofGraph graph iv
  ((compileSteps pi1 (hashedOf rows.logWidth pi1)).run (emptySt rows.logWidth)).1

/-- The trace's limbs as the stop set of the nodes' linear forms. -/
def runStop (tr : Trace) : Nat → Bool := let S := limbSet tr; fun u ↦ S.contains u

theorem claimOk_hash {c : Layout.Circuit} {F : Flow} {tr : Trace} {insts : Array InstIO} {stop : Nat → Bool}
    {graph : Spec.Pi1.Graph} {i : Nat} {cr : ClaimRec} (h : claimOk c F tr insts stop graph i cr = true) :
    hashOk c F insts i cr = true ∧ 4 ≤ (graph.calls.getD cr.call []).length := by
  unfold claimOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h4, _⟩, h⟩ := h
  refine ⟨?_, h4⟩
  split at h
  · cases h
  · simp only [Bool.and_eq_true] at h
    exact h.2

/-- π1's claims name nodes of its graph. -/
def callsOk (graph : Spec.Pi1.Graph) : Bool :=
  graph.calls.all (·.all fun w ↦ match w with
    | .node id => decide (id < graph.nodes.size)
    | _ => true)

/-- **The evaluated check of π2's compiled circuit against π1's recorded graph.** -/
def acceptsCheck (rows : Rows) (graph : Spec.Pi1.Graph) (iv : Spec.Bytes) : Bool :=
  let pi1 := Pi1Record.ofGraph graph iv
  let c := (deployedRun rows graph iv).1
  let s := (deployedRun rows graph iv).2
  let F := flowOf c s
  let tr := runTrace rows graph iv
  let insts := runInsts rows s
  let stop := runStop tr
  circuitCheck rows graph iv && typedOk graph && callsOk graph && graph.nonzero.isEmpty &&
    tr.nodes == (expand pi1).1 && tr.map == (expand pi1).2 && tr.hashed.size == graph.streamLen &&
    tr.map.size == graph.nodes.size && tr.live.size == tr.nodes.size &&
    bitsCheck c F tr &&
    (List.range tr.nodes.size).all (fun id ↦ !(tr.live.getD id false) || nodeCheck c F tr insts stop iv id) &&
    stmtPortOk c F tr && zeroPortsOk c F tr graph &&
    c.hashed == tr.claims.map (·.call) &&
    tr.claims.zipIdx.all fun (cr, i) ↦ claimOk c F tr insts stop graph i cr

/-- **π1's graph run accepts** on a stream of its length whose zero checks hold. -/
theorem graph_run_eq (graph : Spec.Pi1.Graph) (iv P S : Spec.Bytes) (hlen : S.length = graph.streamLen)
    (hnz : graph.nonzero = []) (hz : ∀ i ∈ graph.zero, ((valuesOf graph graph.nodes iv P S)[i]!).toE = 0) :
    graph.run iv P S = some (graph.calls.map fun words ↦
      Spec.Pi1.claimOfWords (words.map (Spec.Pi1.Word.bytes S (valuesOf graph graph.nodes iv P S)))) := by
  unfold Spec.Pi1.Graph.run Spec.Pi1.Graph.runWith
  simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [runWith_values graph iv P S]
  have hzall : (graph.zero.all fun i ↦ (valuesOf graph graph.nodes iv P S)[i]!.toE == 0) = true := by
    rw [List.all_eq_true]; intro i hi; rw [hz i hi]; rfl
  simp only [hnz, List.all_nil]
  change (if ((graph.zero.all fun i ↦ (valuesOf graph graph.nodes iv P S)[i]!.toE == 0) && true) = true then
      (pure (some _) : Id _) else pure none).run = _
  rw [Bool.and_true, hzall, ite_eq_left rfl]
  rfl

variable {rows : Rows} {graph : Spec.Pi1.Graph} {iv : Spec.Bytes}

/-- **A hashed claim's port carries its claim's hash** `h40("leanPCS-claim", ·)`, the claim read on π1's values `V`:
given its claim check, the nodes holding their values `X` and the expansion's images holding `V`. -/
theorem claimPort_ok {c : Layout.Circuit} {F : Flow} {w : Nat → K} {tr : Trace} {insts : Array InstIO}
    {stop : Nat → Bool} (hok : F.ok c = true) (hw : Satisfied c w) (hI : ∀ I ∈ insts, I.Sound c w)
    (hbits : bitsCheck c F tr = true) (hcalls : callsOk graph = true) (hhashed : c.hashed = tr.claims.map (·.call))
    (hclaims : ∀ x ∈ tr.claims.zipIdx, claimOk c F tr insts stop graph x.2 x.1 = true) (hzp : ZeroPorts c w)
    {P S : Spec.Bytes} {X V : Array Spec.Pi1.Value} (hS : streamOf c F tr w = S)
    (hXc : ∀ x < tr.nodes.size, operandsOf (tr.nodes.getD x default) = [] →
      X[x]! = Id.run ((tr.nodes.getD x default).evalWith Spec.keccakPerm default iv P S X))
    (hNode : ∀ id < tr.nodes.size, tr.live.getD id false = true → NodeOk (F.val c w) tr X id)
    (hexp : ∀ i < graph.nodes.size, tr.map.getD i 0 < tr.nodes.size ∧ X[tr.map.getD i 0]! = V[i]!)
    {i : Nat} (hi : i < c.hashed.length) {l : Nat} (hl : l < 5) :
    portLimb c w (portOf c (.claimHash i)) l = K.ofBits (Spec.beNat (((Spec.Frame.claimHash
      ((graph.calls.map fun words ↦ Spec.Pi1.claimOfWords (words.map (Spec.Pi1.Word.bytes S V))).getD
        (c.hashed.getD i 0) [])).drop (8 * l)).take 8)) := by
  rw [hhashed, List.length_map] at hi
  have hcl := hclaims (tr.claims[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi]))
  dsimp only at hcl
  have hci : c.hashed.getD i 0 = tr.claims[i].call := by
    rw [hhashed, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  generalize tr.claims[i] = cr at hcl hci
  obtain ⟨hhash, h4⟩ := claimOk_hash hcl
  have hcin : cr.call < graph.calls.length := by
    by_contra hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h4
    simp at h4
  have hXV : ∀ id, Spec.Pi1.Word.node id ∈ graph.calls.getD cr.call [] → X[tr.map.getD id 0]! = V[id]! := by
    intro id hid
    have hlt : id < graph.nodes.size := by
      unfold callsOk at hcalls
      have hmem : graph.calls.getD cr.call [] ∈ graph.calls := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcin, Option.getD_some]; exact List.getElem_mem _
      have := (List.all_eq_true.mp hcalls) _ hmem
      have := (List.all_eq_true.mp this) _ hid
      simpa using this
    exact (hexp id hlt).2
  have hm := claim_msg hok hw hbits hcl hzp (iv := iv) (P := P) (by rw [hS]; exact hXc) hNode hXV
  rw [hS] at hm
  have hb := hash_bits hok hw hI hhash hm.1 hm.2
  rw [claimPort_limbs hok hw hhash (by simp [k320_eq, PcsUse.length_keccak256]) hb l hl, hci,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hcin, Option.map_some, Option.getD_some]
  have hcw : graph.calls[cr.call] = graph.calls.getD cr.call [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcin, Option.getD_some]
  rw [hcw]
  rfl



/-- **π2's compiled circuit computes π1's recorded graph** (`Pi2CircuitAccepts`), given the evaluated check: on every
witness satisfying the circuit whose zero and padding ports carry zeros, π1's graph run on the public input the
statement port spells and the stream the witness holds accepts, and each hashed claim's port carries
`h40("leanPCS-claim", ·)` of its claim. -/
theorem pi2CircuitAccepts_of_check (h : acceptsCheck rows graph iv = true) :
    Pi2CircuitAccepts rows graph iv
      (streamOf (compileLayout rows graph iv) (runFlow rows graph iv) (runTrace rows graph iv)) := by
  unfold acceptsCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcc, hty⟩, hcalls⟩, hnz⟩, htn⟩, htm⟩, hlen⟩, hmsz⟩, hlsz⟩, hbits⟩, hnodes⟩, hstmt⟩,
    hzero⟩, hhashed⟩, hclaims⟩ := h
  have hok := circuitCheck_flow hcc
  unfold Pi2CircuitAccepts
  dsimp only
  intro w hw hzp
  have hI := runInsts_sound hcc hw
  change Satisfied (deployedRun rows graph iv).1 w at hw
  change ∀ I ∈ runInsts rows (deployedRun rows graph iv).2, I.Sound (deployedRun rows graph iv).1 w at hI
  change (flowOf (deployedRun rows graph iv).1 (deployedRun rows graph iv).2).ok (deployedRun rows graph iv).1 = true
    at hok
  change ∃ claims, graph.run iv (statementBytes (deployedRun rows graph iv).1 w)
    (streamOf (deployedRun rows graph iv).1 (flowOf (deployedRun rows graph iv).1 (deployedRun rows graph iv).2)
      (runTrace rows graph iv) w) = some claims ∧
    ∀ i < (deployedRun rows graph iv).1.hashed.length, ∀ l < 5,
      portLimb (deployedRun rows graph iv).1 w (portOf (deployedRun rows graph iv).1 (.claimHash i)) l =
        K.ofBits (Spec.beNat (((Spec.Frame.claimHash (claims.getD ((deployedRun rows graph iv).1.hashed.getD i 0)
          [])).drop (8 * l)).take 8))
  change ZeroPorts (deployedRun rows graph iv).1 w at hzp
  generalize (deployedRun rows graph iv).2 = s at *
  generalize (deployedRun rows graph iv).1 = c at *
  generalize hFd : flowOf c s = F at *
  generalize hTd : runTrace rows graph iv = tr at *
  generalize runInsts rows s = insts at *
  generalize runStop tr = stop at *
  -- The public input, the stream and the values.
  have hP := stmtPort_public hok hw hbits hstmt
  generalize hPd : statementBytes c w = P at *
  generalize hSd : streamOf c F tr w = S at *
  have hnodes' : ∀ id < tr.nodes.size, tr.live.getD id false = true → nodeCheck c F tr insts stop iv id = true :=
    fun id hid hl ↦ (hnodes id hid).resolve_left (by rw [hl]; decide)
  have hNode := nodes_ok hok hw hI hbits hP hnodes'
  rw [hSd] at hNode
  generalize hXd : valuesOf default tr.nodes iv P S = X at hNode
  have hXc : ∀ x < tr.nodes.size, operandsOf (tr.nodes.getD x default) = [] →
      X[x]! = Id.run ((tr.nodes.getD x default).evalWith Spec.keccakPerm default iv P S X) :=
    fun x hx hops ↦ by rw [← hXd]; exact valuesOf_getD hx fun j hj ↦ by rw [hops] at hj; cases hj
  -- The expansion.
  have hexp := expand_sound iv P S graph (Pi1Record.ofGraph graph iv) rfl rfl hty
  rw [← htn, ← htm, hXd] at hexp
  generalize hVd : valuesOf graph graph.nodes iv P S = V at hexp
  have hzs := zeroPorts_sound hok hw hzero hzp hXc hNode
  have hzV : ∀ i ∈ graph.zero, (V[i]!).toE = 0 := by
    intro i hi
    have hi' : i < graph.nodes.size := by
      unfold zeroPortsOk at hzero
      have := (List.all_eq_true.mp hzero) i hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    rw [← (hexp i hi').2]
    exact hzs i hi
  have hSlen : S.length = graph.streamLen := by rw [← hSd, streamOf_length, hlen]
  have hrun := graph_run_eq graph iv P S hSlen hnz (by rw [hVd]; exact hzV)
  rw [hVd] at hrun
  refine ⟨_, hrun, ?_⟩
  exact fun i hi l hl ↦ claimPort_ok hok hw hI hbits hcalls hhashed hclaims hzp hSd hXc hNode hexp hi hl

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.graph_run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.graph_run_eq

/-- info: 'Pi2.Circuit.pi2CircuitAccepts_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.pi2CircuitAccepts_of_check
