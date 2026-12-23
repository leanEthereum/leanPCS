module

public import Pi2.Circuit.Cert

/-!
# π2's compiled circuit: the facts, at the deployed circuits

`circuitCheck rows graph iv`, evaluated by `lake exe pi2-circuit-check` on the deployed circuits (π1-rec4's recorded
graphs at 8 and 128 signatures, both widths), is the one check the facts below take: the flow of the compiler's run
passes `Flow.ok`, and every Keccak-f instance of the run passes its width's instance check. On any witness satisfying
the compiled circuit `Spec.Pi2.compileLayout rows graph iv`:

* every placement carries its value's word (`placements_sound`);
* every D8t instance (`keccak8_sound`) and every S32 instance (`keccak32_sound`) of the run pushes, at its last round's
  χ slots, `keccakF1600` of the state its first rows hold.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters LeanVM.Semantics Spec.Pi2 Spec.Pi2.Compile Lay

/-- **The evaluated check of π2's compiled circuit** (`lake exe pi2-circuit-check`): the flow of the compiler's run
passes, and so does every Keccak-f instance of the run, D8t's in rows of 8, S32's in rows of 32. -/
def circuitCheck (rows : Rows) (graph : Spec.Pi1.Graph) (iv : Spec.Bytes) : Bool :=
  let (c, s) := deployedRun rows graph iv
  let f := flowOf c s
  f.ok c && match rows with
    | .eight => (d8InstsOf s).all (d8InstOk c f ·)
    | .thirtyTwo => (s32InstsOf s).all (s32InstOk c f ·)

variable {rows : Rows} {graph : Spec.Pi1.Graph} {iv : Spec.Bytes} {w : Nat → K}

/-- The compiler's run's flow. -/
def runFlow (rows : Rows) (graph : Spec.Pi1.Graph) (iv : Spec.Bytes) : Flow :=
  flowOf (deployedRun rows graph iv).1 (deployedRun rows graph iv).2

theorem circuitCheck_flow (h : circuitCheck rows graph iv = true) :
    (runFlow rows graph iv).ok (compileLayout rows graph iv) = true := by
  unfold circuitCheck at h
  exact (Bool.and_eq_true _ _).mp h |>.1

/-- **Every placement carries its value's word** on a witness satisfying the deployed circuit. -/
theorem placements_sound (h : circuitCheck rows graph iv = true) (hw : Satisfied (compileLayout rows graph iv) w) :
    ∀ q < size (compileLayout rows graph iv), (runFlow rows graph iv).cellAt q ≠ noneV →
      w q = (runFlow rows graph iv).val (compileLayout rows graph iv) w ((runFlow rows graph iv).cellAt q) :=
  (runFlow rows graph iv).val_holds _ (circuitCheck_flow h) hw

/-- **D8t's Keccak-f instances compute Keccak-f[1600]** on a witness satisfying the deployed circuit in rows of 8: an
instance's last round's Χ pushes are `keccakF1600` of the state its first Θ rows hold. -/
theorem keccak8_sound (h : circuitCheck .eight graph iv = true) (hw : Satisfied (compileLayout .eight graph iv) w)
    {I : D8Inst} (hI : I ∈ d8InstsOf (deployedRun .eight graph iv).2) (s : KeccakState)
    (hs : ∀ l < 25, ∀ z < 64, w (I.th 0 (l % 5) z + l / 5) = wordsOf s l z) :
    ∀ x < 5, ∀ y < 5, y < I.planes → ∀ z < 64,
      push (compileLayout .eight graph iv) w (I.ch 23 y z + x) = wordsOf (keccakF1600 s) (x + 5 * y) z := by
  unfold circuitCheck at h
  have h' := (Bool.and_eq_true _ _).mp h
  exact d8_inst_keccakF h'.1 hw (List.all_eq_true.mp h'.2 I hI) s hs

/-- **S32's Keccak-f instances compute Keccak-f[1600]** on a witness satisfying the deployed circuit in rows of 32: an
instance's χ pushes are `keccakF1600` of the state its θ rows hold. -/
theorem keccak32_sound (h : circuitCheck .thirtyTwo graph iv = true)
    (hw : Satisfied (compileLayout .thirtyTwo graph iv) w) {I : S32Inst}
    (hI : I ∈ s32InstsOf (deployedRun .thirtyTwo graph iv).2) (s : KeccakState)
    (hs : ∀ l < 25, ∀ z < 64, w (I.rw 0 z + l) = wordsOf s l z) :
    ∀ l < 25, l / 5 < I.planes → ∀ z < 64,
      s32Out (compileLayout .thirtyTwo graph iv) I w l z = wordsOf (keccakF1600 s) l z := by
  unfold circuitCheck at h
  have h' := (Bool.and_eq_true _ _).mp h
  exact s32_inst_keccakF h'.1 hw (List.all_eq_true.mp h'.2 I hI) s hs

end Pi2.Circuit

/-! ## What remains: the circuit computes π1's recorded graph (a target, not proved) -/

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi2 Lay

/-- Port `J`'s limb `l`: the word role `l` of its row holds (`Ports::port` places the limbs at roles `0 .. L`). -/
def portLimb (c : Layout.Circuit) (w : Nat → K) (J l : Nat) : K :=
  w ((c.ports.getD J default).position / width c * width c + l)

/-- The index of the first port of a source. -/
def portOf (c : Layout.Circuit) (src : Layout.Source) : Nat := (c.ports.findIdx? (·.source == src)).getD 0

/-- The 32 bytes the statement port's four limbs spell (`Source.statement`: four 64-bit words, big-endian). -/
def statementBytes (c : Layout.Circuit) (w : Nat → K) : Spec.Bytes :=
  (List.range 4).flatMap fun l ↦ Spec.beBytes 8 (portLimb c w (portOf c .statement) l).lane.toNat

/-- **The fact the recursion's soundness takes of π2's circuit (`Pi2CircuitAccepts`), not proved here**: on a witness
satisfying the compiled circuit whose zero and padding ports carry zeros (the public side gives them zero), π1's
recorded graph, run on the public input the statement port spells and the stream the witness holds (`streamOf`, the
plan's cell map: `Spec.Pi2.pi1StreamOf`'s), accepts; and the port of the `i`-th hashed claim carries
`h40("leanPCS-claim", ·)` of the claim it returns, limb `l` the big-endian word of bytes `8l .. 8l + 8`
(`Source.claimHash`). Proved so far: every placement carries its value's word and every Keccak-f instance computes
`keccakF1600` (`placements_sound`, `keccak8_sound`, `keccak32_sound`); left: the sponges, packings, `E` units and
claim hashes above them, the graph's nodes in order, the expansion of the ring weights. -/
def Pi2CircuitAccepts (rows : Rows) (graph : Spec.Pi1.Graph) (iv : Spec.Bytes) (streamOf : (Nat → K) → Spec.Bytes) :
    Prop :=
  let c := compileLayout rows graph iv
  ∀ w, Satisfied c w →
    (∀ J < c.ports.length, ∀ l < 3, ((c.ports.getD J default).source = .zero ∨ (c.ports.getD J default).source = .pad) →
      portLimb c w J l = 0) →
    ∃ claims, graph.run iv (statementBytes c w) (streamOf w) = some claims ∧
      ∀ i < c.hashed.length, ∀ l < 5,
        portLimb c w (portOf c (.claimHash i)) l =
          K.ofBits (Spec.beNat (((Spec.Frame.claimHash (claims.getD (c.hashed.getD i 0) [])).drop (8 * l)).take 8))

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.placements_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.placements_sound

/-- info: 'Pi2.Circuit.keccak8_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.keccak8_sound

/-- info: 'Pi2.Circuit.keccak32_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.keccak32_sound
