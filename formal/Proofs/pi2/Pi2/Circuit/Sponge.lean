module

public import Pi2.Circuit.Facts
public import Pi2.Circuit.Lin
public import Pi2.Circuit.SpongeMath
public import Pi2.Eval.Circuit.Sponge

/-!
# π2's compiled circuit: the Keccak sponges

`crates/leanvm/rec_2/src/circuit/keccak.rs`'s `Sponge::absorb`: block `0`'s permutation reads the padded message's
first block (and zeros), a later block's reads the previous permutation's outputs XOR the block (at a fused bit's own
XOR slot, in an XOR unit, or unchanged). `chainOk`, an evaluable check against the circuit and its flow, asks that
every input cell of each block's Keccak-f instance hold a value whose linear form is that: the message's bit (pad10*1
past its end, its first byte `pad`: Keccak-256's `0x01`, SHAKE256's `0x1F`, the chain's `0x02`), plus, after block `0`,
one atom produced at the previous instance's output slot. Then on a satisfying witness whose message values are the bits
of a byte string (`chain_sound`), each instance outputs Spec's sponge state after its block (`spongeAfter pad`), its
last that of `Spec.keccakStateWith`, `Spec.LeanPcs.shakeStateWith` or `Spec.Chain.spongeStateWith`. A Keccak-f instance
is read through its input and output positions (`InstIO`), D8t's and S32's alike (`runInsts`, `runInsts_sound`).
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi2 Spec.Pi2.Compile Lay
open LeanVM.Semantics (KeccakState keccakF1600)

/-! ## Keccak-f instances by their inputs and outputs -/

/-- **A sound instance**: on a witness holding a state's bits at its inputs, it pushes Keccak-f[1600] of that state at
its outputs, on the planes made. -/
def InstIO.Sound (c : Layout.Circuit) (w : Nat → K) (I : InstIO) : Prop :=
  ∀ s : KeccakState, (∀ l < 25, ∀ z < 64, w (I.inPos l z) = wordsOf s l z) →
    ∀ l < 25, l / 5 < I.planes → ∀ z < 64, push c w (I.outPos l z) = wordsOf (keccakF1600 s) l z

/-- **Every instance of the deployed run is sound**, given the circuit check. -/
theorem runInsts_sound {rows : Rows} {graph : Spec.Record.Graph} {iv : Spec.Bytes} {w : Nat → K}
    (h : circuitCheck rows graph iv = true) (hw : Satisfied (compileLayout rows graph iv) w) :
    ∀ I ∈ runInsts rows (deployedRun rows graph iv).2, I.Sound (compileLayout rows graph iv) w := by
  intro I hI s hs l hl hp z hz
  cases rows with
  | eight =>
    simp only [runInsts, List.mem_toArray, List.mem_map] at hI
    obtain ⟨J, hJ, rfl⟩ := hI
    have := keccak8_sound h hw hJ s hs (l % 5) (Nat.mod_lt _ (by decide)) (l / 5) (by omega) hp z hz
    rwa [show l % 5 + 5 * (l / 5) = l by omega] at this
  | thirtyTwo =>
    simp only [runInsts, List.mem_toArray, List.mem_map] at hI
    obtain ⟨J, hJ, rfl⟩ := hI
    exact keccak32_sound h hw hJ s hs l hl hp z hz

/-! ## Soundness -/

section Sound

variable {c : Layout.Circuit} {F : Flow} {w : Nat → K}

/-- A message bit's word. -/
def bitVal (c : Layout.Circuit) (F : Flow) (w : Nat → K) : Bit → K
  | .v m => F.val c w m
  | .zero => 0
  | .one => 1

theorem bitLin_eval (hok : F.ok c = true) (hw : Satisfied c w) (b : Bit) :
    (bitLin (linAll c F) b).eval (F.val c w) = bitVal c F w b := by
  cases b with
  | v m => exact Flow.linOf_eval hok hw _ _ _
  | zero => simp [bitLin, bitVal]
  | one => simp [bitLin, bitVal]

/-- The padded message's bit, on words. -/
theorem padAt_val {pad : UInt8} {msg : Array Bit} {data : Spec.Bytes} (hlen : msg.size = 8 * data.length)
    (hmsg : ∀ j < msg.size, bitVal c F w (msg.getD j .zero) = ofBool (bitOf data j)) {T j : Nat}
    (hT : T = data.length / 136 + 1) :
    bitVal c F w (padAt pad msg T j) = ofBool (padBit pad data j) := by
  unfold padAt padBit
  by_cases h1 : j < msg.size
  · rw [ite_eq_left h1, hmsg j h1, ite_eq_left (show j < 8 * data.length by omega)]
  · rw [ite_eq_right h1, ite_eq_right (show ¬ j < 8 * data.length by omega)]
    split
    next h2 =>
      rw [hlen, hT] at h2
      have : ((decide (j < 8 * data.length + 8) && pad.toNat.testBit (j - 8 * data.length)) ||
          decide (j = 1088 * (data.length / 136 + 1) - 1)) = true := by
        simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h2
      rw [this]; rfl
    next h2 =>
      rw [hlen, hT] at h2
      have : ((decide (j < 8 * data.length + 8) && pad.toNat.testBit (j - 8 * data.length)) ||
          decide (j = 1088 * (data.length / 136 + 1) - 1)) = false := by
        rw [Bool.eq_false_iff]
        intro hc
        exact h2 (by simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hc)
      rw [this]; rfl

theorem eval_blockBit (hok : F.ok c = true) (hw : Satisfied c w) {pad : UInt8} (hpad : pad.toNat < 128)
    {msg : Array Bit} {data : Spec.Bytes} (hlen : msg.size = 8 * data.length)
    (hmsg : ∀ j < msg.size, bitVal c F w (msg.getD j .zero) = ofBool (bitOf data j)) {b l z : Nat}
    (hb : b < msg.size / 1088 + 1) (hz : z < 64) :
    (blockBit c F pad msg (msg.size / 1088 + 1) b l z).eval (F.val c w) =
      ofBool (decide (l < 17) && bitOf (blockOf pad data b) (64 * l + z)) := by
  unfold blockBit
  by_cases hl : 64 * l + z < 1088
  · rw [ite_eq_left hl, bitLin_eval hok hw, padAt_val hlen hmsg (by omega),
      bitOf_blockOf pad hpad data (by omega) hl, decide_eq_true (by omega : l < 17), Bool.true_and, Nat.add_assoc]
  · rw [ite_eq_right hl, decide_eq_false (by omega : ¬ l < 17), Bool.false_and]
    simp [ofBool]

/-- **The inputs of block `b`'s instance hold the block's input state**, given the previous instance's outputs. -/
theorem input_words (hok : F.ok c = true) (hw : Satisfied c w) {pad : UInt8} (hpad : pad.toNat < 128)
    {insts : Array InstIO} {ks : List Nat} {msg : Array Bit} {data : Spec.Bytes} (hlen : msg.size = 8 * data.length)
    (hmsg : ∀ j < msg.size, bitVal c F w (msg.getD j .zero) = ofBool (bitOf data j)) {b : Nat}
    (hb : b < msg.size / 1088 + 1)
    (hin : ∀ l < 25, ∀ z < 64, inputOk c F pad insts ks msg (msg.size / 1088 + 1) b l z = true)
    (hprev : 0 < b → ∀ l < 25, ∀ z < 64,
      push c w ((insts.getD (ks.getD (b - 1) 0) default).outPos l z) = wordsOf (spongeBefore pad data b) l z) :
    ∀ l < 25, ∀ z < 64, w ((insts.getD (ks.getD b 0) default).inPos l z) =
      wordsOf (absorbInput (spongeBefore pad data b) (blockOf pad data b)) l z := by
  intro l hl z hz
  have h := hin l hl z hz
  unfold inputOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hq, hv⟩, h⟩ := h
  rw [F.val_holds c hok hw _ hq hv, ← Flow.linOf_eval hok hw (fun _ ↦ false) spongeFuel]
  unfold wordsOf
  rw [sbit_absorbInput _ _ hl hz]
  have hbb := eval_blockBit hok hw hpad hlen hmsg (l := l) hb hz
  split at h
  next hb0 =>
    subst hb0
    rw [show Flow.linOf c F (fun _ ↦ false) spongeFuel = linAll c F from rfl, linEq_eval h, hbb]
    simp [spongeBefore, sbit_zeroState]
  next hb0 =>
    generalize hN : ((linAll c F (F.cellAt ((insts.getD (ks.getD b 0) default).inPos l z))).add
      (blockBit c F pad msg (msg.size / 1088 + 1) b l z)).norm = N at h
    obtain ⟨k, terms⟩ := N
    match terms, h with
    | [(a, k1)], h =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨hk, hk1⟩, hpa⟩, hpa'⟩ := h
      have e := congrArg (LinForm.eval (F.val c w)) hN
      rw [LinForm.eval_norm, LinForm.eval_add, hbb] at e
      have hR : LinForm.eval (F.val c w) ⟨k, [(a, k1)]⟩ = F.val c w a := by
        simp [LinForm.eval, hk, hk1]
      rw [hR] at e
      have ha : F.val c w a = push c w ((insts.getD (ks.getD (b - 1) 0) default).outPos l z) := by
        unfold Flow.val
        rw [ite_eq_right (by simpa using hpa), hpa']
      rw [ha, hprev (by omega) l hl z hz] at e
      unfold wordsOf at e
      have e2 := congrArg (· + ofBool (decide (l < 17) && bitOf (blockOf pad data b) (64 * l + z))) e
      simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero] at e2
      rw [show Flow.linOf c F (fun _ ↦ false) spongeFuel = linAll c F from rfl, e2, ofBool_xor]

/-- **A checked sponge chain computes the sponge**: on a satisfying witness whose message values hold the bits of
`data`, the instance of block `b` pushes Spec's sponge state after block `b` (`spongeAfter pad`), on its lanes
made. -/
theorem chain_sound (hok : F.ok c = true) (hw : Satisfied c w) {pad : UInt8} (hpad : pad.toNat < 128)
    {insts : Array InstIO} {ks : List Nat}
    {msg : Array Bit} {lanes : Nat} (h : chainOk c F pad insts ks msg lanes = true)
    (hI : ∀ I ∈ insts, I.Sound c w) {data : Spec.Bytes} (hlen : msg.size = 8 * data.length)
    (hmsg : ∀ j < msg.size, bitVal c F w (msg.getD j .zero) = ofBool (bitOf data j)) :
    ∀ b < msg.size / 1088 + 1, ∀ l < 25, (b + 1 = msg.size / 1088 + 1 → l < lanes) → ∀ z < 64,
      push c w ((insts.getD (ks.getD b 0) default).outPos l z) = wordsOf (spongeAfter pad data b) l z := by
  unfold chainOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨hks, _⟩, hlt⟩, hblocks⟩ := h
  have hmem : ∀ b < msg.size / 1088 + 1, insts.getD (ks.getD b 0) default ∈ insts := by
    intro b hb
    have hk : ks.getD b 0 < insts.size := hlt _ (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem _)
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
    exact Array.getElem_mem hk
  have hblk := hblocks
  have hins : ∀ b < msg.size / 1088 + 1, ∀ l < 25, ∀ z < 64,
      inputOk c F pad insts ks msg (msg.size / 1088 + 1) b l z = true := fun b hb l hl z hz ↦
    (allFrom_iff _ _ _).mp ((allFrom_iff _ _ _).mp (hblk b hb).2 l (Nat.zero_le _) hl) z (Nat.zero_le _) hz
  have hplanes : ∀ b < msg.size / 1088 + 1, ∀ l < 25, (b + 1 = msg.size / 1088 + 1 → l < lanes) →
      l / 5 < (insts.getD (ks.getD b 0) default).planes := by
    intro b hb l hl hlast
    have hp := (hblk b hb).1
    split at hp
    next he =>
      have := hlast he
      simp only [decide_eq_true_eq] at hp
      omega
    · simp only [decide_eq_true_eq] at hp
      omega
  intro b
  induction b with
  | zero =>
    intro hb l hl hlast z hz
    rw [spongeAfter_eq]
    exact hI _ (hmem 0 hb) _ (input_words hok hw hpad hlen hmsg hb (hins 0 hb) (fun h0 ↦ absurd h0 (by omega)))
      l hl (hplanes 0 hb l hl hlast) z hz
  | succ b ih =>
    intro hb l hl hlast z hz
    rw [spongeAfter_eq]
    refine hI _ (hmem _ hb) _ (input_words hok hw hpad hlen hmsg hb (hins _ hb) ?_) l hl
      (hplanes _ hb l hl hlast) z hz
    intro _ l' hl' z' hz'
    exact ih (by omega) l' hl' (fun h' ↦ absurd h' (by omega)) z' hz'

end Sound

end Pi2.Circuit

end
