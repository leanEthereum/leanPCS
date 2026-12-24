module

public import Pi2.Circuit.Facts
public import Pi2.Circuit.Lin
public import Pi2.Circuit.SpongeMath

/-!
# π2's compiled circuit: Keccak-256's sponges

`crates/leanvm/rec/src/circuit/keccak.rs`'s `Sponge::absorb`: block `0`'s permutation reads the padded message's
first block (and zeros), a later block's reads the previous permutation's outputs XOR the block (at a fused bit's own
XOR slot, in an XOR unit, or unchanged). `chainOk`, an evaluable check against the circuit and its flow, asks that
every input cell of each block's Keccak-f instance hold a value whose linear form is that: the message's bit (pad10*1
past its end), plus, after block `0`, one atom produced at the previous instance's output slot. Then on a satisfying
witness whose message values are the bits of a byte string (`chain_sound`), each instance outputs Spec's sponge
state after its block (`spongeAfter`), its last that of `Spec.keccakStateWith`. A Keccak-f instance is read through
its input and output positions (`InstIO`), D8t's and S32's alike (`runInsts`, `runInsts_sound`).
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr Spec.Pi2 Spec.Pi2.Compile Lay

/-! ## Keccak-f instances by their inputs and outputs -/

/-- **A Keccak-f instance's interface**: where lane `l`'s bit `z` is read and pushed, the last round's planes made. -/
structure InstIO where
  inPos : Nat → Nat → Nat
  outPos : Nat → Nat → Nat
  planes : Nat
  deriving Inhabited

/-- The interface of a D8t instance. -/
def d8IO (I : D8Inst) : InstIO := ⟨fun l z ↦ I.th 0 (l % 5) z + l / 5, fun l z ↦ I.ch 23 (l / 5) z + l % 5, I.planes⟩

/-- The interface of an S32 instance. -/
def s32IO (I : S32Inst) : InstIO :=
  ⟨fun l z ↦ I.rw 0 z + at32 l, fun l z ↦ I.cq (l / 5) z + at32 (5 * (planeRow (l / 5) z).2 + l % 5), I.planes⟩

/-- **A sound instance**: on a witness holding a state's bits at its inputs, it pushes Keccak-f[1600] of that state at
its outputs, on the planes made. -/
def InstIO.Sound (c : Layout.Circuit) (w : Nat → K) (I : InstIO) : Prop :=
  ∀ s : KeccakState, (∀ l < 25, ∀ z < 64, w (I.inPos l z) = wordsOf s l z) →
    ∀ l < 25, l / 5 < I.planes → ∀ z < 64, push c w (I.outPos l z) = wordsOf (keccakF1600 s) l z

/-- The run's Keccak-f instances in order, by their interfaces. -/
def runInsts (rows : Rows) (s : St) : Array InstIO :=
  match rows with
  | .eight => ((d8InstsOf s).map d8IO).toArray
  | .thirtyTwo => ((s32InstsOf s).map s32IO).toArray

/-- **Every instance of the deployed run is sound**, given the circuit check. -/
theorem runInsts_sound {rows : Rows} {graph : Spec.Pi1.Graph} {iv : Spec.Bytes} {w : Nat → K}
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

/-! ## The chain check -/

/-- A message bit's form: a value's, or a constant. -/
def bitLin (lin : Nat → LinForm) : Bit → LinForm
  | .v m => lin m
  | .zero => .ofConst 0
  | .one => .ofConst 1

/-- The padded message's bit `j` (`Sponge::absorb`'s `bit_of`), `T` blocks. -/
def padAt (msg : Array Bit) (T j : Nat) : Bit :=
  if j < msg.size then msg.getD j .zero else if j = msg.size ∨ j = 1088 * T - 1 then .one else .zero

/-- The depth the sponges' linear forms are read to. -/
def spongeFuel : Nat := 32

section Check

variable (c : Layout.Circuit) (F : Flow)

/-- A value's form, all the way to its atoms. -/
def linAll (u : Nat) : LinForm := Flow.linOf c F (fun _ ↦ false) spongeFuel u

/-- The form block `b`'s input bit `(l, z)` must have, besides the previous state's atom: the padded message's bit
in the rate, zero in the capacity. -/
def blockBit (msg : Array Bit) (T b l z : Nat) : LinForm :=
  if 64 * l + z < 1088 then bitLin (linAll c F) (padAt msg T (1088 * b + 64 * l + z)) else .ofConst 0

/-- **Input `(l, z)` of block `b`'s instance** is placed and its form is the block's bit, plus (after block `0`) one
atom produced at the previous instance's output `(l, z)`. -/
def inputOk (insts : Array InstIO) (ks : List Nat) (msg : Array Bit) (T b l z : Nat) : Bool :=
  let I := insts.getD (ks.getD b 0) default
  let q := I.inPos l z
  let v := F.cellAt q
  decide (q < size c) && v != noneV &&
    (if b = 0 then linEq (linAll c F v) (blockBit c F msg T b l z)
     else match ((linAll c F v).add (blockBit c F msg T b l z)).norm with
       | ⟨k, [(a, k1)]⟩ =>
         k == 0 && k1 == 1 && F.producerOf a != noneV &&
           F.producerOf a == (insts.getD (ks.getD (b - 1) 0) default).outPos l z
       | _ => false)

/-- **A sponge's chain of instances**: `ks` the instances of the message's `T` blocks, all lanes made but by the last,
which makes `lanes` lanes, and every input as `inputOk` asks. -/
def chainOk (insts : Array InstIO) (ks : List Nat) (msg : Array Bit) (lanes : Nat) : Bool :=
  let T := msg.size / 1088 + 1
  ks.length == T && msg.size % 8 == 0 && ks.all (· < insts.size) &&
    (List.range T).all (fun b ↦
      let I := insts.getD (ks.getD b 0) default
      (if b + 1 = T then decide ((lanes + 4) / 5 ≤ I.planes) else decide (5 ≤ I.planes)) &&
        allFrom (fun l ↦ allFrom (fun z ↦ inputOk c F insts ks msg T b l z) 0 64) 0 25)

end Check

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
theorem padAt_val {msg : Array Bit} {data : Spec.Bytes} (hlen : msg.size = 8 * data.length)
    (hmsg : ∀ j < msg.size, bitVal c F w (msg.getD j .zero) = ofBool (msgBit data j)) {T j : Nat}
    (hT : T = data.length / 136 + 1) (hj : j < 1088 * T) :
    bitVal c F w (padAt msg T j) = ofBool (padBit data j) := by
  unfold padAt padBit
  by_cases h1 : j < msg.size
  · rw [ite_eq_left h1, hmsg j h1, ite_eq_left (show j < 8 * data.length by omega)]
  · rw [ite_eq_right h1, ite_eq_right (show ¬ j < 8 * data.length by omega)]
    by_cases h2 : j = msg.size ∨ j = 1088 * T - 1
    · rw [ite_eq_left h2]
      have : (decide (j = 8 * data.length) || decide (j = 1088 * (data.length / 136 + 1) - 1)) = true := by
        rcases h2 with h2 | h2 <;> simp only [Bool.or_eq_true, decide_eq_true_eq] <;> omega
      rw [this]; rfl
    · rw [ite_eq_right h2]
      have : (decide (j = 8 * data.length) || decide (j = 1088 * (data.length / 136 + 1) - 1)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [this]; rfl

theorem eval_blockBit (hok : F.ok c = true) (hw : Satisfied c w) {msg : Array Bit} {data : Spec.Bytes}
    (hlen : msg.size = 8 * data.length)
    (hmsg : ∀ j < msg.size, bitVal c F w (msg.getD j .zero) = ofBool (msgBit data j)) {b l z : Nat}
    (hb : b < msg.size / 1088 + 1) (hz : z < 64) :
    (blockBit c F msg (msg.size / 1088 + 1) b l z).eval (F.val c w) =
      ofBool (decide (l < 17) && msgBit (blockOf data b) (64 * l + z)) := by
  unfold blockBit
  by_cases hl : 64 * l + z < 1088
  · rw [ite_eq_left hl, bitLin_eval hok hw, padAt_val hlen hmsg (by omega) (by omega),
      msgBit_blockOf data (by omega) hl, decide_eq_true (by omega : l < 17), Bool.true_and, Nat.add_assoc]
  · rw [ite_eq_right hl, decide_eq_false (by omega : ¬ l < 17), Bool.false_and]
    simp [ofBool]

/-- **The inputs of block `b`'s instance hold the block's input state**, given the previous instance's outputs. -/
theorem input_words (hok : F.ok c = true) (hw : Satisfied c w) {insts : Array InstIO} {ks : List Nat}
    {msg : Array Bit} {data : Spec.Bytes} (hlen : msg.size = 8 * data.length)
    (hmsg : ∀ j < msg.size, bitVal c F w (msg.getD j .zero) = ofBool (msgBit data j)) {b : Nat}
    (hb : b < msg.size / 1088 + 1)
    (hin : ∀ l < 25, ∀ z < 64, inputOk c F insts ks msg (msg.size / 1088 + 1) b l z = true)
    (hprev : 0 < b → ∀ l < 25, ∀ z < 64,
      push c w ((insts.getD (ks.getD (b - 1) 0) default).outPos l z) = wordsOf (spongeBefore data b) l z) :
    ∀ l < 25, ∀ z < 64, w ((insts.getD (ks.getD b 0) default).inPos l z) =
      wordsOf (absorbInput (spongeBefore data b) (blockOf data b)) l z := by
  intro l hl z hz
  have h := hin l hl z hz
  unfold inputOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hq, hv⟩, h⟩ := h
  rw [F.val_holds c hok hw _ hq hv, ← Flow.linOf_eval hok hw (fun _ ↦ false) spongeFuel]
  unfold wordsOf
  rw [sbit_absorbInput _ _ hl hz]
  have hbb := eval_blockBit hok hw hlen hmsg (l := l) hb hz
  split at h
  · rename_i hb0
    subst hb0
    rw [show Flow.linOf c F (fun _ ↦ false) spongeFuel = linAll c F from rfl, linEq_eval h, hbb]
    simp [spongeBefore, sbit_zeroState]
  · rename_i hb0
    generalize hN : ((linAll c F (F.cellAt ((insts.getD (ks.getD b 0) default).inPos l z))).add
      (blockBit c F msg (msg.size / 1088 + 1) b l z)).norm = N at h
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
      have e2 := congrArg (· + ofBool (decide (l < 17) && msgBit (blockOf data b) (64 * l + z))) e
      simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero] at e2
      rw [show Flow.linOf c F (fun _ ↦ false) spongeFuel = linAll c F from rfl, e2, ofBool_xor]

/-- **A checked sponge chain computes Keccak-256's sponge**: on a satisfying witness whose message values hold the
bits of `data`, the instance of block `b` pushes Spec's sponge state after block `b` (`spongeAfter`), on its lanes
made. -/
theorem chain_sound (hok : F.ok c = true) (hw : Satisfied c w) {insts : Array InstIO} {ks : List Nat}
    {msg : Array Bit} {lanes : Nat} (h : chainOk c F insts ks msg lanes = true)
    (hI : ∀ I ∈ insts, I.Sound c w) {data : Spec.Bytes} (hlen : msg.size = 8 * data.length)
    (hmsg : ∀ j < msg.size, bitVal c F w (msg.getD j .zero) = ofBool (msgBit data j)) :
    ∀ b < msg.size / 1088 + 1, ∀ l < 25, (b + 1 = msg.size / 1088 + 1 → l < lanes) → ∀ z < 64,
      push c w ((insts.getD (ks.getD b 0) default).outPos l z) = wordsOf (spongeAfter data b) l z := by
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
      inputOk c F insts ks msg (msg.size / 1088 + 1) b l z = true := fun b hb l hl z hz ↦
    (allFrom_iff _ _ _).mp ((allFrom_iff _ _ _).mp (hblk b hb).2 l (Nat.zero_le _) hl) z (Nat.zero_le _) hz
  have hplanes : ∀ b < msg.size / 1088 + 1, ∀ l < 25, (b + 1 = msg.size / 1088 + 1 → l < lanes) →
      l / 5 < (insts.getD (ks.getD b 0) default).planes := by
    intro b hb l hl hlast
    have hp := (hblk b hb).1
    split at hp
    · rename_i he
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
    exact hI _ (hmem 0 hb) _ (input_words hok hw hlen hmsg hb (hins 0 hb) (fun h0 ↦ absurd h0 (by omega)))
      l hl (hplanes 0 hb l hl hlast) z hz
  | succ b ih =>
    intro hb l hl hlast z hz
    rw [spongeAfter_eq]
    refine hI _ (hmem _ hb) _ (input_words hok hw hlen hmsg hb (hins _ hb) ?_) l hl (hplanes _ hb l hl hlast) z hz
    intro _ l' hl' z' hz'
    exact ih (by omega) l' hl' (fun h' ↦ absurd h' (by omega)) z' hz'

end Sound

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.runInsts_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.runInsts_sound

/-- info: 'Pi2.Circuit.chain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.chain_sound
