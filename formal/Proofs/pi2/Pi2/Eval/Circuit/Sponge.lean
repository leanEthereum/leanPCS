module

public import Pi2.Eval.Circuit.Facts
public import Pi2.Eval.Circuit.Lin
public import Pi2.Eval.Circuit.SpongeMath

/-!
# `Pi2.Circuit.Sponge`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.Sponge` that `pi2-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.Sponge`), so that the runner compiles no proof module.
-/

@[expose] public section

namespace Pi2.Circuit

open Spec.Pi2 Spec.Pi2.Compile Lay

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

/-- The run's Keccak-f instances in order, by their interfaces. -/
def runInsts (rows : Rows) (s : St) : Array InstIO :=
  match rows with
  | .eight => ((d8InstsOf s).map d8IO).toArray
  | .thirtyTwo => ((s32InstsOf s).map s32IO).toArray

/-- A message bit's form: a value's, or a constant. -/
def bitLin (lin : Nat → LinForm) : Bit → LinForm
  | .v m => lin m
  | .zero => .ofConst 0
  | .one => .ofConst 1

/-- The padded message's bit `j` (`Sponge::absorb`'s `bit_of`), `T` blocks: the message, then the byte `dom`
(Keccak-256's `0x01`, SHAKE256's `0x1F`), zeros, and the last bit set. -/
def padAt (dom : UInt8) (msg : Array Bit) (T j : Nat) : Bit :=
  if j < msg.size then msg.getD j .zero
  else if (j < msg.size + 8 ∧ dom.toNat.testBit (j - msg.size)) ∨ j = 1088 * T - 1 then .one else .zero

/-- The depth the sponges' linear forms are read to. -/
def spongeFuel : Nat := 32

section Check

variable (c : Layout.Circuit) (F : Flow)

/-- A value's form, all the way to its atoms. -/
def linAll (u : Nat) : LinForm := Flow.linOf c F (fun _ ↦ false) spongeFuel u

/-- The form block `b`'s input bit `(l, z)` must have, besides the previous state's atom: the padded message's bit
in the rate, zero in the capacity. -/
def blockBit (dom : UInt8) (msg : Array Bit) (T b l z : Nat) : LinForm :=
  if 64 * l + z < 1088 then bitLin (linAll c F) (padAt dom msg T (1088 * b + 64 * l + z)) else .ofConst 0

/-- **Input `(l, z)` of block `b`'s instance** is placed and its form is the block's bit, plus (after block `0`) one
atom produced at the previous instance's output `(l, z)`. -/
def inputOk (dom : UInt8) (insts : Array InstIO) (ks : List Nat) (msg : Array Bit) (T b l z : Nat) : Bool :=
  let I := insts.getD (ks.getD b 0) default
  let q := I.inPos l z
  let v := F.cellAt q
  decide (q < size c) && v != noneV &&
    (if b = 0 then linEq (linAll c F v) (blockBit c F dom msg T b l z)
     else match ((linAll c F v).add (blockBit c F dom msg T b l z)).norm with
       | ⟨k, [(a, k1)]⟩ =>
         k == 0 && k1 == 1 && F.producerOf a != noneV &&
           F.producerOf a == (insts.getD (ks.getD (b - 1) 0) default).outPos l z
       | _ => false)

/-- **A sponge's chain of instances**, its padding's first byte `dom`: `ks` the instances of the message's `T` blocks,
all lanes made but by the last, which makes `lanes` lanes, and every input as `inputOk` asks. -/
def chainOk (dom : UInt8) (insts : Array InstIO) (ks : List Nat) (msg : Array Bit) (lanes : Nat) : Bool :=
  let T := msg.size / 1088 + 1
  ks.length == T && msg.size % 8 == 0 && ks.all (· < insts.size) &&
    (List.range T).all (fun b ↦
      let I := insts.getD (ks.getD b 0) default
      (if b + 1 = T then decide ((lanes + 4) / 5 ≤ I.planes) else decide (5 ≤ I.planes)) &&
        allFrom (fun l ↦ allFrom (fun z ↦ inputOk c F dom insts ks msg T b l z) 0 64) 0 25)

end Check

end Pi2.Circuit

end
