-- New here: the prover's writer and the verifier's channel, synchronised.
module

public import Spec.Pi1.Prover.Writer
public import Pi1.Graph.Bytes
public import Base.Evm.Words
public import Mathlib.Control.Lawful

/-!
# The writer and the verifier's channel

The prover writes the stream with `Spec.Pi1.KeccakChannel` as its state (`Spec/Pi1/Prover/Writer.lean`): every byte
written is read at once (`Written`: `cursor = stream.size`). The verifier reads a whole stream `S` with the same
structure. **The reader of `S` at a writer's state** (`KeccakChannel.on c S Z`: the writer's channel with `S` as its
stream and the verifier's collected zeros `Z`) is where the verifier stands when it has read what the writer wrote,
whenever the written bytes are a prefix of `S`:

* the bytes the verifier hashes for a challenge are the writer's (`absorbing_on`), so a challenge drawn by the
  verifier is the writer's, over any permutation in any monad (`sampleWith_on`, `sampleWideWith_on`);
* a read of the next bytes returns what the writer wrote and moves to the reader at the writer's next state
  (`take_on`): a scalar (`read_on`), a root (`readRoot_on`), an integer (`readInteger_on`);
* the writer's operations, run (`writeBytes_run`, `send_run`, `sendRoot_run`, `sendInteger_run`, `sampleW_run`,
  `sampleWideW_run`), keep `Written` (`Written.write`, `Written.sample`, `Written.sampleWide`).

At the end the reader of the written stream at the writer's last state has read every byte (`on_cursor`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1

/-! ## Bytes -/

/-- A big-endian word's eight bytes read back. -/
theorem beWord_wordBe (w : UInt64) : beWord (wordBe w) = w := by
  apply UInt64.toNat_inj.mp
  rw [Pi1.Graph.toNat_beWord, Pi1.Graph.wordBe_eq, Base.Evm.beNat_beBytes, show (256 : ℕ) ^ 8 = 2 ^ 64 by norm_num,
    Nat.mod_mod, Nat.mod_eq_of_lt (UInt64.toNat_lt w)]

theorem length_wordBe (w : UInt64) : (wordBe w).length = 8 := by simp [wordBe]

/-- **A scalar read back** from its 24 bytes. -/
theorem scalarOfBytes_scalarBytes (x : E) : scalarOfBytes (scalarBytes x) = x := by
  unfold scalarOfBytes scalarBytes eNew
  simp only [List.drop_append, List.take_append, length_wordBe, List.length_append, List.drop_of_length_le
    (show (wordBe x.c2.lane).length ≤ 16 by rw [length_wordBe]; omega)]
  simp [List.take_of_length_le, List.drop_eq_nil_of_le, length_wordBe, beWord_wordBe]

theorem length_scalarBytes (x : E) : (scalarBytes x).length = 24 := by simp [scalarBytes, wordBe]

/-! ## The reader at a writer's state -/

/-- **Everything written is read**: the writer's invariant. -/
def Written (c : KeccakChannel) : Prop := c.cursor = c.stream.size

/-- **The reader of the stream `S` at the writer's state `c`**, with the verifier's collected zeros `Z`. -/
def _root_.Spec.Pi1.KeccakChannel.on (c : KeccakChannel) (S : Bytes) (Z : Array E) : KeccakChannel :=
  { c with stream := S.toArray, zeros := Z }

theorem Written.writer (seed : Bytes) : Written (KeccakChannel.writer seed) := rfl

theorem Written.write {c : KeccakChannel} (h : Written c) (b : Bytes) : Written (c.write b) := by
  unfold Written KeccakChannel.write at *
  simp [h]

theorem write_stream (c : KeccakChannel) (b : Bytes) : (c.write b).stream.toList = c.stream.toList ++ b := by
  simp [KeccakChannel.write]

theorem toArray_written {c : KeccakChannel} (rest : Bytes) :
    (c.stream.toList ++ rest).toArray = c.stream ++ rest.toArray := by
  simp

/-- **A challenge's bytes**: the reader's are the writer's. -/
theorem absorbing_on {c : KeccakChannel} (h : Written c) (rest : Bytes) (Z : Array E) :
    (c.on (c.stream.toList ++ rest) Z).absorbing = c.absorbing := by
  unfold KeccakChannel.absorbing KeccakChannel.on
  dsimp only
  rw [toArray_written, Array.extract_append, h]
  simp

/-- **A challenge drawn by the reader is the writer's**, over any permutation. -/
theorem sampleWith_on {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)
    {c : KeccakChannel} (h : Written c) (rest : Bytes) (Z : Array E) :
    (c.on (c.stream.toList ++ rest) Z).sampleWith π =
      (fun p ↦ (p.1, p.2.on (c.stream.toList ++ rest) Z)) <$> c.sampleWith π := by
  unfold KeccakChannel.sampleWith
  rw [absorbing_on h]
  simp only [map_bind, map_pure]
  rfl

/-- **A wide draw of the reader is the writer's**, over any permutation. -/
theorem sampleWideWith_on {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)
    {c : KeccakChannel} (h : Written c) (rest : Bytes) (Z : Array E) (count : Nat) :
    (c.on (c.stream.toList ++ rest) Z).sampleWideWith π count =
      (fun p ↦ (p.1, p.2.on (c.stream.toList ++ rest) Z)) <$> c.sampleWideWith π count := by
  unfold KeccakChannel.sampleWideWith
  rw [absorbing_on h]
  simp only [map_bind, map_pure]
  rfl

/-- **The next bytes are the written ones**: the reader moves to the writer's next state. -/
theorem take_on {c : KeccakChannel} (h : Written c) (b rest : Bytes) (Z : Array E) :
    (c.on (c.stream.toList ++ b ++ rest) Z).take b.length =
      some (b, (c.write b).on ((c.write b).stream.toList ++ rest) Z) := by
  have h' : c.cursor = c.stream.size := h
  unfold KeccakChannel.take KeccakChannel.on KeccakChannel.write
  dsimp only
  have hs : (c.stream.toList ++ b ++ rest).toArray = c.stream ++ b.toArray ++ rest.toArray := by simp
  rw [hs]
  split_ifs with hc
  · simp [h', Array.extract_append]
  · exact absurd (by simp [h']) hc

theorem write_write (c : KeccakChannel) (a b : Bytes) : (c.write a).write b = c.write (a ++ b) := by
  simp [KeccakChannel.write, Nat.add_assoc]

/-- **A scalar read** is the written one. -/
theorem read_on {c : KeccakChannel} (h : Written c) (x : E) (rest : Bytes) (Z : Array E) :
    (c.on (c.stream.toList ++ scalarBytes x ++ rest) Z).read =
      some (x, (c.write (scalarBytes x)).on ((c.write (scalarBytes x)).stream.toList ++ rest) Z) := by
  unfold KeccakChannel.read
  rw [← length_scalarBytes x, take_on h]
  simp [scalarOfBytes_scalarBytes]

/-- **A root read**: its 40 bytes as the two scalars `next_root` reads. -/
theorem readRoot_on {c : KeccakChannel} (h : Written c) {root : Bytes} (hr : root.length = 40) (rest : Bytes)
    (Z : Array E) :
    (c.on (c.stream.toList ++ root ++ rest) Z).readRoot =
      some ((rootHeadOfBytes (root.take 16), scalarOfBytes (root.drop 16)),
        (c.write root).on ((c.write root).stream.toList ++ rest) Z) := by
  unfold KeccakChannel.readRoot
  have e1 : c.stream.toList ++ root ++ rest = c.stream.toList ++ root.take 16 ++ (root.drop 16 ++ rest) := by
    rw [List.append_assoc c.stream.toList (root.take 16), ← List.append_assoc (root.take 16),
      List.take_append_drop, List.append_assoc]
  have l1 : (root.take 16).length = 16 := by simp [hr]
  have t1 := take_on h (root.take 16) (root.drop 16 ++ rest) Z
  rw [l1] at t1
  rw [e1, t1]
  have e2 : (c.write (root.take 16)).stream.toList ++ (root.drop 16 ++ rest) =
      (c.write (root.take 16)).stream.toList ++ root.drop 16 ++ rest := by simp
  have l2 : (root.drop 16).length = 24 := by simp [hr]
  have t2 := take_on (h.write (root.take 16)) (root.drop 16) rest Z
  rw [l2, write_write, List.take_append_drop] at t2
  show (do
    let (tail, c') ← ((c.write (root.take 16)).on
      ((c.write (root.take 16)).stream.toList ++ (root.drop 16 ++ rest)) Z).read
    pure ((rootHeadOfBytes (root.take 16), tail), c')) = _
  unfold KeccakChannel.read
  rw [e2, t2]
  rfl

/-- **An integer read**: its `bytes` big-endian bytes. -/
theorem readInteger_on {c : KeccakChannel} (h : Written c) (b rest : Bytes) (Z : Array E) :
    (c.on (c.stream.toList ++ b ++ rest) Z).readInteger b.length =
      some (eK (beWord b), (c.write b).on ((c.write b).stream.toList ++ rest) Z) := by
  unfold KeccakChannel.readInteger
  rw [take_on h]
  rfl

/-! ## The writer's operations, run -/

section Run

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

theorem writeBytes_run (b : Bytes) (c : KeccakChannel) :
    (writeBytes b : WriterM m Unit).run c = pure ((), c.write b) := rfl

theorem send_run (x : E) (c : KeccakChannel) :
    (send x : WriterM m Unit).run c = pure ((), c.write (scalarBytes x)) := rfl

theorem sendRoot_run (root : Bytes) (c : KeccakChannel) :
    (sendRoot root : WriterM m Unit).run c = pure ((), c.write root) := rfl

/-- The bytes `send_integer(value, bytes)` writes. -/
def integerBytes (value bytes : Nat) : Bytes := (List.range bytes).reverse.map fun k ↦ (value >>> (8 * k)).toUInt8

theorem sendInteger_run (value bytes : Nat) (c : KeccakChannel) :
    (sendInteger value bytes : WriterM m Unit).run c = pure ((), c.write (integerBytes value bytes)) := rfl

theorem length_integerBytes (value bytes : Nat) : (integerBytes value bytes).length = bytes := by
  simp [integerBytes]

/-- `sample()` changes only the absorbed count and the state. -/
theorem sampleWith_eq (c : KeccakChannel) :
    c.sampleWith π = (fun st ↦ (challengeOf st, { c with absorbed := c.cursor, state := st })) <$>
      keccak256With π c.absorbing := by
  unfold KeccakChannel.sampleWith
  simp [map_eq_bind_pure_comp]

/-- `sample_wide()` changes only the absorbed count and the state. -/
theorem sampleWideWith_eq (c : KeccakChannel) (count : Nat) :
    c.sampleWideWith π count = (fun out ↦ ((List.range count).map (challengeAt out),
      { c with absorbed := c.cursor, state := out.take 32 })) <$> keccak256RateWith π c.absorbing := by
  unfold KeccakChannel.sampleWideWith
  simp [map_eq_bind_pure_comp]

theorem Written.update {c : KeccakChannel} (h : Written c) (a : Nat) (st : Bytes) :
    Written { c with absorbed := a, state := st } := h

theorem sampleW_run (c : KeccakChannel) : (sampleW π).run c = c.sampleWith π := by
  unfold sampleW
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc, StateT.run_set,
    StateT.run_pure]
  conv_rhs => rw [← bind_pure (c.sampleWith π)]

theorem sampleWideW_run (count : Nat) (c : KeccakChannel) :
    (sampleWideW π count).run c = c.sampleWideWith π count := by
  unfold sampleWideW
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc, StateT.run_set,
    StateT.run_pure]
  conv_rhs => rw [← bind_pure (c.sampleWideWith π count)]

end Run


theorem on_cursor {c : KeccakChannel} (h : Written c) (Z : Array E) :
    (c.on c.stream.toList Z).cursor = (c.on c.stream.toList Z).stream.size := by
  have h' : c.cursor = c.stream.size := h
  simp [KeccakChannel.on, h']

end Pi1.Complete

end

/-- info: 'Pi1.Complete.sampleWideWith_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.sampleWideWith_on

/-- info: 'Pi1.Complete.readRoot_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.readRoot_on

/-- info: 'Pi1.Complete.read_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.read_on

