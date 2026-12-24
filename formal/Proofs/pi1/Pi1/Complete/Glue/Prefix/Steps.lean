-- New here: the verifier's reads and draws on the honest stream, one writer step at a time.
module

public import Pi1.Complete.Glue.Defs
public import Pi1.Ids.Counts

/-!
# The verifier's steps on a written stream

At the reader of a written stream (`R c rest Z`, `Pi1.Complete.Core.Batch.Reads`), each of the verifier's reads
returns what the writer's matching step wrote, and its draws are the writer's, in `Id` over a function `g`:

* an integer (`runC_nextInteger_R`), a root (`runC_nextRoot_R`), a scalar (`runC_nextScalar_R`), a wide draw
  (`runC_sampleWide_R`), a value required zero (`runC_requireZero_R`);
* the six row counts, their range checks and bits (`runC_counts_R`), as the writer's loop wrote them
  (`forIn_sendInteger_run`);
* an integer of at most 32 bits reads back as itself (`beWord_integerBytes`), and a count in range has zero range
  checks (`countZerosE_zero`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Sound.Code

variable (g : KeccakState → KeccakState)

theorem R_append_assoc (c : KeccakChannel) (b rest : Bytes) (Z : Array E) :
    R c (b ++ rest) Z = c.on (c.stream.toList ++ b ++ rest) Z := by
  simp [R, List.append_assoc]

/-- **An integer read** is the written one. -/
theorem runC_nextInteger_R {c : KeccakChannel} (h : Written c) (b rest : Bytes) (Z : Array E) :
    runC (Channel.nextInteger (S := E) (M := ChannelM Id) b.length) (permOf g) (R c (b ++ rest) Z) =
      pure (.ok (eK (beWord b)), R (c.write b) rest Z) := by
  rw [runC_nextInteger, R_append_assoc, readInteger_on h]
  rfl

/-- **A root read** is the written one, as its two scalars. -/
theorem runC_nextRoot_R {c : KeccakChannel} (h : Written c) {root : Bytes} (hr : root.length = 40) (rest : Bytes)
    (Z : Array E) :
    runC (Channel.nextRoot (S := E) (M := ChannelM Id)) (permOf g) (R c (root ++ rest) Z) =
      pure (.ok (rootScalarsOf root), R (c.write root) rest Z) := by
  rw [runC_nextRoot, R_append_assoc, readRoot_on h hr]
  rfl

/-- **A scalar read** is the written one. -/
theorem runC_nextScalar_R {c : KeccakChannel} (h : Written c) (x : E) (rest : Bytes) (Z : Array E) :
    runC (Channel.nextScalar (S := E) (M := ChannelM Id)) (permOf g) (R c (scalarBytes x ++ rest) Z) =
      pure (.ok x, R (c.write (scalarBytes x)) rest Z) := by
  rw [runC_nextScalar, R_append_assoc, read_on h]
  rfl

/-- **A wide draw** is the writer's. -/
theorem runC_sampleWide_R {c : KeccakChannel} (h : Written c) (n : Nat) (rest : Bytes) (Z : Array E) :
    runC (Channel.sampleWide (S := E) (M := ChannelM Id) n) (permOf g) (R c rest Z) =
      pure (.ok (Id.run (c.sampleWideWith (permOf g) n)).1, R (Id.run (c.sampleWideWith (permOf g) n)).2 rest Z) := by
  rw [runC_sampleWide]
  have ha : (R c rest Z).absorbing = c.absorbing := absorbing_on h rest Z
  rw [ha, sampleWideWith_eq]
  rfl

/-- **A value required zero** is collected. -/
theorem runC_requireZero_R (c : KeccakChannel) (x : E) (rest : Bytes) (Z : Array E) :
    runC (Channel.requireZero (S := E) (M := ChannelM Id) x) (permOf g) (R c rest Z) =
      pure (.ok (), R c rest (Z.push x)) := by
  rw [runC_requireZero]
  rfl

/-- The writer's state after a wide draw is still written. -/
theorem written_sampleWide {c : KeccakChannel} (h : Written c) (n : Nat) :
    Written (Id.run (c.sampleWideWith (permOf g) n)).2 := by
  rw [sampleWideWith_eq]
  exact h

/-- A wide draw does not change the stream. -/
theorem stream_sampleWide (c : KeccakChannel) (n : Nat) :
    (Id.run (c.sampleWideWith (permOf g) n)).2.stream = c.stream := by
  rw [sampleWideWith_eq]
  rfl

/-! ## The row counts -/

/-- The bytes of the row counts, four each. -/
def countsBytes (vs : List Nat) : Bytes := vs.flatMap (integerBytes · 4)

/-- **The writer's loop over the row counts** writes their bytes. -/
theorem forIn_sendInteger_run (vs : List Nat) (c : KeccakChannel) :
    (forIn vs PUnit.unit fun rows (_ : PUnit) ↦ do
        sendInteger rows 4
        pure (ForInStep.yield PUnit.unit) : WriterM Id PUnit).run c = pure (⟨⟩, c.write (countsBytes vs)) := by
  induction vs generalizing c with
  | nil => simp [countsBytes, write_nil]
  | cons v vs ih =>
    rw [List.forIn_cons]
    simp only [StateT.run_bind, sendInteger_run, StateT.run_pure, pure_bind]
    rw [ih, write_write]
    rfl

/-- The row counts as the verifier reads them. -/
def countsRead (vs : List Nat) : List E := vs.map fun v ↦ eK (beWord (integerBytes v 4))

/-- **The row counts read**, each with its two range checks and its bits, as `reduce`'s step 0 reads them. -/
theorem runC_counts_R : ∀ (hs vs : List Nat) (_ : hs.length = vs.length) {c : KeccakChannel} (_ : Written c)
    (rest : Bytes) (Z : Array E),
    runC (hs.mapM fun r ↦ do
        let count ← Channel.nextInteger (S := E) (M := ChannelM Id) 4
        Channel.requireZero (S := E) (M := ChannelM Id) (eBits count (r + 1) 32)
        Channel.requireZero (S := E) (M := ChannelM Id) (eBits count r 1 * eBits count 0 r)
        pure ((List.range (r + 1)).map fun b ↦ eBits count b 1)) (permOf g) (R c (countsBytes vs ++ rest) Z) =
      pure (.ok (countBitsE hs (countsRead vs)),
        R (c.write (countsBytes vs)) rest (Z ++ (countZerosE hs (countsRead vs)).toArray))
  | [], [], _, c, _, rest, Z => by
    simp [countsBytes, countsRead, countBitsE, countZerosE, write_nil, runC_pure]
  | [], _ :: _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _ => by simp at hl
  | r :: hs, v :: vs, hl, c, h, rest, Z => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have e4 := runC_nextInteger_R g h (integerBytes v 4) (countsBytes vs ++ rest) Z
    rw [length_integerBytes] at e4
    rw [List.mapM_cons]
    simp only [countsBytes, List.flatMap_cons, List.append_assoc] at e4 ⊢
    rw [runC_bind, runC_bind, e4]
    simp only [pure_bind]
    rw [runC_bind, runC_requireZero_R, pure_bind]
    dsimp only
    rw [runC_bind, runC_requireZero_R, pure_bind]
    dsimp only
    rw [runC_pure, pure_bind]
    dsimp only
    rw [show List.flatMap (fun x ↦ integerBytes x 4) vs = countsBytes vs from rfl, runC_bind,
      runC_counts_R hs vs hl (h.write _) rest, pure_bind]
    dsimp only
    rw [runC_pure]
    simp only [countsRead, countBitsE, countZerosE, List.map_cons, List.zip_cons_cons, List.flatMap_cons,
      write_write, countsBytes, Array.push_eq_append, Array.append_assoc, List.cons_append, List.nil_append]
    simp

/-! ## Integers and their range checks -/

/-- `send_integer`'s bytes are the integer's big-endian bytes. -/
theorem integerBytes_eq (v n : Nat) : integerBytes v n = beBytes n v := by
  unfold integerBytes beBytes
  refine List.map_congr_left fun k _ ↦ ?_
  apply UInt8.toNat_inj.mp
  simp only [Nat.toUInt8, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

/-- **An integer of at most 32 bits** reads back as itself. -/
theorem beWord_integerBytes {v : Nat} (hv : v < 2 ^ 32) : beWord (integerBytes v 4) = v.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [Pi1.Graph.toNat_beWord, integerBytes_eq, Base.Evm.beNat_beBytes]
  simp only [Nat.toUInt64, UInt64.toNat_ofNat']
  norm_num
  omega

/-- **A count in range has zero range checks**: `c ≤ 2^r < 2^32` gives `c`'s bits `r + 1 … 31` zero, and bit `r`
or the bits below zero. -/
theorem count_zeros_of_le {v r : Nat} (hr : r ≤ 31) (hv : v ≤ 2 ^ r) :
    eBits (eK v.toUInt64) (r + 1) 32 = 0 ∧ eBits (eK v.toUInt64) r 1 * eBits (eK v.toUInt64) 0 r = 0 := by
  have hv32 : v < 2 ^ 64 := lt_of_le_of_lt hv (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hl : (eK v.toUInt64).c0.lane.toNat = v := by
    simp [eK, eNew, Nat.toUInt64, UInt64.toNat_ofNat']
  refine ⟨?_, ?_⟩
  · rw [Pi1.Ids.eBits_eq_zero _ _ _ (by omega) (by omega), hl]
    have : v / 2 ^ (r + 1) = 0 := Nat.div_eq_of_lt (lt_of_le_of_lt hv (Nat.pow_lt_pow_right (by norm_num) (by omega)))
    simp [this]
  · rcases Nat.lt_or_ge v (2 ^ r) with h | h
    · have h0 : eBits (eK v.toUInt64) r 1 = 0 := by
        rw [Pi1.Ids.eBits_eq_zero _ _ _ (by omega) (by omega), hl, Nat.div_eq_of_lt h]
        simp
      rw [h0, zero_mul]
    · have he : v = 2 ^ r := le_antisymm hv h
      have h0 : eBits (eK v.toUInt64) 0 r = 0 := by
        rw [Pi1.Ids.eBits_eq_zero _ _ _ (by omega) (by omega), hl, he]
        simp
      rw [h0, mul_zero]

/-- **The row counts' range checks vanish** on counts in range. -/
theorem countZerosE_zero : ∀ (hs vs : List Nat), (∀ p ∈ hs.zip vs, p.1 ≤ 31 ∧ p.2 ≤ 2 ^ p.1) →
    ∀ z ∈ countZerosE hs (vs.map fun v ↦ eK v.toUInt64), z = 0
  | [], _, _ => by simp [countZerosE]
  | _ :: _, [], _ => by simp [countZerosE]
  | r :: hs, v :: vs, h => by
    intro z hz
    simp only [countZerosE, List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    obtain ⟨hr, hv⟩ := h (r, v) (by simp)
    obtain ⟨h1, h2⟩ := count_zeros_of_le hr hv
    rcases hz with (rfl | rfl) | hz
    · exact h1
    · exact h2
    · exact countZerosE_zero hs vs (fun p hp ↦ h p (by simp [hp])) z (by simpa [countZerosE] using hz)

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.runC_counts_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.runC_counts_R
