module

public import Pi1.Graph.Ops

/-!
# The paired run's reads and challenges simulate the verifier's

The stream's scalars and integers (a node at the cursor, its bytes the verifier's while they are in the stream, the
same rejection past its end), and the challenges: the transcript's step is a hash node of the state node and the
bytes read since the last challenge, whose rate is Keccak-256's last state; a challenge is the rate's bytes `8..32`
(`challengeOf` of the digest, the rate's first 32 bytes), a narrow one cut, a wide draw's `k`-th its bytes
`8 + 24k ..`.
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

variable {env : Env} {w : Val}

/-! ## Keccak-256: the digest is the rate's first 32 bytes -/

theorem length_wordBytes (w : UInt64) : (KeccakHash.wordBytes w).length = 8 := by
  simp [KeccakHash.wordBytes]

theorem rateBytes_take (s : KeccakState) :
    (rateBytes s).take 32 =
      KeccakHash.digestBytes #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3] := by
  have h17 : List.range 17 = [0, 1, 2, 3] ++ List.range' 4 13 := by decide
  unfold rateBytes KeccakHash.digestBytes
  rw [h17, List.flatMap_append]
  apply List.take_left'
  simp [length_wordBytes]

theorem keccak256With_eq (π : KeccakState → Id KeccakState) (d : Bytes) :
    keccak256With π d = (keccak256RateWith π d).take 32 :=
  (rateBytes_take _).symm

theorem challengeOf_take (out : Bytes) : challengeOf (out.take 32) = challengeAt out 0 := by
  unfold challengeOf challengeAt
  rw [List.drop_take, List.take_take]
  rfl

/-! ## The stream's bytes -/

theorem extract_toList (l : List UInt8) (a b : Nat) : (l.toArray.extract a b).toList = (l.drop a).take (b - a) := by
  rw [Array.toList_extract]

theorem bytesAt_of_le (l : List UInt8) {a n : Nat} (h : a + n ≤ l.length) :
    bytesAt l a n = (l.toArray.extract a (a + n)).toList := by
  rw [extract_toList, Nat.add_sub_cancel_left]
  unfold bytesAt
  rw [show n - (l.length - a) = 0 by omega, List.replicate_zero, List.append_nil]

/-! ## A read -/

theorem runE_read {α : Type} (f : KeccakChannel → Option (α × KeccakChannel)) (c : KeccakChannel) :
    runE env (ChannelM.read (m := Id) f) c = match f c with
      | some (x, c') => (.ok x, c')
      | none => (.error .streamExhausted, c) := by
  show Id.run (((match f c with
    | some (x, c) => do set c; pure x
    | none => throw Error.streamExhausted : ChannelM Id α).run env.π).run.run c) = _
  cases f c with
  | none => rfl
  | some p => obtain ⟨x, c'⟩ := p; rfl

theorem runP_guard (n : Nat) (r : Recorder) :
    runP (PM.guard (env := env) n) r =
      if r.cursor + n ≤ env.stream.length then (.ok (), r) else (.error (.err .streamExhausted), r) := by
  unfold PM.guard
  rw [runP_lift, runR_bind]
  show (Except.mapError PError.err (runR (if r.cursor + n ≤ env.stream.length then pure ()
    else throw Error.streamExhausted : RecordM Unit) r).1, (runR (if r.cursor + n ≤ env.stream.length then pure ()
    else throw Error.streamExhausted : RecordM Unit) r).2) = _
  by_cases h : r.cursor + n ≤ env.stream.length
  · rw [ite_pos h, ite_pos h]; rfl
  · rw [ite_neg h, ite_neg h]; rfl

/-- `Record.input len`: a node at the cursor, then the cursor moved. -/
theorem input_spec {r : Recorder} (hg : Good r) (len : Nat) :
    ∃ i r1, runR (Record.input len) r = (.ok i, { r1 with cursor := r.cursor + len }) ∧ Good r1 ∧ Le r r1 ∧
      Fixed r r1 ∧ i < r1.nodes.size ∧
      valE env r1 i = inputOf (bytesAt env.stream r.cursor len) len := by
  obtain ⟨i, r1, hrun, hn, hg1, hle, hfix, -, hv⟩ :=
    node_spec (env := env) (n := .input r.cursor len) hg ⟨by simp [nodeArgs], by simp⟩
  refine ⟨i, r1, ?_, hg1, hle, hfix, (Array.getElem?_eq_some_iff.mp hn).1, ?_⟩
  · show runR (do
      let i ← Record.node (.input (← (MonadStateOf.get : RecordM Recorder)).cursor len)
      modify fun r ↦ { r with cursor := r.cursor + len }
      pure i) r = _
    rw [runR_bind]
    show runR (do
      let i ← Record.node (.input r.cursor len)
      modify fun r ↦ { r with cursor := r.cursor + len }
      pure i) r = _
    rw [runR_bind, hrun]
    dsimp only
    rw [runR_bind]
    show (Except.ok i, { r1 with cursor := r1.cursor + len }) = _
    rw [hfix.cursor]
  · unfold valE; rw [hv]; rfl

/-- A recorder with only its cursor moved stands for the channel with its cursor moved. -/
theorem chanOf_cursor {r r1 : Recorder} (hg : Good r) (hle : Le r r1) (hfix : Fixed r r1) (n : Nat) :
    chanOf env { r1 with cursor := n } = { chanOf env r with cursor := n } := by
  have h := chanOf_fixed (env := env) hg hle hfix
  have hv : valE env { r1 with cursor := n } = valE env r1 := funext (valE_of_nodes rfl rfl)
  have hv2 : valueAt env { r1 with cursor := n } = valueAt env r1 := funext fun i ↦ by
    unfold valueAt; rw [vals_of_nodes (r := r1) (r' := { r1 with cursor := n }) rfl rfl]
  rw [← h]
  unfold chanOf
  rw [hv, hv2]

theorem good_cursor {r : Recorder} (hg : Good r) (n : Nat) : Good { r with cursor := n } :=
  ⟨hg.index, hg.args, hg.kernels, hg.state, hg.zero, hg.seed⟩

theorem le_cursor {r r1 : Recorder} (hle : Le r r1) (n : Nat) : Le r { r1 with cursor := n } :=
  ⟨hle.nodes, hle.kernels, hle.roots⟩

theorem valE_cursor {r : Recorder} (n i : Nat) : valE env { r with cursor := n } i = valE env r i :=
  valE_of_nodes rfl rfl i

/-- **A read of `len` bytes** of the scalar `f` reads, on both sides: the verifier's `read` of the channel and the
paired guard and input. -/
theorem sim_input {len : Nat} {read : KeccakChannel → Option (E × KeccakChannel)}
    (hread : ∀ c : KeccakChannel, read c = (c.take len).map fun (b, c) ↦ (inputOf b len, c)) :
    SimAt env w (do PM.guard len; PM.scalar (Record.input len)) (ChannelM.read (m := Id) read) := by
  intro r hg _ hc
  have hrunE := runE_read (env := env) read (chanOf env r)
  rw [hread] at hrunE
  rw [runP_bind, runP_guard]
  by_cases hlen : r.cursor + len ≤ env.stream.length
  · obtain ⟨i, r1, hx, hg1, hle, hfix, hi, hv⟩ := input_spec (env := env) hg len
    have hrun : runP (PM.scalar (env := env) (Record.input len)) r =
        (.ok (i, valE env { r1 with cursor := r.cursor + len } i), { r1 with cursor := r.cursor + len }) := by
      unfold PM.scalar
      rw [runP_bind, runP_lift, hx]
      rfl
    rw [ite_pos hlen]
    dsimp only
    rw [hrun]
    refine ⟨good_cursor hg1 _, le_cursor hle _, by simp [hfix.roots], Or.inr ⟨hlen, .ok (inputOf
      (bytesAt env.stream r.cursor len) len), ?_, ?_, fun _ _ ↦ trivial⟩⟩
    · rw [hrunE, chanOf_cursor hg hle hfix]
      have htake : (chanOf env r).take len = some ((env.stream.toArray.extract r.cursor (r.cursor + len)).toList,
          { chanOf env r with cursor := r.cursor + len }) := by
        unfold KeccakChannel.take
        rw [ite_pos (by simp [chanOf]; omega)]
        rfl
      rw [htake, ← bytesAt_of_le _ hlen]
      rfl
    · refine ⟨by rw [valE_cursor, hv], ?_, ?_⟩
      · rw [valOf_v (good_cursor hg1 _), valE_cursor]
      · rw [valOf_size (good_cursor hg1 _)]; exact hi
  · rw [ite_neg hlen]
    dsimp only
    refine ⟨hg, Le.refl r, rfl, Or.inr ⟨hc, .error .streamExhausted, ?_, rfl, fun _ h ↦ by cases h⟩⟩
    rw [hrunE]
    have htake : (chanOf env r).take len = none := by
      unfold KeccakChannel.take
      rw [ite_neg (by simp [chanOf]; omega)]
    rw [htake]
    rfl

theorem sim_nextScalar :
    SimAt env w (Channel.nextScalar (S := Nat × E) (M := PM env))
      (Channel.nextScalar (S := E) (M := ChannelM Id)) :=
  sim_input fun c ↦ by
    unfold KeccakChannel.read inputOf
    rfl

theorem sim_nextInteger (bytes : Nat) :
    SimAt env w (Channel.nextInteger (S := Nat × E) (M := PM env) bytes)
      (Channel.nextInteger (S := E) (M := ChannelM Id) bytes) := by
  have hP : Channel.nextInteger (S := Nat × E) (M := PM env) bytes = if bytes = 16 ∨ bytes = 24 then PM.hazard
      else (do PM.guard bytes; PM.scalar (Record.input bytes)) := rfl
  rw [hP]
  split
  · exact SimAt.hazard
  · rename_i h
    exact sim_input fun c ↦ by
      unfold KeccakChannel.readInteger inputOf
      simp only [show bytes ≠ 24 by omega, show bytes ≠ 16 by omega, ↓reduceIte]

end Pi1.Graph

end
