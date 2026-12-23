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

/-! ## The challenges -/

/-- The verifier's channel after a challenge of state `s`. -/
def afterChallenge (c : KeccakChannel) (s : Bytes) : KeccakChannel := { c with absorbed := c.cursor, state := s }

/-- **The transcript's step**: a hash node of the state and the bytes since the last challenge, whose value is
Keccak-256's rate on what the verifier's channel absorbs; the state is the hash, the bytes absorbed the cursor. -/
theorem step_spec {r : Recorder} (hg : Good r) :
    ∃ h r1, runR Record.step r = (.ok h, { r1 with state := h, absorbed := r.cursor }) ∧ Good r1 ∧ Le r r1 ∧
      Fixed r r1 ∧ h < r1.nodes.size ∧
      valueAt env r1 h = .rate (keccak256RateWith env.π (chanOf env r).absorbing) := by
  obtain ⟨h, r1, hrun, hn, hg1, hle, hfix, -, hv⟩ :=
    node_spec (env := env) (n := .hash r.state r.absorbed r.cursor) hg
      ⟨fun a ha ↦ by simp only [nodeArgs, List.mem_singleton] at ha; rw [ha]; exact hg.state, by simp⟩
  refine ⟨h, r1, ?_, hg1, hle, hfix, (Array.getElem?_eq_some_iff.mp hn).1, ?_⟩
  · show runR (do
      let r ← (MonadStateOf.get : RecordM Recorder)
      let h ← Record.node (.hash r.state r.absorbed r.cursor)
      modify fun r ↦ { r with state := h, absorbed := r.cursor }
      pure h) r = _
    rw [runR_bind]
    show runR (do
      let h ← Record.node (.hash r.state r.absorbed r.cursor)
      modify fun r ↦ { r with state := h, absorbed := r.cursor }
      pure h) r = _
    rw [runR_bind, hrun]
    dsimp only
    rw [runR_bind]
    show (Except.ok h, { r1 with state := h, absorbed := r1.cursor }) = _
    rw [hfix.cursor]
  · rw [hv]
    simp only [nodeVal, Node.evalWith, KeccakChannel.absorbing, chanOf, extract_toList]
    rfl

theorem good_step {r1 : Recorder} (hg : Good r1) {h : Nat} (hh : h < r1.nodes.size) (a : Nat) :
    Good { r1 with state := h, absorbed := a } :=
  ⟨hg.index, hg.args, hg.kernels, hh, hg.zero, hg.seed⟩

/-- After the step the recorder stands for the verifier's channel after its challenge. -/
theorem chanOf_step {r r1 : Recorder} (hg : Good r) (hle : Le r r1) (hfix : Fixed r r1) {h : Nat}
    (hv : valueAt env r1 h = .rate (keccak256RateWith env.π (chanOf env r).absorbing)) :
    chanOf env { r1 with state := h, absorbed := r.cursor } =
      afterChallenge (chanOf env r) (keccak256With env.π (chanOf env r).absorbing) := by
  have h0 := chanOf_fixed (env := env) hg hle hfix
  have hv1 : valE env { r1 with state := h, absorbed := r.cursor } = valE env r1 := funext (valE_of_nodes rfl rfl)
  have hv2 : valueAt env { r1 with state := h, absorbed := r.cursor } = valueAt env r1 := funext fun i ↦ by
    unfold valueAt; rw [vals_of_nodes (r := r1) (r' := { r1 with state := h, absorbed := r.cursor }) rfl rfl]
  have hz : r1.zero.map (valE env r1) = r.zero.map (valE env r) := by
    have := congrArg KeccakChannel.zeros h0
    simpa [chanOf] using this
  rw [keccak256With_eq]
  generalize (chanOf env r).absorbing = A at hv ⊢
  unfold chanOf afterChallenge
  rw [hv1, hv2]
  simp only [hv, hfix.cursor, hz, Value.bytes]

theorem runE_sample (c : KeccakChannel) :
    runE env (Channel.sample (S := E) (M := ChannelM Id)) c =
      (.ok (challengeOf (keccak256With env.π c.absorbing)), afterChallenge c (keccak256With env.π c.absorbing)) :=
  rfl

theorem runE_sampleNarrow (c : KeccakChannel) :
    runE env (Channel.sampleNarrow (S := E) (M := ChannelM Id)) c =
      (.ok (narrow (challengeOf (keccak256With env.π c.absorbing))),
        afterChallenge c (keccak256With env.π c.absorbing)) := rfl

theorem runE_sampleWide (count : Nat) (c : KeccakChannel) :
    runE env (Channel.sampleWide (S := E) (M := ChannelM Id) count) c =
      (.ok ((List.range count).map (challengeAt (keccak256RateWith env.π c.absorbing))),
        afterChallenge c ((keccak256RateWith env.π c.absorbing).take 32)) := rfl

/-- **A challenge**: the step, then a node of the hash's bytes `8..32` (cut when narrow). -/
theorem sim_challenge (narrowed : Bool) :
    SimAt env w (PM.scalar (do
        let h ← Record.step
        Record.node (if narrowed then Node.narrow h else Node.low h)))
      (if narrowed then Channel.sampleNarrow (S := E) (M := ChannelM Id)
        else Channel.sample (S := E) (M := ChannelM Id)) := by
  intro r hg _ hc
  obtain ⟨h, r1, hstep, hg1, hle1, hfix1, hh, hv1⟩ := step_spec (env := env) hg
  let r2 : Recorder := { r1 with state := h, absorbed := r.cursor }
  have hg2 : Good r2 := good_step hg1 hh _
  have hle2 : Le r r2 := ⟨hle1.nodes, hle1.kernels, hle1.roots⟩
  let X := keccak256RateWith env.π (chanOf env r).absorbing
  have hvh : valueAt env r2 h = .rate X := by
    rw [show valueAt env r2 h = valueAt env r1 h by
      unfold valueAt; rw [vals_of_nodes (r := r1) (r' := r2) rfl rfl], hv1]
  obtain ⟨i, r3, hnode, hn3, hg3, hle3, hfix3, -, hv3⟩ :=
    node_spec (env := env) (n := if narrowed then Node.narrow h else Node.low h) hg2
      ⟨fun a ha ↦ by cases narrowed <;> simp only [nodeArgs, Bool.false_eq_true, ↓reduceIte,
        List.mem_singleton] at ha <;> rw [ha] <;> exact hh, by cases narrowed <;> simp⟩
  have hrun : runP (PM.scalar (env := env) (do
      let h ← Record.step
      Record.node (if narrowed then Node.narrow h else Node.low h))) r = (.ok (i, valE env r3 i), r3) := by
    unfold PM.scalar
    rw [runP_bind, runP_lift, runR_bind, hstep]
    dsimp only
    rw [hnode]
    rfl
  have hval : valE env r3 i = if narrowed then narrow (challengeAt X 0) else challengeAt X 0 := by
    unfold valE
    rw [hv3]
    cases narrowed <;> simp only [nodeVal, Node.evalWith, Bool.false_eq_true, ↓reduceIte] <;>
      rw [show (vals env r2)[h]! = valueAt env r2 h from rfl, hvh] <;> rfl
  have hch : chanOf env r3 = afterChallenge (chanOf env r) (keccak256With env.π (chanOf env r).absorbing) := by
    rw [chanOf_fixed hg2 hle3 hfix3]
    exact chanOf_step hg hle1 hfix1 hv1
  rw [hrun]
  refine ⟨hg3, hle2.trans hle3, by simp [hfix3.roots, hfix1.roots, r2],
    Or.inr ⟨by rw [hfix3.cursor]; show r1.cursor ≤ _; rw [hfix1.cursor]; exact hc, .ok (valE env r3 i), ?_, ?_,
      fun _ _ ↦ trivial⟩⟩
  · rw [hch, hval]
    cases narrowed
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [runE_sample, keccak256With_eq, challengeOf_take]
    · simp only [↓reduceIte]
      rw [runE_sampleNarrow, keccak256With_eq, challengeOf_take]
  · exact ⟨rfl, valOf_v hg3 i, by rw [valOf_size hg3]; exact (Array.getElem?_eq_some_iff.mp hn3).1⟩

theorem sim_sample :
    SimAt env w (Channel.sample (S := Nat × E) (M := PM env)) (Channel.sample (S := E) (M := ChannelM Id)) :=
  sim_challenge (env := env) false

theorem sim_sampleNarrow :
    SimAt env w (Channel.sampleNarrow (S := Nat × E) (M := PM env))
      (Channel.sampleNarrow (S := E) (M := ChannelM Id)) :=
  sim_challenge (env := env) true

/-! ## A wide draw -/

theorem wides_spec {h : Nat} {X : Bytes} : ∀ (ks : List Nat) {r : Recorder}, Good r → h < r.nodes.size →
    valueAt env r h = .rate X →
    ∃ is r', runR (ks.mapM fun k ↦ Record.node (.wide h k)) r = (.ok is, r') ∧ Good r' ∧ Le r r' ∧ Fixed r r' ∧
      List.Forall₂ (fun i k ↦ i < r'.nodes.size ∧ valE env r' i = challengeAt X k) is ks
  | [], r, hg, _, _ => ⟨[], r, rfl, hg, Le.refl r, Fixed.refl r, List.Forall₂.nil⟩
  | k :: ks, r, hg, hh, hX => by
    obtain ⟨i, r1, hrun, hn, hg1, hle1, hfix1, -, hv1⟩ :=
      node_spec (env := env) (n := .wide h k) hg
        ⟨fun a ha ↦ by simp only [nodeArgs, List.mem_singleton] at ha; rw [ha]; exact hh, by simp⟩
    have hh1 : h < r1.nodes.size := Nat.lt_of_lt_of_le hh (by simpa using hle1.nodes.length_le)
    have hX1 : valueAt env r1 h = .rate X := by rw [valueAt_of_le hg hle1 hh, hX]
    obtain ⟨is, r', hrun', hg', hle', hfix', hall⟩ := wides_spec ks hg1 hh1 hX1
    have hi : i < r1.nodes.size := (Array.getElem?_eq_some_iff.mp hn).1
    refine ⟨i :: is, r', ?_, hg', hle1.trans hle', hfix1.trans hfix', List.Forall₂.cons ⟨?_, ?_⟩ hall⟩
    · rw [List.mapM_cons, runR_bind, hrun]
      dsimp only
      rw [runR_bind, hrun']
      rfl
    · exact Nat.lt_of_lt_of_le hi (by simpa using hle'.nodes.length_le)
    · rw [valE_of_le hg1 hle' hi]
      unfold valE
      rw [hv1]
      simp only [nodeVal, Node.evalWith]
      rw [show (vals env r)[h]! = valueAt env r h from rfl, hX]
      rfl

theorem runP_mapM_attach (r : Recorder) : ∀ l : List Nat,
    runP (l.mapM (PM.attach (env := env))) r = (.ok (l.map fun i ↦ (i, valE env r i)), r)
  | [] => rfl
  | i :: l => by
    rw [List.mapM_cons, runP_bind, runP_attach]
    dsimp only
    rw [runP_bind, runP_mapM_attach r l]
    rfl

theorem range_eq_cons {count : Nat} (h : count ≠ 0) : List.range count = 0 :: List.range' 1 (count - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [List.range_eq_range', List.range'_succ]
  rfl

theorem sim_sampleWide (count : Nat) :
    SimAt env w (Channel.sampleWide (S := Nat × E) (M := PM env) count)
      (Channel.sampleWide (S := E) (M := ChannelM Id) count) := by
  have hP : Channel.sampleWide (S := Nat × E) (M := PM env) count = if count = 0 then PM.hazard else
      (PM.lift (Channel.sampleWide (S := Nat) (M := RecordM) count) >>= fun l ↦ l.mapM PM.attach) := rfl
  rw [hP]
  split
  · exact SimAt.hazard
  rename_i hcount
  intro r hg _ hc
  obtain ⟨h, r1, hstep, hg1, hle1, hfix1, hh, hv1⟩ := step_spec (env := env) hg
  let r2 : Recorder := { r1 with state := h, absorbed := r.cursor }
  have hg2 : Good r2 := good_step hg1 hh _
  let X := keccak256RateWith env.π (chanOf env r).absorbing
  have hvh : valueAt env r2 h = .rate X := by
    rw [show valueAt env r2 h = valueAt env r1 h by
      unfold valueAt; rw [vals_of_nodes (r := r1) (r' := r2) rfl rfl], hv1]
  obtain ⟨i0, r3, hnode, hn3, hg3, hle3, hfix3, -, hv3⟩ :=
    node_spec (env := env) (n := .low h) hg2
      ⟨fun a ha ↦ by simp only [nodeArgs, List.mem_singleton] at ha; rw [ha]; exact hh, by simp⟩
  have hi0 : i0 < r3.nodes.size := (Array.getElem?_eq_some_iff.mp hn3).1
  have hh3 : h < r3.nodes.size := Nat.lt_of_lt_of_le hh (by simpa using hle3.nodes.length_le)
  have hX3 : valueAt env r3 h = .rate X := by rw [valueAt_of_le hg2 hle3 hh, hvh]
  obtain ⟨is, r4, hwides, hg4, hle4, hfix4, hall⟩ := wides_spec (env := env) (List.range' 1 (count - 1)) hg3 hh3 hX3
  have hrunR : runR (Channel.sampleWide (S := Nat) (M := RecordM) count) r = (.ok (i0 :: is), r4) := by
    show runR (do
      let h ← Record.step
      pure ((← Record.node (.low h)) :: (← (List.range' 1 (count - 1)).mapM fun k ↦ Record.node (.wide h k)))) r = _
    rw [runR_bind, hstep]
    dsimp only
    rw [runR_bind, hnode]
    dsimp only
    rw [runR_bind, hwides]
    rfl
  have hrun : runP (PM.lift (env := env) (Channel.sampleWide (S := Nat) (M := RecordM) count) >>= fun l ↦
      l.mapM PM.attach) r = (.ok ((i0 :: is).map fun i ↦ (i, valE env r4 i)), r4) := by
    rw [runP_bind, runP_lift, hrunR]
    exact runP_mapM_attach r4 (i0 :: is)
  have hle24 : Le r r4 := (⟨hle1.nodes, hle1.kernels, hle1.roots⟩ : Le r r2).trans (hle3.trans hle4)
  have hch : chanOf env r4 = afterChallenge (chanOf env r) (X.take 32) := by
    rw [chanOf_fixed hg3 hle4 hfix4, chanOf_fixed hg2 hle3 hfix3]
    rw [chanOf_step hg hle1 hfix1 hv1, keccak256With_eq]
  rw [hrun]
  refine ⟨hg4, hle24, by simp [hfix4.roots, hfix3.roots, hfix1.roots, r2],
    Or.inr ⟨?_, .ok ((List.range count).map (challengeAt X)), ?_, ?_, fun _ _ ↦ trivial⟩⟩
  · rw [hfix4.cursor, hfix3.cursor]; show r1.cursor ≤ _; rw [hfix1.cursor]; exact hc
  · rw [runE_sampleWide, hch]
  · show List.Forall₂ _ _ _
    rw [range_eq_cons hcount, List.map_cons, List.map_cons]
    refine List.Forall₂.cons ⟨?_, valOf_v hg4 i0, ?_⟩ ?_
    · rw [valE_of_le hg3 hle4 hi0]
      unfold valE
      rw [hv3]
      simp only [nodeVal, Node.evalWith]
      rw [show (vals env r2)[h]! = valueAt env r2 h from rfl, hvh]
      rfl
    · rw [valOf_size hg4]; exact Nat.lt_of_lt_of_le hi0 (by simpa using hle4.nodes.length_le)
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hall.imp fun i k ⟨hi, hv⟩ ↦ ⟨hv, valOf_v hg4 i, by rw [valOf_size hg4]; exact hi⟩

/-! ## Comparisons -/

theorem same_rel {a : Nat × E} {b : Nat × E} {a' b' : E} (ha : Rel.R w a a') (hb : Rel.R w b b') :
    Channel.same (M := PM env) a b = Channel.same (M := ChannelM Id) a' b' := by
  show (a.2 == b.2) = (a' == b')
  rw [ha.1, hb.1]

end Pi1.Graph

end
