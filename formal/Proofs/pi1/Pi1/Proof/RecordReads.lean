-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from `Pi1/Graph/Reads.lean` and
-- `Pi1/Graph/Reduce.lean` of `formal/Proofs/pi1` at `9c933c59a`.
module

public import Pi1.Proof.RecordNode

/-!
# The recorder's reads and challenges simulate the verifier's

The stream's scalars (a node at the cursor, its bytes the verifier's while they are in the stream; past its end the
verifier stops and the recorder's cursor is past the end too), and the challenges: the transcript's step is a hash
node of the state node and the bytes read since the last challenge, whose rate is the chain's; a challenge is the
rate's bytes `16..40` (`challengeOf` of the state, the rate's first 40 bytes), a wide draw's `k`-th its bytes
`16 + 24k ..`.

A root is a node of its first 16 bytes and one of its last 24, at an offset of the stream. `NodeIs` records the kind
of a node, stably. `SimG.bind_nextRoot` reads a root, `SimG.bind_const` makes a constant.
-/

@[expose] public section

namespace Pi1.Proof.Record

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Record
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol

variable {env : Env} {w : Val}

/-! ## The chain: the state is the rate's first 40 bytes -/

/-- `chainStateWith` is the first 40 bytes of `chainRateWith`. -/
theorem chainStateWith_eq (π : KeccakState → Id KeccakState) (d : Bytes) :
    chainStateWith π d = (chainRateWith π d).take stateBytes := rfl

/-- The challenge of the first `40` bytes of `out` is the challenge of `out` at `0`. -/
theorem challengeOf_take (out : Bytes) : challengeOf (out.take stateBytes) = challengeAt out 0 := by
  unfold challengeOf challengeAt
  rw [List.drop_take, List.take_take]
  rfl

/-! ## The stream's bytes -/

theorem extract_toList (l : List UInt8) (a b : Nat) : (l.toArray.extract a b).toList = (l.drop a).take (b - a) := by
  rw [Array.toList_extract]

/-- In range, `bytesAt` is the array's `extract`. -/
theorem bytesAt_of_le (l : List UInt8) {a n : Nat} (h : a + n ≤ l.length) :
    bytesAt l a n = (l.toArray.extract a (a + n)).toList := by
  rw [extract_toList, Nat.add_sub_cancel_left]
  unfold bytesAt
  rw [show n - (l.length - a) = 0 by omega, List.replicate_zero, List.append_nil]

/-- The channel's next `n` bytes, when there are `n`, are the stream's from the cursor on. The cursor moves by `n`. -/
theorem channel_take_of_le {c : KeccakChannel} {n : ℕ} (h : c.cursor + n ≤ c.stream.size) :
    c.take n = some ((c.stream.extract c.cursor (c.cursor + n)).toList, { c with cursor := c.cursor + n }) := by
  simp only [KeccakChannel.take, h, ↓reduceIte]

/-- Past the stream's end the channel has no next `n` bytes. -/
theorem chanOf_take_none {env : Env} {r : Recorder} {n : Nat} (h : ¬r.cursor + n ≤ env.stream.length) :
    (chanOf env r).take n = none := by
  unfold KeccakChannel.take
  rw [ite_neg (by simpa [chanOf] using h)]

/-! ## A read -/

/-- A verifier run of a read applies `f`, failing with `streamExhausted` on `none`. -/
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

/-- `Sym.input len`: an input node of the `len` bytes at the cursor, then the cursor moved. -/
theorem input_spec {r : Recorder} (hg : Good r) (len : Nat) :
    ∃ i r1, runR (Sym.input len) r = (.ok i, { r1 with cursor := r.cursor + len }) ∧ Good r1 ∧ Le r r1 ∧
      Fixed r r1 ∧ r1.nodes[i]? = some (.input r.cursor len) ∧
      valE env r1 i = inputOf (bytesAt env.stream r.cursor len) len := by
  obtain ⟨i, r1, hrun, hn, hg1, hle, hfix, -, hv⟩ :=
    node_spec (env := env) (n := .input r.cursor len) hg ⟨by simp [nodeArgs], by simp⟩
  refine ⟨i, r1, ?_, hg1, hle, hfix, hn, ?_⟩
  · show runR (do
      let i ← Sym.node (.input (← (MonadStateOf.get : RecordM Recorder)).cursor len)
      modify fun r ↦ { r with cursor := r.cursor + len }
      pure i) r = _
    rw [runR_bind]
    show runR (do
      let i ← Sym.node (.input r.cursor len)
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

/-- Moving the cursor keeps a recorder good. -/
theorem good_cursor {r : Recorder} (hg : Good r) (n : Nat) : Good { r with cursor := n } :=
  ⟨hg.index, hg.args, hg.kernels, hg.state, hg.zero, hg.seed⟩

theorem le_cursor {r r1 : Recorder} (hle : Le r r1) (n : Nat) : Le r { r1 with cursor := n } :=
  ⟨hle.nodes, hle.kernels⟩

/-- Moving the cursor keeps the nodes' values. -/
theorem valE_cursor {r : Recorder} (n i : Nat) : valE env { r with cursor := n } i = valE env r i :=
  valE_of_nodes rfl rfl i

/-- **A read of `len` bytes** of the scalar `f` reads, on both sides: the verifier's `read` of the channel and the
recorder's input. -/
theorem sim_input {len : Nat} {read : KeccakChannel → Option (E × KeccakChannel)}
    (hread : ∀ c : KeccakChannel, read c = (c.take len).map fun (b, c) ↦ (inputOf b len, c)) :
    SimAt env w (Sym.input len) (ChannelM.read (m := Id) read) := by
  intro r hg _
  obtain ⟨i, r1, hx, hg1, hle, hfix, hi, hv⟩ := input_spec (env := env) hg len
  rw [hx]
  dsimp only
  refine ⟨i, inputOf (bytesAt env.stream r.cursor len) len, rfl, good_cursor hg1 _, le_cursor hle _,
    Nat.le_add_right _ _, ⟨?_, ?_⟩, trivial, ?_⟩
  · rw [valOf_size (good_cursor hg1 _)]; exact (Array.getElem?_eq_some_iff.mp hi).1
  · rw [valOf_v (good_cursor hg1 _), valE_cursor, hv]
  by_cases hlen : r.cursor + len ≤ env.stream.length
  · right
    rw [runE_read, hread, chanOf_cursor hg hle hfix]
    have htake : (chanOf env r).take len = some ((env.stream.toArray.extract r.cursor (r.cursor + len)).toList,
        { chanOf env r with cursor := r.cursor + len }) :=
      channel_take_of_le (by simp [chanOf]; omega)
    rw [htake, ← bytesAt_of_le _ hlen]
    rfl
  · refine Or.inl ⟨by omega, .streamExhausted, ?_⟩
    rw [runE_read, hread, chanOf_take_none hlen]
    rfl

/-- `nextScalar` on the recorder simulates `nextScalar` on `E`. -/
theorem sim_nextScalar :
    SimAt env w (Channel.nextScalar (S := Nat) (M := RecordM)) (Channel.nextScalar (S := E) (M := ChannelM Id)) :=
  sim_input fun c ↦ by
    unfold KeccakChannel.read inputOf
    rfl

/-! ## The challenges -/

/-- The verifier's channel after a challenge of state `s`. -/
def afterChallenge (c : KeccakChannel) (s : Bytes) : KeccakChannel := { c with absorbed := c.cursor, state := s }

/-- **The transcript's step**: a hash node of the state and the bytes since the last challenge, whose value is
the chain sponge's rate on what the verifier's channel absorbs; the state is the hash, the bytes absorbed the cursor. -/
theorem step_spec {r : Recorder} (hg : Good r) :
    ∃ h r1, runR Sym.step r = (.ok h, { r1 with state := h, absorbed := r.cursor }) ∧ Good r1 ∧ Le r r1 ∧
      Fixed r r1 ∧ h < r1.nodes.size ∧
      valueAt env r1 h = .rate (chainRateWith env.π (chanOf env r).absorbing) := by
  obtain ⟨h, r1, hrun, hn, hg1, hle, hfix, -, hv⟩ :=
    node_spec (env := env) (n := .hash r.state r.absorbed r.cursor) hg
      ⟨fun a ha ↦ by simp only [nodeArgs, List.mem_singleton] at ha; rw [ha]; exact hg.state, by simp⟩
  refine ⟨h, r1, ?_, hg1, hle, hfix, (Array.getElem?_eq_some_iff.mp hn).1, ?_⟩
  · show runR (do
      let r ← (MonadStateOf.get : RecordM Recorder)
      let h ← Sym.node (.hash r.state r.absorbed r.cursor)
      modify fun r ↦ { r with state := h, absorbed := r.cursor }
      pure h) r = _
    rw [runR_bind]
    show runR (do
      let h ← Sym.node (.hash r.state r.absorbed r.cursor)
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
    (hv : valueAt env r1 h = .rate (chainRateWith env.π (chanOf env r).absorbing)) :
    chanOf env { r1 with state := h, absorbed := r.cursor } =
      afterChallenge (chanOf env r) (chainStateWith env.π (chanOf env r).absorbing) := by
  have h0 := chanOf_fixed (env := env) hg hle hfix
  have hv1 : valE env { r1 with state := h, absorbed := r.cursor } = valE env r1 := funext (valE_of_nodes rfl rfl)
  have hv2 : valueAt env { r1 with state := h, absorbed := r.cursor } = valueAt env r1 := funext fun i ↦ by
    unfold valueAt; rw [vals_of_nodes (r := r1) (r' := { r1 with state := h, absorbed := r.cursor }) rfl rfl]
  have hz : r1.zero.map (valE env r1) = r.zero.map (valE env r) := by
    have := congrArg KeccakChannel.zeros h0
    simpa [chanOf] using this
  rw [chainStateWith_eq]
  generalize (chanOf env r).absorbing = A at hv ⊢
  unfold chanOf afterChallenge
  rw [hv1, hv2]
  simp only [hv, hfix.cursor, hz, Value.bytes]

theorem runE_sample (c : KeccakChannel) :
    runE env (Channel.sample (S := E) (M := ChannelM Id)) c =
      (.ok (challengeOf (chainStateWith env.π c.absorbing)), afterChallenge c (chainStateWith env.π
        c.absorbing)) :=
  rfl

theorem runE_sampleWide (count : Nat) (c : KeccakChannel) :
    runE env (Channel.sampleWide (S := E) (M := ChannelM Id) count) c =
      (.ok ((List.range count).map (challengeAt (chainRateWith env.π c.absorbing))),
        afterChallenge c ((chainRateWith env.π c.absorbing).take stateBytes)) := rfl

/-- **A challenge** (`sample`): the step, then a node of the hash's bytes `16..40`. -/
theorem sim_sample :
    SimAt env w (Channel.sample (S := Nat) (M := RecordM)) (Channel.sample (S := E) (M := ChannelM Id)) := by
  intro r hg _
  obtain ⟨h, r1, hstep, hg1, hle1, hfix1, hh, hv1⟩ := step_spec (env := env) hg
  let r2 : Recorder := { r1 with state := h, absorbed := r.cursor }
  have hg2 : Good r2 := good_step hg1 hh _
  have hle2 : Le r r2 := ⟨hle1.nodes, hle1.kernels⟩
  let X := chainRateWith env.π (chanOf env r).absorbing
  have hvh : valueAt env r2 h = .rate X := by
    rw [show valueAt env r2 h = valueAt env r1 h by
      unfold valueAt; rw [vals_of_nodes (r := r1) (r' := r2) rfl rfl], hv1]
  obtain ⟨i, r3, hnode, hn3, hg3, hle3, hfix3, -, hv3⟩ :=
    node_spec (env := env) (n := Node.low h) hg2
      ⟨fun a ha ↦ by simp only [nodeArgs, List.mem_singleton] at ha; rw [ha]; exact hh, by simp⟩
  have hrun : runR (Channel.sample (S := Nat) (M := RecordM)) r = (.ok i, r3) := by
    rw [show (Channel.sample (S := Nat) (M := RecordM)) = (do Sym.node (.low (← Sym.step))) from rfl,
      runR_bind, hstep]
    exact hnode
  have hval : valE env r3 i = challengeAt X 0 := by
    unfold valE
    rw [hv3]
    simp only [nodeVal, Node.evalWith]
    rw [show (vals env r2)[h]! = valueAt env r2 h from rfl, hvh]
    rfl
  have hch : chanOf env r3 = afterChallenge (chanOf env r) (chainStateWith env.π (chanOf env r).absorbing) := by
    rw [chanOf_fixed hg2 hle3 hfix3]
    exact chanOf_step hg hle1 hfix1 hv1
  have hcur : r3.cursor = r.cursor := by rw [hfix3.cursor]; show r1.cursor = _; rw [hfix1.cursor]
  rw [hrun]
  dsimp only
  refine ⟨i, valE env r3 i, rfl, hg3, hle2.trans hle3, Nat.le_of_eq hcur.symm,
    ⟨by rw [valOf_size hg3]; exact (Array.getElem?_eq_some_iff.mp hn3).1, valOf_v hg3 i⟩, trivial, Or.inr ?_⟩
  rw [hch, hval, runE_sample, chainStateWith_eq, challengeOf_take]

/-! ## A wide draw -/

theorem wides_spec {h : Nat} {X : Bytes} : ∀ (ks : List Nat) {r : Recorder}, Good r → h < r.nodes.size →
    valueAt env r h = .rate X →
    ∃ is r', runR (ks.mapM fun k ↦ Sym.node (.wide h k)) r = (.ok is, r') ∧ Good r' ∧ Le r r' ∧ Fixed r r' ∧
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

theorem range_eq_cons {count : Nat} (h : count ≠ 0) : List.range count = 0 :: List.range' 1 (count - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [List.range_eq_range', List.range'_succ]
  rfl

/-- A wide draw of at least one challenge. -/
theorem sim_sampleWide (count : Nat) (hcount : count ≠ 0) :
    SimAt env w (Channel.sampleWide (S := Nat) (M := RecordM) count)
      (Channel.sampleWide (S := E) (M := ChannelM Id) count) := by
  intro r hg _
  obtain ⟨h, r1, hstep, hg1, hle1, hfix1, hh, hv1⟩ := step_spec (env := env) hg
  let r2 : Recorder := { r1 with state := h, absorbed := r.cursor }
  have hg2 : Good r2 := good_step hg1 hh _
  let X := chainRateWith env.π (chanOf env r).absorbing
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
      let h ← Sym.step
      pure ((← Sym.node (.low h)) :: (← (List.range' 1 (count - 1)).mapM fun k ↦ Sym.node (.wide h k)))) r = _
    rw [runR_bind, hstep]
    dsimp only
    rw [runR_bind, hnode]
    dsimp only
    rw [runR_bind, hwides]
    rfl
  have hle24 : Le r r4 := (⟨hle1.nodes, hle1.kernels⟩ : Le r r2).trans (hle3.trans hle4)
  have hch : chanOf env r4 = afterChallenge (chanOf env r) (X.take stateBytes) := by
    rw [chanOf_fixed hg3 hle4 hfix4, chanOf_fixed hg2 hle3 hfix3]
    rw [chanOf_step hg hle1 hfix1 hv1, chainStateWith_eq]
  have hcur : r4.cursor = r.cursor := by
    rw [hfix4.cursor, hfix3.cursor]; show r1.cursor = _; rw [hfix1.cursor]
  rw [hrunR]
  dsimp only
  refine ⟨i0 :: is, (List.range count).map (challengeAt X), rfl, hg4, hle24, Nat.le_of_eq hcur.symm, ?_, trivial,
    Or.inr ?_⟩
  · show List.Forall₂ _ _ _
    rw [range_eq_cons hcount, List.map_cons]
    refine List.Forall₂.cons ⟨?_, ?_⟩ ?_
    · rw [valOf_size hg4]; exact Nat.lt_of_lt_of_le hi0 (by simpa using hle4.nodes.length_le)
    · rw [valOf_v hg4, valE_of_le hg3 hle4 hi0]
      unfold valE
      rw [hv3]
      simp only [nodeVal, Node.evalWith]
      rw [show (vals env r2)[h]! = valueAt env r2 h from rfl, hvh]
      rfl
    · rw [List.forall₂_map_right_iff]
      exact hall.imp fun i k ⟨hi, hv⟩ ↦ ⟨by rw [valOf_size hg4]; exact hi, by rw [valOf_v hg4]; exact hv⟩
  · rw [runE_sampleWide, hch]

/-! ## Nodes of a known kind -/

/-- **A node of a known kind**, its index and the node it holds. -/
structure NodeIs where
  index : Nat
  node : Node

/-- Node `index` exists and holds `node`. -/
instance : Rel NodeIs Unit where
  R w t _ := t.index < w.size ∧ w.node t.index = some t.node
  mono := by
    intro w w' h t _ ht
    exact ⟨Nat.lt_of_lt_of_le ht.1 h.1, by rw [← (h.2 _ ht.1).2, ht.2]⟩

/-- A recorder run that keeps the state, the zeros and the bytes absorbed stands for the channel with its cursor
moved. -/
theorem chanOf_moved {r r' : Recorder} (hg : Good r) (hle : Le r r') (hz : r'.zero = r.zero)
    (hs : r'.state = r.state) (ha : r'.absorbed = r.absorbed) :
    chanOf env r' = { chanOf env r with cursor := r'.cursor } := by
  have hz' : r.zero.map (valE env r') = r.zero.map (valE env r) := by
    apply Array.toList_inj.mp
    simp only [Array.toList_map]
    exact List.map_congr_left fun i hi ↦ valE_of_le hg hle (hg.zero i hi)
  unfold chanOf
  rw [hz, hs, ha, valueAt_of_le hg hle hg.state, hz']

theorem good_roots {r : Recorder} (hg : Good r) (roots : Array Nat) : Good { r with roots := roots } :=
  ⟨hg.index, hg.args, hg.kernels, hg.state, hg.zero, hg.seed⟩

theorem nextRoot_eq : Channel.nextRoot (S := E) (M := ChannelM Id) = ChannelM.read (m := Id) KeccakChannel.readRoot :=
  rfl

/-- **The recorder reads a root**, an input node of the 16 bytes at the cursor and one of the 24 after. The cursor
moves by 40, and of the rest only the nodes and the roots change. -/
theorem runR_nextRoot {r : Recorder} (hg : Good r) :
    ∃ i1 i2 r', runR (Channel.nextRoot (S := Nat) (M := RecordM)) r = (.ok (i1, i2), r') ∧ Good r' ∧ Le r r' ∧
      r'.cursor = r.cursor + 16 + 24 ∧ r'.zero = r.zero ∧ r'.state = r.state ∧ r'.absorbed = r.absorbed ∧
      r'.nodes[i1]? = some (.input r.cursor 16) ∧ r'.nodes[i2]? = some (.input (r.cursor + 16) 24) ∧
      valE env r' i1 = rootHeadOfBytes (bytesAt env.stream r.cursor 16) ∧
      valE env r' i2 = scalarOfBytes (bytesAt env.stream (r.cursor + 16) 24) := by
  let c := r.cursor
  let r1 : Recorder := { r with roots := r.roots.push c }
  have hle1 : Le r r1 := ⟨List.prefix_refl _, List.prefix_refl _⟩
  obtain ⟨i1, r2, hrun2, hg2, hle2, hfix2, hn1, hv1⟩ := input_spec (env := env) (good_roots hg r1.roots) 16
  let r2' : Recorder := { r2 with cursor := c + 16 }
  obtain ⟨i2, r3, hrun3, hg3, hle3, hfix3, hn2, hv2⟩ := input_spec (env := env) (good_cursor hg2 r2'.cursor) 24
  let r3' : Recorder := { r3 with cursor := c + 16 + 24 }
  have hle23 : Le r2 r3' := ⟨hle3.nodes, hle3.kernels⟩
  have hi1 := (Array.getElem?_eq_some_iff.mp hn1).1
  refine ⟨i1, i2, r3', ?_, good_cursor hg3 _,
    hle1.trans ((⟨hle2.nodes, hle2.kernels⟩ : Le r1 r2').trans ⟨hle3.nodes, hle3.kernels⟩),
    rfl, by rw [hfix3.zero, hfix2.zero], by rw [hfix3.state, hfix2.state], by rw [hfix3.absorbed, hfix2.absorbed],
    by show r3'.nodes[i1]? = _; rw [getElem?_of_le hle23 hi1, hn1], by show r3'.nodes[i2]? = _; rw [hn2],
    by rw [valE_of_le hg2 hle23 hi1, hv1]; rfl, by rw [valE_cursor, hv2]; rfl⟩
  change runR (modify (fun r : Recorder ↦ { r with roots := r.roots.push r.cursor }) >>= fun _ ↦
    Sym.input 16 >>= fun a ↦ Sym.input 24 >>= fun b ↦ Pure.pure (a, b)) r = _
  rw [runR_bind]
  change runR (Sym.input 16 >>= fun a ↦ Sym.input 24 >>= fun b ↦ Pure.pure (a, b)) r1 = _
  rw [runR_bind, hrun2]
  change runR (Sym.input 24 >>= fun b ↦ Pure.pure (i1, b)) r2' = _
  rw [runR_bind, hrun3]
  change (Except.ok (i1, i2), { r3 with cursor := r2'.cursor + 24 }) = _
  rfl

/-- **The verifier reads a root** within the stream: the 16 bytes at the cursor as the root's head, the 24 after as its
tail, the cursor moved by 40. -/
theorem readRoot_chanOf {r : Recorder} (hlen : r.cursor + 40 ≤ env.stream.length) :
    (chanOf env r).readRoot = some ((rootHeadOfBytes (bytesAt env.stream r.cursor 16),
      scalarOfBytes (bytesAt env.stream (r.cursor + 16) 24)), { chanOf env r with cursor := r.cursor + 16 + 24 }) := by
  have ht16 : (chanOf env r).take 16 = some ((env.stream.toArray.extract r.cursor (r.cursor + 16)).toList,
      { chanOf env r with cursor := r.cursor + 16 }) :=
    channel_take_of_le (by simp [chanOf]; omega)
  have ht24 : ({ chanOf env r with cursor := r.cursor + 16 } : KeccakChannel).take 24 =
      some ((env.stream.toArray.extract (r.cursor + 16) (r.cursor + 16 + 24)).toList,
        { chanOf env r with cursor := r.cursor + 16 + 24 }) :=
    channel_take_of_le (by simp [chanOf]; omega)
  unfold KeccakChannel.readRoot KeccakChannel.read
  rw [ht16]
  change Option.map _ (({ chanOf env r with cursor := r.cursor + 16 } : KeccakChannel).take 24) >>= _ = _
  rw [ht24, ← bytesAt_of_le _ (by omega), ← bytesAt_of_le _ (by omega)]
  rfl

/-- **The verifier reads no root** past the stream's end. -/
theorem readRoot_none {r : Recorder} (hlen : ¬r.cursor + 40 ≤ env.stream.length) : (chanOf env r).readRoot = none := by
  unfold KeccakChannel.readRoot KeccakChannel.read
  by_cases h16 : r.cursor + 16 ≤ env.stream.length
  · rw [channel_take_of_le (by simp [chanOf]; omega)]
    change Option.map _ (({ chanOf env r with cursor := r.cursor + 16 } : KeccakChannel).take 24) >>= _ = _
    rw [show ({ chanOf env r with cursor := r.cursor + 16 } : KeccakChannel).take 24 = none by
      unfold KeccakChannel.take
      rw [ite_neg (by simp [chanOf]; omega)]]
    rfl
  · rw [chanOf_take_none h16]
    rfl

variable {γ δ : Type} [Rel γ δ]

/-- **Reading a root**: the recorder and the verifier read the same 40 bytes; the root's nodes read them. -/
theorem SimG.bind_nextRoot {f : Nat × Nat → RecordM γ} {g : E × E → ChannelM Id δ} {Q : Val → γ → Prop}
    (hf : ∀ w' a b o, w.Le w' → Rel.R w' a b → Rel.R w' (NodeIs.mk a.1 (.input o 16)) () →
      Rel.R w' (NodeIs.mk a.2 (.input (o + 16) 24)) () → SimG env w' (f a) (g b) Q) :
    SimG env w (Channel.nextRoot (S := Nat) (M := RecordM) >>= f)
      (Channel.nextRoot (S := E) (M := ChannelM Id) >>= g) Q := by
  intro r hg hr
  obtain ⟨i1, i2, r', hrunR, hg', hle', hcur, hz, hs, ha, hn1, hn2, hv1, hv2⟩ := runR_nextRoot (env := env) hg
  rw [runR_bind_ok f (show (runR _ r).1 = .ok (i1, i2) by rw [hrunR]), hrunR]
  dsimp only
  have hi1 : i1 < r'.nodes.size := (Array.getElem?_eq_some_iff.mp hn1).1
  have hi2 : i2 < r'.nodes.size := (Array.getElem?_eq_some_iff.mp hn2).1
  have hrel : Rel.R (valOf env r') (i1, i2)
      (rootHeadOfBytes (bytesAt env.stream r.cursor 16), scalarOfBytes (bytesAt env.stream (r.cursor + 16) 24)) :=
    ⟨⟨by rw [valOf_size hg']; exact hi1, by rw [valOf_v hg']; exact hv1⟩,
      ⟨by rw [valOf_size hg']; exact hi2, by rw [valOf_v hg']; exact hv2⟩⟩
  obtain ⟨a', b', hfa, hg4, hle4, hc4, hab', hQ, hx4⟩ :=
    hf (valOf env r') _ _ r.cursor (hr.trans (valOf_le hg hle')) hrel
      ⟨by rw [valOf_size hg']; exact hi1, hn1⟩ ⟨by rw [valOf_size hg']; exact hi2, hn2⟩ r' hg' (Val.Le.refl _)
  refine ⟨a', b', hfa, hg4, hle'.trans hle4, by omega, hab', hQ, ?_⟩
  by_cases hlen : r.cursor + 40 ≤ env.stream.length
  · have hch : chanOf env r' = { chanOf env r with cursor := r.cursor + 16 + 24 } := by
      rw [chanOf_moved hg hle' hz hs ha, hcur]
    have hrun : runE env (Channel.nextRoot (S := E) (M := ChannelM Id) >>= g) (chanOf env r) =
        runE env (g (rootHeadOfBytes (bytesAt env.stream r.cursor 16),
          scalarOfBytes (bytesAt env.stream (r.cursor + 16) 24))) (chanOf env r') := by
      rw [runE_bind, nextRoot_eq, runE_read, readRoot_chanOf hlen, hch]
    rcases hx4 with ⟨h4, e, he⟩ | h4
    · exact Or.inl ⟨h4, e, by rw [hrun]; exact he⟩
    · exact Or.inr (by rw [hrun]; exact h4)
  · refine Or.inl ⟨by omega, .streamExhausted, ?_⟩
    rw [runE_bind, nextRoot_eq, runE_read, readRoot_none hlen]

/-- **Making a constant** gives a constant node. -/
theorem SimG.bind_const (x : E) {f : Nat → RecordM γ} {g : E → ChannelM Id δ} {Q : Val → γ → Prop}
    (hf : ∀ w' a, w.Le w' → Rel.R w' a x → Rel.R w' (NodeIs.mk a (.const x.c0.lane x.c1.lane x.c2.lane)) () →
      SimG env w' (f a) (g x) Q) :
    SimG env w (Channel.const (S := Nat) (M := RecordM) x >>= f)
      (Channel.const (S := E) (M := ChannelM Id) x >>= g) Q := by
  intro r hg hr
  obtain ⟨i, r', hrun, hn, hg', hle, hfix, -, hv⟩ :=
    node_spec (env := env) (n := .const x.c0.lane x.c1.lane x.c2.lane) hg ⟨by simp [nodeArgs], by simp⟩
  have hrun' : runR (Channel.const (S := Nat) (M := RecordM) x) r = (.ok i, r') := hrun
  rw [runR_bind_ok f (show (runR _ r).1 = .ok i by rw [hrun']), hrun']
  dsimp only
  have hi : i < r'.nodes.size := (Array.getElem?_eq_some_iff.mp hn).1
  have hrel : Rel.R (valOf env r') i x :=
    ⟨by rw [valOf_size hg']; exact hi, by
      rw [valOf_v hg']
      unfold valE
      rw [hv]
      simp only [nodeVal, Node.evalWith, eNew_lanes]
      rfl⟩
  obtain ⟨a', b', hfa, hg4, hle4, hc4, hab', hQ, hx4⟩ :=
    hf (valOf env r') _ (hr.trans (valOf_le hg hle)) hrel ⟨by rw [valOf_size hg']; exact hi, hn⟩ r' hg'
      (Val.Le.refl _)
  refine ⟨a', b', hfa, hg4, hle.trans hle4, by rw [← hfix.cursor]; exact hc4, hab', hQ, ?_⟩
  have hrun : runE env (Channel.const (S := E) (M := ChannelM Id) x >>= g) (chanOf env r) =
      runE env (g x) (chanOf env r') := by
    rw [runE_bind, show runE env (Channel.const (S := E) (M := ChannelM Id) x) (chanOf env r) =
      (.ok x, chanOf env r) from rfl, chanOf_fixed hg hle hfix]
  rcases hx4 with ⟨h4, e, he⟩ | h4
  · exact Or.inl ⟨h4, e, by rw [hrun]; exact he⟩
  · exact Or.inr (by rw [hrun]; exact h4)

end Pi1.Proof.Record

end
