module

public import Pi1.Proof.FiatShamir.Prog
public import Spec.Pi1.Verifier
public import Pi2.Bytes

/-!
# The writer and the verifier's channel

The prover writes the stream on the verifier's channel (`ChainWriter`). Every byte written is read at once
(`Written`), and a draw hashes the bytes since the last draw (`writeRound`). The verifier reads a whole stream with the
same channel. The reader of a stream at a writer's channel (`readerAt`) is where the verifier stands when it has read
what the writer wrote. It hashes the writer's bytes (`absorbing_readerAt`), so it draws the writer's challenges, and a
read of the next bytes gives what the writer wrote (`take_readerAt`, `read_readerAt`, `readRoot_readerAt`).

At a permutation in `Id`, a chain program's rounds read on the written stream give the writer's messages and
challenges (**`runRoundsW_writeRounds`**), if the layout reads no integer and no scalar before a root and the rounds
require no value zero.
-/

@[expose] public section

namespace Pi1.Proof.Honest

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Scalar Spec.Transcript Pi1.Proof.FiatShamir Pi2.Rounds
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- The channel after `bytes` are written and read (`ChainWriter::send`). -/
def writeBytes (c : KeccakChannel) (bytes : Bytes) : KeccakChannel :=
  { c with stream := c.stream ++ bytes.toArray, cursor := c.cursor + bytes.length }

/-- **Everything written is read**, the writer's invariant. -/
def Written (c : KeccakChannel) : Prop := c.cursor = c.stream.size

/-- **The reader of the stream `S` at the writer's channel `c`**, with the zeros `Z`. -/
def readerAt (c : KeccakChannel) (S : Bytes) (Z : Array E) : KeccakChannel := { c with stream := S.toArray, zeros := Z }

theorem Written.writeBytes {c : KeccakChannel} (h : Written c) (b : Bytes) : Written (writeBytes c b) := by
  unfold Written Honest.writeBytes at *
  simp [h]

theorem stream_writeBytes (c : KeccakChannel) (b : Bytes) :
    (writeBytes c b).stream.toList = c.stream.toList ++ b := by
  simp [writeBytes]

theorem writeBytes_writeBytes (c : KeccakChannel) (a b : Bytes) :
    writeBytes (writeBytes c a) b = writeBytes c (a ++ b) := by
  simp [writeBytes, Nat.add_assoc]

/-- **A challenge's bytes** at the reader are the writer's. -/
theorem absorbing_readerAt {c : KeccakChannel} (h : Written c) (rest : Bytes) (Z : Array E) :
    (readerAt c (c.stream.toList ++ rest) Z).absorbing = c.absorbing := by
  unfold KeccakChannel.absorbing readerAt
  dsimp only
  rw [show (c.stream.toList ++ rest).toArray = c.stream ++ rest.toArray by simp, Array.extract_append, h]
  simp

/-- **The next bytes are the written ones**, and the reader moves to the writer's next channel. -/
theorem take_readerAt {c : KeccakChannel} (h : Written c) (b rest : Bytes) (Z : Array E) :
    (readerAt c (c.stream.toList ++ b ++ rest) Z).take b.length =
      some (b, readerAt (writeBytes c b) ((writeBytes c b).stream.toList ++ rest) Z) := by
  have h' : c.cursor = c.stream.size := h
  unfold KeccakChannel.take readerAt writeBytes
  dsimp only
  rw [show (c.stream.toList ++ b ++ rest).toArray = c.stream ++ b.toArray ++ rest.toArray by simp]
  split_ifs with hc
  · simp [h', Array.extract_append]
  · exact absurd (by simp [h']) hc

/-- **A scalar read** is the written one. -/
theorem read_readerAt {c : KeccakChannel} (h : Written c) (x : E) (rest : Bytes) (Z : Array E) :
    (readerAt c (c.stream.toList ++ Spec.Chain.scalarBytes x ++ rest) Z).read =
      some (x, readerAt (writeBytes c (Spec.Chain.scalarBytes x))
        ((writeBytes c (Spec.Chain.scalarBytes x)).stream.toList ++ rest) Z) := by
  unfold KeccakChannel.read
  rw [← Pi2.Bytes.length_scalarBytes x, take_readerAt h]
  simp [Pi2.Bytes.scalarOfBytes_scalarBytes]

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- A draw at the writer's channel (`sample`, `sample_wide`). -/
def drawWith : Draw → KeccakChannel → m (List E × KeccakChannel)
  | .plain, c => (fun (x, c) ↦ ([x], c)) <$> c.sampleWith π
  | .wide n, c => c.sampleWideWith π n

/-- **A round written** is its root's bytes, its scalars, then its draw (`send_root`, `send`, then `sample` or
`sample_wide`). -/
def writeRound (root : Bytes) (values : List E) (draw : Draw) (c : KeccakChannel) : m (List E × KeccakChannel) :=
  drawWith π draw (writeBytes c (root ++ values.flatMap Spec.Chain.scalarBytes))

end With

/-- **A root read** gives its 40 bytes as the two scalars that `next_root` reads. -/
theorem readRoot_readerAt {c : KeccakChannel} (h : Written c) {root : Bytes} (hr : root.length = 40) (rest : Bytes)
    (Z : Array E) :
    (readerAt c (c.stream.toList ++ root ++ rest) Z).readRoot =
      some (Spec.Pi1.rootHalves root,
        readerAt (writeBytes c root) ((writeBytes c root).stream.toList ++ rest) Z) := by
  unfold KeccakChannel.readRoot
  have e1 : c.stream.toList ++ root ++ rest = c.stream.toList ++ root.take 16 ++ (root.drop 16 ++ rest) := by
    rw [List.append_assoc c.stream.toList (root.take 16), ← List.append_assoc (root.take 16),
      List.take_append_drop, List.append_assoc]
  have l1 : (root.take 16).length = 16 := by simp [hr]
  have t1 := take_readerAt h (root.take 16) (root.drop 16 ++ rest) Z
  rw [l1] at t1
  rw [e1, t1]
  have e2 : (writeBytes c (root.take 16)).stream.toList ++ (root.drop 16 ++ rest) =
      (writeBytes c (root.take 16)).stream.toList ++ root.drop 16 ++ rest := by simp
  have l2 : (root.drop 16).length = 24 := by simp [hr]
  have t2 := take_readerAt (h.writeBytes (root.take 16)) (root.drop 16) rest Z
  rw [l2, writeBytes_writeBytes, List.take_append_drop] at t2
  show (do
    let (tail, c') ← (readerAt (writeBytes c (root.take 16))
      ((writeBytes c (root.take 16)).stream.toList ++ (root.drop 16 ++ rest)) Z).read
    pure ((rootHeadOfBytes (root.take 16), tail), c')) = _
  unfold KeccakChannel.read
  rw [e2, t2, Spec.Pi1.rootHalves, List.take_of_length_le l2.le]
  rfl

/-! ## Rounds read at the writer -/

section Rounds

variable (π : KeccakState → Id KeccakState)

/-- The bytes of scalars. -/
def scalarsBytes (values : List E) : Bytes := values.flatMap Spec.Chain.scalarBytes

theorem nextScalars_succ (n : ℕ) : nextScalars (S := E) (M := ChannelM Id) (n + 1) =
    (do
      let x ← Channel.nextScalar (S := E) (M := ChannelM Id)
      let xs ← nextScalars (S := E) (M := ChannelM Id) n
      pure (x :: xs)) := by
  simp only [nextScalars, List.range_succ_eq_map, List.mapM_cons, List.mapM_map, Function.comp_def]

/-- **Scalars read** are the written ones. -/
theorem runC_nextScalars_readerAt : ∀ (values : List E) (c : KeccakChannel), Written c → ∀ (rest : Bytes)
    (Z : Array E), runC (nextScalars (S := E) (M := ChannelM Id) values.length) π
      (readerAt c (c.stream.toList ++ scalarsBytes values ++ rest) Z) =
    pure (.ok values, readerAt (writeBytes c (scalarsBytes values))
      ((writeBytes c (scalarsBytes values)).stream.toList ++ rest) Z)
  | [], c, _, rest, Z => by simp [scalarsBytes, nextScalars, runC_pure, writeBytes]
  | x :: xs, c, hc, rest, Z => by
    have e : c.stream.toList ++ scalarsBytes (x :: xs) ++ rest =
        c.stream.toList ++ Spec.Chain.scalarBytes x ++ (scalarsBytes xs ++ rest) := by simp [scalarsBytes]
    have ih := runC_nextScalars_readerAt xs (writeBytes c (Spec.Chain.scalarBytes x)) (hc.writeBytes _) rest Z
    rw [stream_writeBytes, List.append_assoc] at ih
    rw [e, List.length_cons, nextScalars_succ, runC_bind, runC_nextScalar, read_readerAt hc, pure_bind]
    dsimp only
    rw [runC_bind, stream_writeBytes, ih, pure_bind]
    dsimp only
    simp only [runC_pure, scalarsBytes, List.flatMap_cons, writeBytes_writeBytes]

theorem drawWith_eq (d : Draw) (c : KeccakChannel) :
    ∃ s : Bytes, Id.run (drawWith π d c) = ((Id.run (drawWith π d c)).1, afterDraw c s) := by
  cases d with
  | plain => exact ⟨_, rfl⟩
  | wide n => exact ⟨_, rfl⟩

/-- **A draw at the reader** is the writer's. -/
theorem runC_draw_readerAt (d : Draw) {c : KeccakChannel} (hc : Written c) (rest : Bytes) (Z : Array E) :
    runC (d.run (m := Id)) π (readerAt c (c.stream.toList ++ rest) Z) =
      pure (.ok (Id.run (drawWith π d c)).1,
        readerAt (Id.run (drawWith π d c)).2 (c.stream.toList ++ rest) Z) := by
  cases d with
  | plain =>
    rw [runC_drawPlain, absorbing_readerAt hc]
    rfl
  | wide n =>
    rw [runC_drawWide, absorbing_readerAt hc]
    rfl

theorem stream_drawWith (d : Draw) (c : KeccakChannel) : (Id.run (drawWith π d c)).2.stream = c.stream := by
  obtain ⟨s, hs⟩ := drawWith_eq π d c
  rw [hs]
  rfl

theorem written_drawWith (d : Draw) {c : KeccakChannel} (hc : Written c) : Written (Id.run (drawWith π d c)).2 := by
  obtain ⟨s, hs⟩ := drawWith_eq π d c
  rw [hs]
  exact hc

/-- The message that a round's root and values are read as. -/
def readMsg (s : RoundSpec) (root : Bytes) (values : List E) : UMsg :=
  (if s.root then some (Spec.Pi1.rootHalves root) else none, values)

/-- **A round's message read at the writer** is the round's root and values as the reader reads them. -/
theorem runC_readRound_written (L : ChainLayout) (j : ℕ) (s : RoundSpec) (hL : L.ints j = 0 ∧ L.pre j = 0)
    (root : Bytes) (values : List E) (hroot : root.length = if s.root then 40 else 0) (hv : values.length = s.nv)
    {c : KeccakChannel} (hc : Written c) (rest : Bytes) (Z : Array E) :
    runC (readRound (m := Id) L j s) π (readerAt c (c.stream.toList ++ root ++ scalarsBytes values ++ rest) Z) =
      pure (.ok (readMsg s root values), readerAt (writeBytes c (root ++ scalarsBytes values))
        ((writeBytes c (root ++ scalarsBytes values)).stream.toList ++ rest) Z) := by
  have hc₁ : Written (writeBytes c root) := hc.writeBytes root
  have hpost := runC_nextScalars_readerAt π values (writeBytes c root) hc₁ rest Z
  rw [stream_writeBytes, writeBytes_writeBytes] at hpost
  unfold readRound
  rw [hL.1, hL.2, List.range_zero, List.mapM_nil, runC_bind, runC_pure, pure_bind]
  dsimp only
  rw [runC_bind, show nextScalars (S := E) (M := ChannelM Id) 0 = pure [] from rfl, runC_pure, pure_bind]
  dsimp only
  cases hs : s.root with
  | true =>
    simp only [hs, ↓reduceIte] at hroot
    simp only [↓reduceIte, Nat.sub_zero]
    rw [runC_bind, runC_map, runC_nextRoot, List.append_assoc (c.stream.toList ++ root),
      readRoot_readerAt hc hroot]
    simp only [map_pure, pure_bind]
    rw [show Except.map some (Except.ok (Spec.Pi1.rootHalves root)) =
      (Except.ok (some (Spec.Pi1.rootHalves root)) : Except Error _) from rfl]
    dsimp only
    rw [runC_bind, ← hv, stream_writeBytes, ← List.append_assoc, hpost, pure_bind]
    simp [readMsg, hs, runC_pure]
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte, List.length_eq_zero_iff] at hroot
    subst hroot
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, runC_bind, runC_pure, pure_bind]
    rw [← hv]
    have h0 : writeBytes c [] = c := by simp [writeBytes]
    rw [h0] at hpost
    simp only [List.append_nil, List.nil_append] at hpost ⊢
    rw [hpost]
    simp [readMsg, hs]

/-- **A round read at the writer.** The reader of the written stream reads the round's message, requires no zero,
draws the writer's challenges and stands at the writer's channel after the round. -/
theorem runRoundsW_cons_written {α : Type} (P : ChainProg α) (L : ChainLayout) (s : RoundSpec) (rs : List RoundSpec)
    (done : Done) (hL : L.ints done.length = 0 ∧ L.pre done.length = 0) (root : Bytes) (values : List E)
    (hroot : root.length = if s.root then 40 else 0) (hv : values.length = s.nv)
    (hz : P.zeros done (readMsg s root values) = []) {c : KeccakChannel} (hc : Written c) (rest : Bytes)
    (Z : Array E) :
    let w := Id.run (writeRound π root values (L.draw done.length) c)
    runC (runRoundsW P L (s :: rs) done) π (readerAt c (w.2.stream.toList ++ rest) Z) =
      runC (runRoundsW P L rs (done ++ [(readMsg s root values, w.1)])) π
        (readerAt w.2 (w.2.stream.toList ++ rest) Z) := by
  intro w
  set c₂ := writeBytes c (root ++ scalarsBytes values)
  have hc₂ : Written c₂ := hc.writeBytes _
  have hw : w.2.stream.toList = c₂.stream.toList := by
    show (Id.run (drawWith π _ _)).2.stream.toList = _
    rw [stream_drawWith]
    rfl
  have e : c₂.stream.toList ++ rest = c.stream.toList ++ root ++ scalarsBytes values ++ rest := by
    simp [c₂, stream_writeBytes]
  rw [hw, runRoundsW_cons, runC_bind, e, runC_readRound_written π L _ s hL root values hroot hv hc, pure_bind]
  dsimp only
  rw [runC_bind, hz, requireZeros_nil, runC_pure, pure_bind]
  dsimp only
  rw [runC_bind, runC_draw_readerAt π _ hc₂, pure_bind]
  dsimp only
  rw [e]
  rfl

theorem written_writeRound (root : Bytes) (values : List E) (d : Draw) {c : KeccakChannel} (hc : Written c) :
    Written (Id.run (writeRound π root values d c)).2 :=
  written_drawWith π d (hc.writeBytes _)

theorem stream_writeRound (root : Bytes) (values : List E) (d : Draw) (c : KeccakChannel) :
    (Id.run (writeRound π root values d c)).2.stream.toList =
      c.stream.toList ++ (root ++ values.flatMap Spec.Chain.scalarBytes) := by
  show (Id.run (drawWith π _ _)).2.stream.toList = _
  rw [stream_drawWith, stream_writeBytes]

end Rounds

/-! ## Rounds with no root, written and read -/

section Many

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **Rounds written** are `n` rounds with no root, round `done.length` with the values `msg done`, drawn by the
layout. -/
def writeRounds (L : ChainLayout) (msg : Done → List E) : ℕ → Done → KeccakChannel → m (Done × KeccakChannel)
  | 0, done, c => pure (done, c)
  | n + 1, done, c => do
    let (chs, c) ← writeRound π [] (msg done) (L.draw done.length) c
    writeRounds L msg n (done ++ [((none, msg done), chs)]) c

end Many

section ManyId

variable (π : KeccakState → Id KeccakState)

theorem written_writeRounds (L : ChainLayout) (msg : Done → List E) :
    ∀ (n : ℕ) (done : Done) (c : KeccakChannel), Written c → Written (Id.run (writeRounds π L msg n done c)).2
  | 0, _, _, hc => hc
  | n + 1, done, _, hc => written_writeRounds L msg n _ _ (written_writeRound π [] (msg done) _ hc)

theorem stream_writeRounds (L : ChainLayout) (msg : Done → List E) :
    ∀ (n : ℕ) (done : Done) (c : KeccakChannel),
      ∃ b, (Id.run (writeRounds π L msg n done c)).2.stream.toList = c.stream.toList ++ b
  | 0, _, _ => ⟨[], by simp [writeRounds]⟩
  | n + 1, done, c => by
    set w₁ := Id.run (writeRound π [] (msg done) (L.draw done.length) c)
    have hw : Id.run (writeRounds π L msg (n + 1) done c) =
        Id.run (writeRounds π L msg n (done ++ [((none, msg done), w₁.1)]) w₁.2) := rfl
    obtain ⟨b, hb⟩ := stream_writeRounds L msg n (done ++ [((none, msg done), w₁.1)]) w₁.2
    refine ⟨[] ++ (msg done).flatMap Spec.Chain.scalarBytes ++ b, ?_⟩
    rw [hw, hb, stream_writeRound, List.append_assoc]

/-- **A transcript's challenges fit the layout** when each round has the challenges of its draw. -/
def DrawsFit (L : ChainLayout) (done : Done) : Prop := ∀ k (h : k < done.length), done[k].2.length = (L.draw k).count

theorem length_drawWith (d : Draw) (c : KeccakChannel) : (Id.run (drawWith π d c)).1.length = d.count := by
  cases d with
  | plain => rfl
  | wide n => simp [drawWith, KeccakChannel.sampleWideWith, Draw.count]

theorem DrawsFit.snoc {L : ChainLayout} {done : Done} (h : DrawsFit L done) (msg : UMsg) {chs : List E}
    (hc : chs.length = (L.draw done.length).count) : DrawsFit L (done ++ [(msg, chs)]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
  · rw [List.getElem_append_left hk]
    exact h k hk
  · simpa using hc

/-- **The transcript written** extends `done` by `n` rounds, its challenges fit the layout, and each new round's
message is `msg` of the rounds before it. -/
theorem writeRounds_fst (L : ChainLayout) (msg : Done → List E) :
    ∀ (n : ℕ) (done : Done) (c : KeccakChannel), DrawsFit L done →
      let D := (Id.run (writeRounds π L msg n done c)).1
      D.length = done.length + n ∧ D.take done.length = done ∧ DrawsFit L D ∧
        ∀ k (h : k < D.length), done.length ≤ k → D[k].1 = (none, msg (D.take k))
  | 0, done, c, hd => ⟨rfl, List.take_length, hd, fun k h hk ↦ absurd h (by simp [writeRounds]; omega)⟩
  | n + 1, done, c, hd => by
    intro D
    set w₁ := Id.run (writeRound π [] (msg done) (L.draw done.length) c)
    have hD : D = (Id.run (writeRounds π L msg n (done ++ [((none, msg done), w₁.1)]) w₁.2)).1 := rfl
    obtain ⟨hlen, htake, hfit, hmsg⟩ := writeRounds_fst L msg n (done ++ [((none, msg done), w₁.1)]) w₁.2
      (hd.snoc (none, msg done)
        (length_drawWith π (L.draw done.length) (writeBytes c ([] ++ (msg done).flatMap Spec.Chain.scalarBytes))))
    rw [← hD] at hlen htake hfit hmsg
    simp only [List.length_append, List.length_singleton] at hlen htake hmsg
    have htake' : D.take done.length = done := by
      have h := congrArg (List.take done.length) htake
      rwa [List.take_take, min_eq_left (Nat.le_succ _), List.take_left' rfl] at h
    refine ⟨by omega, htake', hfit, fun k hk hk' ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hk' with hk' | rfl
    · exact hmsg k hk hk'
    · have he : D[done.length] = ((none, msg done), w₁.1) := by
        have h := congrArg (·[done.length]?) htake
        simp only [List.getElem?_take_of_lt (Nat.lt_succ_self _), List.getElem?_eq_getElem hk] at h
        simpa using h
      rw [he, htake']

/-- **Rounds read at the writer.** The reader of the written stream reads the writer's messages and draws its
challenges, round by round, if the rounds have no root, the layout reads no integer and no scalar before a root, the
program requires no zero in a round, and each message has its round's values. -/
theorem runRoundsW_writeRounds {α : Type} (P : ChainProg α) (L : ChainLayout) (msg : Done → List E)
    (hL : ∀ j, L.ints j = 0 ∧ L.pre j = 0) (hz : ∀ d u, P.zeros d u = []) :
    ∀ (rs : List RoundSpec) (done : Done) (c : KeccakChannel), Written c → DrawsFit L done →
      (∀ s ∈ rs, s.root = false) →
      (∀ i (h : i < rs.length) (d : Done), d.length = done.length + i → DrawsFit L d → (msg d).length = rs[i].nv) →
      ∀ (rest : Bytes) (Z : Array E),
        let w := Id.run (writeRounds π L msg rs.length done c)
        runC (runRoundsW P L rs done) π (readerAt c (w.2.stream.toList ++ rest) Z) =
          pure (.ok w.1, readerAt w.2 (w.2.stream.toList ++ rest) Z)
  | [], done, c, _, _, _, _, rest, Z => rfl
  | s :: rs, done, c, hc, hd, hroot, hv, rest, Z => by
    intro w
    set w₁ := Id.run (writeRound π [] (msg done) (L.draw done.length) c)
    have hw : w = Id.run (writeRounds π L msg rs.length (done ++ [((none, msg done), w₁.1)]) w₁.2) := rfl
    obtain ⟨b, hb⟩ := stream_writeRounds π L msg rs.length (done ++ [((none, msg done), w₁.1)]) w₁.2
    have hs : s.root = false := hroot s List.mem_cons_self
    have hd₁ : DrawsFit L (done ++ [((none, msg done), w₁.1)]) :=
      hd.snoc (none, msg done)
        (length_drawWith π (L.draw done.length) (writeBytes c ([] ++ (msg done).flatMap Spec.Chain.scalarBytes)))
    have ih := runRoundsW_writeRounds P L msg hL hz rs (done ++ [((none, msg done), w₁.1)]) _
      (written_writeRound π [] (msg done) (L.draw done.length) hc) hd₁
      (fun s' hs' ↦ hroot s' (List.mem_cons_of_mem _ hs'))
      (fun i hi d hdl hdf ↦ by
        have := hv (i + 1) (by simp; omega) d (by rw [hdl]; simp; omega) hdf
        simpa using this) rest Z
    rw [← hw] at ih
    rw [hw, hb, List.append_assoc]
    have hmsg : readMsg s [] (msg done) = (none, msg done) := by simp [readMsg, hs]
    have hc' := runRoundsW_cons_written π P L s rs done (hL _) [] (msg done) (by simp [hs])
      (hv 0 (by simp) done (by simp) hd) (by rw [hz]) hc (b ++ rest) Z
    rw [hmsg] at hc'
    rw [hc', ← List.append_assoc, ← hb, ← hw]
    exact ih

end ManyId

end Pi1.Proof.Honest

end
