-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from `Pi1/Sound/Link/Spec.lean` and
-- `Pi1/Sound/Link/Ok.lean` of `formal/Proofs/pi1` at `9c933c59a`.
module

public import Pi1.Proof.FiatShamir.Prog
public import Pi2.Chain.Defs
public import PcsUse.Rate.Count
public import PcsUse.Rate.Run

/-!
# The reads of a chain program

In round `j`, a chain program reads a chunk of the stream. `parseRound` gives the message of the round from its chunk,
`chunkCommitment` the commitment that the chunk names, and `drawChals` the challenges that a draw reads off its rate
answer. `specOf` is the chain specification of a laid-out chain program.

`Ok p c Post` tells that each successful run of `p` from `c` in a recorded game satisfies `Post`. It composes
(`Ok.bind`). The reads of the channel satisfy it (`ok_nextScalar`, `ok_nextInteger`, `ok_nextRoot`,
`ok_nextScalars`, `ok_readRound`), and so does a draw (`Drawn`, the sponge run of the bytes in the calls).
-/

@[expose] public section

open Security

namespace Pi1.Proof.FiatShamir

open Spec Spec.Pi1 LeanVM.Parameters Pi2.Rounds PcsUse.Rate Pi2.Chain
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec Spec.Pi1 LeanVM.Parameters Pi1.Rounds Pi1.Sound.Code
open PcsUse (Always RunIn FwdIn SpSt always_bind always_pure always_map always_recorded_bind)
open Security.Frame (recorded)

/-! ## The chain specification of a layout -/

/-- The scalars `n` 24-byte groups of `b` are, in order. -/
def scalarsAt (b : Bytes) (n : Nat) : List E :=
  (List.range n).map fun i ↦ scalarOfBytes ((b.drop (24 * i)).take 24)

/-- The integers `n` 4-byte groups of `b` are, big-endian, in limb `0` (`readInteger 4`). -/
def intsAt (b : Bytes) (n : Nat) : List E :=
  (List.range n).map fun i ↦ eK (beWord ((b.drop (4 * i)).take 4))

/-- Where a round's root starts in its chunk: after its integers and its scalars before the root. -/
def rootStart (L : ChainLayout) (j : Nat) : Nat := 4 * L.ints j + 24 * L.pre j

/-- **A round's values read off its chunk**: its integers, its scalars before the root, its scalars after the root. -/
def chunkValues (L : ChainLayout) (j : Nat) (s : RoundSpec) (b : Bytes) : List E :=
  intsAt b (L.ints j) ++ scalarsAt (b.drop (4 * L.ints j)) (L.pre j) ++
    scalarsAt (b.drop (rootStart L j + if s.root then 40 else 0)) (s.nv - L.ints j - L.pre j)

/-- **A round's message read off its chunk** (`readRound`): the root's two scalars (`readRoot`: its bytes `0 … 16`,
then a scalar), if the round has a root, and its values. -/
def parseRound (L : ChainLayout) (j : Nat) (s : RoundSpec) (b : Bytes) : UMsg :=
  (if s.root then
      some (rootHeadOfBytes ((b.drop (rootStart L j)).take 16), scalarOfBytes ((b.drop (rootStart L j + 16)).take 24))
    else none,
    chunkValues L j s b)

/-- **The commitment a round's chunk names**: its root's 40 bytes. -/
def chunkCommitment (L : ChainLayout) (j : Nat) (b : Bytes) : Spec.LeanPcs.Commitment :=
  ⟨Spec.LeanPcs.digestOfBytes ((b.drop (rootStart L j)).take 40)⟩

/-- **The challenges a draw reads off its rate answer.** -/
def drawChals : Draw → RateAns → List E
  | .plain, a => chalsOf 1 a
  | .wide n, a => chalsOf n a

/-- **The chain specification of a laid-out chain program**: its rounds; round `k`'s commitment the one its chunk
names, at the shape `shapes k` (none where the round commits nothing); its values and challenges read as the channel
reads them; the statement a label names. -/
def specOf {St : Type} (rounds : List RoundSpec) (L : ChainLayout) (shapes : Nat → Option Spec.LeanPcs.Shape)
    (label : Bytes → Option St) : ChainSpec St where
  rounds := rounds
  commit k b := (shapes k).map fun sh ↦ (sh, chunkCommitment L k b)
  values k b := chunkValues L k (rounds.getD k ⟨false, 0, 0⟩) b
  chals k a := drawChals (L.draw k) a
  label := label
  shapes := (List.range rounds.length).filterMap shapes

/-- **The opened transcript of a run**: each round's message with its root halves replaced by the words chosen for
it, and its challenges. -/
def openedOf (ws : List (Option Words)) (done : Done) : Op Words :=
  done.zipIdx.map fun ((m, c), k) ↦ ((ws.getD k none, m.2), c)

/-! ## Sponge runs in the calls -/

/-- **The chain's hash of `x` was computed with these calls**: a sponge run of `x ++ [0x02]`'s padding in the log's
transcript, ending at `t`. -/
def Drawn (log : Rpm.Log) (x : Bytes) (t : SpSt) : Prop :=
  RunIn (FwdIn (LeanPcs.commitQueries log)) LeanPcs.pcsKit.iv (LeanPcs.pcsKit.pad.pad (x ++ [LeanPcs.chainTag])) t

theorem Drawn.mono {L L' : Rpm.Log} (hL : ∀ e ∈ LeanPcs.commitQueries L, e ∈ LeanPcs.commitQueries L') {x : Bytes}
    {t : SpSt} (h : Drawn L x t) : Drawn L' x t :=
  RunIn.mono (fun _ hp ↦ FwdIn.mono hL hp) h

theorem Drawn.append_right {L : Rpm.Log} {x : Bytes} {t : SpSt} (h : Drawn L x t) (L' : Rpm.Log) :
    Drawn (L ++ L') x t :=
  h.mono fun e he ↦ by rw [PcsUse.commitQueries_append]; exact List.mem_append_left _ he

theorem Drawn.append_left {L : Rpm.Log} {x : Bytes} {t : SpSt} (h : Drawn L x t) (L' : Rpm.Log) :
    Drawn (L' ++ L) x t :=
  h.mono fun e he ↦ by rw [PcsUse.commitQueries_append]; exact List.mem_append_right _ he

/-! ## Successful runs -/

/-- **What a successful run did**: on every path of the recorded run of `p` from `c` over the model's permutation,
a successful run's value, channel after and calls satisfy `Post`. -/
def Ok {α : Type} (p : ChannelM Rpm.Comp α) (c : KeccakChannel) (Post : α → KeccakChannel → Rpm.Log → Prop) :
    Prop :=
  Always (recorded (runC p Rpm.queryPermutation c)) fun q ↦ ∀ a, q.1.1 = .ok a → Post a q.1.2 q.2

theorem Ok.mono {α : Type} {p : ChannelM Rpm.Comp α} {c : KeccakChannel}
    {P Q : α → KeccakChannel → Rpm.Log → Prop}
    (h : Ok p c P) (hPQ : ∀ a c' L, P a c' L → Q a c' L) : Ok p c Q :=
  Always.mono (fun _ hq a ha ↦ hPQ _ _ _ (hq a ha)) h

/-- `pure a` satisfies a postcondition that holds of `a`, the same channel and no calls. -/
theorem ok_pure {α : Type} (a : α) (c : KeccakChannel) {P : α → KeccakChannel → Rpm.Log → Prop}
    (h : P a c []) :
    Ok (pure a) c P := by
  unfold Ok
  rw [runC_pure, PcsUse.recorded_pure]
  exact always_pure fun b hb ↦ by cases hb; exact h

theorem Ok.bind {α β : Type} {p : ChannelM Rpm.Comp α} {f : α → ChannelM Rpm.Comp β} {c : KeccakChannel}
    {P : α → KeccakChannel → Rpm.Log → Prop} {Q : β → KeccakChannel → Rpm.Log → Prop} (hp : Ok p c P)
    (hf : ∀ a c' L, P a c' L → Ok (f a) c' fun b c'' L' ↦ Q b c'' (L ++ L')) : Ok (p >>= f) c Q := by
  unfold Ok at hp ⊢
  rw [runC_bind]
  refine always_recorded_bind hp fun q hq ↦ ?_
  obtain ⟨⟨r, c'⟩, L⟩ := q
  cases r with
  | error e =>
    show Always (recorded (pure ((Except.error e : Except Error β), c'))) _
    rw [PcsUse.recorded_pure]
    exact always_pure fun b hb ↦ by cases hb
  | ok a => exact hf a c' L (hq a rfl)

/-! ## Reads -/

/-- The stream's next `n` bytes. -/
def bytesAt (c : KeccakChannel) (n : Nat) : Bytes := (c.stream.toList.drop c.cursor).take n

/-- The channel after `n` bytes are read. -/
def advance (c : KeccakChannel) (n : Nat) : KeccakChannel := { c with cursor := c.cursor + n }

theorem take_eq_some {c : KeccakChannel} {n : Nat} {b : Bytes} {c' : KeccakChannel}
    (h : c.take n = some (b, c')) : c.cursor + n ≤ c.stream.size ∧ b = bytesAt c n ∧ c' = advance c n := by
  unfold KeccakChannel.take at h
  split_ifs at h with hle
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  refine ⟨hle, ?_, rfl⟩
  rw [bytesAt, Array.toList_extract, List.extract_eq_take_drop]
  congr 1
  omega

theorem ok_read {α : Type} (f : KeccakChannel → Option (α × KeccakChannel)) (c : KeccakChannel) :
    Ok (ChannelM.read f) c fun a c' _ ↦ f c = some (a, c') := by
  unfold Ok
  rw [runC_read, PcsUse.recorded_pure]
  refine always_pure fun a ha ↦ ?_
  cases h : f c with
  | none => rw [h] at ha; cases ha
  | some p =>
    obtain ⟨x, c'⟩ := p
    rw [h] at ha
    cases ha
    rfl

theorem ok_nextScalar (c : KeccakChannel) :
    Ok (Channel.nextScalar (S := E) (M := ChannelM Rpm.Comp)) c fun x c' _ ↦
      c.cursor + 24 ≤ c.stream.size ∧ x = scalarOfBytes (bytesAt c 24) ∧ c' = advance c 24 :=
  (ok_read KeccakChannel.read c).mono fun x c' _ h ↦ by
    unfold KeccakChannel.read at h
    obtain ⟨⟨b, c₁⟩, hb, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hle, rfl, rfl⟩ := take_eq_some hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨hle, rfl, rfl⟩

theorem ok_nextInteger (c : KeccakChannel) :
    Ok (Channel.nextInteger (S := E) (M := ChannelM Rpm.Comp) 4) c fun x c' _ ↦
      c.cursor + 4 ≤ c.stream.size ∧ x = eK (beWord (bytesAt c 4)) ∧ c' = advance c 4 :=
  (ok_read (·.readInteger 4) c).mono fun x c' _ h ↦ by
    unfold KeccakChannel.readInteger at h
    obtain ⟨⟨b, c₁⟩, hb, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hle, rfl, rfl⟩ := take_eq_some hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨hle, rfl, rfl⟩

theorem bytesAt_advance (c : KeccakChannel) (a n : Nat) : bytesAt (advance c a) n = (bytesAt c (a + n)).drop a := by
  simp only [bytesAt, advance, List.drop_take, List.drop_drop]
  congr 1
  · omega

theorem advance_advance (c : KeccakChannel) (a b : Nat) : advance (advance c a) b = advance c (a + b) := by
  simp only [advance, Nat.add_assoc]

theorem bytesAt_take (c : KeccakChannel) {a n : Nat} (h : a ≤ n) : (bytesAt c n).take a = bytesAt c a := by
  simp only [bytesAt, List.take_take, Nat.min_eq_left h]

theorem ok_nextRoot (c : KeccakChannel) :
    Ok (Channel.nextRoot (S := E) (M := ChannelM Rpm.Comp)) c fun x c' _ ↦
      c.cursor + 40 ≤ c.stream.size ∧
        x = (rootHeadOfBytes ((bytesAt c 40).take 16), scalarOfBytes ((bytesAt c 40).drop 16)) ∧
        c' = advance c 40 :=
  (ok_read KeccakChannel.readRoot c).mono fun x c' _ h ↦ by
    unfold KeccakChannel.readRoot at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨hd, c₁⟩, h1, ⟨tl, c₂⟩, h2, he⟩ := h
    obtain ⟨hle1, rfl, rfl⟩ := take_eq_some h1
    unfold KeccakChannel.read at h2
    obtain ⟨⟨b, c₃⟩, hb, he2⟩ := Option.map_eq_some_iff.mp h2
    obtain ⟨hle2, rfl, rfl⟩ := take_eq_some hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simp only [advance] at hle2
    refine ⟨by omega, ?_, by rw [advance_advance]⟩
    rw [bytesAt_take c (by norm_num : 16 ≤ 40), bytesAt_advance, show (16 : Nat) + 24 = 40 by rfl]

/-! ## Reads of fixed size, rounds' messages -/

/-- A slice within the first `M` bytes is the same slice of the whole list. -/
theorem take_drop_take {l : Bytes} {M a b : Nat} (h : a + b ≤ M) :
    ((l.take M).drop a).take b = (l.drop a).take b := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-- The stream's bytes from the cursor. -/
def rest (c : KeccakChannel) : Bytes := c.stream.toList.drop c.cursor

/-- Advancing the channel by `a` drops `a` bytes of the rest. -/
theorem rest_advance (c : KeccakChannel) (a : Nat) : rest (advance c a) = (rest c).drop a := by
  simp [rest, advance, List.drop_drop, Nat.add_comm]

/-- `bytesAt c n` is the first `n` bytes of the rest of the stream. -/
theorem bytesAt_eq (c : KeccakChannel) (n : Nat) : bytesAt c n = (rest c).take n := rfl

/-- The rest of the stream has `stream.size - cursor` bytes. -/
theorem length_rest (c : KeccakChannel) : (rest c).length = c.stream.size - c.cursor := by
  simp [rest]

/-- `n` reads of `k` bytes each, the value of each a function `g` of its bytes. -/
theorem ok_mapM_read {r : ChannelM Rpm.Comp E} {k : Nat} {g : Bytes → E}
    (hr : ∀ c, Ok r c fun x c' _ ↦ c.cursor + k ≤ c.stream.size ∧ x = g (bytesAt c k) ∧ c' = advance c k) :
    ∀ (n : Nat) (c : KeccakChannel), Ok ((List.range n).mapM fun _ ↦ r) c fun xs c' _ ↦
      k * n ≤ c.stream.size - c.cursor ∧
        xs = (List.range n).map (fun i ↦ g (((rest c).drop (k * i)).take k)) ∧ c' = advance c (k * n)
  | 0, c => ok_pure _ _ ⟨by simp, rfl, by simp [advance]⟩
  | n + 1, c => by
    rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
    refine (hr c).bind fun x c₁ _ ⟨h1, hx, hc₁⟩ ↦ ?_
    subst hc₁ hx
    refine (ok_mapM_read hr n (advance c k)).bind fun xs c₂ _ ⟨h2, hxs, hc₂⟩ ↦ ok_pure _ _ ?_
    subst hc₂ hxs
    simp only [advance] at h2
    refine ⟨by rw [Nat.mul_succ]; omega, ?_, by rw [advance_advance, Nat.mul_succ, Nat.add_comm (k * n)]⟩
    rw [List.map_cons, List.map_map]
    refine congrArg₂ _ (by simp [bytesAt_eq]) (List.map_congr_left fun i _ ↦ ?_)
    simp only [Function.comp_apply, rest_advance, List.drop_drop]
    congr 3
    rw [Nat.mul_succ]
    omega

/-- A successful read of `n` scalars had `24n` bytes left, returns `scalarsAt (rest c) n` and advances the channel by
  `24n` bytes. -/
theorem ok_nextScalars (n : Nat) (c : KeccakChannel) :
    Ok (nextScalars (S := E) (M := ChannelM Rpm.Comp) n) c fun xs c' _ ↦
      24 * n ≤ c.stream.size - c.cursor ∧ xs = scalarsAt (rest c) n ∧ c' = advance c (24 * n) :=
  ok_mapM_read ok_nextScalar n c

theorem ok_nextIntegers (n : Nat) (c : KeccakChannel) :
    Ok ((List.range n).mapM fun _ ↦ Channel.nextInteger (S := E) (M := ChannelM Rpm.Comp) 4) c fun xs c' _ ↦
      4 * n ≤ c.stream.size - c.cursor ∧ xs = intsAt (rest c) n ∧ c' = advance c (4 * n) :=
  ok_mapM_read (g := fun b ↦ eK (beWord b)) ok_nextInteger n c

theorem scalarsAt_drop_take {l : Bytes} {N a n : Nat} (h : a + 24 * n ≤ N) :
    scalarsAt ((l.take N).drop a) n = scalarsAt (l.drop a) n := by
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  rw [List.drop_drop, List.drop_drop, take_drop_take (by nlinarith)]

theorem intsAt_take {l : Bytes} {N n : Nat} (h : 4 * n ≤ N) : intsAt (l.take N) n = intsAt l n := by
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  rw [take_drop_take (by nlinarith)]

/-- **A round's message**: the round's bytes read, parsed by `parseRound`. -/
theorem ok_readRound (L : ChainLayout) (j : Nat) (s : RoundSpec) (hfit : L.ints j + L.pre j ≤ s.nv)
    (c : KeccakChannel) :
    Ok (readRound (m := Rpm.Comp) L j s) c fun msg c' _ ↦
      L.roundBytes j s ≤ c.stream.size - c.cursor ∧ msg = parseRound L j s (bytesAt c (L.roundBytes j s)) ∧
        c' = advance c (L.roundBytes j s) := by
  set R := s.nv - L.ints j - L.pre j with hR
  have hN : L.roundBytes j s = rootStart L j + (if s.root then 40 else 0) + 24 * R := by
    unfold ChainLayout.roundBytes rootStart
    split_ifs <;> omega
  unfold readRound
  refine (ok_nextIntegers _ c).bind fun ints c₁ _ ⟨h1, hi, hc₁⟩ ↦ ?_
  subst hc₁ hi
  refine (ok_nextScalars _ _).bind fun pre c₂ _ ⟨h2, hp, hc₂⟩ ↦ ?_
  subst hc₂ hp
  simp only [rest_advance, advance_advance] at h2 ⊢
  cases hr : s.root with
  | true =>
    simp only [↓reduceIte, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
    refine (ok_nextRoot _).bind fun x c₃ _ ⟨h3, hx, hc₃⟩ ↦ ?_
    subst hc₃ hx
    refine (ok_nextScalars _ _).bind fun post c₅ _ ⟨h5, hq, hc₅⟩ ↦ ok_pure _ _ ?_
    subst hc₅ hq
    simp only [hr, ↓reduceIte] at hN
    simp only [advance] at h2 h3 h5
    refine ⟨by rw [hN]; unfold rootStart; omega, ?_, ?_⟩
    · rw [bytesAt_eq, hN]
      simp only [parseRound, hr, ↓reduceIte, chunkValues, bytesAt_eq, rest_advance, advance_advance]
      refine Prod.ext ?_ ?_
      · simp only [rootStart]
        rw [List.take_take, take_drop_take (by omega), List.drop_take, take_drop_take (by omega), List.drop_drop]
        congr 4
      · rw [intsAt_take (by unfold rootStart; omega), scalarsAt_drop_take (by unfold rootStart; omega),
          scalarsAt_drop_take (by unfold rootStart; omega)]
        rfl
    · rw [hN]
      simp only [advance, rootStart, hR, Nat.add_assoc]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine (ok_nextScalars _ _).bind fun post c₅ _ ⟨h5, hq, hc₅⟩ ↦ ok_pure _ _ ?_
    subst hc₅ hq
    simp only [hr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hN
    simp only [advance] at h2 h5
    refine ⟨by rw [hN]; unfold rootStart; omega, ?_, ?_⟩
    · rw [bytesAt_eq, hN]
      simp only [parseRound, hr, Bool.false_eq_true, ↓reduceIte, chunkValues, rest_advance,
        Nat.add_zero]
      refine Prod.ext rfl ?_
      rw [intsAt_take (by unfold rootStart; omega), scalarsAt_drop_take (by unfold rootStart; omega),
        scalarsAt_drop_take (by unfold rootStart; omega)]
      rfl
    · rw [hN]
      simp only [advance, rootStart, hR, Nat.add_assoc]

end Pi1.Proof.FiatShamir

end
