module

public import Pi1.Graph.GVerifier

/-!
# The paired run simulates the verifier: `reduce`

The roots are the only reads the verifier keeps besides scalars: `C1`'s and `C2`'s, each a node of its first 16 bytes
and one of its last 24, at an offset the recorder keeps (`Recorder.roots`), which the recorded graph's claims read
the root's bytes at. `RootTag` records it of a root, stably; `SimG.bind_nextRoot` reads a root.
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics

variable {env : Env}

/-- **A root read**: its two nodes, which root it is, and its offset in the stream. -/
structure RootTag where
  head : Nat
  tail : Nat
  index : Nat
  offset : Nat

/-- A root read: the recorder kept its offset, and its nodes read the stream there. -/
instance : Rel RootTag Unit where
  R w t _ := w.roots[t.index]? = some t.offset ∧ t.head < w.size ∧ t.tail < w.size ∧
    w.node t.head = some (.input t.offset 16) ∧ w.node t.tail = some (.input (t.offset + 16) 24)
  monoV := by
    intro w w' h t _ ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht
    refine ⟨?_, Nat.lt_of_lt_of_le h2 h.1, Nat.lt_of_lt_of_le h3 h.1, ?_, ?_⟩
    · obtain ⟨l, hl⟩ := h.2.2
      rw [← hl, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1, h1]
    · rw [← (h.2.1 _ h2).2, h4]
    · rw [← (h.2.1 _ h3).2, h5]

theorem node_input_spec {r : Recorder} (hg : Good r) (len : Nat) :
    ∃ i r1, runR (Record.input len) r = (.ok i, { r1 with cursor := r.cursor + len }) ∧ Good r1 ∧ Le r r1 ∧
      Fixed r r1 ∧ r1.nodes[i]? = some (.input r.cursor len) ∧
      valE env r1 i = inputOf (bytesAt env.stream r.cursor len) len := by
  obtain ⟨i, r1, hrun, hn, hg1, hle, hfix, -, hv⟩ :=
    node_spec (env := env) (n := .input r.cursor len) hg ⟨by simp [nodeArgs], by simp⟩
  refine ⟨i, r1, ?_, hg1, hle, hfix, hn, ?_⟩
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

theorem valOf_leV {r r' : Recorder} (hg : Good r) (hle : Le r r') : (valOf env r).LeV (valOf env r') := by
  have hl := hle.nodes.length_le
  simp only [Array.length_toList] at hl
  refine ⟨?_, fun a ha ↦ ?_, ?_⟩
  · simp only [valOf]; omega
  · rw [valOf_size hg] at ha
    refine ⟨?_, ?_⟩
    · simp only [valOf]
      split
      · rfl
      · exact (valE_of_le hg hle ha).symm
    · simp only [valOf]
      exact (getElem?_of_le hle ha).symm
  · exact hle.roots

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

/-- **Reading a root**: the paired run and the verifier read the same 40 bytes; the recorder keeps their offset, the
root's nodes read them. -/
theorem SimG.bind_nextRoot {w : Val} {γ δ : Type} [Rel γ δ]
    {f : (Nat × E) × (Nat × E) → PM env γ} {g : E × E → ChannelM Id δ}
    {R : List Nat → List Nat → Prop} {Q : Val → γ → Prop} (hR : ∀ l, R l l)
    (hRR : ∀ l o l', R (l ++ [o]) l' → R l l')
    (hf : ∀ w' a b o, w.LeV w' → w'.roots = w.roots ++ [o] → Rel.R w' a b →
      Rel.R w' (RootTag.mk a.1.1 a.2.1 w.roots.length o) () → SimG env w' (f a) (g b) R Q) :
    SimG env w (Channel.nextRoot (S := Nat × E) (M := PM env) >>= f)
      (Channel.nextRoot (S := E) (M := ChannelM Id) >>= g) R Q := by
  intro r hg hr hc
  have hP : Channel.nextRoot (S := Nat × E) (M := PM env) = (PM.guard 40 >>= fun _ ↦
      PM.lift (Channel.nextRoot (S := Nat) (M := RecordM)) >>= fun p ↦
        PM.attach p.1 >>= fun a ↦ PM.attach p.2 >>= fun b ↦ Pure.pure (a, b)) := rfl
  rw [hP, runP_bind, runP_bind, runP_guard, runE_bind, nextRoot_eq, runE_read]
  by_cases hlen : r.cursor + 40 ≤ env.stream.length
  · rw [ite_pos hlen]
    dsimp only
    -- The recorder: the offset kept, then the two reads.
    let c := r.cursor
    let r1 : Recorder := { r with roots := r.roots.push c }
    have hg1 : Good r1 := good_roots hg _
    have hle1 : Le r r1 := ⟨List.prefix_refl _, List.prefix_refl _, by simp [r1]⟩
    obtain ⟨i1, r2, hrun2, hg2, hle2, hfix2, hn1, hv1⟩ := node_input_spec (env := env) hg1 16
    let r2' : Recorder := { r2 with cursor := c + 16 }
    have hg2' : Good r2' := good_cursor hg2 _
    obtain ⟨i2, r3, hrun3, hg3, hle3, hfix3, hn2, hv2⟩ := node_input_spec (env := env) hg2' 24
    let r3' : Recorder := { r3 with cursor := c + 16 + 24 }
    have hg3' : Good r3' := good_cursor hg3 _
    have hle23 : Le r2 r3' := ⟨hle3.nodes, hle3.kernels, hle3.roots⟩
    have hle13 : Le r1 r3' :=
      (⟨hle2.nodes, hle2.kernels, hle2.roots⟩ : Le r1 r2').trans ⟨hle3.nodes, hle3.kernels, hle3.roots⟩
    have hle03 : Le r r3' := hle1.trans hle13
    have hrunR : runR (Channel.nextRoot (S := Nat) (M := RecordM)) r = (.ok (i1, i2), r3') := by
      change runR (modify (fun r : Recorder ↦ { r with roots := r.roots.push r.cursor }) >>= fun _ ↦
        Record.input 16 >>= fun a ↦ Record.input 24 >>= fun b ↦ Pure.pure (a, b)) r = _
      rw [runR_bind]
      change runR (Record.input 16 >>= fun a ↦ Record.input 24 >>= fun b ↦ Pure.pure (a, b)) r1 = _
      rw [runR_bind, hrun2]
      change runR (Record.input 24 >>= fun b ↦ Pure.pure (i1, b)) r2' = _
      rw [runR_bind, hrun3]
      change (Except.ok (i1, i2), { r3 with cursor := r2'.cursor + 24 }) = _
      rfl
    rw [runP_bind, runP_lift, hrunR]
    rw [show Except.mapError PError.err (Except.ok (i1, i2) : Except Error (Nat × Nat)) = Except.ok (i1, i2) from rfl]
    dsimp only
    rw [runP_bind, runP_attach]
    dsimp only
    rw [runP_bind, runP_attach]
    dsimp only
    rw [runP_pure]
    dsimp only
    -- The verifier reads the same bytes.
    have hsize : (chanOf env r).stream.size = env.stream.length := by simp [chanOf]
    have ht16 : (chanOf env r).take 16 = some ((env.stream.toArray.extract c (c + 16)).toList,
        { chanOf env r with cursor := c + 16 }) := by
      unfold KeccakChannel.take
      rw [ite_pos (by simp [chanOf]; omega)]
      rfl
    have ht24 : ({ chanOf env r with cursor := c + 16 } : KeccakChannel).take 24 =
        some ((env.stream.toArray.extract (c + 16) (c + 16 + 24)).toList,
          { chanOf env r with cursor := c + 16 + 24 }) := by
      unfold KeccakChannel.take
      rw [ite_pos (by simp [chanOf]; omega)]
      rfl
    have hread : (chanOf env r).readRoot = some ((rootHeadOfBytes (bytesAt env.stream c 16),
        scalarOfBytes (bytesAt env.stream (c + 16) 24)), { chanOf env r with cursor := c + 16 + 24 }) := by
      unfold KeccakChannel.readRoot KeccakChannel.read
      rw [ht16]
      change Option.map _ (({ chanOf env r with cursor := c + 16 } : KeccakChannel).take 24) >>= _ = _
      rw [ht24, ← bytesAt_of_le _ (by omega), ← bytesAt_of_le _ (by omega)]
      rfl
    rw [hread]
    dsimp only
    -- The values attached are the bytes read.
    have hv1' : valE env r3' i1 = rootHeadOfBytes (bytesAt env.stream c 16) := by
      rw [valE_of_le hg2 hle23 (Array.getElem?_eq_some_iff.mp hn1).1, hv1]
      rfl
    have hv2' : valE env r3' i2 = scalarOfBytes (bytesAt env.stream (c + 16) 24) := by
      rw [valE_cursor, hv2]
      rfl
    have hi1 : i1 < r3'.nodes.size :=
      Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hn1).1 (by simpa using hle23.nodes.length_le)
    have hi2 : i2 < r3'.nodes.size := (Array.getElem?_eq_some_iff.mp hn2).1
    have hrel : Rel.R (valOf env r3') ((i1, valE env r3' i1), (i2, valE env r3' i2))
        (rootHeadOfBytes (bytesAt env.stream c 16), scalarOfBytes (bytesAt env.stream (c + 16) 24)) :=
      ⟨⟨hv1', valOf_v hg3' i1, by rw [valOf_size hg3']; exact hi1⟩,
        ⟨hv2', valOf_v hg3' i2, by rw [valOf_size hg3']; exact hi2⟩⟩
    have hr3 : r3'.roots = r.roots.push c := by
      show r3.roots = _
      rw [hfix3.roots]
      show r2.roots = _
      rw [hfix2.roots]
    have hroots : (valOf env r3').roots = w.roots ++ [c] := by
      show r3'.roots.toList = _
      rw [hr3, Array.toList_push, hr.2.2]
      rfl
    have htag : Rel.R (valOf env r3') (RootTag.mk i1 i2 w.roots.length c) () := by
      refine ⟨by rw [hroots]; simp, by rw [valOf_size hg3']; exact hi1, by rw [valOf_size hg3']; exact hi2, ?_, ?_⟩
      · show r3'.nodes[i1]? = _
        rw [getElem?_of_le hle23 (Array.getElem?_eq_some_iff.mp hn1).1, hn1]
      · show r3'.nodes[i2]? = _
        rw [hn2]
    have hwv : w.LeV (valOf env r3') := hr.toV.trans (valOf_leV hg hle03)
    obtain ⟨hg4, hle4, hR4, hx4⟩ := hf (valOf env r3') _ _ c hwv hroots hrel htag r3' hg3' (Val.Le.refl _)
      (by show c + 16 + 24 ≤ _; omega)
    have hch : chanOf env r3' = { chanOf env r with cursor := c + 16 + 24 } :=
      chanOf_moved hg hle03 (by rw [hfix3.zero, hfix2.zero]) (by rw [hfix3.state, hfix2.state])
        (by rw [hfix3.absorbed, hfix2.absorbed])
    rw [← hch]
    refine ⟨hg4, hle03.trans hle4, ?_, hx4⟩
    apply hRR r.roots.toList c
    have : r3'.roots.toList = r.roots.toList ++ [c] := by rw [hr3, Array.toList_push]
    rw [← this]
    exact hR4
  · rw [ite_neg hlen]
    have hread : (chanOf env r).readRoot = none := by
      unfold KeccakChannel.readRoot KeccakChannel.read
      by_cases h16 : r.cursor + 16 ≤ env.stream.length
      · have ht16 : (chanOf env r).take 16 = some ((env.stream.toArray.extract r.cursor (r.cursor + 16)).toList,
            { chanOf env r with cursor := r.cursor + 16 }) := by
          unfold KeccakChannel.take
          rw [ite_pos (by simp [chanOf]; omega)]
          rfl
        have ht24 : ({ chanOf env r with cursor := r.cursor + 16 } : KeccakChannel).take 24 = none := by
          unfold KeccakChannel.take
          rw [ite_neg (by simp [chanOf]; omega)]
        rw [ht16]
        change Option.map _ (({ chanOf env r with cursor := r.cursor + 16 } : KeccakChannel).take 24) >>= _ = _
        rw [ht24]
        rfl
      · have ht16 : (chanOf env r).take 16 = none := by
          unfold KeccakChannel.take
          rw [ite_neg (by simp [chanOf]; omega)]
        rw [ht16]
        rfl
    rw [hread]
    exact ⟨hg, Le.refl r, hR _, Or.inr ⟨hc, .error .streamExhausted, rfl, rfl, fun _ h ↦ by cases h⟩⟩

/-- **What the reduction's roots are**: `C1`'s root read first, `C2`'s second, their nodes reading the stream at the
offsets the recorder kept. -/
def RootsRead (w : Val) (red : Reduced (Nat × E)) : Prop :=
  ∃ o1 o2, Rel.R w (RootTag.mk red.roots.1.1.1 red.roots.1.2.1 0 o1) () ∧
    Rel.R w (RootTag.mk red.roots.2.1.1 red.roots.2.2.1 1 o2) ()

/-- **The paired run of `reduce` simulates the verifier's**, from no root read: the roots read are `C1`'s and `C2`'s. -/
theorem sim_reduce {w : Val} (shape : Shape) (hvalid : shape.validate = true) {pub : List (Nat × E)}
    {pub' : List E} (hpub : Rel.R w pub pub') (hroots : w.roots = []) :
    SimG env w (reduce (M := PM env) shape pub) (reduce (M := ChannelM Id) shape pub') (· <+: ·) RootsRead := by
  unfold reduce
  simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  gop
  refine SimG.bind_nextRoot (fun l ↦ List.prefix_refl l) (fun l o l' h ↦ (List.prefix_append l [o]).trans h)
    fun w2 root root' o1 hw2 hr2 hroot htag1 ↦ ?_
  rw [hroots] at htag1
  replace hroots : w2.roots = [o1] := by rw [hr2, hroots]; rfl
  rel_up hw2
  rel_split
  gauto
  refine SimG.bind_nextRoot (fun l ↦ List.prefix_refl l) (fun l o l' h ↦ (List.prefix_append l [o]).trans h)
    fun w3 root2 root2' o2 hw3 hr3 hroot2 htag2 ↦ ?_
  rw [hroots] at htag2
  replace hroots : w3.roots = [o1, o2] := by rw [hr3, hroots]; rfl
  rel_up hw3
  rel_split
  gauto
  refine SimG.pure (fun l ↦ List.prefix_refl l) ⟨by srel, by srel, by srel, ?_, ?_⟩
    fun w' hw' ↦ ⟨o1, o2, Rel.mono hw' htag1, Rel.mono hw' htag2⟩
  · dsimp only
    simp only [Array.size_push, Nat.add_right_cancel_iff]
    exact rel_arr_size (by assumption)
  · dsimp only

end Pi1.Graph

end
