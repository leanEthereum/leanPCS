module

public import Pi1.Graph.GVerifier
public import Pi1.Hazard.Split

/-!
# The recorder simulates the verifier: `reduce` before its merges

`Pi1.Hazard.reduceRels` (`reduce`'s code before `combine`) on the recorder simulates it on `E` (`sim_reduceRels`).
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

/-- **Reading a root**: the recorder and the verifier read the same 40 bytes; the recorder keeps their offset, the
root's nodes read them. -/
theorem SimG.bind_nextRoot {w : Val} {γ δ : Type} [Rel γ δ]
    {f : Nat × Nat → RecordM γ} {g : E × E → ChannelM Id δ}
    {R : List Nat → List Nat → Prop} {Q : Val → γ → Prop}
    (hRR : ∀ l o l', R (l ++ [o]) l' → R l l')
    (hf : ∀ w' a b o, w.LeV w' → w'.roots = w.roots ++ [o] → Rel.R w' a b →
      Rel.R w' (RootTag.mk a.1 a.2 w.roots.length o) () → SimG env w' (f a) (g b) R Q) :
    SimG env w (Channel.nextRoot (S := Nat) (M := RecordM) >>= f)
      (Channel.nextRoot (S := E) (M := ChannelM Id) >>= g) R Q := by
  intro r hg hr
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
  rw [runR_bind_ok f (show (runR _ r).1 = .ok (i1, i2) by rw [hrunR])]
  rw [hrunR]
  dsimp only
  -- The values the nodes take are the bytes read.
  have hv1' : valE env r3' i1 = rootHeadOfBytes (bytesAt env.stream c 16) := by
    rw [valE_of_le hg2 hle23 (Array.getElem?_eq_some_iff.mp hn1).1, hv1]
    rfl
  have hv2' : valE env r3' i2 = scalarOfBytes (bytesAt env.stream (c + 16) 24) := by
    rw [valE_cursor, hv2]
    rfl
  have hi1 : i1 < r3'.nodes.size :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hn1).1 (by simpa using hle23.nodes.length_le)
  have hi2 : i2 < r3'.nodes.size := (Array.getElem?_eq_some_iff.mp hn2).1
  have hrel : Rel.R (valOf env r3') (i1, i2)
      (rootHeadOfBytes (bytesAt env.stream c 16), scalarOfBytes (bytesAt env.stream (c + 16) 24)) :=
    ⟨⟨by rw [valOf_size hg3']; exact hi1, by rw [valOf_v hg3']; exact hv1'⟩,
      ⟨by rw [valOf_size hg3']; exact hi2, by rw [valOf_v hg3']; exact hv2'⟩⟩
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
  obtain ⟨a', b', hfa, hg4, hle4, hc4, hR4, hab', hQ, hx4⟩ :=
    hf (valOf env r3') _ _ c hwv hroots hrel htag r3' hg3' (Val.Le.refl _)
  have hc3 : r.cursor + 16 + 24 ≤ (runR (f (i1, i2)) r3').2.cursor := hc4
  refine ⟨a', b', hfa, hg4, hle03.trans hle4, by omega, ?_, hab', hQ, ?_⟩
  · apply hRR r.roots.toList c
    have : r3'.roots.toList = r.roots.toList ++ [c] := by rw [hr3, Array.toList_push]
    rw [← this]
    exact hR4
  by_cases hlen : r.cursor + 40 ≤ env.stream.length
  · rcases hx4 with h4 | h4
    · exact Or.inl h4
    right
    -- The verifier reads the same bytes.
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
    have hch : chanOf env r3' = { chanOf env r with cursor := c + 16 + 24 } :=
      chanOf_moved hg hle03 (by rw [hfix3.zero, hfix2.zero]) (by rw [hfix3.state, hfix2.state])
        (by rw [hfix3.absorbed, hfix2.absorbed])
    rw [runE_bind, nextRoot_eq, runE_read, hread]
    dsimp only
    rw [← hch]
    exact h4
  · exact Or.inl (by omega)

/-- **The roots read**: `C1`'s root read first, `C2`'s second, their nodes reading the stream at the offsets the
recorder kept. -/
def RootsRead (w : Val) (roots : (Nat × Nat) × (Nat × Nat)) : Prop :=
  ∃ o1 o2, Rel.R w (RootTag.mk roots.1.1 roots.1.2 0 o1) () ∧ Rel.R w (RootTag.mk roots.2.1 roots.2.2 1 o2) ()

/-- What `reduceRels` returns, related fieldwise (the layouts are data). -/
instance : Rel (Pi1.Hazard.RelsOut Nat) (Pi1.Hazard.RelsOut E) where
  R w o o' := Rel.R w o.roots o'.roots ∧ Rel.R w o.oods o'.oods ∧ Rel.R w o.relations o'.relations ∧
    o.layouts = o'.layouts ∧ Rel.R w o.ringMap o'.ringMap ∧ Rel.R w o.rho o'.rho ∧ Rel.R w o.lambda o'.lambda ∧
    Rel.R w o.t o'.t ∧ Rel.R w o.flockPoint o'.flockPoint
  monoV := by
    intro _ _ h _ _ ho
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ho
    exact ⟨Rel.monoV h h1, Rel.monoV h h2, Rel.monoV h h3, h4, Rel.monoV h h5, Rel.monoV h h6, Rel.monoV h h7,
      Rel.monoV h h8, Rel.monoV h h9⟩

/-- **The recorder's `reduceRels` simulates the verifier's**, from no root read: the roots read are `C1`'s and
`C2`'s. -/
theorem sim_reduceRels {w : Val} (shape : Shape) (hvalid : shape.validate = true) {pub : List Nat}
    {pub' : List E} (hpub : Rel.R w pub pub') (hroots : w.roots = []) :
    SimG env w (Pi1.Hazard.reduceRels (M := RecordM) shape pub)
      (Pi1.Hazard.reduceRels (M := ChannelM Id) shape pub') (· <+: ·) (fun w o ↦ RootsRead w o.roots) := by
  unfold Pi1.Hazard.reduceRels
  simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  gop
  refine SimG.bind_nextRoot (fun l o l' h ↦ (List.prefix_append l [o]).trans h)
    fun w2 root root' o1 hw2 hr2 hroot htag1 ↦ ?_
  rw [hroots] at htag1
  replace hroots : w2.roots = [o1] := by rw [hr2, hroots]; rfl
  rel_up hw2
  rel_split
  gauto
  refine SimG.bind_nextRoot (fun l o l' h ↦ (List.prefix_append l [o]).trans h)
    fun w3 root2 root2' o2 hw3 hr3 hroot2 htag2 ↦ ?_
  rw [hroots] at htag2
  replace hroots : w3.roots = [o1, o2] := by rw [hr3, hroots]; rfl
  rel_up hw3
  rel_split
  gauto
  exact SimG.pure (fun l ↦ List.prefix_refl l)
    ⟨by srel, by srel, by srel, rfl, by srel, by srel, by srel, by srel, by srel⟩ fun w' hw' ↦ ⟨o1, o2, Rel.mono hw' htag1, Rel.mono hw' htag2⟩

end Pi1.Graph

end

/-- info: 'Pi1.Graph.sim_reduceRels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Graph.sim_reduceRels
