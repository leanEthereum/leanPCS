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

/-- **The recorder reads a root**: it keeps the cursor as the root's offset, then reads an input node of the 16 bytes
there and one of the 24 after; the cursor moves by 40, and of the rest only the nodes and the roots change. -/
theorem runR_nextRoot {r : Recorder} (hg : Good r) :
    ∃ i1 i2 r', runR (Channel.nextRoot (S := Nat) (M := RecordM)) r = (.ok (i1, i2), r') ∧ Good r' ∧ Le r r' ∧
      r'.cursor = r.cursor + 16 + 24 ∧ r'.roots = r.roots.push r.cursor ∧ r'.zero = r.zero ∧
      r'.state = r.state ∧ r'.absorbed = r.absorbed ∧ r'.nodes[i1]? = some (.input r.cursor 16) ∧
      r'.nodes[i2]? = some (.input (r.cursor + 16) 24) ∧
      valE env r' i1 = rootHeadOfBytes (bytesAt env.stream r.cursor 16) ∧
      valE env r' i2 = scalarOfBytes (bytesAt env.stream (r.cursor + 16) 24) := by
  let c := r.cursor
  let r1 : Recorder := { r with roots := r.roots.push c }
  have hle1 : Le r r1 := ⟨List.prefix_refl _, List.prefix_refl _, by simp [r1]⟩
  obtain ⟨i1, r2, hrun2, hg2, hle2, hfix2, hn1, hv1⟩ := input_spec (env := env) (good_roots hg r1.roots) 16
  let r2' : Recorder := { r2 with cursor := c + 16 }
  obtain ⟨i2, r3, hrun3, hg3, hle3, hfix3, hn2, hv2⟩ := input_spec (env := env) (good_cursor hg2 r2'.cursor) 24
  let r3' : Recorder := { r3 with cursor := c + 16 + 24 }
  have hle23 : Le r2 r3' := ⟨hle3.nodes, hle3.kernels, hle3.roots⟩
  have hi1 := (Array.getElem?_eq_some_iff.mp hn1).1
  refine ⟨i1, i2, r3', ?_, good_cursor hg3 _,
    hle1.trans ((⟨hle2.nodes, hle2.kernels, hle2.roots⟩ : Le r1 r2').trans ⟨hle3.nodes, hle3.kernels, hle3.roots⟩),
    rfl, ?_, by rw [hfix3.zero, hfix2.zero], by rw [hfix3.state, hfix2.state], by rw [hfix3.absorbed, hfix2.absorbed],
    by show r3'.nodes[i1]? = _; rw [getElem?_of_le hle23 hi1, hn1], by show r3'.nodes[i2]? = _; rw [hn2],
    by rw [valE_of_le hg2 hle23 hi1, hv1]; rfl, by rw [valE_cursor, hv2]; rfl⟩
  · change runR (modify (fun r : Recorder ↦ { r with roots := r.roots.push r.cursor }) >>= fun _ ↦
      Record.input 16 >>= fun a ↦ Record.input 24 >>= fun b ↦ Pure.pure (a, b)) r = _
    rw [runR_bind]
    change runR (Record.input 16 >>= fun a ↦ Record.input 24 >>= fun b ↦ Pure.pure (a, b)) r1 = _
    rw [runR_bind, hrun2]
    change runR (Record.input 24 >>= fun b ↦ Pure.pure (i1, b)) r2' = _
    rw [runR_bind, hrun3]
    change (Except.ok (i1, i2), { r3 with cursor := r2'.cursor + 24 }) = _
    rfl
  · show r3.roots = _
    rw [hfix3.roots]
    show r2.roots = _
    rw [hfix2.roots]

/-- **The verifier reads a root** within the stream: the 16 bytes at the cursor as the root's head, the 24 after as its
tail, the cursor moved by 40. -/
theorem readRoot_chanOf {r : Recorder} (hlen : r.cursor + 40 ≤ env.stream.length) :
    (chanOf env r).readRoot = some ((rootHeadOfBytes (bytesAt env.stream r.cursor 16),
      scalarOfBytes (bytesAt env.stream (r.cursor + 16) 24)), { chanOf env r with cursor := r.cursor + 16 + 24 }) := by
  have ht16 : (chanOf env r).take 16 = some ((env.stream.toArray.extract r.cursor (r.cursor + 16)).toList,
      { chanOf env r with cursor := r.cursor + 16 }) := by
    unfold KeccakChannel.take
    rw [ite_pos (by simp [chanOf]; omega)]
    rfl
  have ht24 : ({ chanOf env r with cursor := r.cursor + 16 } : KeccakChannel).take 24 =
      some ((env.stream.toArray.extract (r.cursor + 16) (r.cursor + 16 + 24)).toList,
        { chanOf env r with cursor := r.cursor + 16 + 24 }) := by
    unfold KeccakChannel.take
    rw [ite_pos (by simp [chanOf]; omega)]
    rfl
  unfold KeccakChannel.readRoot KeccakChannel.read
  rw [ht16]
  change Option.map _ (({ chanOf env r with cursor := r.cursor + 16 } : KeccakChannel).take 24) >>= _ = _
  rw [ht24, ← bytesAt_of_le _ (by omega), ← bytesAt_of_le _ (by omega)]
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
  -- The recorder's reads: two nodes of the bytes at the cursor, its offset kept.
  obtain ⟨i1, i2, r', hrunR, hg', hle', hcur, hroots', hz, hs, ha, hn1, hn2, hv1, hv2⟩ := runR_nextRoot (env := env) hg
  rw [runR_bind_ok f (show (runR _ r).1 = .ok (i1, i2) by rw [hrunR]), hrunR]
  dsimp only
  have hi1 : i1 < r'.nodes.size := (Array.getElem?_eq_some_iff.mp hn1).1
  have hi2 : i2 < r'.nodes.size := (Array.getElem?_eq_some_iff.mp hn2).1
  have hrel : Rel.R (valOf env r') (i1, i2)
      (rootHeadOfBytes (bytesAt env.stream r.cursor 16), scalarOfBytes (bytesAt env.stream (r.cursor + 16) 24)) :=
    ⟨⟨by rw [valOf_size hg']; exact hi1, by rw [valOf_v hg']; exact hv1⟩,
      ⟨by rw [valOf_size hg']; exact hi2, by rw [valOf_v hg']; exact hv2⟩⟩
  have hroots : (valOf env r').roots = w.roots ++ [r.cursor] := by
    show r'.roots.toList = _
    rw [hroots', Array.toList_push, hr.2.2]
    rfl
  have htag : Rel.R (valOf env r') (RootTag.mk i1 i2 w.roots.length r.cursor) () :=
    ⟨by rw [hroots]; simp, by rw [valOf_size hg']; exact hi1, by rw [valOf_size hg']; exact hi2, hn1, hn2⟩
  -- The continuation.
  obtain ⟨a', b', hfa, hg4, hle4, hc4, hR4, hab', hQ, hx4⟩ :=
    hf (valOf env r') _ _ r.cursor (hr.toV.trans (valOf_leV hg hle')) hroots hrel htag r' hg' (Val.Le.refl _)
  refine ⟨a', b', hfa, hg4, hle'.trans hle4, by omega, ?_, hab', hQ, ?_⟩
  · apply hRR r.roots.toList r.cursor
    rw [← Array.toList_push, ← hroots']
    exact hR4
  -- The verifier reads the same bytes, while they are in the stream.
  by_cases hlen : r.cursor + 40 ≤ env.stream.length
  · rcases hx4 with h4 | h4
    · exact Or.inl h4
    right
    have hch : chanOf env r' = { chanOf env r with cursor := r.cursor + 16 + 24 } := by
      rw [chanOf_moved hg hle' hz hs ha, hcur]
    rw [runE_bind, nextRoot_eq, runE_read, readRoot_chanOf hlen]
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
