-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Hazard.Tail

/-!
# The recorded graph is the verifier, or the stream is a merge hazard

**`graphOrHazard : GraphOrHazard`**. `record`'s run is the seed's node, the public input's four nodes, `reduceRels`
(`prefixR`), then the tail (`reduce_eq_rels`). The recorder runs alike on every stream:

* on a stream as long as its prefix's reads, the prefix simulates the verifier's (`sim_prefix`), which completes with
  the prefix's facts (`prefixFacts_of_relsWith`), and the recorder's tail runs (`sim_tailT`): `record` is the graph of
  that run;
* on the stream at hand, the graph returns claims only on a stream of its length, which the prefix's reads do not
  pass: the verifier's prefix completes there; at a root of `Z_bad` that is `HazardRun`; otherwise its tail is the
  recorder's (`tailT_eq`) and the graph's checks and claims are the verifier's (`zeros_all`, `claims_eq`).
-/

@[expose] public section

namespace Pi1.Hazard

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Pi1.Graph

/-- **The recorder's prefix** after the seed: the public input's four nodes, then `reduceRels`. -/
def prefixR (shape : Shape) : RecordM (RelsOut Nat) :=
  (List.range 4).mapM (fun k ↦ Record.node (.statement k)) >>= reduceRels shape

theorem sim_prefix (env : Env) (shape : Shape) (hvalid : shape.validate = true) :
    SimG env (valOf env r0) (prefixR shape) (reduceRels (M := ChannelM Id) shape (publicWords env.publicInput))
      (· <+: ·) (fun w o ↦ RootsRead w o.roots) := by
  have hE : reduceRels (M := ChannelM Id) shape (publicWords env.publicInput) =
      (List.range 4).mapM (fun k ↦ (pure (publicWords env.publicInput).toArray[k]! : ChannelM Id E)) >>=
        reduceRels shape := by
    rw [List.mapM_pure, publicWords_map, pure_bind]
  rw [hE]
  exact SimG.bind (SimAt.mapM (fun _ x x' _ hx ↦ by cases Rel.Data.eq hx; exact sim_statement x)
    (rel_data_list (List.range 4))) fun w' a b hw hab ↦ sim_reduceRels shape hvalid hab (by rw [← hw.2.2]; rfl)

/-- `record`'s graph from its run. -/
theorem record_eq (shape : Shape) (setup : LeanPcs.Commitment) :
    record shape setup = match runR (prefixR shape >>= tailOf) r0 with
      | (.ok reduced, r) => ⟨r.nodes, r.zero.toList, [], r.kernels, callWords setup r.roots.toList reduced, r.cursor⟩
      | (.error _, _) => default := by
  have h : runR (do
      let seed ← Record.node .seed
      modify fun r ↦ { r with state := seed }
      let words ← (List.range 4).mapM fun k ↦ Record.node (.statement k)
      reduce shape words : RecordM (Reduced Nat)) start0 = runR (prefixR shape >>= tailOf) r0 := by
    rw [runR_bind, runR_node]
    have h0 : start0.index.get? Node.seed = none := by
      simp only [start0, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty]
    simp only [h0]
    unfold prefixR
    simp only [reduce_eq_rels, bind_assoc]
    rfl
  unfold record
  dsimp only
  rw [← h]
  unfold runR start0
  split
  next result r heq =>
    rw [Id.run, heq]
    cases result <;> rfl

theorem runE_bind_ok {env : Env} {α β : Type} {y : ChannelM Id α} (f : α → ChannelM Id β) {c c' : KeccakChannel}
    {a : α} (h : runE env y c = (.ok a, c')) : runE env (y >>= f) c = runE env (f a) c' := by
  rw [runE_bind, h]

/-- The verifier's prefix on a stream, from the seed. -/
theorem relsWith_eq (π : KeccakState → Id KeccakState) (shape : Shape) (iv pub stream : Bytes) :
    Id.run (relsWith π shape iv pub stream) =
      runE ⟨π, iv, pub, stream⟩ (reduceRels shape (publicWords pub)) (chanOf ⟨π, iv, pub, stream⟩ r0) := by
  rw [← chan_r0]
  rfl

theorem post_tailOf_roots (out : RelsOut Nat) : Post (tailOf (M := RecordM) out) fun red ↦ red.roots = out.roots := by
  unfold tailOf
  exact Post.skip fun _ ↦ Post.skip fun _ ↦ Post.pure' rfl

/-- A graph returns claims only on a stream of its length. -/
theorem runWith_length {g : Spec.Pi1.Graph} {π : KeccakState → Id KeccakState} {iv pub stream : Bytes}
    {cs : List Bytes} (h : Id.run (g.runWith π iv pub stream) = some cs) : stream.length = g.streamLen := by
  by_contra hl
  unfold Graph.runWith at h
  simp [hl] at h

/-- **A recorder's graph is the verifier**, at the end of a run related to the verifier's. -/
theorem graph_claims (env : Env) (shape : Shape) (setup : LeanPcs.Commitment) {red : Reduced Nat} {b : Reduced E}
    {rF : Recorder} (hgF : Good rF) (hrel : Rel.R (valOf env rF) red b) (hroots : RootsRead (valOf env rF) red.roots)
    (hE : runE env (reduce shape (publicWords env.publicInput)) (chanOf env r0) = (.ok b, chanOf env rF)) :
    Id.run ((⟨rF.nodes, rF.zero.toList, [], rF.kernels, callWords setup rF.roots.toList red, rF.cursor⟩ :
      Spec.Pi1.Graph).runWith env.π env.iv env.publicInput env.stream) =
      (accepted (Id.run (reduceWith env.π shape env.iv env.publicInput env.stream))).map (claims setup) := by
  have hEside : Id.run (reduceWith env.π shape env.iv env.publicInput env.stream) =
      runE env (do
        let reduced ← reduce shape (publicWords env.publicInput)
        if (← get).cursor ≠ (← get).stream.size then throw Error.streamNotConsumed
        pure reduced) (chanOf env r0) := by
    rw [← chan_r0]
    rfl
  rw [hEside, runE_bind, hE]
  dsimp only
  have hget : ∀ {α : Type} (f : KeccakChannel → ChannelM Id α) c, runE env (get >>= f) c = runE env (f c) c :=
    fun _ _ ↦ rfl
  rw [hget, hget]
  have hcur : (chanOf env rF).cursor = rF.cursor := rfl
  have hsz : (chanOf env rF).stream.size = env.stream.length := by simp [chanOf]
  simp only [hcur, hsz]
  unfold Graph.runWith
  dsimp only
  by_cases hc : rF.cursor = env.stream.length
  · rw [Graph.ite_neg (by omega), Graph.ite_neg (by omega), runE_pure, foldlM_vals rF.kernels rfl, pure_bind]
    unfold accepted
    dsimp only
    rw [zeros_all]
    by_cases hz : (rF.zero.toList.all fun i ↦ (vals env rF)[i]!.toE == 0) = true
    · simp only [hz, List.all_nil, Bool.and_true, ↓reduceIte, Option.map_some]
      rw [claims_eq hgF setup hrel hroots]
      rfl
    · simp only [hz, List.all_nil, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Option.map_none]
      rfl
  · rw [Graph.ite_pos (by omega), Graph.ite_pos (by omega)]
    rfl

/-- **π1-rec4's recorded graph is its verifier, or the stream is a merge hazard.** -/
theorem graphOrHazard : GraphOrHazard := by
  intro π shape hs setup iv pub stream claims hrun
  have hvalid : shape.validate = true := by
    simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel
  -- The prefix, on a stream as long as its reads: the verifier's completes, with the prefix's facts.
  obtain ⟨outN, outL, hP, hg1, -, -, -, hrelL, -, hxL⟩ :=
    sim_prefix ⟨π, iv, pub, List.replicate (runR (prefixR shape) r0).2.cursor 0⟩ shape hvalid r0 good_r0
      (Val.Le.refl _)
  generalize hr1 : (runR (prefixR shape) r0).2 = r1 at hg1 hrelL hxL
  have hrun1 : runR (prefixR shape) r0 = (.ok outN, r1) := Prod.ext hP hr1
  have hokL : runE ⟨π, iv, pub, List.replicate r1.cursor 0⟩ (reduceRels shape (publicWords pub))
      (chanOf ⟨π, iv, pub, List.replicate r1.cursor 0⟩ r0) =
        (.ok outL, chanOf ⟨π, iv, pub, List.replicate r1.cursor 0⟩ r1) := by
    rcases hxL with h | h
    · have h' : (List.replicate r1.cursor (0 : UInt8)).length < r1.cursor := h
      simp at h'
    · exact h
  have hfL : PrefixFacts shape outL :=
    prefixFacts_of_relsWith hs π iv pub _ outL (by rw [relsWith_eq, hokL])
  -- The tail runs: `record` is the graph of the recorder's run.
  obtain ⟨red, -, htail, -, -, hc2, -, -, -, -⟩ :=
    sim_tailT (env := ⟨π, iv, pub, List.replicate r1.cursor 0⟩) hrelL hfL r1 hg1 (Val.Le.refl _)
  generalize hr2 : (runR (tailOf outN) r1).2 = r2 at hc2
  have hrunT : runR (tailOf outN) r1 = (.ok red, r2) := Prod.ext htail hr2
  have hrec : record shape setup =
      ⟨r2.nodes, r2.zero.toList, [], r2.kernels, callWords setup r2.roots.toList red, r2.cursor⟩ := by
    rw [record_eq, runR_bind_ok _ hP, hr1, hrunT]
  rw [hrec] at hrun
  have hl : stream.length = r2.cursor := runWith_length hrun
  -- On the stream: the prefix does not read past it.
  obtain ⟨outN', outE, hP', -, -, -, -, hrel, hRR, hx⟩ :=
    sim_prefix ⟨π, iv, pub, stream⟩ shape hvalid r0 good_r0 (Val.Le.refl _)
  rw [hP] at hP'
  cases hP'
  rw [hr1] at hrel hRR hx
  have hok : runE ⟨π, iv, pub, stream⟩ (reduceRels shape (publicWords pub)) (chanOf ⟨π, iv, pub, stream⟩ r0) =
      (.ok outE, chanOf ⟨π, iv, pub, stream⟩ r1) := by
    rcases hx with h | h
    · have h' : stream.length < r1.cursor := h
      omega
    · exact h
  by_cases hz : zbAt shape outE = 0
  · exact Or.inr ⟨outE, by rw [relsWith_eq, hok], hz⟩
  · refine Or.inl ?_
    have hf := prefixFacts_of_relsWith hs π iv pub stream outE (by rw [relsWith_eq, hok])
    obtain ⟨red', b, htail', hg2, hle12, -, hroots12, hrel2, -, hx2⟩ :=
      sim_tailT (env := ⟨π, iv, pub, stream⟩) hrel hf r1 hg1 (Val.Le.refl _)
    rw [hrunT] at htail' hg2 hle12 hroots12 hrel2 hx2
    obtain rfl : red = red' := Except.ok.inj htail'
    have hE2 : runE ⟨π, iv, pub, stream⟩ (tailOf outE) (chanOf ⟨π, iv, pub, stream⟩ r1) =
        (.ok b, chanOf ⟨π, iv, pub, stream⟩ r2) := by
      rcases hx2 with h | h
      · have h' : stream.length < r2.cursor := h
        omega
      · rw [← tailT_eq hrel hf hz]
        exact h
    have hEred : runE ⟨π, iv, pub, stream⟩ (reduce shape (publicWords pub)) (chanOf ⟨π, iv, pub, stream⟩ r0) =
        (.ok b, chanOf ⟨π, iv, pub, stream⟩ r2) := by
      rw [reduce_eq_rels, runE_bind_ok _ hok]
      exact hE2
    have hroots : RootsRead (valOf ⟨π, iv, pub, stream⟩ r2) red.roots := by
      have hR : red.roots = outN.roots := post_tailOf_roots outN r1 red (by rw [hrunT])
      rw [hR]
      obtain ⟨o1, o2, h1, h2⟩ := hRR
      have hle : (valOf ⟨π, iv, pub, stream⟩ r1).Le (valOf ⟨π, iv, pub, stream⟩ r2) :=
        valOf_le hg1 hle12 (Array.toList_inj.mp hroots12.symm)
      exact ⟨o1, o2, Rel.mono hle h1, Rel.mono hle h2⟩
    exact (graph_claims ⟨π, iv, pub, stream⟩ shape setup hg2 hrel2 hroots hEred).symm.trans hrun

end Pi1.Hazard

end

/-- info: 'Pi1.Hazard.graphOrHazard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.graphOrHazard
