module

public import Pi1.Graph.Reduce
public import Pi1.Graph.Bytes
public import Spec.Pi1.Data.Graph
public import Spec.Pi1.Data.Graph8
public import Spec.Pi1.Data.Shapes

/-!
# The recorded graph = the verifier

`record shape setup` is the recorder's run of the verifier (the seed's node, the public input's four nodes,
`reduce`). The paired run (`topP`) is the same with each node's value attached and `same` decided by value; it
simulates the verifier on `E` (`sim_top`). The two runs differ only where `same` does, on two nodes of equal values
(`combine`'s merge of equal points): `NoMergeHazard` asks that the paired run record `record`'s graph on the
stream at hand. Under it, the graph's run is the verifier's (`graph_eq_verifier`, `graph_run_eq_verify`).

`GraphsAgree`: `record` at the reference and benchmark shapes is the Rust's recorded graph (`Data/Graph.lean`,
`Data/Graph8.lean`). It is evaluated by `lake exe pi1-differential`, not proved in the kernel (the recorder's hash map
hashes by `mixHash`, which the kernel does not reduce); `data_graph_run_eq_verify` takes it as a hypothesis.
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics

/-- The recorder's start (`record`'s). -/
def start0 : Recorder := ⟨#[], {}, #[], #[], 0, 0, 0, #[]⟩

/-- **The paired run** of `record`'s: the seed's node, the public input's four nodes, `reduce`. -/
def topP (env : Env) (shape : Shape) : PM env (Reduced (Nat × E)) := do
  let seed ← PM.lift (Record.node .seed)
  PM.lift (modify fun r ↦ { r with state := seed } : RecordM Unit)
  let words ← (List.range 4).mapM fun k ↦ PM.scalar (Record.node (.statement k))
  reduce shape words

/-- A paired reduction's nodes. -/
def fstR (red : Reduced (Nat × E)) : Reduced Nat :=
  ⟨((red.roots.1.1.1, red.roots.1.2.1), (red.roots.2.1.1, red.roots.2.2.1)), (red.oods.1.1, red.oods.2.1),
    red.openings.map (fun o ↦ (o.1, o.2.1.map (·.1), o.2.2.1)), red.relations, red.stackVars⟩

/-- **No merge hazard on a stream**: the paired run completes and records the graph `record` records. The two runs
differ only where `same` does (by node in the recorder, by value in the paired run: `combine`'s merge of equal
points), and then in the nodes they make. -/
def NoMergeHazard (env : Env) (shape : Shape) (setup : LeanPcs.Commitment) : Prop :=
  ∃ red rF, runP (topP env shape) start0 = (.ok red, rF) ∧
    record shape setup = ⟨rF.nodes, rF.zero.toList, [], rF.kernels, callWords setup rF.roots.toList (fstR red), rF.cursor⟩

/-! ## The seed -/

/-- The recorder after the seed's node. -/
def r0 : Recorder := ⟨#[.seed], (∅ : Std.HashMap Node Nat).insert .seed 0, #[], #[], 0, 0, 0, #[]⟩

theorem good_r0 : Good r0 := by
  refine ⟨fun n i h ↦ ?_, fun i n h a ha ↦ ?_, fun i k n h ↦ ?_, by decide, by simp [r0], rfl⟩
  · simp only [r0, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty] at h
    split at h
    · rename_i he
      cases Option.some.inj h
      cases (beq_iff_eq.mp he)
      rfl
    · cases h
  · have hi : i = 0 ∧ n = .seed := by
      simp only [r0, List.getElem?_toArray] at h
      rcases i with _ | i
      · exact ⟨rfl, (Option.some.inj h).symm⟩
      · simp at h
    rw [hi.2] at ha
    simp [nodeArgs] at ha
  · have hi : i = 0 ∧ Node.ringWeight k n = .seed := by
      simp only [r0, List.getElem?_toArray] at h
      rcases i with _ | i
      · exact ⟨rfl, (Option.some.inj h).symm⟩
      · simp at h
    cases hi.2

theorem runP_topP (env : Env) (shape : Shape) : runP (topP env shape) start0 =
    runP ((List.range 4).mapM (fun k ↦ PM.scalar (env := env) (Record.node (.statement k))) >>= reduce shape) r0 := by
  unfold topP
  rw [runP_bind, runP_lift, runR_node]
  have h : start0.index.get? Node.seed = none := by
    simp only [start0, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty]
  simp only [h, Except.mapError]
  rw [runP_bind, runP_lift]
  rfl

/-! ## The paired run simulates the verifier -/

variable {env : Env}

theorem sim_statement {w : Val} (k : Nat) :
    SimAt env w (PM.scalar (Record.node (.statement k)))
      (pure (publicWords env.publicInput).toArray[k]! : ChannelM Id E) :=
  sim_scalar fun _ hg _ ↦ makes_node hg ⟨by simp [nodeArgs], by simp⟩ rfl

theorem publicWords_map (pub : Bytes) :
    (List.range 4).map (fun k ↦ (publicWords pub).toArray[k]!) = publicWords pub := by
  simp [publicWords, List.range_succ]

theorem sim_top (shape : Shape) (hvalid : shape.validate = true) :
    SimG env (valOf env r0)
      ((List.range 4).mapM (fun k ↦ PM.scalar (env := env) (Record.node (.statement k))) >>= reduce shape)
      (reduce (M := ChannelM Id) shape (publicWords env.publicInput)) (· <+: ·) RootsRead := by
  have hE : reduce (M := ChannelM Id) shape (publicWords env.publicInput) =
      (List.range 4).mapM (fun k ↦ (pure (publicWords env.publicInput).toArray[k]! : ChannelM Id E)) >>=
        reduce shape := by
    rw [List.mapM_pure, publicWords_map, pure_bind]
  rw [hE]
  refine SimG.bind (fun l ↦ List.prefix_refl l)
    (SimAt.mapM (fun _ x x' _ hx ↦ ?_) (rel_data_list (List.range 4))) fun w' a b hw hab ↦ ?_
  · cases Rel.Data.eq hx
    exact sim_statement x
  · refine sim_reduce shape hvalid hab ?_
    rw [← hw.2.2]
    rfl

/-! ## The claims' bytes -/

/-- **A claim's bytes**: the header, the root's 40 bytes, each element's 24. -/
def claimCanon (root : Bytes) (ood : E) (point : List E) (value : E) : Bytes :=
  [1, point.length.toUInt8] ++ root ++ scalarBytes ood ++ point.flatMap scalarBytes ++ scalarBytes value

theorem claimOf_eq {root : Bytes} (h : root.length = 40) (ood : E) (point : List E) (value : E) :
    claimOf root ood point value = claimCanon root ood point value := by
  have hf : LeanPcs.elementBytes = scalarBytes := funext elementBytes_eq_scalarBytes
  unfold claimOf LeanPcs.claimBytes LeanPcs.Commitment.bytes claimCanon
  rw [digestBytes_digestOfBytes h, hf]
  simp only [List.append_assoc]
  rfl

theorem length_scalarBytes (x : E) : (scalarBytes x).length = 24 := by
  simp [scalarBytes, wordBe]

theorem claimOfWords_eq (r0 r1 o : Bytes) (pts : List Bytes) (v : Bytes) :
    claimOfWords ([r0, r1, o] ++ pts ++ [v]) =
      [1, pts.length.toUInt8] ++ r0 ++ r1.take 8 ++ o.drop 8 ++ pts.flatMap (·.drop 8) ++ v.drop 8 := by
  simp only [List.cons_append, List.nil_append, claimOfWords, List.dropLast_concat, List.getLast?_concat,
    Option.map_some, Option.getD_some]

theorem drop_nodeBytes (x : E) : (List.replicate 8 (0 : UInt8) ++ scalarBytes x).drop 8 = scalarBytes x :=
  List.drop_left' (by simp)

theorem forall₂_map_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ} (hfg : ∀ a b, R a b → f a = g b) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → l.map f = l'.map g
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons h hs => by rw [List.map_cons, List.map_cons, hfg _ _ h, forall₂_map_eq hfg hs]

theorem setup_root0 (setup : LeanPcs.Commitment) :
    beBytes 32 (wordNat ((LeanPcs.digestBytes setup.root).take 32)) = (LeanPcs.digestBytes setup.root).take 32 := by
  have hf := length_digestBytes setup.root
  unfold wordNat
  rw [beBytes_beNat _ 32 (by simp [hf]), show 32 - ((LeanPcs.digestBytes setup.root).take 32).length = 0 by simp [hf],
    List.replicate_zero, List.nil_append]

theorem setup_root1 (setup : LeanPcs.Commitment) :
    (beBytes 32 (wordNat ((LeanPcs.digestBytes setup.root).drop 32 ++ List.replicate 24 0))).take 8 =
      (LeanPcs.digestBytes setup.root).drop 32 := by
  have hf := length_digestBytes setup.root
  unfold wordNat
  rw [beBytes_beNat _ 32 (by simp [hf]),
    show 32 - ((LeanPcs.digestBytes setup.root).drop 32 ++ List.replicate 24 (0 : UInt8)).length = 0 by simp [hf],
    List.replicate_zero, List.nil_append, List.take_left' (by simp [hf])]

theorem setup_ood (x : E) : (beBytes 32 (wordNat (scalarBytes x))).drop 8 = scalarBytes x := by
  unfold wordNat
  rw [beBytes_beNat _ 32 (by simp [length_scalarBytes]), length_scalarBytes]
  exact List.drop_left' (by simp)

theorem rootRead {env : Env} {rF : Recorder} (hg : Good rF) {t : RootTag} (ht : Rel.R (valOf env rF) t ())
    {a b : Nat × E} {a' b' : E} (ha : Rel.R (valOf env rF) a a') (hb : Rel.R (valOf env rF) b b')
    (hta : t.head = a.1) (htb : t.tail = b.1) :
    rootBytes a' b' = bytesAt env.stream t.offset 40 ∧ rF.roots.toList.getD t.index 0 = t.offset := by
  obtain ⟨h1, -, -, h4, h5⟩ := ht
  refine ⟨?_, ?_⟩
  · have hva : a' = rootHeadOfBytes (bytesAt env.stream t.offset 16) := by
      rw [← ha.1, ← ha.2.1, valOf_v hg, ← hta]
      unfold valE
      rw [valueAt_of_node hg h4]
      rfl
    have hvb : b' = scalarOfBytes (bytesAt env.stream (t.offset + 16) 24) := by
      rw [← hb.1, ← hb.2.1, valOf_v hg, ← htb]
      unfold valE
      rw [valueAt_of_node hg h5]
      rfl
    rw [hva, hvb, rootBytes_of_bytes (length_bytesAt _ _ _) (length_bytesAt _ _ _), ← bytesAt_add]
  · have : rF.roots.toList[t.index]? = some t.offset := h1
    rw [List.getD_eq_getElem?_getD, this, Option.getD_some]

theorem forall₂_flatMap_eq {α β γ : Type} {R : α → β → Prop} {f : α → List γ} {g : β → List γ}
    (hfg : ∀ a b, R a b → f a = g b) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → l.flatMap f = l'.flatMap g
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons h hs => by
    rw [List.flatMap_cons, List.flatMap_cons, hfg _ _ h, forall₂_flatMap_eq hfg hs]

theorem scal {env : Env} {rF : Recorder} (hg : Good rF) {a : Nat × E} {y : E} (h : Rel.R (valOf env rF) a y) :
    (vals env rF)[a.1]!.toE = y := by
  rw [← h.1, ← h.2.1, valOf_v hg]
  rfl

theorem words_claim {env : Env} {rF : Recorder} (hg : Good rF) {p : List (Nat × E)} {p' : List E}
    (hp : Rel.R (valOf env rF) p p') {v : Nat × E} {v' : E} (hv : Rel.R (valOf env rF) v v') (r0 r1 o : Word) :
    claimOfWords ((r0 :: r1 :: [] ++ [o] ++ List.map Word.node (p.map (·.1)) ++ [Word.node v.1]).map
        (Word.bytes env.stream (vals env rF))) =
      [1, p'.length.toUInt8] ++ Word.bytes env.stream (vals env rF) r0 ++
        (Word.bytes env.stream (vals env rF) r1).take 8 ++ (Word.bytes env.stream (vals env rF) o).drop 8 ++
        p'.flatMap scalarBytes ++ scalarBytes v' := by
  have e : (r0 :: r1 :: [] ++ [o] ++ List.map Word.node (p.map (·.1)) ++ [Word.node v.1]).map
      (Word.bytes env.stream (vals env rF)) = [Word.bytes env.stream (vals env rF) r0,
        Word.bytes env.stream (vals env rF) r1, Word.bytes env.stream (vals env rF) o] ++
        (p.map fun a ↦ Word.bytes env.stream (vals env rF) (.node a.1)) ++
        [Word.bytes env.stream (vals env rF) (.node v.1)] := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, List.cons_append, List.nil_append,
      Function.comp_def]
  rw [e, claimOfWords_eq, List.length_map, List.Forall₂.length_eq hp, List.flatMap_map]
  have hv' : (Word.bytes env.stream (vals env rF) (.node v.1)).drop 8 = scalarBytes v' := by
    unfold Word.bytes
    rw [drop_nodeBytes, scal hg hv]
  rw [hv', forall₂_flatMap_eq (g := scalarBytes) (fun a a' ha ↦ ?_) hp]
  unfold Word.bytes
  rw [drop_nodeBytes, scal hg ha]

/-- **The graph's claims are the verifier's**, at the end of a paired run related to the verifier's. -/
theorem claims_eq {env : Env} {rF : Recorder} (hg : Good rF) (setup : LeanPcs.Commitment)
    {red : Reduced (Nat × E)} {red' : Reduced E} (h : Rel.R (valOf env rF) red red')
    (hroots : RootsRead (valOf env rF) red) :
    (callWords setup rF.roots.toList (fstR red)).map
        (fun words ↦ claimOfWords (words.map (Word.bytes env.stream (vals env rF)))) = claims setup red' := by
  obtain ⟨o1, o2, ht1, ht2⟩ := hroots
  obtain ⟨⟨⟨hr11, hr12⟩, hr21, hr22⟩, ⟨ho1, ho2⟩, hops, -, -⟩ := h
  obtain ⟨rb1, ri1⟩ := rootRead hg ht1 hr11 hr12 rfl rfl
  obtain ⟨rb2, ri2⟩ := rootRead hg ht2 hr21 hr22 rfl rfl
  unfold callWords claims fstR
  dsimp only
  rw [List.map_map, List.map_map]
  refine forall₂_map_eq (fun op op' hop ↦ ?_) hops
  obtain ⟨c, p, v⟩ := op
  obtain ⟨c', p', v'⟩ := op'
  obtain ⟨hc, hp, hv⟩ := hop
  cases Rel.Data.eq hc
  cases c
  · simp only [Function.comp_def]
    rw [words_claim hg hp hv, claimOf_eq (by rw [rb1]; exact length_bytesAt _ _ _), rb1, ri1]
    have e : bytesAt env.stream o1 40 = bytesAt env.stream o1 32 ++ bytesAt env.stream (o1 + 32) 8 :=
      bytesAt_add _ _ 32 8
    simp only [Word.bytes, claimCanon, drop_nodeBytes, scal hg ho1, take_bytesAt _ _ (by omega : 8 ≤ 32), e,
      List.append_assoc]
  · simp only [Function.comp_def]
    rw [words_claim hg hp hv, claimOf_eq (by rw [rb2]; exact length_bytesAt _ _ _), rb2, ri2]
    have e : bytesAt env.stream o2 40 = bytesAt env.stream o2 32 ++ bytesAt env.stream (o2 + 32) 8 :=
      bytesAt_add _ _ 32 8
    simp only [Word.bytes, claimCanon, drop_nodeBytes, scal hg ho2, take_bytesAt _ _ (by omega : 8 ≤ 32), e,
      List.append_assoc]
  · simp only [Function.comp_def]
    rw [words_claim hg hp hv, claimOf_eq (length_digestBytes _)]
    simp only [Word.bytes, claimCanon, setup_root0, setup_root1, setup_ood, List.append_assoc]
    rw [← List.append_assoc (List.take 32 _), List.take_append_drop]

/-! ## The graph = the verifier -/

theorem chan_r0 (env : Env) :
    KeccakChannel.start (Id.run (seedWith env.π name env.iv env.publicInput)) env.stream = chanOf env r0 := by
  unfold chanOf KeccakChannel.start
  have hv : valueAt env r0 r0.state = .rate (Id.run (keccak256RateWith env.π (name ++ env.iv ++ env.publicInput))) :=
    valueAt_of_node good_r0 (rfl : r0.nodes[0]? = some .seed)
  rw [hv]
  simp only [r0, seedWith, keccak256With_eq, Value.bytes, Array.map_empty]
  rfl

theorem foldlM_vals {env : Env} {rF : Recorder} (kernels : Array (List Nat)) (hk : kernels = rF.kernels)
    (zero nonzero : List Nat) (calls : List (List Word)) (len : Nat) :
    (rF.nodes.foldlM (fun values n ↦ do
      let x ← Node.evalWith env.π ⟨rF.nodes, zero, nonzero, kernels, calls, len⟩ env.iv env.publicInput env.stream
        values n
      pure (values.push x)) #[] : Id (Array Value)) = pure (vals env rF) := by
  rw [vals, evalList_graph env (g' := ⟨rF.nodes, zero, nonzero, kernels, calls, len⟩) _
    (fun _ _ _ _ _ ↦ by rw [hk]; rfl), evalList, Array.foldl_toList]
  rfl

theorem zeros_all {env : Env} {rF : Recorder} :
    ((chanOf env rF).zeros.all fun x ↦ x == 0) = (rF.zero.toList.all fun i ↦ (vals env rF)[i]!.toE == 0) := by
  unfold chanOf
  dsimp only
  rw [← Array.all_toList, Array.toList_map, List.all_map]
  rfl

/-- **The recorded graph runs to the verifier's claims**, over any permutation, on every stream with no merge
hazard. -/
theorem graph_eq_verifier (env : Env) (shape : Shape) (setup : LeanPcs.Commitment) (hvalid : shape.validate = true)
    (h : NoMergeHazard env shape setup) :
    Id.run ((record shape setup).runWith env.π env.iv env.publicInput env.stream) =
      (accepted (Id.run (reduceWith env.π shape env.iv env.publicInput env.stream))).map (claims setup) := by
  obtain ⟨red, rF, hP, hR⟩ := h
  rw [hR]
  have hsim := sim_top (env := env) shape hvalid r0 good_r0 (Val.Le.refl _) (Nat.zero_le _)
  rw [← runP_topP, hP] at hsim
  obtain ⟨hgF, -, -, hcase⟩ := hsim
  rcases hcase with hcase | ⟨-, o, hE, hres, hQ⟩
  · simp at hcase
  have hroots := hQ red rfl
  rcases o with e | red'
  · exact hres.elim
  have hrel : Rel.R (valOf env rF) red red' := hres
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
  dsimp only at hgF hroots
  by_cases hc : rF.cursor = env.stream.length
  · rw [ite_neg (by omega), ite_neg (by omega), runE_pure, foldlM_vals rF.kernels rfl, pure_bind]
    unfold accepted
    dsimp only
    rw [zeros_all]
    by_cases hz : (rF.zero.toList.all fun i ↦ (vals env rF)[i]!.toE == 0) = true
    · simp only [hz, List.all_nil, Bool.and_true, ↓reduceIte, Option.map_some]
      rw [claims_eq hgF setup hrel hroots]
      rfl
    · simp only [hz, List.all_nil, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Option.map_none]
      rfl
  · rw [ite_pos (by omega), ite_pos (by omega)]
    rfl

/-- **π1-rec4's recorded graph = its verifier**, over any permutation of the identity monad: on a stream with no
merge hazard, the graph run on the contract's IV gives the claims `verifyWith` gives. -/
theorem graph_run_eq_verifyWith (π : KeccakState → Id KeccakState) (shape : Shape) (setup : LeanPcs.Commitment)
    (programIv publicInput stream : Bytes) (hvalid : shape.validate = true)
    (h : NoMergeHazard ⟨π, Id.run (contractIvWith π shape programIv setup), publicInput, stream⟩ shape setup) :
    Id.run ((record shape setup).runWith π (Id.run (contractIvWith π shape programIv setup)) publicInput stream) =
      Id.run (verifyWith π shape setup programIv publicInput stream) :=
  graph_eq_verifier ⟨π, Id.run (contractIvWith π shape programIv setup), publicInput, stream⟩ shape setup hvalid h

/-- **π1-rec4's recorded graph = its verifier**, over Keccak-f[1600] (`Graph.run`, `verify`). -/
theorem graph_run_eq_verify (shape : Shape) (setup : LeanPcs.Commitment) (programIv publicInput stream : Bytes)
    (hvalid : shape.validate = true)
    (h : NoMergeHazard ⟨keccakPerm, contractIv shape programIv setup, publicInput, stream⟩ shape setup) :
    (record shape setup).run (contractIv shape programIv setup) publicInput stream =
      verify shape setup programIv publicInput stream :=
  graph_run_eq_verifyWith keccakPerm shape setup programIv publicInput stream hvalid h

/-- **The recorded graphs are the Rust's** at the reference and benchmark shapes (evaluated by
`lake exe pi1-differential`). -/
def GraphsAgree : Prop :=
  record Data.reference Data.setupReference = Data.graph ∧ record Data.bench8 Data.setupBench8 = Data.graph8

/-- **The Rust's recorded graph = the verifier** at the reference shape (128 signatures), given `GraphsAgree`. -/
theorem data_graph_run_eq_verify (hagree : GraphsAgree) (programIv publicInput stream : Bytes)
    (h : NoMergeHazard ⟨keccakPerm, contractIv Data.reference programIv Data.setupReference, publicInput, stream⟩
      Data.reference Data.setupReference) :
    Data.graph.run (contractIv Data.reference programIv Data.setupReference) publicInput stream =
      verify Data.reference Data.setupReference programIv publicInput stream := by
  rw [← hagree.1]
  exact graph_run_eq_verify _ _ _ _ _ (by decide) h

/-- **The Rust's recorded graph = the verifier** at the benchmark shape (8 signatures), given `GraphsAgree`. -/
theorem data_graph8_run_eq_verify (hagree : GraphsAgree) (programIv publicInput stream : Bytes)
    (h : NoMergeHazard ⟨keccakPerm, contractIv Data.bench8 programIv Data.setupBench8, publicInput, stream⟩
      Data.bench8 Data.setupBench8) :
    Data.graph8.run (contractIv Data.bench8 programIv Data.setupBench8) publicInput stream =
      verify Data.bench8 Data.setupBench8 programIv publicInput stream := by
  rw [← hagree.2]
  exact graph_run_eq_verify _ _ _ _ _ (by decide) h

end Pi1.Graph

end

/-- info: 'Pi1.Graph.graph_eq_verifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Graph.graph_eq_verifier

/-- info: 'Pi1.Graph.graph_run_eq_verifyWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Graph.graph_run_eq_verifyWith

/-- info: 'Pi1.Graph.graph_run_eq_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Graph.graph_run_eq_verify

/-- info: 'Pi1.Graph.data_graph_run_eq_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Graph.data_graph_run_eq_verify

/-- info: 'Pi1.Graph.data_graph8_run_eq_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Graph.data_graph8_run_eq_verify
