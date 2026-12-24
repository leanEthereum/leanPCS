module

public import Pi1.Graph.Reduce
public import Pi1.Bytes
import Base.Evm.Words
import Base.Evm.Eval

/-!
# The recorded graph's start and its claims

`record shape setup` is the recorder's run of the verifier: the seed's node (`r0`), the public input's four nodes
(`sim_statement`), `reduce`. At its end the graph's claims, read at the nodes' values, are the verifier's claims on
related values (`claims_eq`), and the graph's checks are the verifier's zeros (`zeros_all`).
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics Pi1.Bytes

/-- The recorder's start (`record`'s). -/
def start0 : Recorder := ⟨#[], {}, #[], #[], 0, 0, 0, #[]⟩

/-! ## The seed -/

/-- The recorder after the seed's node. -/
def r0 : Recorder := ⟨#[.seed], (∅ : Std.HashMap Node Nat).insert .seed 0, #[], #[], 0, 0, 0, #[]⟩

/-- The starting recorder `r0` is good. -/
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

/-! ## The public input -/

variable {env : Env}

/-- The recorder's statement node `k` simulates reading word `k` of the public input. -/
theorem sim_statement {w : Val} (k : Nat) :
    SimAt env w (Record.node (.statement k)) (pure (publicWords env.publicInput).toArray[k]! : ChannelM Id E) :=
  sim_scalar fun _ hg _ ↦ makes_node hg ⟨by simp [nodeArgs], by simp⟩ rfl

/-- Reading the four public words by index gives `publicWords pub`. -/
theorem publicWords_map (pub : Bytes) :
    (List.range 4).map (fun k ↦ (publicWords pub).toArray[k]!) = publicWords pub := by
  simp [publicWords, List.range_succ]

/-! ## The claims' bytes -/

/-- **A claim's bytes**: the header, the root's 40 bytes, each element's 24. -/
def claimCanon (root : Bytes) (ood : E) (point : List E) (value : E) : Bytes :=
  [1, point.length.toUInt8] ++ root ++ scalarBytes ood ++ point.flatMap scalarBytes ++ scalarBytes value

theorem claimOf_eq {root : Bytes} (h : root.length = 40) (ood : E) (point : List E) (value : E) :
    claimOf root ood point value = claimCanon root ood point value := by
  have hf : LeanPcs.elementBytes = scalarBytes := funext elementBytes_eq_scalarBytes
  unfold claimOf LeanPcs.claimBytes LeanPcs.Commitment.bytes claimCanon
  rw [Base.Evm.digestBytes_digestOfBytes h, hf]
  simp only [List.append_assoc]
  rfl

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
    {a b : Nat} {a' b' : E} (ha : Rel.R (valOf env rF) a a') (hb : Rel.R (valOf env rF) b b')
    (hta : t.head = a) (htb : t.tail = b) :
    rootBytes a' b' = bytesAt env.stream t.offset 40 ∧ rF.roots.toList.getD t.index 0 = t.offset := by
  obtain ⟨h1, -, -, h4, h5⟩ := ht
  refine ⟨?_, ?_⟩
  · have hva : a' = rootHeadOfBytes (bytesAt env.stream t.offset 16) := by
      rw [← ha.2, valOf_v hg, ← hta]
      unfold valE
      rw [valueAt_of_node hg h4]
      rfl
    have hvb : b' = scalarOfBytes (bytesAt env.stream (t.offset + 16) 24) := by
      rw [← hb.2, valOf_v hg, ← htb]
      unfold valE
      rw [valueAt_of_node hg h5]
      rfl
    rw [hva, hvb, rootBytes_of_bytes (Base.Evm.length_bytesAt _ _ _) (Base.Evm.length_bytesAt _ _ _), ← bytesAt_add]
  · have : rF.roots.toList[t.index]? = some t.offset := h1
    rw [List.getD_eq_getElem?_getD, this, Option.getD_some]

theorem forall₂_flatMap_eq {α β γ : Type} {R : α → β → Prop} {f : α → List γ} {g : β → List γ}
    (hfg : ∀ a b, R a b → f a = g b) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → l.flatMap f = l'.flatMap g
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons h hs => by
    rw [List.flatMap_cons, List.flatMap_cons, hfg _ _ h, forall₂_flatMap_eq hfg hs]

theorem scal {env : Env} {rF : Recorder} (hg : Good rF) {a : Nat} {y : E} (h : Rel.R (valOf env rF) a y) :
    (vals env rF)[a]!.toE = y := by
  rw [← h.2, valOf_v hg]
  rfl

theorem words_claim {env : Env} {rF : Recorder} (hg : Good rF) {p : List Nat} {p' : List E}
    (hp : Rel.R (valOf env rF) p p') {v : Nat} {v' : E} (hv : Rel.R (valOf env rF) v v') (r0 r1 o : Word) :
    claimOfWords ((r0 :: r1 :: [] ++ [o] ++ List.map Word.node p ++ [Word.node v]).map
        (Word.bytes env.stream (vals env rF))) =
      [1, p'.length.toUInt8] ++ Word.bytes env.stream (vals env rF) r0 ++
        (Word.bytes env.stream (vals env rF) r1).take 8 ++ (Word.bytes env.stream (vals env rF) o).drop 8 ++
        p'.flatMap scalarBytes ++ scalarBytes v' := by
  have e : (r0 :: r1 :: [] ++ [o] ++ List.map Word.node p ++ [Word.node v]).map
      (Word.bytes env.stream (vals env rF)) = [Word.bytes env.stream (vals env rF) r0,
        Word.bytes env.stream (vals env rF) r1, Word.bytes env.stream (vals env rF) o] ++
        (p.map fun a ↦ Word.bytes env.stream (vals env rF) (.node a)) ++
        [Word.bytes env.stream (vals env rF) (.node v)] := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, List.cons_append, List.nil_append,
      Function.comp_def]
  rw [e, claimOfWords_eq, List.length_map, List.Forall₂.length_eq hp, List.flatMap_map]
  have hv' : (Word.bytes env.stream (vals env rF) (.node v)).drop 8 = scalarBytes v' := by
    unfold Word.bytes
    rw [drop_nodeBytes, scal hg hv]
  rw [hv', forall₂_flatMap_eq (g := scalarBytes) (fun a a' ha ↦ ?_) hp]
  unfold Word.bytes
  rw [drop_nodeBytes, scal hg ha]

/-- **The graph's claims are the verifier's**, at the end of a recorder's run related to the verifier's. -/
theorem claims_eq {env : Env} {rF : Recorder} (hg : Good rF) (setup : LeanPcs.Commitment)
    {red : Reduced Nat} {red' : Reduced E} (h : Rel.R (valOf env rF) red red')
    (hroots : RootsRead (valOf env rF) red.roots) :
    (callWords setup rF.roots.toList red).map
        (fun words ↦ claimOfWords (words.map (Word.bytes env.stream (vals env rF)))) = claims setup red' := by
  obtain ⟨o1, o2, ht1, ht2⟩ := hroots
  obtain ⟨⟨⟨hr11, hr12⟩, hr21, hr22⟩, ⟨ho1, ho2⟩, hops, -, -⟩ := h
  obtain ⟨rb1, ri1⟩ := rootRead hg ht1 hr11 hr12 rfl rfl
  obtain ⟨rb2, ri2⟩ := rootRead hg ht2 hr21 hr22 rfl rfl
  unfold callWords claims
  dsimp only
  rw [List.map_map]
  refine forall₂_map_eq (fun op op' hop ↦ ?_) hops
  obtain ⟨c, p, v⟩ := op
  obtain ⟨c', p', v'⟩ := op'
  obtain ⟨hc, hp, hv⟩ := hop
  cases Rel.Data.eq hc
  cases c
  · simp only [Function.comp_def]
    rw [words_claim hg hp hv, claimOf_eq (by rw [rb1]; exact Base.Evm.length_bytesAt _ _ _), rb1, ri1]
    have e : bytesAt env.stream o1 40 = bytesAt env.stream o1 32 ++ bytesAt env.stream (o1 + 32) 8 :=
      bytesAt_add _ _ 32 8
    simp only [Word.bytes, claimCanon, drop_nodeBytes, scal hg ho1, take_bytesAt _ _ (by omega : 8 ≤ 32), e,
      List.append_assoc]
  · simp only [Function.comp_def]
    rw [words_claim hg hp hv, claimOf_eq (by rw [rb2]; exact Base.Evm.length_bytesAt _ _ _), rb2, ri2]
    have e : bytesAt env.stream o2 40 = bytesAt env.stream o2 32 ++ bytesAt env.stream (o2 + 32) 8 :=
      bytesAt_add _ _ 32 8
    simp only [Word.bytes, claimCanon, drop_nodeBytes, scal hg ho2, take_bytesAt _ _ (by omega : 8 ≤ 32), e,
      List.append_assoc]
  · simp only [Function.comp_def]
    rw [words_claim hg hp hv, claimOf_eq (length_digestBytes _)]
    simp only [Word.bytes, claimCanon, setup_root0, setup_root1, setup_ood, List.append_assoc]
    rw [← List.append_assoc (List.take 32 _), List.take_append_drop]

/-! ## The run's start and end -/

/-- The verifier's starting channel is the channel of the recorder `r0`. -/
theorem chan_r0 (env : Env) :
    KeccakChannel.start (Id.run (seedWith env.π name env.iv env.publicInput)) env.stream = chanOf env r0 := by
  unfold chanOf KeccakChannel.start
  have hv : valueAt env r0 r0.state = .rate (Id.run (keccak256RateWith env.π (name ++ env.iv ++ env.publicInput))) :=
    valueAt_of_node good_r0 (rfl : r0.nodes[0]? = some .seed)
  rw [hv]
  simp only [r0, seedWith, keccak256With_eq, Value.bytes, Array.map_empty]
  rfl

/-- Evaluating the final graph's nodes in order gives `vals env rF`. -/
theorem foldlM_vals {env : Env} {rF : Recorder} (kernels : Array (List Nat)) (hk : kernels = rF.kernels)
    (zero nonzero : List Nat) (calls : List (List Word)) (len : Nat) :
    (rF.nodes.foldlM (fun values n ↦ do
      let x ← Node.evalWith env.π ⟨rF.nodes, zero, nonzero, kernels, calls, len⟩ env.iv env.publicInput env.stream
        values n
      pure (values.push x)) #[] : Id (Array Value)) = pure (vals env rF) := by
  rw [vals, evalList_graph env (g' := ⟨rF.nodes, zero, nonzero, kernels, calls, len⟩) _
    (fun _ _ _ _ _ ↦ by rw [hk]; rfl), evalList, Array.foldl_toList]
  rfl

/-- The channel's zeros all vanish exactly when the recorder's zero nodes' values do. -/
theorem zeros_all {env : Env} {rF : Recorder} :
    ((chanOf env rF).zeros.all fun x ↦ x == 0) = (rF.zero.toList.all fun i ↦ (vals env rF)[i]!.toE == 0) := by
  unfold chanOf
  dsimp only
  rw [← Array.all_toList, Array.toList_map, List.all_map]
  rfl

end Pi1.Graph

end

/-- info: 'Pi1.Graph.claims_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Graph.claims_eq
