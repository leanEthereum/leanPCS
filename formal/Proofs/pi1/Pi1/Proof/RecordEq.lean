-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Proof.RecordVerify
public import Pi1.Proof.Parts.Deployment
import Pi1.Proof.WitnessSetup
import PcsUse.ChainBytes
import Base.Evm.Words
import Base.Evm.Eval
import LeanPcs.RomCalls

/-!
# π1's recorded verifier is its verifier

`record layout` is the recorder's run of π1's verifier: the seed's node (`r0`), the public input's four nodes
(`sim_statement`), `verify` (`prefixR`). The run simulates the verifier on every stream (`sim_prefix`). At its end the
graph's claims, read at the nodes' values, are the verifier's claims (`claim_eq`), and the graph's checks are the
verifier's zeros (`zeros_all`). The graph and the verifier reject a stream of another length than the bytes read.

The graph reads the root of `F` from the layout's 40 bytes, the verifier from the halves of the root. These agree when
the layout's root has 40 bytes, which a setup of a commitment's root has (`fixed_length_of_new`).
-/

@[expose] public section

namespace Pi1.Proof.Record

open Spec Spec.Scalar Spec.Transcript LeanVM.Parameters Spec.Record Spec.Pi1
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The recorder's start (`record`'s). -/
def start0 : Recorder := ⟨#[], {}, #[], #[], 0, 0, 0, #[]⟩

/-! ## The seed -/

/-- The recorder after the seed's node. -/
def r0 : Recorder := ⟨#[.seed], (∅ : Std.HashMap Spec.Record.Node Nat).insert .seed 0, #[], #[], 0, 0, 0, #[]⟩

/-- The starting recorder `r0` is good. -/
theorem good_r0 : Good r0 := by
  refine ⟨fun n i h ↦ ?_, fun i n h a ha ↦ ?_, fun i k n h ↦ ?_, by decide, by simp [r0], rfl⟩
  · simp only [r0, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty] at h
    split at h
    next he =>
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
  · have hi : i = 0 ∧ Spec.Record.Node.ringWeight k n = .seed := by
      simp only [r0, List.getElem?_toArray] at h
      rcases i with _ | i
      · exact ⟨rfl, (Option.some.inj h).symm⟩
      · simp at h
    cases hi.2

/-! ## The public input -/

variable {env : Env}

/-- The recorder's statement node `k` simulates reading word `k` of the public input. -/
theorem sim_statement {w : Val} (k : Nat) :
    SimAt env w (Sym.node (.statement k))
      (pure (Spec.Record.publicWords env.publicInput).toArray[k]! : ChannelM Id E) :=
  sim_scalar fun _ hg _ ↦ makes_node hg ⟨by simp [nodeArgs], by simp⟩ rfl

/-- Reading the four public words by index gives `Spec.Record.publicWords pub`. -/
theorem publicWords_map (pub : Bytes) :
    (List.range 4).map (fun k ↦ (Spec.Record.publicWords pub).toArray[k]!) = Spec.Record.publicWords pub := by
  simp [Spec.Record.publicWords, List.range_succ]

/-- **The recorder's run** after the seed: the public input's four nodes, then π1's verifier. -/
def prefixR (layout : Layout) : RecordM (List (Claim Nat)) :=
  (List.range 4).mapM (fun k ↦ Sym.node (.statement k)) >>= Spec.Pi1.verify layout

theorem sim_prefix (env : Env) (layout : Layout) :
    SimG env (valOf env r0) (prefixR layout) (Spec.Pi1.verify layout (Spec.Record.publicWords env.publicInput))
      (fun w claims ↦ ∀ c ∈ claims, RootRead layout.fixed w c) := by
  have hE : (Spec.Pi1.verify layout (Spec.Record.publicWords env.publicInput) : ChannelM Id (List (Claim E))) =
      (List.range 4).mapM (fun k ↦ (pure (Spec.Record.publicWords env.publicInput).toArray[k]! : ChannelM Id E)) >>=
        Spec.Pi1.verify layout := by
    rw [List.mapM_pure, publicWords_map, pure_bind]
  rw [hE]
  exact SimG.bind (SimAt.mapM (fun _ x x' _ hx ↦ by cases Rel.Data.eq hx; exact sim_statement x)
    (rel_data_list (List.range 4))) fun _ _ _ _ hab ↦ sim_verify layout hab

/-- `record`'s graph from its run. -/
theorem record_run (layout : Layout) :
    Spec.Inner.record layout = match runR (prefixR layout) r0 with
      | (.ok claims, r) => ⟨r.nodes, r.zero.toList, [], r.kernels,
          claims.map (Spec.Inner.claimWords r.nodes layout.fixed), r.cursor, Spec.Inner.name⟩
      | (.error _, _) => default := by
  have h : runR (do
      let seed ← Sym.node .seed
      modify fun r ↦ { r with state := seed }
      Spec.Pi1.verify layout (← (List.range 4).mapM fun k ↦ Sym.node (.statement k)) :
        RecordM (List (Claim Nat))) start0 = runR (prefixR layout) r0 := by
    rw [runR_bind, runR_node]
    have h0 : start0.index.get? Spec.Record.Node.seed = none := by
      simp only [start0, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty]
    simp only [h0]
    rfl
  unfold Spec.Inner.record
  dsimp only
  rw [← h]
  rfl

/-! ## The claims' bytes -/

/-- **Reads at consecutive offsets join.** -/
theorem bytesAt_add (d : Bytes) (o a b : Nat) : bytesAt d o (a + b) = bytesAt d o a ++ bytesAt d (o + a) b := by
  unfold bytesAt
  rw [List.take_add, List.drop_drop, List.append_assoc, List.append_assoc]
  by_cases h : a ≤ d.length - o
  · have h1 : a - (d.length - o) = 0 := by omega
    rw [h1, List.replicate_zero, List.nil_append, show a + b - (d.length - o) = b - (d.length - (o + a)) by omega]
  · have h2 : (List.drop (o + a) d) = [] := List.drop_eq_nil_of_le (by omega)
    rw [h2, List.take_nil, List.nil_append, List.nil_append, ← List.replicate_add]
    congr 2
    omega

/-- The first `k ≤ l` bytes of `bytesAt d o l` are `bytesAt d o k`. -/
theorem take_bytesAt (d : Bytes) (o : Nat) {k l : Nat} (h : k ≤ l) : (bytesAt d o l).take k = bytesAt d o k := by
  rw [show l = k + (l - k) by omega, bytesAt_add, List.take_left' (Base.Evm.length_bytesAt d o k)]

/-- **A root's 40 bytes read back** from its head (16 bytes) and tail (24). -/
theorem rootBytes_of_bytes {h t : Bytes} (hh : h.length = 16) (ht : t.length = 24) :
    rootBytes (rootHeadOfBytes h) (scalarOfBytes t) = h ++ t := by
  unfold rootBytes rootHeadOfBytes eNew
  dsimp only
  rw [PcsUse.ChainBytes.scalarBytes_scalarOfBytes ht, PcsUse.ChainBytes.wordBe_beWord (by simp; omega),
    PcsUse.ChainBytes.wordBe_beWord (by simp; omega), PcsUse.ChainBytes.take_drop_eq (by omega),
    List.take_append_drop]

theorem length_rootBytes (h t : E) : (rootBytes h t).length = 40 := by
  simp [rootBytes, wordBe, scalarBytes]

/-- **A claim's bytes**: the header, the root's 40 bytes, each element's 24. -/
theorem claimBytes_eq (c : Claim E) : Pi1.Statement.claimBytes c =
    [1, c.point.length.toUInt8] ++ rootBytes c.root.1 c.root.2 ++ c.point.flatMap scalarBytes ++
      scalarBytes c.value := by
  have hf : Spec.LeanPcs.elementBytes = scalarBytes := funext PcsUse.ChainBytes.elementBytes_eq_scalarBytes
  unfold Pi1.Statement.claimBytes Spec.LeanPcs.claimBytes LeanPcs.Claim.encode
  rw [Base.Evm.digestBytes_digestOfBytes (length_rootBytes _ _), hf]
  simp only [Vector.toList_mk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]
  rfl

theorem claimOfWords_eq (r0 r1 : Bytes) (pts : List Bytes) (v : Bytes) :
    claimOfWords ([r0, r1] ++ pts ++ [v]) =
      [1, pts.length.toUInt8] ++ r0 ++ r1.take 8 ++ pts.flatMap (·.drop 8) ++ v.drop 8 := by
  simp only [List.cons_append, List.nil_append, claimOfWords, List.dropLast_concat, List.getLast?_concat,
    Option.map_some, Option.getD_some]

theorem drop_nodeBytes (x : E) : (List.replicate 8 (0 : UInt8) ++ scalarBytes x).drop 8 = scalarBytes x :=
  List.drop_left' (by simp)

theorem forall₂_flatMap_eq {α β γ : Type} {R : α → β → Prop} {f : α → List γ} {g : β → List γ}
    (hfg : ∀ a b, R a b → f a = g b) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → l.flatMap f = l'.flatMap g
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons h hs => by
    rw [List.flatMap_cons, List.flatMap_cons, hfg _ _ h, forall₂_flatMap_eq hfg hs]

theorem scal {rF : Recorder} (hg : Good rF) {a : Nat} {y : E} (h : Rel.R (valOf env rF) a y) :
    (vals env rF)[a]!.toE = y := by
  rw [← h.2, valOf_v hg]
  rfl

theorem words_claim {rF : Recorder} (hg : Good rF) {p : List Nat} {p' : List E}
    (hp : Rel.R (valOf env rF) p p') {v : Nat} {v' : E} (hv : Rel.R (valOf env rF) v v') (r0 r1 : Word) :
    claimOfWords (([r0, r1] ++ List.map Word.node p ++ [Word.node v]).map (Word.bytes env.stream (vals env rF))) =
      [1, p'.length.toUInt8] ++ Word.bytes env.stream (vals env rF) r0 ++
        (Word.bytes env.stream (vals env rF) r1).take 8 ++ p'.flatMap scalarBytes ++ scalarBytes v' := by
  have e : ([r0, r1] ++ List.map Word.node p ++ [Word.node v]).map (Word.bytes env.stream (vals env rF)) =
      [Word.bytes env.stream (vals env rF) r0, Word.bytes env.stream (vals env rF) r1] ++
        (p.map fun a ↦ Word.bytes env.stream (vals env rF) (.node a)) ++
        [Word.bytes env.stream (vals env rF) (.node v)] := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
  rw [e, claimOfWords_eq, List.length_map, List.Forall₂.length_eq hp, List.flatMap_map]
  have hv' : (Word.bytes env.stream (vals env rF) (.node v)).drop 8 = scalarBytes v' := by
    unfold Word.bytes
    rw [drop_nodeBytes, scal hg hv]
  rw [hv', forall₂_flatMap_eq (g := scalarBytes) (fun a a' ha ↦ ?_) hp]
  unfold Word.bytes
  rw [drop_nodeBytes, scal hg ha]

/-- **A claim's graph bytes are the verifier's**, its root as the graph reads it. -/
theorem claim_eq {rF : Recorder} (hg : Good rF) {fixed : Bytes} (hfixed : fixed.length = 40) {c : Claim Nat}
    {c' : Claim E} (h : Rel.R (valOf env rF) c c') (hroot : RootRead fixed (valOf env rF) c) :
    claimOfWords ((Spec.Inner.claimWords rF.nodes fixed c).map (Word.bytes env.stream (vals env rF))) =
      Pi1.Statement.claimBytes c' := by
  obtain ⟨⟨c1, c2⟩, point, value⟩ := c
  obtain ⟨⟨c1', c2'⟩, point', value'⟩ := c'
  obtain ⟨⟨h1, h2⟩, hp, hv⟩ := h
  dsimp only at h1 h2 hp hv hroot
  rw [claimBytes_eq]
  unfold Spec.Inner.claimWords
  dsimp only
  rcases hroot with ⟨o, ho1, ho2⟩ | ⟨hno, hv1, hv2⟩
  · have hn1 : rF.nodes[c1]? = some (.input o 16) := ho1
    have hn2 : rF.nodes[c2]? = some (.input (o + 16) 24) := ho2
    have e1 : c1' = rootHeadOfBytes (bytesAt env.stream o 16) := by
      rw [← scal hg h1, show (vals env rF)[c1]! = valueAt env rF c1 from rfl, valueAt_of_node hg hn1]
      rfl
    have e2 : c2' = scalarOfBytes (bytesAt env.stream (o + 16) 24) := by
      rw [← scal hg h2, show (vals env rF)[c2]! = valueAt env rF c2 from rfl, valueAt_of_node hg hn2]
      rfl
    simp only [hn1]
    rw [words_claim hg hp hv, e1, e2,
      rootBytes_of_bytes (Base.Evm.length_bytesAt _ _ _) (Base.Evm.length_bytesAt _ _ _), ← bytesAt_add,
      show bytesAt env.stream o (16 + 24) = bytesAt env.stream o 32 ++ bytesAt env.stream (o + 32) 8 from
        bytesAt_add _ _ 32 8]
    simp only [Word.bytes, take_bytesAt _ _ (by omega : 8 ≤ 32), List.append_assoc]
  · split
    · next heq => exact absurd heq (hno _)
    rw [words_claim hg hp hv, ← h1.2, ← h2.2, hv1, hv2, rootHalves,
      rootBytes_of_bytes (by simp; omega) (by simp; omega)]
    simp only [Word.bytes, wordNat]
    rw [Base.Evm.beBytes_beNat (by simp; omega), Base.Evm.beBytes_beNat (by simp; omega),
      List.take_left' (by simp; omega), List.take_of_length_le (l := fixed.drop 16) (by simp; omega),
      List.take_append_drop]
    simp only [List.append_assoc]
    rw [← List.append_assoc (List.take 32 fixed), List.take_append_drop]

/-- **The graph's claims are the verifier's**, at the end of a recorder's run related to the verifier's. -/
theorem claims_eq {rF : Recorder} (hg : Good rF) {fixed : Bytes} (hfixed : fixed.length = 40) :
    ∀ {cs : List (Claim Nat)} {cs' : List (Claim E)}, List.Forall₂ (Rel.R (valOf env rF)) cs cs' →
      (∀ c ∈ cs, RootRead fixed (valOf env rF) c) →
      (cs.map (Spec.Inner.claimWords rF.nodes fixed)).map
          (fun words ↦ claimOfWords (words.map (Word.bytes env.stream (vals env rF)))) =
        cs'.map Pi1.Statement.claimBytes
  | [], [], _, _ => rfl
  | c :: _, _ :: _, .cons h hs, hr => by
    rw [List.map_cons, List.map_cons, List.map_cons, claim_eq hg hfixed h (hr c (List.mem_cons_self ..)),
      claims_eq hg hfixed hs fun c hc ↦ hr c (List.mem_cons_of_mem _ hc)]

/-! ## The run's start and end -/

/-- The verifier's starting channel is the channel of the recorder `r0`. -/
theorem chan_r0 (env : Env) (iv : Bytes) (h : env.seedPrefix = Spec.Inner.name ++ iv) :
    KeccakChannel.start (Id.run (Spec.Pi1.seedWith env.π iv env.publicInput)) env.stream = chanOf env r0 := by
  unfold chanOf KeccakChannel.start
  have hv : valueAt env r0 r0.state = .rate (Id.run (chainRateWith env.π (env.seedPrefix ++ env.publicInput))) :=
    valueAt_of_node good_r0 (rfl : r0.nodes[0]? = some .seed)
  rw [hv, h]
  simp only [r0, Spec.Pi1.seedWith, Spec.Transcript.seedWith, chainStateWith_eq, Value.bytes, Array.map_empty]
  rfl

/-- Evaluating the final graph's nodes in order gives `vals env rF`. -/
theorem foldlM_vals {rF : Recorder} (zero nonzero : List Nat) (calls : List (List Word)) (len : Nat) (name : Bytes) :
    (rF.nodes.foldlM (fun values n ↦ do
      pure (values.push (← Node.evalWith env.π ⟨rF.nodes, zero, nonzero, rF.kernels, calls, len, name⟩
        env.seedPrefix env.publicInput env.stream values n))) #[] : Id (Array Value)) = pure (vals env rF) := by
  rw [vals, evalList_graph env (g := graphOf rF) (g' := ⟨rF.nodes, zero, nonzero, rF.kernels, calls, len, name⟩) _
    (fun _ _ _ _ _ ↦ rfl), evalList, Array.foldl_toList]
  rfl

/-- The channel's zeros all vanish exactly when the recorder's zero nodes' values do. -/
theorem zeros_all {rF : Recorder} :
    ((chanOf env rF).zeros.all fun x ↦ x == 0) = (rF.zero.toList.all fun i ↦ (vals env rF)[i]!.toE == 0) := by
  unfold chanOf
  dsimp only
  rw [← Array.all_toList, Array.toList_map, List.all_map]
  rfl

/-! ## The graph is the verifier -/

/-- `Setup.new` puts its root in the layout, so the setup of a commitment's root has a layout root of 40 bytes. -/
theorem fixed_length_of_new {c : Spec.VerifierCircuit.Circuit} {bytecode : List UInt64} {shape : Bytes}
    {root : Spec.LeanPcs.Digest320} {s : Setup}
    (hnew : Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root) = some s) : s.layout.fixed.length = 40 := by
  obtain ⟨-, -, -, hs⟩ := Pi1.Proof.setup_new c bytecode hnew
  rw [show s.layout.fixed = Spec.LeanPcs.digestBytes root by rw [hs]; rfl]
  exact LeanPcs.length_digestBytes root

/-- **The recorded graph's run is the verifier's reading**, on a stream, a public input and a permutation, when the
layout's root has 40 bytes. -/
theorem runWith_eq (env : Env) {layout : Layout} (hroot : layout.fixed.length = 40) (iv : Bytes)
    (hseed : env.seedPrefix = Spec.Inner.name ++ iv) :
    Id.run ((Spec.Inner.record layout).runWith env.π iv env.publicInput env.stream) =
      Id.run (Pi1.Statement.claimsWith env.π layout iv env.publicInput env.stream) := by
  obtain ⟨claims, claims', hrun, hgF, -, -, hrel, hQ, hx⟩ := sim_prefix env layout r0 good_r0 (Val.Le.refl _)
  generalize hrF : (runR (prefixR layout) r0).2 = rF at hgF hrel hQ hx
  have hrec : Spec.Inner.record layout = ⟨rF.nodes, rF.zero.toList, [], rF.kernels,
      claims.map (Spec.Inner.claimWords rF.nodes layout.fixed), rF.cursor, Spec.Inner.name⟩ := by
    rw [record_run, show runR (prefixR layout) r0 = (.ok claims, rF) from Prod.ext hrun hrF]
  have hE : Id.run (Pi1.Statement.claimsWith env.π layout iv env.publicInput env.stream) =
      (fun p : Except Error (List (Claim E)) × KeccakChannel ↦ match p.1 with
        | .ok cs => if p.2.cursor = p.2.stream.size ∧ p.2.zeros.all (· == 0) then
            some (cs.map Pi1.Statement.claimBytes) else none
        | .error _ => none)
        (runE env (Spec.Pi1.verify layout (Spec.Record.publicWords env.publicInput)) (chanOf env r0)) := by
    rw [← chan_r0 env iv hseed]
    rfl
  rw [hrec, hE]
  unfold Graph.runWith
  dsimp only
  rcases hx with ⟨hlt, e, he⟩ | h
  · rw [he, ite_pos (by omega)]
    rfl
  rw [h]
  dsimp only
  have hcur : (chanOf env rF).cursor = rF.cursor := rfl
  have hsize : (chanOf env rF).stream.size = env.stream.length := List.size_toArray
  rw [hcur, hsize, zeros_all]
  by_cases hc : env.stream.length = rF.cursor
  · have hfold := foldlM_vals (env := env) (rF := rF) rF.zero.toList []
      (claims.map (Spec.Inner.claimWords rF.nodes layout.fixed)) rF.cursor Spec.Inner.name
    rw [← hseed, ite_neg (by omega), hfold, pure_bind, List.all_nil, Bool.and_true]
    by_cases hz : (rF.zero.toList.all fun i ↦ (vals env rF)[i]!.toE == 0) = true
    · rw [ite_pos hz, ite_pos ⟨hc.symm, hz⟩, claims_eq hgF hroot hrel hQ]
      rfl
    · rw [ite_neg hz, ite_neg fun h ↦ hz h.2]
      rfl
  · rw [ite_pos hc, ite_neg fun h ↦ hc h.1.symm]
    rfl

/-- **π1's recorded verifier is its verifier.** At a layout whose root of `F` has 40 bytes, the run of the recorded
graph over any permutation gives what the verifier's reading gives. -/
theorem record_eq {layout : Layout} (hroot : layout.fixed.length = 40)
    (σ : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState) (iv publicInput stream : Spec.Bytes) :
    Id.run ((Spec.Inner.record layout).runWith (fun x ↦ pure (σ x)) iv publicInput stream) =
      Id.run (Pi1.Statement.claimsWith (fun x ↦ pure (σ x)) layout iv publicInput stream) :=
  runWith_eq ⟨fun x ↦ pure (σ x), Spec.Inner.name ++ iv, publicInput, stream⟩ hroot iv rfl

theorem recordRefines {layout : Layout} (hroot : layout.fixed.length = 40) : Pi1.Statement.RecordRefines layout :=
  fun σ iv publicInput stream _ h ↦ (record_eq hroot σ iv publicInput stream).symm.trans h

theorem recordComplete {layout : Layout} (hroot : layout.fixed.length = 40) :
    Pi1.Statement.RecordComplete layout :=
  fun σ iv publicInput stream _ h ↦ (record_eq hroot σ iv publicInput stream).trans h

end Pi1.Proof.Record

end
