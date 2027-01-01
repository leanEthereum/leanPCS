module

public import VerifierCircuit.Proof.FinishUTopologySizes

public import VerifierCircuit.Proof.FinishWhirUTopologyQueries
import Batteries.Control.Lemmas

/-! # Topology of a level of the WHIR loop of a range

Two runs of a level from ladders that agree up to the values of their one-hots record one topology and give the same
state, for any hints. The Merkle opening of the level is a hypothesis (`OpeningsTopology`) over a relation of the
pools. The rows of the level's tree are a switched opening (`rowsU_topology`), whose outputs are related by that
relation, not by equality (`switched_relatedU`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal Spec.VerifierCircuit.Universal.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The guarded grind keeps the units and the reads flag and appends front words. -/
theorem KeepsUnits.grindCheckIf (sel : Val) (n : Nat) : KeepsUnits (Transcript.grindCheckIf sel n) := by
  unfold Transcript.grindCheckIf
  split
  · exact KeepsUnits.grindCheck n
  by_cases ok : n ≤ 64
  · simp only [ok, guard_true, pure_bind]
    refine KeepsUnits.next.bind fun nonce => ⟨fun {s b t u a} run => ?_⟩
    simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, StateT.run_set, pure_bind, bind_assoc] at run
    obtain ⟨⟨⟨x, sp⟩, c⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨bs, c'⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨⟨_, v⟩, c''⟩, loop, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    obtain ⟨units, reads, front⟩ := (KeepsUnits.forIn (fun _ _ => (KeepsUnits.lift _).bind fun _ =>
      KeepsUnits.pure _) _ _).run loop
    exact ⟨units, reads, front⟩
  · exact ⟨fun run => by simp [ok, Option.failure_eq_none] at run⟩

/-- `switched_pairU` for two steps whose outputs are related by `R`. -/
theorem switched_relatedU {α : Type} [Mux α] (sel : Val) {keep keep' : α} {R : α → α → Prop} (kept : R keep keep')
    {f g : Walk α} (h : WalkPairU f g R)
    (out : ∀ a b, R a b → SameRuns (Mux.mux a sel keep) (Mux.mux b sel keep') R) :
    WalkPairU (Transcript.switched sel keep f) (Transcript.switched sel keep' g) R := by
  by_cases one : sel = .constant 1
  · subst one; simpa using h
  by_cases zero : sel = .constant 0
  · subst zero; simpa using StatePair.pure (S := SameTranscriptU) kept
  constructor; intro x y st
  rw [switched_of_ne one zero, switched_of_ne one zero]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_monadLift, StateT.run_set, bind_assoc,
    monadLift_self]
  apply SameRuns.bind ((readIf_pairU sel h).run st)
  rintro ⟨o, u⟩ ⟨o', v⟩ ⟨r, uv⟩
  dsimp only
  rw [uv.1.1, st.1.1]
  apply SameRuns.bind (Mux.sponge_topology ..).sameRuns; rintro p _ rfl
  apply SameRuns.bind (out o o' r); intro b b' rb
  apply Mirrors.sameRuns; exact .pure ⟨rb, ⟨rfl, uv.1.2⟩, uv.2⟩

/-- Two successful runs of a row fold read rows of one length. -/
def OneWidth (fold : List Word → Build Val) : Prop :=
  ∀ {ws ws' : List Word} {s s' t t' : Builder} {v v' : Val}, (fold ws).run s = some (v, t) →
    (fold ws').run s' = some (v', t') → ws.length = ws'.length

/-- The topology of the Merkle openings over a relation `Same` of their pools. An opening reads the value of the
row one-hot, which is a hint at level 0, so two runs read leaves of `value` words. The fold of a level
reads rows of one width (`OneWidth`), so two successful runs read leaves of one width. -/
structure OpeningsTopology (merkle : Openings) (Same : merkle.Pool → merkle.Pool → Prop) : Prop where
  default : Same merkle.default merkle.default
  «open» {p q : merkle.Pool} (same : Same p q) {a b : Merkle.Tree}
    (tree : { a with height := Erase.oneHot a.height } = { b with height := Erase.oneHot b.height })
    (positions : List Val) {r r' : OneHot} (rowWords : Erase.oneHot r = Erase.oneHot r')
    {fold : List Word → Build Val} (fixed : ∀ ws, FixedBuild (fold ws)) (width : OneWidth fold) :
    WalkPair (merkle.open p a positions r fold) (merkle.open q b positions r' fold)
      fun x y => x.1 = y.1 ∧ Same x.2 y.2
  keeps (p : merkle.Pool) (tree : Merkle.Tree) (positions : List Val) (rowWords : OneHot)
    (fold : List Word → Build Val) : KeepsUnits (merkle.open p tree positions rowWords fold)
  close {p q : merkle.Pool} (same : Same p q) (sizes : Merkle.Sizes) :
    SameRuns (merkle.close p sizes) (merkle.close q sizes) Same

/-- The rows of two trees that agree up to the value of their height one-hot, with two row one-hots that agree up to
their values, give the same values and related pools and record one topology, for any hints. -/
theorem rowsU_topology {merkle : Openings} {Same : merkle.Pool → merkle.Pool → Prop}
    (geometry : OpeningsTopology merkle Same) {p q : merkle.Pool} (same : Same p q) {a b : Merkle.Tree}
    (tree : { a with height := Erase.oneHot a.height } = { b with height := Erase.oneHot b.height })
    (positions : List Val) {r r' : OneHot} (rowWords : Erase.oneHot r = Erase.oneHot r')
    {fold : List Word → Build Val} (fixed : ∀ ws, FixedBuild (fold ws)) (width : OneWidth fold) :
    WalkPairU (rows merkle p a positions r fold) (rows merkle q b positions r' fold)
      fun x y => x.1 = y.1 ∧ Same x.2 y.2 := by
  have active : b.active = a.active := (congrArg Merkle.Tree.active tree).symm
  unfold rows
  rw [active]
  refine switched_relatedU a.active ⟨rfl, same⟩ ((geometry.open same tree positions rowWords fixed width).toU
    (geometry.keeps ..) (geometry.keeps ..)) ?_
  rintro ⟨v, p'⟩ ⟨_, q'⟩ ⟨rfl, same'⟩
  change SameRuns (do return (← Mux.mux v a.active (positions.map fun _ => Val.constant 0), ← (pure p' : Build _)))
    (do return (← Mux.mux v a.active (positions.map fun _ => Val.constant 0), ← (pure q' : Build _))) _
  simp only [pure_bind]
  apply SameRuns.bind (Mux.list_topology (fun x y => Mux.val_topology x a.active y) v _).sameRuns
  rintro x _ rfl
  apply SameRuns.pure; exact ⟨rfl, same'⟩

/-- The polynomial of a sumcheck round keeps the units and records one topology. -/
theorem roundPolyU_topology (count : Nat) (claim : Val) (eq : Option Val) :
    WalkPairU (Transcript.sumcheckRoundPoly count claim eq) (Transcript.sumcheckRoundPoly count claim eq) Eq := by
  have scalars (n : Nat) := (scalars_topology n).toU (KeepsUnits.nextScalars n)
  have sum (xs : List Val) : WalkPairU (liftM (xs.foldlM Val.add (Val.constant 0)))
      (liftM (xs.foldlM Val.add (Val.constant 0))) Eq :=
    WalkPairU.liftEq (Mirrors.foldEq xs _ fun _ _ => add_topology _ _)
  unfold Transcript.sumcheckRoundPoly
  cases eq
  · exact (scalar_topology.toU KeepsUnits.nextScalar).bindEq fun _ => (scalars _).bindEq fun _ =>
      (sum _).bindEq fun _ => (WalkPairU.liftEq (add_topology _ _)).bindEq fun _ => StatePair.pure rfl
  · exact (scalars _).bindEq fun _ => (sum _).bindEq fun _ => (WalkPairU.liftEq (mul_topology _ _)).bindEq fun _ =>
      (WalkPairU.liftEq (add_topology _ _)).bindEq fun _ => StatePair.pure rfl

private theorem ite_pair {α β : Type} {R : α → β → Prop} {c : Prop} [Decidable c] {f g : Walk α} {f' g' : Walk β}
    (yes : c → WalkPairU f f' R) (no : ¬c → WalkPairU g g' R) :
    WalkPairU (if c then f else g) (if c then f' else g') R := by
  by_cases h : c
  · simpa only [h, ↓reduceIte] using yes h
  · simpa only [h, ↓reduceIte] using no h

private theorem oneHotNew_fixed (low high value : Nat) : FixedBuild (OneHot.new low high value) := by
  unfold OneHot.new
  refine (Mirrors.guard _).bindEq fun _ => (Mirrors.guard _).bindEq fun _ => ?_
  exact (booleans_topology _ _ rfl).bindEq fun bits => (kernel_topology bits).bindEq fun _ =>
    (Mirrors.forInEq _ _ fun _ _ => (assertEq_topology _ _).bindEq fun _ => .pure rfl).bindEq fun _ => .pure rfl

private theorem oneHotNew_erase (low high value : Nat) : SameRuns (OneHot.new low high value)
    (OneHot.new low high value) fun a b => Erase.oneHot a = Erase.oneHot b := by
  intro s t u v a b top left right
  obtain ⟨top', rfl⟩ := (oneHotNew_fixed low high value).sameRuns top left right
  exact ⟨top', rfl⟩

private theorem grouped (g : List Word) : FixedBuild (match g with
    | [a, b, c] => pure (Val.fromLimbs #v[a, b, c])
    | _ => failure) := by
  match g with
  | [a, b, c] => exact .pure rfl
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    constructor; intro _ _ _ _ _ run; simp [Option.failure_eq_none] at run

private theorem dot_length {xs ys : List Val} {s t : Builder} {v : Val} (run : (dot xs ys).run s = some (v, t)) :
    xs.length = ys.length := by
  by_contra ne
  simp [dot, ne, Option.failure_eq_none] at run

private theorem groups_width {ws : List Word} {lanes : List Val} {s t : Builder}
    (run : ((groupsOfThree ws).mapM fun g => match g with
      | [a, b, c] => (pure (Val.fromLimbs #v[a, b, c]) : Build Val)
      | _ => failure).run s = some (lanes, t)) : ws.length = 3 * lanes.length := by
  induction ws using groupsOfThree.induct generalizing lanes s with
  | case1 a b c rest ih =>
    simp only [groupsOfThree, List.mapM_cons, StateT.run_bind, StateT.run_pure, pure_bind] at run
    obtain ⟨⟨tail, u⟩, rest', done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    simp only [List.length_cons, ih rest']
    omega
  | case2 =>
    simp only [groupsOfThree, List.mapM_nil, StateT.run_pure] at run
    obtain ⟨rfl, rfl⟩ := run
    rfl
  | case3 xs h1 h2 =>
    rw [groupsOfThree] at run
    · match xs, h1, h2 with
      | [_], _, _ | [_, _], _, _ => simp [Option.failure_eq_none] at run
      | [], _, h2 => exact absurd rfl h2
      | _ :: _ :: _ :: _, h1, _ => exact absurd rfl (h1 _ _ _ _)
    all_goals assumption

theorem levelWeights_topology (k : Nat) {r r' : OneHot} (same : Erase.oneHot r = Erase.oneHot r')
    (eq : List Val) : Mirrors (levelWeights k r eq) (levelWeights k r' eq) Eq := by
  obtain ⟨low, v, entries⟩ := r
  obtain ⟨low', v', entries'⟩ := r'
  simp only [Erase.oneHot, OneHot.mk.injEq] at same
  obtain ⟨rfl, _, rfl⟩ := same
  unfold levelWeights
  split
  · apply (mask_topology _).bindEq
    exact fun _ => Mirrors.mapListEq _ fun _ => mul_topology _ _
  · exact .pure rfl

/-- A level of two ladders that agree up to the values of their one-hots, from one state and related pools, gives the
same state and related pools and records one topology, for any hints. -/
theorem levelU_topology {merkle : Openings} {Same : merkle.Pool → merkle.Pool → Prop}
    (geometry : OpeningsTopology merkle Same) (state : FoldState) {p q : merkle.Pool} (same : Same p q)
    {a b : Ladder} (ladder : Erase.ladder a = Erase.ladder b) (level : Nat) :
    WalkPairU (state.level merkle p a level) (state.level merkle q b level) fun x y => x.1 = y.1 ∧ Same x.2 y.2 := by
  have top : a.top = b.top := (congrArg Ladder.top ladder :)
  have levels : a.levels.map Erase.level = b.levels.map Erase.level := congrArg Ladder.levels ladder
  have lanes : Erase.oneHot a.lanes = Erase.oneHot b.lanes := congrArg Ladder.lanes ladder
  unfold FoldState.level
  rw [← top]
  apply StatePair.bindEq (WalkPairU.optionEq _); intro t
  apply StatePair.bind (StatePair.lift (SameRuns.option (E := Erase.level) (by
    rw [← List.getElem?_map, ← List.getElem?_map, levels])))
  intro s s' slot
  have active : s'.active = s.active := (congrArg Level.active slot).symm
  have last : s'.last = s.last := (congrArg Level.last slot).symm
  have next : s'.next = s.next := (congrArg Level.next slot).symm
  have blocks : s'.blocks = s.blocks := (congrArg Level.blocks slot).symm
  have ood : s'.ood = s.ood := (congrArg Level.ood slot).symm
  have masks : s'.queries = s.queries := (congrArg Level.queries slot).symm
  rw [active, last, next, blocks, ood, masks]
  apply StatePair.bindEq (WalkPairU.optionEq _); intro count
  dsimp only
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  apply StatePair.bindEq (WalkPairU.forInEq _ _ fun _ _ => (switched_pairU _ _ ((roundPolyU_topology ..).bindEq
    fun _ => sampleU_topology.bindEq fun _ =>
      (WalkPairU.liftEq (polyEval_topology ..)).bindEq fun _ => StatePair.pure rfl) fun _ =>
        Mux.prod_topology (fun _ _ => Mux.val_topology ..) (fun _ _ => Mux.val_topology ..) _ _).bindEq fun _ =>
          StatePair.pure rfl)
  intro folded
  have val (sel : Val) : ∀ a b : Val, FixedBuild (Mux.mux a sel b) := fun _ _ => Mux.val_topology ..
  have grind (sel : Val) := (grindCheckIf_topology sel LeanVM.Parameters.Whir.queryGrindingBits).toU
    (KeepsUnits.grindCheckIf ..)
  apply StatePair.bindEq (switched_pairU _ _ ((WalkPairU.mapListEq _ fun _ => switched_pairU _ _
    ((scalars_topology 4).toU (KeepsUnits.nextScalars 4)) fun _ => Mux.list_topology (val _) _ _).bindEq fun _ =>
      (grind _).bindEq fun _ => sampleU_topology.bindEq fun _ => StatePair.pure rfl) fun _ =>
        Mux.prod_topology (fun _ _ => Mux.list_topology (val _) _ _) (val _) _ _)
  intro residual
  apply StatePair.bindEq (switched_pairU _ _ ((digest_topology.toU KeepsUnits.nextDigest).bindEq fun _ =>
    (WalkPairU.mapListEq _ fun _ => switched_pairU _ _ sampleU_topology fun _ => Mux.val_topology ..).bindEq fun _ =>
      (scalar_topology.toU KeepsUnits.nextScalar).bindEq fun _ => (grind _).bindEq fun _ =>
        sampleU_topology.bindEq fun _ => StatePair.pure rfl) fun _ =>
          Mux.prod_topology (fun _ _ => Mux.prod_topology (fun _ _ => Mux.vector_topology ..)
            (fun _ _ => Mux.list_topology (val _) _ _) _ _) (fun _ _ => Mux.prod_topology (val _) (val _) _ _) _ _)
  intro opened
  apply StatePair.bindEq (queriesU_topology _ slot); intro positions
  refine ite_pair (fun _ => ?_) (fun _ => ?_)
  on_goal 1 =>
    refine StatePair.bind (R := fun r r' => Erase.oneHot r = Erase.oneHot r') (StatePair.pure lanes)
      fun r r' rowWords => ?_
  on_goal 2 =>
    refine StatePair.bind (R := fun r r' => Erase.oneHot r = Erase.oneHot r')
      (StatePair.lift (oneHotNew_erase _ _ _)) fun r r' rowWords => ?_
  all_goals
    apply StatePair.bindEq (WalkPairU.liftEq (kernel_topology _)); intro eq
    apply StatePair.bindEq (switched_pairU _ _ sampleU_topology fun _ => Mux.val_topology ..); intro lambda
    apply StatePair.bindEq (StatePair.lift (levelWeights_topology level rowWords eq).sameRuns); intro factors
    refine StatePair.bind (rowsU_topology geometry same
      (congrArg (Merkle.Tree.mk level state.root · s.active) (congrArg Level.height slot)) positions rowWords _
      (fun ws => ?_) ?_) ?_
    rotate_left
    · intro ws ws' u u' v v' x x' left right
      by_cases zero : level = 0 <;> simp only [zero, ↓reduceIte, pure_bind] at left right
      · simpa using (dot_length left).symm.trans (dot_length right)
      · simp only [StateT.run_bind] at left right
        obtain ⟨⟨lanes, _⟩, groups, left⟩ := Option.bind_eq_some_iff.mp left
        obtain ⟨⟨lanes', _⟩, groups', right⟩ := Option.bind_eq_some_iff.mp right
        rw [groups_width groups, groups_width groups', ← dot_length left, ← dot_length right]
    · rintro ⟨values, p'⟩ ⟨_, q'⟩ ⟨rfl, same'⟩
      apply StatePair.bindEq (WalkPairU.liftEq (coordinates_topology _ _)); intro normalized
      refine ite_pair (fun _ => ?_) (fun _ => ?_)
      all_goals repeat with_reducible first
        | apply StatePair.bindEq | intro _ | apply WalkPairU.forInEq | apply WalkPairU.mapListEq
        | apply WalkPairU.liftEq (powers_topology _ _) | apply WalkPairU.liftEq (mul_topology _ _)
        | apply WalkPairU.liftEq (add_topology _ _) | apply WalkPairU.liftEq (dot_topology _ _)
        | apply WalkPairU.optionEq | exact StatePair.pure rfl | exact StatePair.pure ⟨rfl, same'⟩
    · split <;> first
        | exact (Mirrors.pure rfl).bindEq fun _ => dot_topology _ _
        | exact (Mirrors.mapListEq _ grouped).bindEq fun _ => dot_topology _ _

end VerifierCircuit.Proof
