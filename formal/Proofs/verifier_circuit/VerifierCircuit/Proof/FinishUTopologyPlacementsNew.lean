module

public import VerifierCircuit.Proof.FinishUTopologyPlacements
import Batteries.Control.Lemmas

/-! # Topology of the placements

The placements of like stackings are like (`placementsNew_topology`). The index of a block is data, so a group reads
it only through hints of its bits, and a block with a constant power has the same index in each run, since powers of
`x` below `2^64 - 1` are distinct. The runs of one kappa and the places of each run then record the same cells
(`group_topology`, `place_topology`, `placeSlots_topology`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

attribute [local instance] lexOrd

private theorem fields {x y : Placements} (h : PlacementsLike x y) : x.aboveWindow = y.aboveWindow ∧
    x.groups = y.groups ∧ x.columns = y.columns ∧ x.sides = y.sides ∧ x.pushed = y.pushed := by
  have e := h.2
  obtain ⟨_, _, _, _, _, _⟩ := x
  obtain ⟨_, _, _, _, _, _⟩ := y
  simpa [Erase.placements] using e

private theorem like_of {x y : Placements} (k : KappasLike x.kappas y.kappas) (a : x.aboveWindow = y.aboveWindow)
    (g : x.groups = y.groups) (c : x.columns = y.columns) (s : x.sides = y.sides) (p : x.pushed = y.pushed) :
    PlacementsLike x y := by
  refine ⟨k, ?_⟩
  obtain ⟨_, _, _, _, _, _⟩ := x
  obtain ⟨_, _, _, _, _, _⟩ := y
  simp_all [Erase.placements]

private theorem block_parts {a b : Block} (h : Erase.block a = Erase.block b) :
    a.kappa = b.kappa ∧ a.power = b.power := by
  obtain ⟨k, p, i⟩ := a
  obtain ⟨k', p', i'⟩ := b
  simpa [Erase.block] using h

private theorem zip_left {α β γ : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (rel : List.Forall₂ R xs ys) :
    ∀ {ps qs : List γ}, ps.length = qs.length → List.Forall₂ (fun a b => R a.1 b.1) (xs.zip ps) (ys.zip qs) := by
  induction rel with
  | nil => intro ps qs _; exact .nil
  | cons r _ ih =>
    intro ps qs h
    cases ps <;> cases qs
    · exact .nil
    · simp at h
    · simp at h
    · exact .cons r (ih (Nat.succ.inj h))

/-- A run of blocks whose indices are data records the same cells and places from like placements and runs that
agree up to their indices. -/
theorem group_topology (cube : Nat) {run run' : List Block} (h : run.map Erase.block = run'.map Erase.block)
    (top : Nat) : StatePair PlacementsLike (Placements.group cube run top) (Placements.group cube run' top) Eq := by
  unfold Placements.group
  have rel := Erase.forall₂_of_map h
  have hlen : run'.length = run.length := by
    rw [← List.length_map (f := Erase.block), ← h, List.length_map]
  cases run with
  | nil => exact StatePair.failure
  | cons first rest =>
  cases run' with
  | nil => simp at hlen
  | cons first' rest' =>
  obtain ⟨hkappa, -⟩ := block_parts (List.forall₂_cons.mp rel).1
  dsimp only
  rw [hlen, ← hkappa]
  apply StatePair.get.bind; intro p p' like
  apply (StatePair.lift (SameRuns.option (like.1.getElem? first.kappa))).bind; intro kap kap' hk
  obtain ⟨ho, -, hstep⟩ := kappa_parts hk
  rw [← hstep, ← OneHot.low_like ho, ← OneHot.high_like ho]
  apply StatePair.get.bind; intro p₁ p₁' like₁
  rw [← (fields like₁).1]
  apply (StatePair.lift (fixed_option _).sameRuns).bindEq; intro above
  have candidate (v v' carry length : Nat) : StatePair PlacementsLike (do
      let bits ← liftM (Universal.hints v (kap.oneHot.low + log2Ceil (first :: rest).length) length)
      forIn (List.range' (kap.oneHot.low + log2Ceil (first :: rest).length) (kap.oneHot.high - kap.oneHot.low))
        PUnit.unit fun k _ => do
          let a ← liftM above[k - log2Ceil (first :: rest).length]?
          let b ← liftM ((Val.constant 1).add a)
          let c ← liftM bits[k]?
          liftM (assertEqIf b c (Val.constant 0))
          pure (ForInStep.yield PUnit.unit)
      pure bits : StateT Placements Build (List Val)) (do
      let bits ← liftM (Universal.hints v' (kap.oneHot.low + log2Ceil (first :: rest).length) length)
      forIn (List.range' (kap.oneHot.low + log2Ceil (first :: rest).length) (kap.oneHot.high - kap.oneHot.low))
        PUnit.unit fun k _ => do
          let a ← liftM above[k - log2Ceil (first :: rest).length]?
          let b ← liftM ((Val.constant 1).add a)
          let c ← liftM bits[k]?
          liftM (assertEqIf b c (Val.constant 0))
          pure (ForInStep.yield PUnit.unit)
      pure bits) Eq := by
    apply (StatePair.lift (hints_topology _ _ _ _)).bind; rintro bits _ rfl
    apply (StatePair.loop (X := Eq) (P := Eq) (List.forall₂_same.mpr fun _ _ => rfl) rfl fun k _ e c _ e' => ?_).bind
    · intro _ _ _; exact .pure rfl
    · subst e e'
      exact (StatePair.lift (fixed_option _).sameRuns).bindEq fun _ =>
        (StatePair.lift (add_topology _ _).sameRuns).bindEq fun _ =>
          (StatePair.lift (fixed_option _).sameRuns).bindEq fun _ =>
            (StatePair.lift (assertEqIf_topology _ _ _).sameRuns).bindEq fun _ => .pure (.yield rfl)
  apply (candidate _ _ 0 top).bind; rintro low _ rfl
  split
  on_goal 1 => apply (candidate _ _ 1 (top + 1)).bind; rintro high _ rfl
  on_goal 2 => apply (StatePair.pure (R := Eq) rfl).bind; rintro high _ rfl
  all_goals
    apply (StatePair.lift (powerOf_topology _).sameRuns).bindEq; intro lowPower
    apply (StatePair.lift (powerOf_topology _).sameRuns).bindEq; intro highPower
    apply (StatePair.fold (X := Eq) (P := Eq) (List.forall₂_same.mpr fun _ _ => rfl) rfl fun c _ e x _ e' => ?_).bind
    · rintro ⟨steps, _⟩ _ rfl
      apply StatePair.get.bind; intro p₂ p₂' like₂
      rw [← (fields like₂).2.1]
      apply (StatePair.lift (fixed_option _).sameRuns).bindEq; intro groups
      apply (StatePair.mapEq (X := fun a b => Erase.block a.1 = Erase.block b.1) ?_ (zip_left rel (by simp))).bind
      · rintro places _ rfl
        refine (StatePair.modify ?_).bind fun _ _ _ => .pure rfl
        intro x y like
        obtain ⟨a, g, c, s, q⟩ := fields like
        exact like_of like.1 a (by rw [g]) c s q
      · rintro ⟨b, pos⟩ ⟨b', pos'⟩ hb
        obtain ⟨-, hpow⟩ := block_parts hb
        dsimp only
        rw [← hpow]
        apply (StatePair.lift (hints_topology _ _ _ _)).bind; rintro bits _ rfl
        apply (StatePair.fold (X := Eq) (P := Eq) (List.forall₂_same.mpr fun _ _ => rfl) rfl
          fun c _ e x _ e' => ?_).bind
        · rintro within _ rfl
          exact (StatePair.lift (mux_topology _ _ _).sameRuns).bindEq fun _ =>
            (StatePair.lift (mul_topology _ _).sameRuns).bindEq fun _ =>
              (StatePair.lift (assertEq_topology _ _).sameRuns).bindEq fun _ => .pure rfl
        · subst e e'
          exact (StatePair.lift (add_topology _ _).sameRuns).bindEq fun _ =>
            (StatePair.lift (mul_topology _ _).sameRuns).bindEq fun _ =>
              (StatePair.lift (add_topology _ _).sameRuns).bindEq fun _ => StatePair.lift (mul_topology _ _).sameRuns
    · subst e e'
      exact (StatePair.lift (mul_topology _ _).sameRuns).bindEq fun _ => .pure rfl

private theorem splitBy_loop_map {α β : Type} (f : α → β) {R : α → α → Bool} {R' : β → β → Bool}
    (hR : ∀ a b, R a b = R' (f a) (f b)) : ∀ (l : List α) (b : α) (r : List α) (acc : List (List α)),
    (List.splitBy.loop R l b r acc).map (List.map f) =
      List.splitBy.loop R' (l.map f) (f b) (r.map f) (acc.map (List.map f))
  | [], b, r, acc => by simp [List.splitBy.loop, List.map_reverse]
  | a :: l, b, r, acc => by
    simp only [List.splitBy.loop, List.map_cons, ← hR]
    cases R b a <;> simp only [splitBy_loop_map f hR l, List.map_cons, List.map_nil, List.map_reverse]

private theorem splitBy_map {α β : Type} (f : α → β) {R : α → α → Bool} {R' : β → β → Bool}
    (hR : ∀ a b, R a b = R' (f a) (f b)) (xs : List α) :
    (xs.splitBy R).map (List.map f) = (xs.map f).splitBy R' := by
  cases xs with
  | nil => rfl
  | cons a as => simp only [List.splitBy, List.map_cons]; exact splitBy_loop_map f hR as a [] []

private theorem runs_like {blocks blocks' : List Block} (h : blocks.map Erase.block = blocks'.map Erase.block) :
    List.Forall₂ (fun a b => a.map Erase.block = b.map Erase.block)
      (blocks.splitBy fun a b => a.kappa == b.kappa) (blocks'.splitBy fun a b => a.kappa == b.kappa) := by
  apply Erase.forall₂_of_map
  rw [splitBy_map Erase.block (R := fun a b => a.kappa == b.kappa) (R' := fun a b => a.kappa == b.kappa)
    (fun _ _ => rfl), splitBy_map Erase.block (R := fun a b => a.kappa == b.kappa)
    (R' := fun a b => a.kappa == b.kappa) (fun _ _ => rfl), h]

private theorem constant_pair (v : Val) :
    StatePair PlacementsLike (do return decide (v = .constant (← liftM v.value)) : StateT Placements Build Bool)
      (do return decide (v = .constant (← liftM v.value))) Eq := by
  apply (StatePair.lift (value_fixed v).sameRuns).bind; intro x y same
  cases cells : v.cells with
  | none => rw [same cells]; exact .pure rfl
  | some _ =>
    have other (z : E) : v ≠ .constant z := fun e => by simp [e, Val.constant] at cells
    simp only [other]; exact .pure rfl

/-- The places of blocks that agree up to their indices record the same cells, where the cube has fewer than 64
coordinates. -/
theorem place_topology (cube : Nat) {blocks blocks' : List Block} (h : blocks.map Erase.block = blocks'.map Erase.block)
    (top : Nat) (small : top < 64) :
    StatePair PlacementsLike (Placements.place cube blocks top) (Placements.place cube blocks' top) Eq := by
  unfold Placements.place
  apply (StatePair.mapEq (fun run run' hr => ?_) (runs_like h)).bind
  · rintro places _ rfl; exact .pure rfl
  · have rel := Erase.forall₂_of_map hr
    have all : StatePair PlacementsLike
        (run.allM fun block => do return decide (block.power = .constant (← liftM block.power.value)))
        (run'.allM fun block => do return decide (block.power = .constant (← liftM block.power.value))) Eq := by
      clear hr
      induction rel with
      | nil => rw [List.allM_nil]; exact .pure rfl
      | cons hb _ ih =>
        rw [List.allM_cons, List.allM_cons, ← (block_parts hb).2]
        apply (constant_pair _).bind; rintro c _ rfl
        cases c
        · exact .pure rfl
        · exact ih
    apply all.bind; rintro c _ rfl
    split
    · apply StatePair.mapEq (fun b b' hb => ?_) rel
      obtain ⟨hk, hp⟩ := block_parts hb
      rw [← hk, ← hp]
      exact (StatePair.lift (exponentBits_topology _ _ _ _ _ small)).bindEq fun _ => .pure rfl
    · exact group_topology cube hr top

private theorem discard_pair {σ α β : Type} {S : σ → σ → Prop} {f : StateT σ Build α} {g : StateT σ Build β}
    {R : α → β → Prop} (h : StatePair S f g R) :
    StatePair S ((StateT.map ∘ Function.const α) PUnit.unit f) ((StateT.map ∘ Function.const β) PUnit.unit g) Eq := by
  have e (γ : Type) (k : StateT σ Build γ) :
      (StateT.map ∘ Function.const γ) PUnit.unit k = k >>= fun _ => pure PUnit.unit := rfl
  rw [e, e]
  exact h.bind fun _ _ _ => .pure rfl

private theorem guard_pair {σ : Type} {S : σ → σ → Prop} (p : Prop) [Decidable p] :
    StatePair S (guard p : StateT σ Build Unit) (guard p) Eq := by
  by_cases hp : p
  · simp only [hp, guard_true]; exact .pure rfl
  · simp only [hp, guard_false]; exact StatePair.failure

private theorem set_column_like {x y : Placements} (h : PlacementsLike x y) (i : Nat) (v : Option Place) :
    PlacementsLike { x with columns := x.columns.set i v } { y with columns := y.columns.set i v } := by
  obtain ⟨a, g, c, s, q⟩ := fields h
  exact like_of h.1 a g (by simp only [c]) s q

/-- The places of the slots of q_keccak record the same cells from like placements. -/
theorem placeSlots_topology {slots slots' : List (Nat × Block)}
    (hs : List.Forall₂ (fun a b => a.1 = b.1 ∧ Erase.block a.2 = Erase.block b.2) slots slots') {q q' : Block}
    (hq : Erase.block q = Erase.block q') (width top : Nat) (small : top < 64) :
    StatePair PlacementsLike (Placements.placeSlots slots q width top) (Placements.placeSlots slots' q' width top)
      Eq := by
  unfold Placements.placeSlots
  have all : StatePair PlacementsLike
      (slots.allM fun x => match x with
        | (_, block) => do return decide (block.power = .constant (← liftM block.power.value)))
      (slots'.allM fun x => match x with
        | (_, block) => do return decide (block.power = .constant (← liftM block.power.value))) Eq := by
    induction hs with
    | nil => rw [List.allM_nil]; exact .pure rfl
    | cons hb _ ih =>
      rw [List.allM_cons, List.allM_cons]
      dsimp only
      rw [← (block_parts hb.2).2]
      apply (constant_pair _).bind; rintro c _ rfl
      cases c
      · exact .pure rfl
      · exact ih
  apply all.bind; rintro c _ rfl
  dsimp only
  split
  · apply (StatePair.loop (P := Eq) hs rfl fun x y hxy _ _ _ => ?_).bind
    · intro _ _ _; exact .pure rfl
    · obtain ⟨column, b⟩ := x
      obtain ⟨column', b'⟩ := y
      obtain ⟨rfl, hb⟩ := hxy
      obtain ⟨hk, hp⟩ := block_parts hb
      dsimp only
      rw [← hk, ← hp]
      apply (StatePair.lift (exponentBits_topology _ _ _ _ _ small)).bind; rintro bits _ rfl
      exact (StatePair.modify fun _ _ h => set_column_like h _ _).bind
        fun _ _ _ => .pure (.yield rfl)
  · apply StatePair.get.bind; intro p p' like
    rw [← (fields like).2.2.1]
    apply (StatePair.lift (fixed_option _).sameRuns).bind; rintro place _ rfl
    split
    on_goal 1 => simp only [pure_bind]
    on_goal 2 =>
      apply (discard_pair (group_topology 0 (show [q].map Erase.block = [q'].map Erase.block by simp [hq]) top)).bind
      intro _ _ _
      apply StatePair.get.bind; intro p₁ p₁' like₁
      rw [← (fields like₁).2.1]
      simp only [pure_bind]
    all_goals
      apply (StatePair.loop (P := Eq) hs rfl fun x y hxy _ _ _ => ?_).bind
      · intro _ _ _; exact .pure rfl
      · obtain ⟨column, b⟩ := x
        obtain ⟨column', b'⟩ := y
        obtain ⟨rfl, hb⟩ := hxy
        obtain ⟨hk, -⟩ := block_parts hb
        dsimp only
        rw [← hk]
        apply (StatePair.lift (fixed_option _).sameRuns).bind; rintro slot _ rfl
        dsimp only
        exact (StatePair.modify fun _ _ h => set_column_like h _ _).bind fun _ _ _ => .pure (.yield rfl)

private theorem stacking_fields {a b : Stacking} (h : StackingLike a b) : a.stack.high = b.stack.high ∧
    a.depth.high = b.depth.high ∧ a.columns.map (Option.map Erase.block) = b.columns.map (Option.map Erase.block) ∧
    a.sides.map (List.map Erase.block) = b.sides.map (List.map Erase.block) := by
  have e := h.2
  obtain ⟨_, _, _, _, _, _⟩ := a
  obtain ⟨_, _, _, _, _, _⟩ := b
  simp only [Erase.stacking, Stacking.mk.injEq] at e
  exact ⟨OneHot.high_like e.1, OneHot.high_like e.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2⟩

private theorem blocks_like {cs cs' : List (Option Block)}
    (h : cs.map (Option.map Erase.block) = cs'.map (Option.map Erase.block)) :
    (cs.zipIdx.filterMap fun x => x.1.map (x.2, ·)).map (fun p => (p.1, Erase.block p.2)) =
      (cs'.zipIdx.filterMap fun x => x.1.map (x.2, ·)).map (fun p => (p.1, Erase.block p.2)) := by
  have key (ds : List (Option Block)) :
      (ds.zipIdx.filterMap fun x => x.1.map (x.2, ·)).map (fun p => (p.1, Erase.block p.2)) =
        (ds.map (Option.map Erase.block)).zipIdx.filterMap fun x => x.1.map (x.2, ·) := by
    rw [List.zipIdx_map, List.map_filterMap, List.filterMap_map]
    congr 1; funext x
    obtain ⟨b, c⟩ := x
    cases b <;> rfl
  rw [key, key, h]

private theorem zip_same {α β γ : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (rel : List.Forall₂ R xs ys)
    (zs : List γ) : List.Forall₂ (fun a b => R a.1 b.1 ∧ a.2 = b.2) (xs.zip zs) (ys.zip zs) := by
  induction rel generalizing zs with
  | nil => exact .nil
  | cons r _ ih => cases zs with
    | nil => exact .nil
    | cons z zs => exact .cons ⟨r, rfl⟩ (ih zs)

private theorem pairs_rel {xs ys : List (Nat × Block)}
    (h : xs.map (fun p => (p.1, Erase.block p.2)) = ys.map (fun p => (p.1, Erase.block p.2))) :
    List.Forall₂ (fun a b => a.1 = b.1 ∧ Erase.block a.2 = Erase.block b.2) xs ys :=
  (Erase.forall₂_of_map h).imp fun _ _ e => Prod.mk.inj e

/-- Like stackings give like placements, where the stack log and the bus depth are below 64. -/
theorem placementsNew_topology {stacking stacking' : Stacking} (h : StackingLike stacking stacking')
    (l : LeanVM.Protocol.Verifier.Layout) (small : stacking.stack.high < 64 ∧ stacking.depth.high < 64) :
    SameRuns (Placements.new stacking l) (Placements.new stacking' l) PlacementsLike := by
  obtain ⟨hstack, hdepth, hcols, hsides⟩ := stacking_fields h
  unfold Placements.new
  rw [← hstack, ← hdepth]
  dsimp only
  apply SameRuns.bind (SameRuns.mapM (X := fun a b => (a.1, Erase.kappa a.2) = (b.1, Erase.kappa b.2)) (Q := Eq)
    ?_ (Erase.forall₂_of_map h.1.toList))
  · intro above above' e
    rw [List.forall₂_eq_eq_eq] at e
    subst e
    have hb := blocks_like hcols
    generalize (List.filterMap (fun x => Option.map (fun x_1 => (x.2, x_1)) x.1) stacking.columns.zipIdx) = B at hb ⊢
    generalize (List.filterMap (fun x => Option.map (fun x_1 => (x.2, x_1)) x.1) stacking'.columns.zipIdx) = B' at hb ⊢
    have part (q : Nat × Block → Bool) (hq : ∀ x, q (x.1, Erase.block x.2) = q x) :
        (B.filter q).map (fun p => (p.1, Erase.block p.2)) = (B'.filter q).map (fun p => (p.1, Erase.block p.2)) := by
      have e (C : List (Nat × Block)) : (C.filter q).map (fun p => (p.1, Erase.block p.2)) =
          (C.map (fun p => (p.1, Erase.block p.2))).filter q := by
        rw [List.filter_map]; congr 2; funext x; exact (hq x).symm
      rw [e, e, hb]
    have side (i : Nat) (hi : i < 2) : stacking.sides[i].map Erase.block = stacking'.sides[i].map Erase.block := by
      have e := congrArg (fun v => v[i]) hsides
      simpa only [Vector.getElem_map] using e
    have sideLength (i : Nat) (hi : i < 2) : stacking.sides[i].length = stacking'.sides[i].length := by
      rw [← List.length_map (f := Erase.block), side i hi, List.length_map]
    apply SameRuns.bind ((show StatePair PlacementsLike _ _ (fun (_ _ : Unit) => True) from ?_).run ?_)
    · rintro ⟨_, p⟩ ⟨_, p'⟩ ⟨_, like⟩
      apply SameRuns.pure; exact like
    · simp only [List.partition_eq_filter_filter]
      have stacked := part (fun x => !(LeanVM.Protocol.Verifier.keccakSlot x.1).isSome) fun _ => rfl
      have slots := part (fun x => (LeanVM.Protocol.Verifier.keccakSlot x.1).isSome) fun _ => rfl
      apply (place_topology 0 ?_ _ small.1).bind
      · rintro places _ rfl
        apply (StatePair.loop (P := Eq) (zip_same (pairs_rel stacked) places) rfl fun x y hxy _ _ _ => ?_).bind
        · intro _ _ _
          apply (StatePair.lift (SameRuns.option (E := Erase.block) ?_)).bind
          · intro q q' hq
            apply (placeSlots_topology (pairs_rel slots) hq _ _ small.1).bind; intro _ _ _
            have each (i : Nat) (hi : i < 2) (cube tables : Nat) : StatePair PlacementsLike (do
                guard (tables ≤ stacking.sides[i].length)
                let framework ← Placements.place cube stacking.sides[i] stacking.depth.high
                pure #v[framework.take (stacking.sides[i].length - tables),
                  framework.drop (stacking.sides[i].length - tables)]) (do
                guard (tables ≤ stacking'.sides[i].length)
                let framework ← Placements.place cube stacking'.sides[i] stacking.depth.high
                pure #v[framework.take (stacking'.sides[i].length - tables),
                  framework.drop (stacking'.sides[i].length - tables)]) Eq := by
              rw [← sideLength i hi]
              apply (guard_pair _).bindEq; intro _
              exact (place_topology cube (side i hi) _ small.2).bindEq fun _ => .pure rfl
            apply (each 0 (by decide) 1 _).bindEq; intro push
            apply (each 1 (by decide) 2 _).bindEq; intro count
            refine StatePair.modify fun x y like => ?_
            obtain ⟨a, g, c, -, q⟩ := fields like
            exact like_of like.1 a g c rfl q
          · have e := congrArg (fun xs => (xs[LeanVM.Protocol.Verifier.qkeccak]?).join) hcols
            simp only [List.getElem?_map] at e
            cases h1 : stacking.columns[LeanVM.Protocol.Verifier.qkeccak]? <;>
              cases h2 : stacking'.columns[LeanVM.Protocol.Verifier.qkeccak]? <;> simp_all
        · obtain ⟨⟨column, b⟩, place⟩ := x
          obtain ⟨⟨column', b'⟩, place'⟩ := y
          obtain ⟨⟨rfl, -⟩, rfl⟩ := hxy
          exact (StatePair.modify fun _ _ h => set_column_like h _ _).bind fun _ _ _ => .pure (.yield rfl)
      · have e := congrArg (List.map Prod.snd) stacked
        simpa only [List.map_map, Function.comp_def] using e
    · have len : stacking.columns.length = stacking'.columns.length := by
        rw [← List.length_map (f := Option.map Erase.block), hcols, List.length_map]
      refine ⟨h.1, ?_⟩
      simp only [Erase.placements, len]
  · rintro ⟨source, ⟨o, m, st⟩⟩ ⟨source', ⟨o', m', st'⟩⟩ e
    simp only [Erase.kappa, Prod.mk.injEq, Kappa.mk.injEq] at e
    obtain ⟨rfl, ho, rfl, -⟩ := e
    dsimp only
    rw [← OneHot.low_like ho, ← OneHot.high_like ho]
    apply Mirrors.sameRuns
    refine (Mirrors.mapListEq _ fun _ => ?_).bindEq fun _ => .pure rfl
    split
    · exact .pure rfl
    split
    · exact .pure rfl
    · exact (fixed_option _).bindEq fun _ => add_topology _ _
end VerifierCircuit.Proof
