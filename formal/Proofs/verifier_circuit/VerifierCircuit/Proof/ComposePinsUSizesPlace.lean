module

public import VerifierCircuit.Proof.ComposePinsUSizesPlaceGroup
import LeanPcs.Field
import Batteries.Control.Lemmas
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.SplitBy

/-! # Pins of the placements

The placements keep the reach. A run of blocks with constant powers gets fixed places and performs no join. The group
of another run joins only the powers of its blocks with new words, so the power of a run of one block that is checked
later stays alone, since it shares no word with the runs checked before it.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The words of the cells of the powers of blocks. -/
def powerWords (blocks : List Block) : List Word :=
  blocks.flatMap fun b => match b.power.cells with
    | some x => x.toList
    | none => []

/-- A fixed place belongs to a block with a constant power. -/
def FixedOk (b : Block) (place : Place) : Prop := ∀ bits kappa, place = .fixed bits kappa → b.power.cells = none

/-- Two reaches chain with the old words of both. -/
private theorem Reach.append {old old' : List Word} {s t u : Builder} (a : Reach old s t) (b : Reach old' t u) :
    Reach (old ++ old') s u :=
  (a.weaken fun _ m => .inl (List.mem_append_left _ m)).trans (b.weaken fun _ m => .inl (List.mem_append_right _ m))

private theorem mem_powerWords {blocks : List Block} {w : Word} (m : w ∈ powerWords blocks) :
    ∃ b ∈ blocks, ∃ x, b.power.cells = some x ∧ w ∈ x.toList := by
  obtain ⟨b,mb,mw⟩ := List.mem_flatMap.mp m
  split at mw
  · exact ⟨b,mb,_,by assumption,mw⟩
  · cases mw

/-- The power of a run of one block stays a constant or alone where the runs before it keep the alone words. -/
private theorem alone_keeps {runs : List (List Block)} {b : Block} {s u : Builder}
    (h : b.power.cells = none ∨ AloneVal s b.power) (k : Reach (powerWords runs.flatten) s u)
    (apart : ∀ r ∈ runs, ∀ c ∈ r, Apart c.power b.power) : b.power.cells = none ∨ AloneVal u b.power := by
  refine h.imp_right fun ⟨x,hx,al⟩ => ⟨x,hx,fun i => (al i).imp_right fun ⟨a,d⟩ => ⟨k.alone _ a fun m => ?_,d⟩⟩
  obtain ⟨c,mc,y,hy,my⟩ := mem_powerWords m
  obtain ⟨r,mr,mcr⟩ := List.mem_flatten.mp mc
  exact a.ne_zero (apart r mr c mcr y x hy hx _ my (by simp))

/-- Marks of the cells of powers in the frame of their own words. -/
private theorem Marked.own {old : List Word} {n : Nat} {s : Builder} {blocks : List Block} {b : Block}
    (h : Marked (Fenced old n) s b.power) (m : b ∈ blocks) :
    Marked (Fenced (powerWords blocks) s.parent.size) s b.power :=
  fun x hx => ⟨fun i => .inr (.inl (List.mem_flatMap.mpr ⟨b,m,by rw [hx]; simp⟩)),(h x hx).2⟩

section
variable {old : List Word} {s₀ s : Builder} {J : Placements → Prop} {q : Placements}

/-- The test that each power is a constant performs no join. -/
private theorem allConstant_steps {β : Type} (xs : List β) (power : β → Val) (hq : J q) :
    SSteps old s₀ s q (xs.allM fun x => do
      let v ← liftM (power x).value
      pure (decide (power x = Val.constant v)))
      fun t c q' => J q' ∧ Quiet s t ∧ (c = true → ∀ x ∈ xs, (power x).cells = none) := by
  induction xs generalizing s q with
  | nil => rw [List.allM_nil]; exact SSteps.pure ⟨hq,Quiet.refl _,fun _ _ m => absurd m List.not_mem_nil⟩
  | cons x xs ih =>
    rw [List.allM_cons]
    refine SSteps.bind (SSteps.bind (SSteps.keep hq
      (BSteps.runs (R := fun _ _ => True) (Val.value_quiet _) fun _ _ _ _ _ => trivial)) fun u v q1 _ ⟨hq1,qv,_⟩ =>
        SSteps.pure (R := fun t c q' => J q' ∧ Quiet s t ∧ (c = true → (power x).cells = none))
          ⟨hq1,qv,fun e => by rw [of_decide_eq_true e]; rfl⟩) fun u c q1 _ ⟨hq1,qc,hc⟩ => ?_
    split
    · rename_i e
      exact BSteps.mono (ih hq1) fun t r ⟨h1,h2,h3⟩ => ⟨h1,qc.trans h2,fun e' y m =>
        (List.mem_cons.mp m).elim (fun e'' => e'' ▸ hc e) fun m => h3 e' y m⟩
    · exact SSteps.pure ⟨hq1,qc,fun e => by cases e⟩

/-- The bits of the index of a constant power are constants and perform no join. -/
private theorem exponentBits_quiet {power : Val} (h : power.cells = none) (e a b : Nat) :
    BSteps old s₀ s (exponentBits power e a b) fun t _ => Quiet s t := by
  refine BSteps.reach fun x t run st => ?_
  unfold exponentBits at run
  obtain ⟨v,u,hv,k⟩ := build_bind run
  have qv := Val.value_quiet _ hv st.size
  split at k
  · have qk := (by repeat quiet_step : Quietly _) k (qv.values st.size)
    exact ⟨Reach.of_quiet (qv.trans qk) st,qv.trans qk⟩
  · rename_i ne
    obtain ⟨cells,o⟩ := power
    cases h
    simp [Val.value,Val.assigned] at hv
    obtain ⟨rfl,-⟩ := hv
    exact absurd (by simp [Val.constant]) ne

/-- The places of a run keep the reach. A fixed place belongs to a constant power. -/
private theorem run_steps {cube top : Nat} {run : List Block} (le : s₀.parent.size ≤ s.parent.size) (hq : J q)
    (hJ : ∀ q' (gs : Vector (List Group) 3), J q' → J { q' with groups := gs })
    (lowValue : ∀ q', J q' → ∀ (a : Source) (k : Kappa), q'.kappas[a]? = some k → k.oneHot.low ≤ k.oneHot.value)
    (powers : ∀ b ∈ run, Marked (Fenced old s₀.parent.size) s b.power)
    (single : ∀ b, run = [b] → b.power.cells = none ∨ AloneVal s b.power) :
    SSteps old s₀ s q (do
      let c ← run.allM fun block => do
        let v ← liftM block.power.value
        pure (decide (block.power = Val.constant v))
      if c = true then run.mapM fun block => do
          let bits ← liftM (exponentBits block.power block.index 0 top)
          pure (Place.fixed bits block.kappa)
        else Placements.group cube run top)
      fun _ places q' => J q' ∧ List.Forall₂ FixedOk run places := by
  refine SSteps.bind (allConstant_steps run Block.power hq) fun u c q1 su ⟨hq1,qc,hc⟩ => ?_
  split
  · rename_i e
    refine BSteps.mono (SSteps.forall₂ (Q := FixedOk) (fun _ q => J q) hq1 fun u' b q' m _ hq' => ?_)
      fun _ _ h => ⟨h.2,h.1⟩
    exact SSteps.bind (SSteps.keep hq' (exponentBits_quiet (hc e b m) _ _ _)) fun _ _ _ _ ⟨hq'',_⟩ =>
      SSteps.pure ⟨fun _ _ _ => hc e b m,hq''⟩
  · exact BSteps.mono (group_steps cube run top (by omega) hq1 hJ (lowValue _ hq1)
      (fun b m => (powers b m).fenced_grow su) fun b e => (single b e).imp_right fun al => AloneVal.quiet al qc)
      fun _ _ h => ⟨h.1,h.2.imp fun _ _ ⟨_,_,_,_,e⟩ _ _ e' => by rw [e] at e'; cases e'⟩

/-- The places of runs keep the reach and keep alone each alone word outside the powers of the runs. -/
private theorem runs_steps {cube top : Nat} (hJ : ∀ q' (gs : Vector (List Group) 3), J q' → J { q' with groups := gs })
    (lowValue : ∀ q', J q' → ∀ (a : Source) (k : Kappa), q'.kappas[a]? = some k → k.oneHot.low ≤ k.oneHot.value) :
    ∀ (runs : List (List Block)) {s : Builder} {q : Placements}, s₀.parent.size ≤ s.parent.size → J q →
    (∀ r ∈ runs, ∀ b ∈ r, Marked (Fenced old s₀.parent.size) s b.power) →
    (∀ b, [b] ∈ runs → b.power.cells = none ∨ AloneVal s b.power) →
    runs.Pairwise (fun r r' => r'.length = 1 → ∀ b ∈ r, ∀ b' ∈ r', Apart b.power b'.power) →
    SSteps old s₀ s q (runs.mapM fun run => do
      let c ← run.allM fun block => do
        let v ← liftM block.power.value
        pure (decide (block.power = Val.constant v))
      if c = true then run.mapM fun block => do
          let bits ← liftM (exponentBits block.power block.index 0 top)
          pure (Place.fixed bits block.kappa)
        else Placements.group cube run top)
      fun t placess q' => J q' ∧ Reach (powerWords runs.flatten) s t ∧ List.Forall₂ (List.Forall₂ FixedOk) runs placess
  | [], _, _, _, hq, _, _, _ => fun _ _ run r => by cases run; exact ⟨r,Nat.le_refl _,hq,Reach.refl r.state,.nil⟩
  | r :: rest, s, q, le, hq, powers, alone, apart => by
    rw [List.mapM_cons]
    obtain ⟨before,after⟩ := List.pairwise_cons.mp apart
    have single (b : Block) (e : r = [b]) := alone b (e ▸ List.mem_cons_self ..)
    refine SSteps.bind (R := fun t places q' => (J q' ∧ List.Forall₂ FixedOk r places) ∧ Reach (powerWords r) s t)
      (BSteps.with (run_steps (cube := cube) (top := top) le hq hJ lowValue (powers r (by simp)) single)
      fun x t hrun st => (run_steps (old := powerWords r) (s₀ := s) (Nat.le_refl _) hq hJ lowValue
        (fun b m => (powers r (by simp) b m).own m) single x t hrun (Reach.refl st)).1)
      fun u places q1 su ⟨⟨hq1,fixed⟩,keep⟩ => ?_
    refine SSteps.bind (runs_steps hJ lowValue rest (by omega) hq1
      (fun r' m b mb => (powers r' (List.mem_cons_of_mem _ m) b mb).fenced_grow su)
      (fun b m => alone_keeps (runs := [r]) (alone b (List.mem_cons_of_mem _ m)) (by simpa using keep)
        fun r'' mr c mc => by
          rw [List.mem_singleton.mp mr] at mc
          exact before [b] m rfl c mc b (List.mem_singleton_self b)) after)
      fun t placess q2 _ ⟨hq2,keep',fixed'⟩ => SSteps.pure ⟨hq2,?_,.cons fixed fixed'⟩
    simpa [powerWords] using Reach.append keep keep'

/-- The places of the blocks of a cube keep the reach and keep alone each alone word outside their powers. A fixed place
belongs to a constant power. The hypotheses `hJ` and `lowValue` are those of `group_steps`. The power of a run of one
block is a constant or alone (`alone`), and no run before it shares a word with that power (`apart`). The check of
that block can have the constant 1 on the left side, so the power must still be a constant or alone there. -/
theorem place_steps (cube : Nat) (blocks : List Block) (top : Nat) (le : s₀.parent.size ≤ s.parent.size) (hq : J q)
    (hJ : ∀ q' (gs : Vector (List Group) 3), J q' → J { q' with groups := gs })
    (lowValue : ∀ q', J q' → ∀ (a : Source) (k : Kappa), q'.kappas[a]? = some k → k.oneHot.low ≤ k.oneHot.value)
    (powers : ∀ b ∈ blocks, Marked (Fenced old s₀.parent.size) s b.power)
    (alone : ∀ b, [b] ∈ blocks.splitBy (fun a b => a.kappa == b.kappa) → b.power.cells = none ∨ AloneVal s b.power)
    (apart : (blocks.splitBy fun a b => a.kappa == b.kappa).Pairwise
      fun r r' => r'.length = 1 → ∀ b ∈ r, ∀ b' ∈ r', Apart b.power b'.power) :
    SSteps old s₀ s q (Placements.place cube blocks top) fun t places q' =>
      J q' ∧ Reach (powerWords blocks) s t ∧ List.Forall₂ FixedOk blocks places := by
  unfold Placements.place
  dsimp only
  have flat := List.flatten_splitBy (fun a b : Block => a.kappa == b.kappa) blocks
  refine SSteps.bind (runs_steps hJ lowValue _ le hq (fun r m b mb => powers b (by
      rw [← flat]; exact List.mem_flatten.mpr ⟨r,m,mb⟩)) alone apart)
    fun t placess q' _ ⟨hq',keep,fixed⟩ => SSteps.pure ⟨hq',by rwa [flat] at keep,?_⟩
  rw [← flat]
  exact List.rel_flatten fixed

end

/-- The steps of `Placements.new st` keep the kappas of the state, and a fixed place only for a constant power. -/
def Keep (st : Stacking) (q : Placements) : Prop :=
  q.kappas = st.kappas ∧ ∀ (c : Nat) bits kappa, q.columns[c]? = some (some (Place.fixed bits kappa)) →
    ∃ b : Block, st.columns[c]? = some (some b) ∧ b.power.cells = none

private theorem Keep.set {st : Stacking} {q : Placements} {c : Nat} {place : Place} (h : Keep st q)
    (ok : ∀ bits kappa, place = .fixed bits kappa → ∃ b : Block, st.columns[c]? = some (some b) ∧
      b.power.cells = none) :
    Keep st { q with columns := q.columns.set c (some place) } := by
  refine ⟨h.1,fun c' bits kappa e => ?_⟩
  by_cases ec : c = c'
  · subst ec
    rw [List.getElem?_set_self'] at e
    obtain ⟨_,e⟩ := Option.map_eq_some_iff.mp e
    cases e.2
    exact ok bits kappa rfl
  · rw [List.getElem?_set_ne ec] at e
    exact h.2 c' bits kappa e

section
variable {σ : Type} {old : List Word} {s₀ s : Builder} {p : σ}

/-- A guard keeps the builder and the state where its condition holds, and fails where it does not. -/
theorem SSteps.guard {c : Prop} [Decidable c] {R : Builder → Unit → σ → Prop} (h : c → R s () p) :
    SSteps old s₀ s p (guard c : StateT σ Build Unit) R := by
  by_cases hc : c
  · rw [show (_root_.guard c : StateT σ Build Unit) = Pure.pure () by simp [hc]]; exact SSteps.pure (h hc)
  · rw [show (_root_.guard c : StateT σ Build Unit) = Alternative.failure by simp [hc]]; exact SSteps.failure

end

private theorem discard_bind {α β : Type} (f : StateT Placements Build α) (g : PUnit → StateT Placements Build β) :
    (discard f >>= g) = f >>= fun _ => g () := by
  simp only [Functor.discard,LawfulFunctor.map_const,Function.comp_apply,map_eq_pure_bind,bind_assoc,pure_bind]

section
variable {old : List Word} {s₀ s : Builder} {q : Placements} {st : Stacking}

/-- The places of the slots of q_keccak keep the reach. The group of a fixed q_keccak has a constant power. -/
private theorem placeSlots_steps {slots : List (Nat × Block)} {qk : Block} {width top : Nat}
    (le : s₀.parent.size ≤ s.parent.size) (hq : Keep st q)
    (lowValue : ∀ (a : Source) (k : Kappa), st.kappas[a]? = some k → k.oneHot.low ≤ k.oneHot.value)
    (hslots : ∀ x ∈ slots, st.columns[x.1]? = some (some x.2))
    (hqk : st.columns[LeanVM.Protocol.Verifier.qkeccak]?.join = some qk) :
    SSteps old s₀ s q (Placements.placeSlots slots qk width top) fun _ _ q' => Keep st q' := by
  unfold Placements.placeSlots
  refine SSteps.bind (allConstant_steps slots (·.2.power) hq) fun u c q1 su ⟨hq1,_,hc⟩ => ?_
  have grouped (g : Nat) {u : Builder} {q' : Placements} (hq' : Keep st q') :
      SSteps old s₀ u q' (do
        forIn slots PUnit.unit fun x _ => do
          let slot ← liftM (LeanVM.Protocol.Verifier.keccakSlot x.1)
          modify fun placements => { placements with columns := (placements.columns.set x.1
            (some (Place.grouped g x.2.kappa ((List.range width).map fun m =>
              Val.constant (if slot.testBit m = true then 1 else 0)) (.constant 0)))) }
          pure (ForInStep.yield PUnit.unit)
        pure () : StateT Placements Build Unit) fun _ _ q'' => Keep st q'' :=
    SSteps.bind (SSteps.loop (R := fun _ _ q => Keep st q) hq' fun _ x _ _ _ _ hq'' =>
      SSteps.bind (SSteps.lookup hq'') fun _ _ _ _ ⟨h,_⟩ =>
        SSteps.bind (SSteps.modify (Q := fun _ _ q => Keep st q) (h.set fun _ _ e => by cases e))
          fun _ _ _ _ h' => SSteps.pure h') fun _ _ _ _ h => SSteps.pure h
  split
  · rename_i e
    refine SSteps.bind (SSteps.loop (R := fun _ _ q => Keep st q) hq1 fun _ x _ q' m _ hq' => ?_)
      fun _ _ _ _ h => SSteps.pure h
    exact SSteps.bind (SSteps.keep hq' (exponentBits_quiet (hc e x m) _ _ _)) fun _ _ _ _ ⟨hq'',_⟩ =>
      SSteps.bind (SSteps.modify (Q := fun _ _ q => Keep st q) (hq''.set fun _ _ _ => ⟨x.2,hslots x m,hc e x m⟩))
        fun _ _ _ _ h => SSteps.pure h
  · refine SSteps.get (SSteps.bind (SSteps.lookup hq1) fun u2 place q2 su2 ⟨hq2,hp,e2⟩ => ?_)
    subst e2
    split
    · exact SSteps.bind (SSteps.pure (R := fun _ _ q => Keep st q) hq2) fun _ g _ _ h => grouped g h
    · obtain ⟨b,hb,hconst⟩ := hq1.2 _ _ _ (Option.join_eq_some_iff.mp hp)
      obtain rfl : b = qk := by rw [hb] at hqk; simpa using hqk
      rw [discard_bind]
      refine SSteps.bind (group_steps 0 [b] top (by omega) hq2 (fun _ _ h => h) (by rw [hq2.1]; exact lowValue)
        (fun b' m => by rw [List.mem_singleton.mp m]; exact Marked.none hconst)
        fun b' e => .inl (by simp at e; subst e; exact hconst)) fun _ _ q3 _ ⟨hq3,_⟩ => ?_
      exact SSteps.get (SSteps.bind (SSteps.pure (R := fun _ _ q => Keep st q) hq3) fun _ g _ _ h => grouped g h)

end

/-- The blocks of the stack and the slots of q_keccak lie in their columns. -/
private theorem column_of_mem {st : Stacking} {p : Nat × Block → Bool} {x : Nat × Block}
    (m : x ∈ ((st.columns.zipIdx.filterMap fun (block, column) => block.map (column, ·)).partition p).1 ∨
      x ∈ ((st.columns.zipIdx.filterMap fun (block, column) => block.map (column, ·)).partition p).2) :
    st.columns[x.1]? = some (some x.2) := by
  rw [List.partition_eq_filter_filter] at m
  obtain ⟨⟨block,c⟩,mc,e⟩ := List.mem_filterMap.mp (m.elim List.mem_of_mem_filter List.mem_of_mem_filter)
  obtain ⟨b,rfl,rfl⟩ := Option.map_eq_some_iff.mp e
  exact List.mem_zipIdx_iff_getElem?.mp mc

/-- The placements keep the reach. -/
theorem placementsU_steps {s₀ s : Builder} {st : Stacking} (l : LeanVM.Protocol.Verifier.Layout)
    (h : PlacementsInput (Late s₀.parent.size) s st) : BSteps [] s₀ s (Placements.new st l) fun _ _ => True := by
  refine BSteps.of_size fun le => ?_
  have lowValue (q' : Placements) (hq' : Keep st q') (a : Source) (k : Kappa) (e : q'.kappas[a]? = some k) :
      k.oneHot.low ≤ k.oneHot.value := h.kappas a k (hq'.1 ▸ e)
  have powers (blocks : List Block) (mb : blocks ∈ [checkedStack st, st.sides[0], st.sides[1]]) {u : Builder}
      (le' : s.parent.size ≤ u.parent.size) : ∀ b ∈ blocks, Marked (Fenced [] s₀.parent.size) u b.power :=
    fun b m => by
      rw [← List.flatten_splitBy (fun a b : Block => a.kappa == b.kappa) blocks] at m
      obtain ⟨r,mr,m⟩ := List.mem_flatten.mp m
      exact (h.powers r (List.mem_flatMap.mpr ⟨blocks,mb,mr⟩) b m).fenced.fenced_grow le'
  have ap := h.apart
  simp only [checkedRuns,List.flatMap_cons,List.flatMap_nil,List.append_nil,← List.append_assoc] at ap
  obtain ⟨ap01,ap2,ap01_2⟩ := List.pairwise_append.mp ap
  obtain ⟨ap0,ap1,ap0_1⟩ := List.pairwise_append.mp ap01
  have side (cube : Nat) (blocks : List Block) (tables : Nat) {u : Builder} {q : Placements} (hq : Keep st q)
      (le' : s₀.parent.size ≤ u.parent.size) (powers : ∀ b ∈ blocks, Marked (Fenced [] s₀.parent.size) u b.power)
      (alone : ∀ b, [b] ∈ blocks.splitBy (fun a b => a.kappa == b.kappa) → b.power.cells = none ∨ AloneVal u b.power)
      (apart : (blocks.splitBy fun a b => a.kappa == b.kappa).Pairwise
        fun r r' => r'.length = 1 → ∀ b ∈ r, ∀ b' ∈ r', Apart b.power b'.power) :
      SSteps [] s₀ u q (do
        guard (tables ≤ blocks.length)
        let framework ← Placements.place cube blocks st.depth.high
        pure #v[framework.take (blocks.length - tables), framework.drop (blocks.length - tables)])
        fun t _ q' => Keep st q' ∧ Reach (powerWords blocks) u t :=
    SSteps.bind (SSteps.guard (R := fun t _ q' => t = u ∧ q' = q) fun _ => ⟨rfl,rfl⟩) fun _ _ _ _ ⟨e,e'⟩ => by
      subst e e'
      exact SSteps.bind (place_steps cube blocks _ le' hq (fun _ _ h => h) lowValue powers alone apart)
        fun _ _ _ _ ⟨hq',keep,_⟩ => SSteps.pure ⟨hq',keep⟩
  unfold Placements.new
  dsimp only
  refine BSteps.bind (BSteps.calm (Quietly.list _ fun _ => by repeat (first | apply Val.add_quiet | quiet_step)))
    fun u0 aboveWindow le0 q0 => BSteps.bind (R := fun _ _ => True) ?_ fun _ _ _ _ => BSteps.pure trivial
  have alone (blocks : List Block) (mb : blocks ∈ [checkedStack st, st.sides[0], st.sides[1]]) (b : Block)
      (m : [b] ∈ blocks.splitBy fun a b => a.kappa == b.kappa) : b.power.cells = none ∨ AloneVal u0 b.power :=
    (h.alone b (List.mem_flatMap.mpr ⟨blocks,mb,m⟩)).imp_right (AloneVal.quiet · q0)
  show SSteps [] s₀ u0 _ _ fun _ _ _ => True
  refine SSteps.bind (place_steps 0 _ st.stack.high (le.trans le0)
      ⟨rfl,fun c bits kappa e => by simp [List.getElem?_replicate] at e⟩ (fun _ _ h => h) lowValue
      (powers (checkedStack st) (by simp) le0) (alone (checkedStack st) (by simp)) ap0)
    fun u1 places q1 le1 ⟨hq1,keep1,fixed⟩ => ?_
  refine SSteps.bind (SSteps.loop (R := fun t _ q => Keep st q ∧ t = u1) ⟨hq1,rfl⟩ fun _ x _ q' m _ ⟨hq',e⟩ =>
      SSteps.bind (SSteps.modify (Q := fun t _ q => Keep st q ∧ t = u1) ⟨hq'.set fun bits kappa ex =>
        ⟨x.1.2,column_of_mem (.inr (List.of_mem_zip m).1),
          List.forall₂_zip (List.forall₂_map_left_iff.mp fixed) m bits kappa ex⟩,e⟩) fun _ _ _ _ h => SSteps.pure h)
    fun u2 _ q2 _ ⟨hq2,e2⟩ => ?_
  subst e2
  refine SSteps.bind (SSteps.lookup (J := Keep st) hq2) fun u3 qk q3 _ ⟨hq3,hqk,e3⟩ => ?_
  subst e3
  refine SSteps.bind (SSteps.alone (le.trans (le0.trans le1)) fun old s₀ le' =>
      placeSlots_steps le' hq3 h.kappas (fun x m => column_of_mem (.inl m)) hqk)
    fun u4 _ q4 le4 ⟨r4,hq4⟩ => ?_
  have keep4 : Reach (powerWords (checkedStack st)) u0 u4 :=
    keep1.trans (r4.weaken fun _ m => absurd m List.not_mem_nil)
  refine SSteps.bind (side 1 st.sides[0] l.push.length hq4 (le.trans (le0.trans (le1.trans le4)))
      (powers _ (by simp) (le0.trans (le1.trans le4)))
      (fun b m => alone_keeps (runs := (checkedStack st).splitBy fun a b => a.kappa == b.kappa)
        (alone _ (by simp) b m) (by simpa [List.flatten_splitBy] using keep4)
        fun r mr c mc => ap0_1 r mr [b] m rfl c mc b (List.mem_singleton_self b)) ap1)
    fun u5 push q5 le5 ⟨hq5,keep5⟩ => ?_
  refine SSteps.bind (side 2 st.sides[1] l.count.length hq5 (le.trans (le0.trans (le1.trans (le4.trans le5))))
      (powers _ (by simp) (le0.trans (le1.trans (le4.trans le5))))
      (fun b m => alone_keeps (runs := (checkedStack st).splitBy (fun a b => a.kappa == b.kappa) ++
          st.sides[0].splitBy fun a b => a.kappa == b.kappa)
        (alone _ (by simp) b m) (by simpa [List.flatten_splitBy,powerWords] using Reach.append keep4 keep5)
        fun r mr c mc => ap01_2 r mr [b] m rfl c mc b (List.mem_singleton_self b)) ap2)
    fun _ _ _ _ _ => SSteps.modify trivial

end VerifierCircuit.Proof.Pins.Front
