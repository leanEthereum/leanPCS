-- New here: what every run of the prover's copy of the verifier's prefix returns, structurally.
module

public import Pi1.Complete.NaturalC
public import Pi1.Sound.Code.Out

/-!
# The combined claims' commitments and the stacks' layouts

**`AlwC p P`**: every run of the channel program `p` over the random permutation, from every channel, that returns a
value returns one satisfying `P`. Walked through `reduceCombined` (normalised by the soundness side's restatements,
`Pi1.Sound.Code`), the heap's fold with its invariant (the relations only grow, the leaves' chunks are
`leafChunkOf`'s): **`reduceCombined_out`**, every value it returns has its combined claims on `C1`, `C2` and the
setup, in this order, and the stacks' layouts of the shape (`stackLayouts shape (c2ColumnsOf shape)`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Sound.Code Pi1.Flock
open PcsUse (Always always_bind always_pure)

/-- **Every run's value satisfies `P`.** -/
def AlwC {α : Type} (p : ChannelM Rpm.Comp α) (P : α → Prop) : Prop :=
  ∀ c, Always (runC p Rpm.queryPermutation c) fun r ↦ ∀ a, r.1 = .ok a → P a

theorem alwC_true {α : Type} (p : ChannelM Rpm.Comp α) : AlwC p fun _ ↦ True := fun _ ↦
  PcsUse.Always.mono (fun _ _ _ _ ↦ trivial) (Pi1.Sound.always_true _)

theorem alwC_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : AlwC (pure a : ChannelM Rpm.Comp α) P :=
  fun c ↦ by
    rw [runC_pure]
    intro b hb
    cases hb
    exact h

theorem alwC_bind {α β : Type} {p : ChannelM Rpm.Comp α} {f : α → ChannelM Rpm.Comp β} {Q : α → Prop}
    {P : β → Prop} (hp : AlwC p Q) (hf : ∀ a, Q a → AlwC (f a) P) : AlwC (p >>= f) P := fun c ↦ by
  rw [runC_bind]
  refine always_bind (hp c) fun r hr ↦ ?_
  obtain ⟨_ | a, c'⟩ := r
  · intro b hb
    cases hb
  · exact hf a (hr a rfl) c'

theorem alwC_reject {α : Type} (e : Error) :
    AlwC (Channel.reject (S := E) (M := ChannelM Rpm.Comp) e : ChannelM Rpm.Comp α) fun _ ↦ False := fun c ↦ by
  rw [runC_reject]
  intro a ha
  cases ha

theorem alwC_bind_true {α β : Type} {p : ChannelM Rpm.Comp α} {f : α → ChannelM Rpm.Comp β} {P : β → Prop}
    (hf : ∀ a, AlwC (f a) P) : AlwC (p >>= f) P :=
  alwC_bind (alwC_true p) fun a _ ↦ hf a

theorem alwC_map {α β : Type} {p : ChannelM Rpm.Comp α} {f : α → β} {P : β → Prop} (h : AlwC p fun a ↦ P (f a)) :
    AlwC (f <$> p) P := by
  rw [map_eq_bind_pure_comp]
  exact alwC_bind h fun a ha ↦ alwC_pure ha

/-- A fold, an invariant relating the start and each step's value. -/
theorem alwC_foldlM {α β : Type} (R : β → β → Prop) (hrefl : ∀ b, R b b) (htrans : ∀ a b c, R a b → R b c → R a c)
    (f : β → α → ChannelM Rpm.Comp β) (hf : ∀ b a, AlwC (f b a) (R b)) :
    ∀ (l : List α) (b : β), AlwC (l.foldlM f b) (R b)
  | [], b => alwC_pure (hrefl b)
  | a :: l, b => by
    rw [List.foldlM_cons]
    exact alwC_bind (hf b a) fun b' hb' ↦ fun c ↦ PcsUse.Always.mono
      (fun r hr x hx ↦ htrans _ _ _ hb' (hr x hx)) (alwC_foldlM R hrefl htrans f hf l b' c)

/-! ## The heap's fold -/

/-- Some relation on the commitment `c`. -/
def HasRel (rels : Array (Relation E)) (c : Commitment) : Prop := ∃ r ∈ rels.toList, r.commitment = c

theorem hasRel_push (rels : Array (Relation E)) (x : Relation E) {c : Commitment} (h : HasRel rels c) :
    HasRel (rels.push x) c :=
  exists_push rels x h

theorem hasRel_push_self (rels : Array (Relation E)) (x : Relation E) {c : Commitment} (h : x.commitment = c) :
    HasRel (rels.push x) c :=
  exists_push_self rels x h

/-- **The heap fold's step**: the relations only grow, the block's chunks are appended. -/
def HeapStep (acc : Array (Relation E) × Array (Nat × List Nat)) (bi : Block × Nat)
    (acc' : Array (Relation E) × Array (Nat × List Nat)) : Prop :=
  (∀ c, HasRel acc.1 c → HasRel acc'.1 c) ∧ acc'.2 = acc.2 ++ (leafChunkOf bi).toList.toArray

/-- **The heap fold**: the relations only grow, the blocks' chunks are appended. -/
def HeapFold (l : List (Block × Nat)) (acc acc' : Array (Relation E) × Array (Nat × List Nat)) : Prop :=
  (∀ c, HasRel acc.1 c → HasRel acc'.1 c) ∧ acc'.2 = acc.2 ++ (l.filterMap leafChunkOf).toArray

theorem alwC_foldlM_heap (f : Array (Relation E) × Array (Nat × List Nat) → Block × Nat →
      ChannelM Rpm.Comp (Array (Relation E) × Array (Nat × List Nat)))
    (hf : ∀ acc bi, AlwC (f acc bi) (HeapStep acc bi)) :
    ∀ (l : List (Block × Nat)) (acc : Array (Relation E) × Array (Nat × List Nat)),
      AlwC (l.foldlM f acc) (HeapFold l acc)
  | [], acc => alwC_pure ⟨fun _ h ↦ h, by simp⟩
  | bi :: l, acc => by
    rw [List.foldlM_cons]
    refine alwC_bind (hf acc bi) fun acc1 h1 c ↦ PcsUse.Always.mono (fun r hr x hx ↦ ?_)
      (alwC_foldlM_heap f hf l acc1 c)
    obtain ⟨g2, e2⟩ := hr x hx
    refine ⟨fun c' h ↦ g2 c' (h1.1 c' h), ?_⟩
    rw [e2, h1.2, List.filterMap_cons]
    cases leafChunkOf bi <;> simp

/-- The heap fold, then a continuation. -/
theorem alwC_bind_heap {γ : Type} (f : Array (Relation E) × Array (Nat × List Nat) → Block × Nat →
      ChannelM Rpm.Comp (Array (Relation E) × Array (Nat × List Nat)))
    (l : List (Block × Nat)) (acc : Array (Relation E) × Array (Nat × List Nat))
    {k : Array (Relation E) × Array (Nat × List Nat) → ChannelM Rpm.Comp γ} {P : γ → Prop}
    (hf : ∀ acc bi, AlwC (f acc bi) (HeapStep acc bi)) (hk : ∀ acc', HeapFold l acc acc' → AlwC (k acc') P) :
    AlwC (l.foldlM f acc >>= k) P :=
  alwC_bind (alwC_foldlM_heap f hf l acc) hk

theorem hasRel_push_term (rels : Array (Relation E)) (col : Column) (pt : List E) (k v : E) {c : Commitment}
    (h : col.commitment = c) : HasRel (rels.push ⟨[term col pt k], v⟩) c :=
  hasRel_push_self rels _ h

/-- **The combined claims' commitments**, when each commitment has a relation. -/
theorem combined_fst (rels : Array (Relation E)) (rho : E) (h1 : HasRel rels .c1) (h2 : HasRel rels .c2)
    (h3 : HasRel rels .setup) :
    (commitments.filterMap fun c ↦ (combineE rels.toList c rho).map fun x ↦ (c, x)).map (·.1) =
      [.c1, .c2, .setup] := by
  rw [filterMap_combine_get _ _ (combineE_isSome _ _ _ h1) (combineE_isSome _ _ _ h2) (combineE_isSome _ _ _ h3)]
  rfl

/-- The heap fold's step, closed. -/
theorem heapStep_push (acc : Array (Relation E) × Array (Nat × List Nat)) (bi : Block × Nat) (x : Relation E)
    (y : Array (Nat × List Nat)) (hy : y = acc.2 ++ (leafChunkOf bi).toList.toArray) :
    HeapStep acc bi (acc.1.push x, y) :=
  ⟨fun _ h ↦ hasRel_push _ _ h, hy⟩

/-- **The walk**: binds whose value does not matter, the heap's fold with its invariant, the branches. -/
macro "alwc_step" : tactic => `(tactic| first
  | with_reducible refine alwC_bind_heap _ _ _ (fun acc bi ↦ ?_) (fun acc' hacc' ↦ ?_)
  | with_reducible refine alwC_bind (alwC_reject _) fun _ h ↦ h.elim
  | with_reducible refine alwC_bind_true fun _ ↦ ?_
  | with_reducible refine alwC_pure ?_
  | split
  | (simp only [pure_bind, bind_assoc]; done)
  | simp only [pure_bind, bind_assoc])

set_option linter.unusedTactic false in
set_option linter.extra.unreachableTactic false in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **What the prefix returns**: its combined claims on `C1`, `C2` and the setup, in order, and the shape's
layouts. -/
theorem reduceCombined_out (shape : Shape) (pw : List E) :
    AlwC (reduceCombined (S := E) (M := ChannelM Rpm.Comp) shape pw) fun out ↦
      out.combined.map (·.1) = [.c1, .c2, .setup] ∧ out.layouts = stackLayouts shape (c2ColumnsOf shape) := by
  unfold reduceCombined
  simp only [bits_eq, mul_eq, add_eq, one_eq, zero_eq, const_eq, mapM_pure_fun, squares_eq, eqKernel_eq, digits_eq,
    activeVanishingFromBits_eq, tablePart_eq _ _ _ (length_weights _), constraintRelation_eq, quotientTerms_eq,
    combine_eq, target_eq, verifyWalked_eq, equalRelation_eq, ite_pure, bind_assoc, map_bind, bind_map_left,
    pure_bind, filterMapM_pure]
  repeat' alwc_step
  -- The heap fold's steps.
  all_goals try (refine heapStep_push _ _ _ _ ?_; unfold leafChunkOf; split <;> simp_all; done)
  -- The end.
  all_goals refine ⟨combined_fst _ _ ?_ ?_ ?_, ?_⟩
  all_goals try (repeat (first
    | (with_reducible apply hasRel_push_term); rfl
    | apply hasRel_push
    | apply (‹HeapFold _ _ _›).1))
  all_goals (rw [(‹HeapFold _ _ _›).2]; simp [c2ColumnsOf, leafChunksOf_eq])

end Pi1.Complete

end

/-- info: 'Pi1.Complete.reduceCombined_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.reduceCombined_out
