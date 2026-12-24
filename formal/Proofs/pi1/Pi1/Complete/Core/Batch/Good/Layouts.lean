-- New here: the layouts the verifier's prefix returns are π1's (WP-π1c, core fork D4).
module

public import Pi1.Complete.NaturalC
public import Pi1.Complete.Core.Batch.Good.Sizes

/-!
# The layouts `reduceCombined` returns

Every run of the verifier's prefix `reduceCombined` (the prover's `combinedOn`, `Spec/Pi1/Prover/Claims.lean`) in
`ChannelM Id` that returns, at a valid shape, returns π1's layouts `layoutsOf shape` (**`reduceCombined_layouts`**):
its `C2` layout's leaf chunks are the heap's blocks' (`heapFold_snd`, `leafChunksOf_eq`), read off no value. Stated
with `Post x Q`: every result of a run of `x` satisfies `Q`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Good

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Sound.Code Pi1.Flock

/-- **Every result of a run of `x`**, from every channel over every permutation, satisfies `Q`. -/
def Post {α : Type} (x : ChannelM Id α) (Q : α → Prop) : Prop :=
  ∀ (π : KeccakState → Id KeccakState) (c : KeccakChannel) (a : α) (c' : KeccakChannel),
    runC x π c = (.ok a, c') → Q a

theorem post_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Post (pure a) Q := by
  intro π c b c' hr
  rw [runC_pure] at hr
  cases hr
  exact h

theorem post_bind {α β : Type} {x : ChannelM Id α} {f : α → ChannelM Id β} {Q : β → Prop}
    (hf : ∀ a, Post (f a) Q) : Post (x >>= f) Q := by
  intro π c b c' hr
  rw [runC_bind] at hr
  generalize runC x π c = p at hr
  obtain ⟨r, c1⟩ := p
  cases r with
  | ok a => exact hf a π c1 b c' hr
  | error e => cases hr

theorem post_map {α β : Type} {x : ChannelM Id α} {f : α → β} {Q : β → Prop} (hf : ∀ a, Q (f a)) :
    Post (f <$> x) Q := by
  rw [map_eq_bind_pure_comp]
  exact post_bind fun a ↦ post_pure (hf a)

theorem post_bindR {α β : Type} {x : ChannelM Id α} {f : α → ChannelM Id β} {R : α → Prop} {Q : β → Prop}
    (hx : Post x R) (hf : ∀ a, R a → Post (f a) Q) : Post (x >>= f) Q := by
  intro π c b c' hr
  rw [runC_bind] at hr
  generalize hp : runC x π c = p at hr
  obtain ⟨r, c1⟩ := p
  cases r with
  | ok a => exact hf a (hx π c a c1 hp) π c1 b c' hr
  | error e => cases hr

/-- **The heap's fold records each used block's leaf chunks**, whatever it computes of its values. -/
theorem post_heapFold (F : Array (Relation E) × Array (ℕ × List ℕ) → Block × ℕ →
      ChannelM Id (Array (Relation E) × Array (ℕ × List ℕ)))
    (hF : ∀ acc bi, Post (F acc bi) fun acc' ↦ acc'.2 = acc.2 ++ (leafChunkOf bi).toList.toArray) :
    ∀ (L : List (Block × ℕ)) (init : Array (Relation E) × Array (ℕ × List ℕ)),
      Post (L.foldlM F init) fun p ↦ p.2 = init.2 ++ (L.filterMap leafChunkOf).toArray
  | [], init => post_pure (by simp)
  | bi :: L, init => by
    rw [List.foldlM_cons]
    refine post_bindR (hF init bi) fun acc h ↦ ?_
    refine fun π c a c' hr ↦ (post_heapFold F hF L acc π c a c' hr).trans ?_
    rw [h, List.filterMap_cons]
    cases leafChunkOf bi <;> simp

/-- The layouts from the heap's recorded chunks. -/
theorem layouts_of_chunks (shape : Shape) (p : Array (Relation E) × Array (ℕ × List ℕ))
    (hp : p.2 = #[] ++ (shape.heap.blocks.zipIdx.filterMap leafChunkOf).toArray) :
    stackLayouts shape (c2Columns shape.heap.h (chunks (constraintCount shape)) p.2.toList) =
      Pi1.Ids.layoutsOf shape := by
  rw [hp]
  unfold Pi1.Ids.layoutsOf
  rw [Pi1.Ids.leafChunksOf_code, leafChunksOf_eq]
  simp

/-- The steps of a walk to the result. -/
macro "post_walk" : tactic => `(tactic| repeat' (first
  | with_reducible refine post_bindR (post_heapFold _ ?_ _ _) fun _ _ ↦ ?_
  | with_reducible refine post_bind fun _ ↦ ?_
  | with_reducible refine post_map fun _ ↦ ?_
  | with_reducible refine post_pure ?_))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The verifier's prefix returns π1's layouts**, at a valid shape. -/
theorem reduceCombined_layouts (shape : Shape) (hv : shape.validate = true) (pw : List E) :
    Post (reduceCombined (S := E) (M := ChannelM Id) shape pw) (fun out ↦ out.layouts = Pi1.Ids.layoutsOf shape) := by
  unfold reduceCombined
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, bits_eq, mul_eq, add_eq, one_eq,
    zero_eq, const_eq, mapM_pure_fun, squares_eq, eqKernel_eq, digits_eq, activeVanishingFromBits_eq,
    tablePart_eq _ _ _ (length_weights _), constraintRelation_eq, quotientTerms_eq, combine_eq, target_eq,
    verifyWalked_eq, equalRelation_eq, ite_pure, bind_assoc, map_bind, bind_map_left]
  post_walk
  · intro acc bi
    split
    · exact post_pure (by simp [leafChunkOf, *])
    · split <;> exact post_pure (by simp [leafChunkOf, *])
  · exact layouts_of_chunks shape _ (by assumption)

end Pi1.Complete.Good

end

/-- info: 'Pi1.Complete.Good.reduceCombined_layouts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Good.reduceCombined_layouts
