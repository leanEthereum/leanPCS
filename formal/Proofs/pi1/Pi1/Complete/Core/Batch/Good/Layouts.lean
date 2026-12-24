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

/-- The steps of a walk to the result. -/
macro "post_walk" : tactic => `(tactic| repeat' (first
  | with_reducible refine post_bindR (post_heapFold _ ?_ _ _) fun _ _ ↦ ?_
  | with_reducible refine post_bind fun _ ↦ ?_
  | with_reducible refine post_map fun _ ↦ ?_
  | with_reducible refine post_pure ?_))

end Pi1.Complete.Good

end
