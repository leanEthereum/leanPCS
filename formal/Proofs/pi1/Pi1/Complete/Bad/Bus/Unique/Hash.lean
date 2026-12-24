-- New here: two SHAKE256-320 hashes at a function agree only on one message, unless two calls collide.
module

public import Pi1.Complete.Bad.Bus.Unique.Edges

/-!
# One message a SHAKE256-320 digest

At a function `g`, two messages of one length whose SHAKE256-320 digests agree are equal, unless two distinct calls of
their sponges have outputs that agree on their digest part or their capacity (**`shake_unique`**, with `NoColl` the
absence of such a pair): going back from the last call, equal inputs give equal capacities of the previous outputs,
hence equal previous calls, hence equal blocks.

At the edges' function, a pair of colliding recorded calls of two sponges is a binding collision
(**`noColl_or_someBad`**, by `Edges.chain_spongeOK` and `Edges.someBad_of_coll`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Bad

attribute [local irreducible] LeanPcs.pcsKit

open Common LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs LeanPcs.Complete Pi1.Sound.Rate

/-- The blocks of the sponge. -/
abbrev Blk : Type := Common.DigestBytes320 × Common.KRest320

/-- **No two distinct calls collide**: among the inputs, two distinct ones' outputs at `g` differ in their digest part
and in their capacity. -/
def NoColl (g : KeccakState → KeccakState) (S : List KeccakState) : Prop :=
  ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → digestPart (g x) ≠ digestPart (g x') ∧ capOf (g x) ≠ capOf (g x')

theorem NoColl.mono {g : KeccakState → KeccakState} {S T : List KeccakState} (h : NoColl g T)
    (hST : ∀ x ∈ S, x ∈ T) : NoColl g S :=
  fun x hx x' hx' hne ↦ h x (hST x hx) x' (hST x' hx') hne

/-! ## The sponge's states and calls, from the end -/

theorem spongeEnd_snoc (g : KeccakState → KeccakState) :
    ∀ (s : PcsUse.SpSt) (bs : List Blk) (B : Blk),
      spongeEnd g s (bs ++ [B]) = kitAt g (Common.absorb (spongeEnd g s bs) B)
  | s, [], B => by rw [List.nil_append, spongeEnd_cons, spongeEnd_nil, spongeEnd_nil]
  | s, C :: bs, B => by
    rw [List.cons_append, spongeEnd_cons, spongeEnd_cons, spongeEnd_snoc g _ bs B]

theorem spongeInputs_snoc (g : KeccakState → KeccakState) :
    ∀ (s : PcsUse.SpSt) (bs : List Blk) (B : Blk),
      spongeInputs g s (bs ++ [B]) =
        spongeInputs g s bs ++ [pcsKit.state.symm (Common.absorb (spongeEnd g s bs) B)]
  | s, [], B => by
    rw [List.nil_append, spongeInputs_cons, spongeEnd_nil]
    rfl
  | s, C :: bs, B => by
    rw [List.cons_append, spongeInputs_cons, spongeInputs_cons, spongeEnd_cons, spongeInputs_snoc g _ bs B,
      List.cons_append]

/-- The sponge has one input a block. -/
theorem length_spongeInputs (g : KeccakState → KeccakState) :
    ∀ (s : PcsUse.SpSt) (bs : List Blk), (spongeInputs g s bs).length = bs.length
  | _, [] => rfl
  | s, B :: bs => by rw [spongeInputs_cons, List.length_cons, length_spongeInputs g _ bs, List.length_cons]

/-- The kit state of `g` at a state is its output's: digest part and capacity. -/
theorem kitAt_symm (g : KeccakState → KeccakState) (a : PcsUse.SpSt) :
    kitAt g a = pcsKit.state (g (pcsKit.state.symm a)) := kitAt_eq g a

theorem absorb_inj {s : PcsUse.SpSt} {B B' : Blk} (h : Common.absorb s B = Common.absorb s B') : B = B' := by
  have h1 : Common.rxor s.1 B = Common.rxor s.1 B' := congrArg Prod.fst h
  have := congrArg (Common.rxor s.1) h1
  rwa [Common.rxor_cancel, Common.rxor_cancel] at this

/-- **One chain of blocks a last call**: two block lists of one length whose last calls are equal are equal, unless two
distinct calls of their sponges collide. -/
theorem sponge_unique (g : KeccakState → KeccakState) (s0 : PcsUse.SpSt) :
    ∀ (n : ℕ) (cs cs' : List Blk) (C C' : Blk), cs.length = n → cs'.length = n →
      NoColl g (spongeInputs g s0 (cs ++ [C]) ++ spongeInputs g s0 (cs' ++ [C'])) →
      Common.absorb (spongeEnd g s0 cs) C = Common.absorb (spongeEnd g s0 cs') C' → cs = cs' ∧ C = C'
  | 0, cs, cs', C, C', h1, h2, _, he => by
    rw [List.length_eq_zero_iff.mp h1, List.length_eq_zero_iff.mp h2] at he ⊢
    exact ⟨rfl, absorb_inj he⟩
  | n + 1, cs, cs', C, C', h1, h2, hnc, he => by
    obtain ⟨ds, D, hds⟩ := List.eq_nil_or_concat cs |>.resolve_left (by intro h; subst h; simp at h1)
    obtain ⟨ds', D', hds'⟩ := List.eq_nil_or_concat cs' |>.resolve_left (by intro h; subst h; simp at h2)
    rw [List.concat_eq_append] at hds hds'
    subst hds hds'
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at h1 h2
    obtain ⟨x, hxd⟩ : ∃ x, x = pcsKit.state.symm (Common.absorb (spongeEnd g s0 ds) D) := ⟨_, rfl⟩
    obtain ⟨x', hxd'⟩ : ∃ x', x' = pcsKit.state.symm (Common.absorb (spongeEnd g s0 ds') D') := ⟨_, rfl⟩
    have he' := he
    rw [spongeEnd_snoc, spongeEnd_snoc, kitAt_symm, kitAt_symm, ← hxd, ← hxd'] at he'
    have hcap : capOf (g x) = capOf (g x') := by
      have h2' := congrArg Prod.snd he'
      rw [absorb_snd, absorb_snd] at h2'
      exact h2'
    have hxx : x = x' := by
      by_contra hne
      have hx : x ∈ spongeInputs g s0 (ds ++ [D] ++ [C]) ++ spongeInputs g s0 (ds' ++ [D'] ++ [C']) := by
        refine List.mem_append_left _ ?_
        rw [spongeInputs_snoc, spongeInputs_snoc, ← hxd]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hx' : x' ∈ spongeInputs g s0 (ds ++ [D] ++ [C]) ++ spongeInputs g s0 (ds' ++ [D'] ++ [C']) := by
        refine List.mem_append_right _ ?_
        rw [spongeInputs_snoc, spongeInputs_snoc, ← hxd']
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
      exact (hnc x hx x' hx' hne).2 hcap
    have hab : Common.absorb (spongeEnd g s0 ds) D = Common.absorb (spongeEnd g s0 ds') D' :=
      pcsKit.state.symm.injective (hxd.symm.trans (hxx.trans hxd'))
    have hsub : NoColl g (spongeInputs g s0 (ds ++ [D]) ++ spongeInputs g s0 (ds' ++ [D'])) :=
      hnc.mono fun y hy ↦ by
        rw [spongeInputs_snoc g s0 (ds ++ [D]), spongeInputs_snoc g s0 (ds' ++ [D'])]
        rcases List.mem_append.mp hy with hy | hy
        · exact List.mem_append_left _ (List.mem_append_left _ hy)
        · exact List.mem_append_right _ (List.mem_append_left _ hy)
    obtain ⟨rfl, rfl⟩ := sponge_unique g s0 n ds ds' D D' h1 h2 hsub hab
    exact ⟨rfl, absorb_inj he⟩

/-! ## SHAKE256-320 -/

/-- SHAKE256-320 absorbs `x.length / 136 + 1` blocks for `x`. -/
theorem length_shakeBlocks (x : Spec.Bytes) : (shakeBlocks x).length = x.length / 136 + 1 := by
  rw [shakeBlocks, pcsKit_pad, Common.padding320_pad_length,
    Common.tagSplit_concat (by decide)]

/-- The calls of SHAKE256-320 of `x` at `g`. -/
def shakeCalls (g : KeccakState → KeccakState) (x : Spec.Bytes) : List KeccakState :=
  spongeInputs g pcsKit.iv (shakeBlocks x)

theorem pad_inj {x x' : Spec.Bytes} (h : shakeBlocks x = shakeBlocks x') : x = x' := by
  have h1 := Common.Padding.unpad_pad pcsKit.pad (x ++ [shakeTag])
  have h2 := Common.Padding.unpad_pad pcsKit.pad (x' ++ [shakeTag])
  rw [show pcsKit.pad.pad (x ++ [shakeTag]) = shakeBlocks x from rfl, h] at h1
  rw [show pcsKit.pad.pad (x' ++ [shakeTag]) = shakeBlocks x' from rfl, h1] at h2
  exact List.append_cancel_right (Option.some.inj h2)

/-- **One message of a length a SHAKE256-320 digest** at `g`, unless two distinct calls collide. -/
theorem shake_unique (g : KeccakState → KeccakState) {x x' : Spec.Bytes} (hl : x.length = x'.length)
    (hnc : NoColl g (shakeCalls g x ++ shakeCalls g x'))
    (h : Id.run (shake256_320With (fun z ↦ (pure (g z) : Id KeccakState)) x) =
      Id.run (shake256_320With (fun z ↦ (pure (g z) : Id KeccakState)) x')) : x = x' := by
  rw [shake_eq, shake_eq] at h
  have hd := pcsKit.digest.symm.injective h
  have hlen : (shakeBlocks x).length = (shakeBlocks x').length := by
    rw [length_shakeBlocks, length_shakeBlocks, hl]
  obtain ⟨cs, C, hc⟩ := (List.eq_nil_or_concat (shakeBlocks x)).resolve_left (by
    intro h0; have := length_shakeBlocks x; rw [h0] at this; simp at this)
  obtain ⟨cs', C', hc'⟩ := (List.eq_nil_or_concat (shakeBlocks x')).resolve_left (by
    intro h0; have := length_shakeBlocks x'; rw [h0] at this; simp at this)
  rw [List.concat_eq_append] at hc hc'
  rw [hc, hc'] at hlen
  simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
  unfold shakeCalls at hnc
  rw [hc, hc'] at hnc hd
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = pcsKit.state.symm (Common.absorb (spongeEnd g pcsKit.iv cs) C) := ⟨_, rfl⟩
  obtain ⟨x0', hx0'⟩ : ∃ x0', x0' = pcsKit.state.symm (Common.absorb (spongeEnd g pcsKit.iv cs') C') :=
    ⟨_, rfl⟩
  rw [spongeEnd_snoc, spongeEnd_snoc, kitAt_symm, kitAt_symm, ← hx0, ← hx0'] at hd
  have hdig : digestPart (g x0) = digestPart (g x0') := hd
  have hxx : x0 = x0' := by
    by_contra hne
    refine (hnc x0 ?_ x0' ?_ hne).1 hdig
    · exact List.mem_append_left _ (by
        rw [spongeInputs_snoc, ← hx0]; exact List.mem_append_right _ (List.mem_singleton_self _))
    · exact List.mem_append_right _ (by
        rw [spongeInputs_snoc, ← hx0']; exact List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨rfl, rfl⟩ := sponge_unique g pcsKit.iv cs.length cs cs' C C' rfl hlen.symm hnc
    (pcsKit.state.symm.injective (hx0.symm.trans (hxx.trans hx0')))
  exact pad_inj (hc.trans hc'.symm)

/-! ## At the edges' function -/

theorem getD_spongeInputs_zero (g : KeccakState → KeccakState) (s : PcsUse.SpSt) (B : Blk) (bs : List Blk) :
    (spongeInputs g s (B :: bs)).getD 0 default = pcsKit.state.symm (Common.absorb s B) := by
  rw [spongeInputs_cons]; rfl

/-- Each sponge input's capacity is that of `g` at the previous input. -/
theorem getD_spongeInputs_succ (g : KeccakState → KeccakState) :
    ∀ (s : PcsUse.SpSt) (bs : List Blk) (i : ℕ), i + 1 < bs.length →
      capOf ((spongeInputs g s bs).getD (i + 1) default) = capOf (g ((spongeInputs g s bs).getD i default))
  | _, [], _, h => by simp at h
  | s, [B], i, h => by simp at h
  | s, B :: B' :: bs, 0, _ => by
    rw [spongeInputs_cons, spongeInputs_cons]
    show capOf (pcsKit.state.symm (Common.absorb (kitAt g (Common.absorb s B)) B')) =
      capOf (g (pcsKit.state.symm (Common.absorb s B)))
    rw [capOf_symm, absorb_snd, kitAt_eq]
    rfl
  | s, B :: B' :: bs, i + 1, h => by
    rw [spongeInputs_cons]
    show capOf ((spongeInputs g (kitAt g (Common.absorb s B)) (B' :: bs)).getD (i + 1) default) =
      capOf (g ((spongeInputs g (kitAt g (Common.absorb s B)) (B' :: bs)).getD i default))
    exact getD_spongeInputs_succ g _ (B' :: bs) i (by simp at h ⊢; omega)

/-- **Every call of a recorded sponge from the zero state is a sponge's input at its edge**, unless some edge is a
binding collision. -/
theorem spongeInputs_ok {E : PermutationEdges KeccakState} (bs : List Blk)
    (hrec : ∀ x ∈ spongeInputs (gOf E) pcsKit.iv bs, Recorded E x) :
    ∀ x ∈ spongeInputs (gOf E) pcsKit.iv bs, SpongeOK E x ∨ SomeBad BindColl E := by
  intro x hx
  set L := spongeInputs (gOf E) pcsKit.iv bs with hL
  have hlen : L.length = bs.length := length_spongeInputs _ _ _
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hpos : 0 < bs.length := by omega
  have key := chain_spongeOK (E := E) (fun j ↦ L.getD j default) (bs.length - 1)
    (fun j hj ↦ hrec _ (by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _))
    (by
      obtain ⟨B, bs', rfl⟩ := List.exists_cons_of_length_pos hpos
      show capOf ((spongeInputs (gOf E) pcsKit.iv (B :: bs')).getD 0 default) = capZero
      rw [getD_spongeInputs_zero, capOf_symm, absorb_snd, capZero_eq])
    (fun j hj ↦ getD_spongeInputs_succ (gOf E) pcsKit.iv bs j (by omega)) i (by omega)
  rwa [List.getD_eq_getElem _ _ hi] at key

/-- **Two recorded sponges from the zero state do not collide**, unless some edge is a binding collision. -/
theorem noColl_or_someBad {E : PermutationEdges KeccakState} (bs bs' : List Blk)
    (hrec : ∀ x ∈ spongeInputs (gOf E) pcsKit.iv bs ++ spongeInputs (gOf E) pcsKit.iv bs', Recorded E x) :
    NoColl (gOf E) (spongeInputs (gOf E) pcsKit.iv bs ++ spongeInputs (gOf E) pcsKit.iv bs') ∨
      SomeBad BindColl E := by
  by_cases h : NoColl (gOf E) (spongeInputs (gOf E) pcsKit.iv bs ++ spongeInputs (gOf E) pcsKit.iv bs')
  · exact Or.inl h
  · right
    simp only [NoColl, not_forall, not_and_or, not_not] at h
    obtain ⟨x, hx, x', hx', hne, hc⟩ := h
    have hok : ∀ z ∈ spongeInputs (gOf E) pcsKit.iv bs ++ spongeInputs (gOf E) pcsKit.iv bs',
        SpongeOK E z ∨ SomeBad BindColl E := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact spongeInputs_ok bs (fun w hw ↦ hrec w (List.mem_append_left _ hw)) z hz
      · exact spongeInputs_ok bs' (fun w hw ↦ hrec w (List.mem_append_right _ hw)) z hz
    exact someBad_of_coll (hrec x hx) (hrec x' hx') hne (hok x hx) (hok x' hx') hc

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.shake_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.shake_unique

/-- info: 'Pi1.Complete.Bad.noColl_or_someBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.noColl_or_someBad
