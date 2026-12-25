module

public import Membership.Soundness.Runs
public import PcsUse.ShakeChain

/-!
# The transcript's bad answers

The chain's bound (`ChainBound.lean`) applies `PcsUse.fresh_le` to one set of bad answers (`allBad`): at a step of the
transcript a message gets its first answer `d`, bad given the evaluations `H` before it when

* `chainBad`: the message is one of the chain's (`ChalBad`, by its length: `α`'s and `s`'s `136` bytes, `t`'s `200`,
  `r`'s `40`) and the challenge of `d` falls in the bad set of what `H` says came before it: the earlier messages of
  the chain, found by their 40-byte states (`PcsUse.ShakeChain.prevOf`), the statement the label names
  (`stOfLabel`), the roots the messages name (`rootAt`), every word the extractor may read under them (`candsOf`:
  `listW` under `W`'s root, `listT` under `T`'s, `candsOf_W`, `candsOf_T`), the stream (`streamOf`);
* `PcsUse.ShakeChain.stateBad`: `d`'s state starts an earlier message or the message, or `d` answers an earlier one;
* `rootBad`: `d` is a root an earlier message or the message names (a root known before its tree);
* `PcsUse.stableBad`: the words under known roots change.

**`card_allBad_le`**: at most `count · 2^128 + 6 |H| + 2` answers, `count` the rounds' bad values, each times its
roots' candidates (`card_chalBad`: `b₁ · listW + (b₂ + b₃ + b₄) · listW · listT`).
-/

@[expose] public section

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanPcs.Protocol.Compile.instFintypeDigest instFintypeVector

namespace Membership.Soundness

open PcsUse.Chain (card_filter_mono card_filter_or card_filter_false card_exists_le)
open PcsUse.ShakeChain (stateOf chalOf prevOf stateBad card_chalOf_eq_le card_stateBad_le)

open Spec Spec.Membership Spec.Field LeanPcs.Protocol
open PcsUse (Evals BadSet)
open Spec.LeanPcs (Digest320)

/-! ## Reading the evaluations -/

/-- The `i`-th scalar a chain message sends after its 40-byte state. -/
def scalarAt (x : Bytes) (i : ℕ) : E := elementOfBytes ((x.drop (48 + 32 * i)).take 24)

/-- The root a chain message's first two scalars name. -/
def rootAt (x : Bytes) : Option Digest320 := (halvesRoot (scalarAt x 0, scalarAt x 1)).map Spec.LeanPcs.digestOfBytes

/-- The statement a label names: `piop`, `y`, `root` after the name, the index commitment and the lengths. -/
def stOfLabel (lab : Bytes) : Statement := ⟨(lab.drop 112).take 32, (lab.drop 144).take 32, (lab.drop 80).take 32⟩

/-- The stream the chain's messages send: three scalars, three, five. -/
def streamOf (a b c : Bytes) : List E :=
  [scalarAt a 0, scalarAt a 1, scalarAt a 2, scalarAt b 0, scalarAt b 1, scalarAt b 2, scalarAt c 0, scalarAt c 1,
    scalarAt c 2, scalarAt c 3, scalarAt c 4]

/-- **The words the extractor may read under a root**, as far as `H` answers: a candidate's of the word under the
root, or of the word under no answer. -/
def candsOf (shape : Spec.LeanPcs.Shape) (H : Evals) (r : Digest320) : Set (Vector K (2 ^ shape.n)) :=
  {w | ∃ q ∈ LeanPcs.Protocol.EndToEnd.Candidates shape.n shape.logInvRate (LeanPcs.thr0 shape)
      (LeanPcs.wordUnder (LeanPcs.Protocol.Rpm.lookupEval H) shape r), q.values = w} ∪
    {w | ∃ q ∈ LeanPcs.Protocol.EndToEnd.Candidates shape.n shape.logInvRate (LeanPcs.thr0 shape)
      (LeanPcs.wordUnder (fun _ ↦ none) shape r), q.values = w}

theorem candsOf_facts {shape : Spec.LeanPcs.Shape} (hv : shape.Valid) (H : Evals) (r : Digest320) :
    (candsOf shape H r).Finite ∧ (candsOf shape H r).ncard ≤ 2 * LeanPcs.listMax0 shape := by
  have himg : ∀ W, {w | ∃ q ∈ LeanPcs.Protocol.EndToEnd.Candidates shape.n shape.logInvRate (LeanPcs.thr0 shape) W,
      q.values = w} = (fun q ↦ q.values) '' LeanPcs.Protocol.EndToEnd.Candidates shape.n shape.logInvRate
        (LeanPcs.thr0 shape) W := fun W ↦ by
    ext w
    simp
  have hpart : ∀ W, ((fun q ↦ q.values) '' LeanPcs.Protocol.EndToEnd.Candidates shape.n shape.logInvRate
      (LeanPcs.thr0 shape) W).Finite ∧ ((fun q ↦ q.values) '' LeanPcs.Protocol.EndToEnd.Candidates shape.n
        shape.logInvRate (LeanPcs.thr0 shape) W).ncard ≤ LeanPcs.listMax0 shape := fun W ↦ by
    obtain ⟨hf, hn⟩ := LeanPcs.candidates_facts hv W
    exact ⟨hf.image _, (Set.ncard_image_le hf).trans hn⟩
  unfold candsOf
  rw [himg, himg]
  obtain ⟨hf1, hn1⟩ := hpart (LeanPcs.wordUnder (LeanPcs.Protocol.Rpm.lookupEval H) shape r)
  obtain ⟨hf2, hn2⟩ := hpart (LeanPcs.wordUnder (fun _ ↦ none) shape r)
  exact ⟨hf1.union hf2, (Set.ncard_union_le _ _).trans (by omega)⟩

/-- leanPCS's level-0 list at `W`'s `2^26` words. -/
theorem listMax0_W : LeanPcs.listMax0 shapeW = 86 := by decide +kernel

/-- leanPCS's level-0 list at `T`'s `2^28` words. -/
theorem listMax0_T : LeanPcs.listMax0 shapeT = 58 := by decide +kernel

theorem shapeW_valid : shapeW.Valid := by decide

theorem shapeT_valid : shapeT.Valid := by decide

/-- **`W`'s candidates**: at most `listW`. -/
theorem candsOf_W (H : Evals) (r : Digest320) :
    (candsOf shapeW H r).Finite ∧ (candsOf shapeW H r).ncard ≤ Security.Membership.listW := by
  have h := candsOf_facts shapeW_valid H r
  rwa [listMax0_W] at h

/-- **`T`'s candidates**: at most `listT`. -/
theorem candsOf_T (H : Evals) (r : Digest320) :
    (candsOf shapeT H r).Finite ∧ (candsOf shapeT H r).ncard ≤ Security.Membership.listT := by
  have h := candsOf_facts shapeT_valid H r
  rwa [listMax0_T] at h

/-! ## The chain's bad answers -/

section Bad

variable (bad₁ : Statement → WWords → E → Prop) (bad₂ : Statement → WWords → E → TWords → E → Prop)
  (bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop)

/-- **What came before a chain message**, as far as `H` says: the statement, `W`'s root, `α`, `T`'s root, `s` and the
stream. -/
structure Ctx where
  st : Statement
  rW : Digest320
  α : E
  rT : Digest320
  s : E
  stream : List E

/-- Before `α`'s message: the label (found by the message's state) and `W`'s root (in the message). -/
def ctxA (H : Evals) (x : Bytes) : Option Ctx := do
  let ℓ ← prevOf H (x.take 40)
  let rW ← rootAt x
  pure ⟨stOfLabel ℓ.1.dropLast, rW, 0, rW, 0, []⟩

/-- Before `s`'s message: `α`'s message, the label, the roots. -/
def ctxS (H : Evals) (x : Bytes) : Option Ctx := do
  let pα ← prevOf H (x.take 40)
  let ℓ ← prevOf H (pα.1.take 40)
  let rW ← rootAt pα.1.dropLast
  let rT ← rootAt x
  pure ⟨stOfLabel ℓ.1.dropLast, rW, chalOf pα.2, rT, 0, []⟩

/-- Before `t`'s message: `s`'s message, `α`'s, the label, the roots, the stream. -/
def ctxT (H : Evals) (x : Bytes) : Option Ctx := do
  let ps ← prevOf H (x.take 40)
  let pα ← prevOf H (ps.1.take 40)
  let ℓ ← prevOf H (pα.1.take 40)
  let rW ← rootAt pα.1.dropLast
  let rT ← rootAt ps.1.dropLast
  pure ⟨stOfLabel ℓ.1.dropLast, rW, chalOf pα.2, rT, chalOf ps.2, streamOf pα.1.dropLast ps.1.dropLast x⟩

/-- Before `r`'s message: `t`'s message, then what came before it. -/
def ctxR (H : Evals) (x : Bytes) : Option Ctx := do
  let pt ← prevOf H (x.take 40)
  ctxT H pt.1.dropLast

/-- `α` in its bad set. -/
def BadA (H : Evals) (x : Bytes) (c : E) : Prop :=
  x.length = 136 ∧ ∃ k, ctxA H x = some k ∧ ∃ W ∈ candsOf shapeW H k.rW, bad₁ k.st W c

/-- `s` in its bad set. -/
def BadS (H : Evals) (x : Bytes) (c : E) : Prop :=
  x.length = 136 ∧ ∃ k, ctxS H x = some k ∧
    ∃ W ∈ candsOf shapeW H k.rW, ∃ T ∈ candsOf shapeT H k.rT, bad₂ k.st W k.α T c

/-- `t` in its bad set. -/
def BadT (H : Evals) (x : Bytes) (c : E) : Prop :=
  x.length = 200 ∧ ∃ k, ctxT H x = some k ∧
    ∃ W ∈ candsOf shapeW H k.rW, ∃ T ∈ candsOf shapeT H k.rT, bad₃t k.st W k.α T k.s k.stream c

/-- `r` in its bad set. -/
def BadR (H : Evals) (x : Bytes) (c : E) : Prop :=
  x.length = 40 ∧ ∃ k, ctxR H x = some k ∧
    ∃ W ∈ candsOf shapeW H k.rW, ∃ T ∈ candsOf shapeT H k.rT, bad₃r k.st W k.α T k.s k.stream c

/-- **A chain message's challenge in its bad set.** -/
def ChalBad (H : Evals) (x : Bytes) (c : E) : Prop :=
  BadA bad₁ H x c ∨ BadS bad₂ H x c ∨ BadT bad₃t H x c ∨ BadR bad₃r H x c

/-- **The chain's bad answers.** -/
def chainBad : BadSet := fun H m d ↦ ChalBad bad₁ bad₂ bad₃t bad₃r H m.dropLast (chalOf d)

end Bad

/-- **A root named before its tree**: by an earlier message, or by the message itself. -/
def rootBad : BadSet := fun H m d ↦ (∃ p ∈ H, rootAt p.1.dropLast = some d) ∨ rootAt m.dropLast = some d

/-- **The transcript's bad answers.** -/
def allBad (bad₁ : Statement → WWords → E → Prop) (bad₂ : Statement → WWords → E → TWords → E → Prop)
    (bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop) : BadSet := fun H m d ↦
  chainBad bad₁ bad₂ bad₃t bad₃r H m d ∨ PcsUse.stableBad H m d ∨ rootBad H m d ∨ stateBad H m d

/-! ## Counting -/

open Classical

section Count

variable {bad₁ : Statement → WWords → E → Prop} {bad₂ : Statement → WWords → E → TWords → E → Prop}
  {bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop} {b₁ b₂ b₃ b₄ : ℕ}
  (h₁ : ∀ st W, (Finset.univ.filter (bad₁ st W)).card ≤ b₁)
  (h₂ : ∀ st W α T, (Finset.univ.filter (bad₂ st W α T)).card ≤ b₂)
  (h₃ : ∀ st W α T s stream, (Finset.univ.filter (bad₃t st W α T s stream)).card ≤ b₃)
  (h₄ : ∀ st W α T s stream, (Finset.univ.filter (bad₃r st W α T s stream)).card ≤ b₄)

open Security.Membership (listW listT)

include h₁ in
theorem card_badA (H : Evals) (x : Bytes) : (Finset.univ.filter (BadA bad₁ H x)).card ≤ listW * b₁ := by
  rcases hk : ctxA H x with _ | k
  · rw [card_filter_false fun c ⟨_, k', hk', _⟩ ↦ by rw [hk] at hk'; cases hk']
    exact Nat.zero_le _
  obtain ⟨hf, hn⟩ := candsOf_W H k.rW
  refine (card_filter_mono (q := fun c ↦ ∃ W ∈ candsOf shapeW H k.rW, bad₁ k.st W c)
    fun c ⟨_, k', hk', hc⟩ ↦ ?_).trans (card_exists_le _ hf hn (fun W ↦ bad₁ k.st W) fun W ↦ h₁ _ W)
  rw [hk] at hk'
  cases hk'
  exact hc

/-- A round after both roots: at most `listW · listT` times its bad values. -/
theorem card_two_roots {H : Evals} {rW rT : Digest320} {B : WWords → TWords → E → Prop} {b : ℕ}
    (hB : ∀ W T, (Finset.univ.filter (B W T)).card ≤ b) :
    (Finset.univ.filter fun c ↦ ∃ W ∈ candsOf shapeW H rW, ∃ T ∈ candsOf shapeT H rT, B W T c).card ≤
      listW * (listT * b) := by
  obtain ⟨hfW, hnW⟩ := candsOf_W H rW
  obtain ⟨hfT, hnT⟩ := candsOf_T H rT
  exact card_exists_le _ hfW hnW (fun W c ↦ ∃ T ∈ candsOf shapeT H rT, B W T c) fun W ↦
    by convert card_exists_le _ hfT hnT (fun T ↦ B W T) fun T ↦ hB W T

include h₂ in
theorem card_badS (H : Evals) (x : Bytes) : (Finset.univ.filter (BadS bad₂ H x)).card ≤ listW * (listT * b₂) := by
  rcases hk : ctxS H x with _ | k
  · rw [card_filter_false fun c ⟨_, k', hk', _⟩ ↦ by rw [hk] at hk'; cases hk']
    exact Nat.zero_le _
  refine (card_filter_mono (q := fun c ↦ ∃ W ∈ candsOf shapeW H k.rW, ∃ T ∈ candsOf shapeT H k.rT,
      bad₂ k.st W k.α T c) fun c ⟨_, k', hk', hc⟩ ↦ ?_).trans (card_two_roots fun W T ↦ h₂ _ W _ T)
  rw [hk] at hk'
  cases hk'
  exact hc

include h₃ in
theorem card_badT (H : Evals) (x : Bytes) : (Finset.univ.filter (BadT bad₃t H x)).card ≤ listW * (listT * b₃) := by
  rcases hk : ctxT H x with _ | k
  · rw [card_filter_false fun c ⟨_, k', hk', _⟩ ↦ by rw [hk] at hk'; cases hk']
    exact Nat.zero_le _
  refine (card_filter_mono (q := fun c ↦ ∃ W ∈ candsOf shapeW H k.rW, ∃ T ∈ candsOf shapeT H k.rT,
      bad₃t k.st W k.α T k.s k.stream c) fun c ⟨_, k', hk', hc⟩ ↦ ?_).trans
    (card_two_roots fun W T ↦ h₃ _ W _ T _ _)
  rw [hk] at hk'
  cases hk'
  exact hc

include h₄ in
theorem card_badR (H : Evals) (x : Bytes) : (Finset.univ.filter (BadR bad₃r H x)).card ≤ listW * (listT * b₄) := by
  rcases hk : ctxR H x with _ | k
  · rw [card_filter_false fun c ⟨_, k', hk', _⟩ ↦ by rw [hk] at hk'; cases hk']
    exact Nat.zero_le _
  refine (card_filter_mono (q := fun c ↦ ∃ W ∈ candsOf shapeW H k.rW, ∃ T ∈ candsOf shapeT H k.rT,
      bad₃r k.st W k.α T k.s k.stream c) fun c ⟨_, k', hk', hc⟩ ↦ ?_).trans
    (card_two_roots fun W T ↦ h₄ _ W _ T _ _)
  rw [hk] at hk'
  cases hk'
  exact hc

/-- **The bad challenges of one message**: each round's bad values times its roots' candidates. -/
def chainCountOf (b₁ b₂ b₃ b₄ : ℕ) : ℕ :=
  b₁ * listW + b₂ * (listW * listT) + b₃ * (listW * listT) + b₄ * (listW * listT)

include h₁ h₂ h₃ h₄ in
theorem card_chalBad (H : Evals) (x : Bytes) :
    (Finset.univ.filter (ChalBad bad₁ bad₂ bad₃t bad₃r H x)).card ≤ chainCountOf b₁ b₂ b₃ b₄ := by
  have e : Finset.univ.filter (ChalBad bad₁ bad₂ bad₃t bad₃r H x) = Finset.univ.filter fun c ↦
      BadA bad₁ H x c ∨ BadS bad₂ H x c ∨ BadT bad₃t H x c ∨ BadR bad₃r H x c :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [e]
  refine (card_filter_or _ _).trans ?_
  refine (add_le_add (card_badA h₁ H x) ((card_filter_or _ _).trans (add_le_add (card_badS h₂ H x)
    ((card_filter_or _ _).trans (add_le_add (card_badT h₃ H x) (card_badR h₄ H x)))))).trans (le_of_eq ?_)
  unfold chainCountOf
  ring

end Count

/-! ### Answers of one challenge, of one state -/

/-- **The answers of challenges in a set**: `2^128` a challenge. -/
theorem card_chalOf_mem_le (S : E → Prop) :
    (Finset.univ.filter fun d : Digest320 ↦ S (chalOf d)).card ≤ (Finset.univ.filter S).card * 2 ^ 128 := by
  calc _ ≤ ((Finset.univ.filter S).biUnion fun e ↦ Finset.univ.filter fun d : Digest320 ↦ chalOf d = e).card :=
        Finset.card_le_card fun d hd ↦ Finset.mem_biUnion.mpr ⟨chalOf d,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    _ ≤ ∑ e ∈ Finset.univ.filter S, (Finset.univ.filter fun d : Digest320 ↦ chalOf d = e).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ Finset.univ.filter S, 2 ^ 128 := Finset.sum_le_sum fun e _ ↦ card_chalOf_eq_le e
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-! ### The bad answers -/

theorem card_rootBad_le (H : Evals) (m : Bytes) : (Finset.univ.filter (rootBad H m)).card ≤ H.length + 1 := by
  calc _ ≤ ((rootAt m.dropLast).toList ++ H.filterMap fun p ↦ rootAt p.1.dropLast).toFinset.card :=
        Finset.card_le_card fun d hd ↦ by
          rcases (Finset.mem_filter.mp hd).2 with ⟨p, hp, hr⟩ | hr
          · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_filterMap.mpr ⟨p, hp, hr⟩))
          · exact List.mem_toFinset.mpr (List.mem_append_left _ (by simp [hr]))
    _ ≤ ((rootAt m.dropLast).toList ++ H.filterMap fun p ↦ rootAt p.1.dropLast).length := List.toFinset_card_le _
    _ ≤ H.length + 1 := by
        rw [List.length_append, Nat.add_comm]
        exact Nat.add_le_add (List.length_filterMap_le _ _) (by cases rootAt m.dropLast <;> simp)

section All

variable {bad₁ : Statement → WWords → E → Prop} {bad₂ : Statement → WWords → E → TWords → E → Prop}
  {bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop} {b₁ b₂ b₃ b₄ : ℕ}
  (h₁ : ∀ st W, (Finset.univ.filter (bad₁ st W)).card ≤ b₁)
  (h₂ : ∀ st W α T, (Finset.univ.filter (bad₂ st W α T)).card ≤ b₂)
  (h₃ : ∀ st W α T s stream, (Finset.univ.filter (bad₃t st W α T s stream)).card ≤ b₃)
  (h₄ : ∀ st W α T s stream, (Finset.univ.filter (bad₃r st W α T s stream)).card ≤ b₄)

include h₁ h₂ h₃ h₄ in
/-- **The transcript's bad answers**: at most `count · 2^128 + 6 |H| + 2`. -/
theorem card_allBad_le (H : Evals) (m : Bytes) :
    Fintype.card {d // allBad bad₁ bad₂ bad₃t bad₃r H m d} ≤
      chainCountOf b₁ b₂ b₃ b₄ * 2 ^ 128 + (6 * H.length + 2) := by
  have e : Finset.univ.filter (allBad bad₁ bad₂ bad₃t bad₃r H m) = Finset.univ.filter fun d ↦
      chainBad bad₁ bad₂ bad₃t bad₃r H m d ∨ PcsUse.stableBad H m d ∨ rootBad H m d ∨ stateBad H m d :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [Fintype.card_subtype, e]
  have hc : (Finset.univ.filter (chainBad bad₁ bad₂ bad₃t bad₃r H m)).card ≤ chainCountOf b₁ b₂ b₃ b₄ * 2 ^ 128 :=
    (card_chalOf_mem_le _).trans (Nat.mul_le_mul_right _ (card_chalBad h₁ h₂ h₃ h₄ H m.dropLast))
  have hs := PcsUse.card_stableBad_le H m
  rw [Fintype.card_subtype] at hs
  refine (card_filter_or _ _).trans ?_
  refine (add_le_add hc ((card_filter_or _ _).trans (add_le_add hs ((card_filter_or _ _).trans
    (add_le_add (card_rootBad_le H m) (card_stateBad_le H m)))))).trans (le_of_eq ?_)
  ring

end All

end Membership.Soundness

end
