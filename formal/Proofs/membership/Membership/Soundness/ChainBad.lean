module

public import Membership.Soundness.Runs

/-!
# The transcript's bad answers

The chain's bound (`ChainBound.lean`) applies `PcsUse.fresh_le` to one set of bad answers (`allBad`): at a step of the
transcript a message gets its first answer `d`, bad given the evaluations `H` before it when

* `chainBad`: the message is one of the chain's (`ChalBad`, by its length: `α`'s and `s`'s `128` bytes, `t`'s `192`,
  `r`'s `32`) and the challenge of `d` falls in the bad set of what `H` says came before it: the earlier messages of
  the chain, found by their states (`prevOf`), the statement the label names (`stOfLabel`), the roots the messages
  name (`rootAt`), every word the extractor may read under them (`candsOf`: at most `2 · 2^11`, `candsOf_facts`),
  the stream (`streamOf`);
* `stateBad`: `d`'s state is the first 32 bytes of an earlier message or of the message (a state used before it was
  drawn);
* `rootBad`: `d` is a root an earlier message names (a root known before its tree);
* `PcsUse.stableBad`, `PcsUse.keccakBad`: the words under known roots change, Keccak-256 collides.

**`card_allBad_le`**: at most `2^181 + 4 |H| + (2 |H| + 1) · 2^64` answers.
-/

@[expose] public section

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanVM.Protocol.Compile.instFintypeDigest instFintypeVector

namespace Membership.Soundness

open Spec Spec.Membership LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open PcsUse (Evals BadSet)
open LeanPcs (Digest320)

/-! ## Reading the evaluations -/

/-- **The Keccak-256 evaluation of `H` whose chain state is `st`**, the first found. -/
def prevOf (H : Evals) (st : Bytes) : Option (Bytes × Digest320) :=
  H.find? fun p ↦ p.1.getLast? == some LeanPcs.keccakTag && stateOf p.2 == st

/-- The `i`-th scalar a chain message sends after its 32-byte state. -/
def scalarAt (x : Bytes) (i : ℕ) : E := elementOfBytes ((x.drop (40 + 32 * i)).take 24)

/-- The root a chain message's first two scalars name. -/
def rootAt (x : Bytes) : Option Digest320 := (halvesRoot (scalarAt x 0, scalarAt x 1)).map LeanPcs.digestOfBytes

/-- The statement a label names: `piop`, `y`, `root` after the name, the index commitment and the lengths. -/
def stOfLabel (lab : Bytes) : Statement := ⟨(lab.drop 112).take 32, (lab.drop 144).take 32, (lab.drop 80).take 32⟩

/-- The stream the chain's messages send: three scalars, three, five. -/
def streamOf (a b c : Bytes) : List E :=
  [scalarAt a 0, scalarAt a 1, scalarAt a 2, scalarAt b 0, scalarAt b 1, scalarAt b 2, scalarAt c 0, scalarAt c 1,
    scalarAt c 2, scalarAt c 3, scalarAt c 4]

/-- **The words the extractor may read under a root**, as far as `H` answers: a candidate's of the word under the
root, or of the word under no answer. -/
def candsOf (shape : LeanPcs.Shape) (H : Evals) (r : Digest320) : Set (Vector K (2 ^ shape.n)) :=
  {w | ∃ q ∈ LeanVM.Protocol.EndToEnd.Candidates shape.n shape.logInvRate (LeanPcs.thr0 shape)
      (LeanPcs.wordUnder (LeanVM.RpmVcv.lookupEval H) shape r), q.values = w} ∪
    {w | ∃ q ∈ LeanVM.Protocol.EndToEnd.Candidates shape.n shape.logInvRate (LeanPcs.thr0 shape)
      (LeanPcs.wordUnder (fun _ ↦ none) shape r), q.values = w}

theorem candsOf_facts {shape : LeanPcs.Shape} (hv : shape.Valid) (H : Evals) (r : Digest320) :
    (candsOf shape H r).Finite ∧ (candsOf shape H r).ncard ≤ 2 * 2 ^ 11 := by
  have hL : LeanPcs.listMax0 shape ≤ 2 ^ 11 := by
    obtain ⟨_, _, F⟩ := LeanPcs.level0Facts hv
    exact F.hL11
  have himg : ∀ W, {w | ∃ q ∈ LeanVM.Protocol.EndToEnd.Candidates shape.n shape.logInvRate (LeanPcs.thr0 shape) W,
      q.values = w} = (fun q ↦ q.values) '' LeanVM.Protocol.EndToEnd.Candidates shape.n shape.logInvRate
        (LeanPcs.thr0 shape) W := fun W ↦ by
    ext w
    simp
  have hpart : ∀ W, ((fun q ↦ q.values) '' LeanVM.Protocol.EndToEnd.Candidates shape.n shape.logInvRate
      (LeanPcs.thr0 shape) W).Finite ∧ ((fun q ↦ q.values) '' LeanVM.Protocol.EndToEnd.Candidates shape.n
        shape.logInvRate (LeanPcs.thr0 shape) W).ncard ≤ 2 ^ 11 := fun W ↦ by
    obtain ⟨hf, hn⟩ := LeanPcs.candidates_facts hv W
    exact ⟨hf.image _, (Set.ncard_image_le hf).trans (hn.trans hL)⟩
  unfold candsOf
  rw [himg, himg]
  obtain ⟨hf1, hn1⟩ := hpart (LeanPcs.wordUnder (LeanVM.RpmVcv.lookupEval H) shape r)
  obtain ⟨hf2, hn2⟩ := hpart (LeanPcs.wordUnder (fun _ ↦ none) shape r)
  exact ⟨hf1.union hf2, (Set.ncard_union_le _ _).trans (by omega)⟩

theorem shapeW_valid : shapeW.Valid := by decide

theorem shapeT_valid : shapeT.Valid := by decide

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
  let ℓ ← prevOf H (x.take 32)
  let rW ← rootAt x
  pure ⟨stOfLabel ℓ.1.dropLast, rW, 0, rW, 0, []⟩

/-- Before `s`'s message: `α`'s message, the label, the roots. -/
def ctxS (H : Evals) (x : Bytes) : Option Ctx := do
  let pα ← prevOf H (x.take 32)
  let ℓ ← prevOf H (pα.1.take 32)
  let rW ← rootAt pα.1.dropLast
  let rT ← rootAt x
  pure ⟨stOfLabel ℓ.1.dropLast, rW, chalOf pα.2, rT, 0, []⟩

/-- Before `t`'s message: `s`'s message, `α`'s, the label, the roots, the stream. -/
def ctxT (H : Evals) (x : Bytes) : Option Ctx := do
  let ps ← prevOf H (x.take 32)
  let pα ← prevOf H (ps.1.take 32)
  let ℓ ← prevOf H (pα.1.take 32)
  let rW ← rootAt pα.1.dropLast
  let rT ← rootAt ps.1.dropLast
  pure ⟨stOfLabel ℓ.1.dropLast, rW, chalOf pα.2, rT, chalOf ps.2, streamOf pα.1.dropLast ps.1.dropLast x⟩

/-- Before `r`'s message: `t`'s message, then what came before it. -/
def ctxR (H : Evals) (x : Bytes) : Option Ctx := do
  let pt ← prevOf H (x.take 32)
  ctxT H pt.1.dropLast

/-- `α` in its bad set. -/
def BadA (H : Evals) (x : Bytes) (c : E) : Prop :=
  x.length = 128 ∧ ∃ k, ctxA H x = some k ∧ ∃ W ∈ candsOf shapeW H k.rW, bad₁ k.st W c

/-- `s` in its bad set. -/
def BadS (H : Evals) (x : Bytes) (c : E) : Prop :=
  x.length = 128 ∧ ∃ k, ctxS H x = some k ∧
    ∃ W ∈ candsOf shapeW H k.rW, ∃ T ∈ candsOf shapeT H k.rT, bad₂ k.st W k.α T c

/-- `t` in its bad set. -/
def BadT (H : Evals) (x : Bytes) (c : E) : Prop :=
  x.length = 192 ∧ ∃ k, ctxT H x = some k ∧
    ∃ W ∈ candsOf shapeW H k.rW, ∃ T ∈ candsOf shapeT H k.rT, bad₃t k.st W k.α T k.s k.stream c

/-- `r` in its bad set. -/
def BadR (H : Evals) (x : Bytes) (c : E) : Prop :=
  x.length = 32 ∧ ∃ k, ctxR H x = some k ∧
    ∃ W ∈ candsOf shapeW H k.rW, ∃ T ∈ candsOf shapeT H k.rT, bad₃r k.st W k.α T k.s k.stream c

/-- **A chain message's challenge in its bad set.** -/
def ChalBad (H : Evals) (x : Bytes) (c : E) : Prop :=
  BadA bad₁ H x c ∨ BadS bad₂ H x c ∨ BadT bad₃t H x c ∨ BadR bad₃r H x c

/-- **The chain's bad answers.** -/
def chainBad : BadSet := fun H m d ↦ ChalBad bad₁ bad₂ bad₃t bad₃r H m.dropLast (chalOf d)

end Bad

/-- **A state used before it is drawn.** -/
def stateBad : BadSet := fun H m d ↦ (∃ p ∈ H, p.1.take 32 = stateOf d) ∨ m.take 32 = stateOf d

/-- **A root named before its tree.** -/
def rootBad : BadSet := fun H _ d ↦ ∃ p ∈ H, rootAt p.1.dropLast = some d

/-- **The transcript's bad answers.** -/
def allBad (bad₁ : Statement → WWords → E → Prop) (bad₂ : Statement → WWords → E → TWords → E → Prop)
    (bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop) : BadSet := fun H m d ↦
  chainBad bad₁ bad₂ bad₃t bad₃r H m d ∨ PcsUse.stableBad H m d ∨ rootBad H m d ∨ stateBad H m d ∨
    PcsUse.keccakBad H m d

/-! ## Counting -/

theorem card_filter_or {α : Type} [Fintype α] [DecidableEq α] (p q : α → Prop) [DecidablePred p] [DecidablePred q] :
    (Finset.univ.filter fun a ↦ p a ∨ q a).card ≤ (Finset.univ.filter p).card + (Finset.univ.filter q).card := by
  rw [Finset.filter_or]
  exact Finset.card_union_le _ _

theorem card_filter_mono {α : Type} [Fintype α] {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a → q a) : (Finset.univ.filter p).card ≤ (Finset.univ.filter q).card :=
  Finset.card_le_card fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a (Finset.mem_filter.mp ha).2⟩

theorem card_filter_false {α : Type} [Fintype α] {p : α → Prop} [DecidablePred p] (h : ∀ a, ¬ p a) :
    (Finset.univ.filter p).card = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ↦ h a)

open Classical in
/-- **A union over a finite set.** -/
theorem card_exists_le {ι α : Type} [Fintype α] [DecidableEq α] (C : Set ι) (hC : C.Finite) {n : ℕ}
    (hn : C.ncard ≤ n) (B : ι → α → Prop) {b : ℕ} (hB : ∀ i, (Finset.univ.filter (B i)).card ≤ b)
    [DecidablePred fun c ↦ ∃ i ∈ C, B i c] :
    (Finset.univ.filter fun c ↦ ∃ i ∈ C, B i c).card ≤ n * b := by
  calc _ ≤ (hC.toFinset.biUnion fun i ↦ Finset.univ.filter (B i)).card := Finset.card_le_card fun c hc ↦ by
        obtain ⟨i, hi, hb⟩ := (Finset.mem_filter.mp hc).2
        exact Finset.mem_biUnion.mpr ⟨i, hC.mem_toFinset.mpr hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    _ ≤ ∑ i ∈ hC.toFinset, (Finset.univ.filter (B i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ hC.toFinset, b := Finset.sum_le_sum fun i _ ↦ hB i
    _ = hC.toFinset.card * b := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * b := Nat.mul_le_mul_right _ (by rw [← Set.ncard_eq_toFinset_card C hC]; exact hn)

open Classical

section Count

variable {bad₁ : Statement → WWords → E → Prop} {bad₂ : Statement → WWords → E → TWords → E → Prop}
  {bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop}
  (h₁ : ∀ st W, (Finset.univ.filter (bad₁ st W)).card ≤ 2 ^ 27)
  (h₂ : ∀ st W α T, (Finset.univ.filter (bad₂ st W α T)).card ≤ 2 ^ 27)
  (h₃ : ∀ st W α T s stream, (Finset.univ.filter (bad₃t st W α T s stream)).card ≤ 2 ^ 27)
  (h₄ : ∀ st W α T s stream, (Finset.univ.filter (bad₃r st W α T s stream)).card ≤ 2 ^ 27)

include h₁ in
theorem card_badA (H : Evals) (x : Bytes) : (Finset.univ.filter (BadA bad₁ H x)).card ≤ 2 * 2 ^ 11 * 2 ^ 27 := by
  rcases hk : ctxA H x with _ | k
  · rw [card_filter_false fun c ⟨_, k', hk', _⟩ ↦ by rw [hk] at hk'; cases hk']
    exact Nat.zero_le _
  obtain ⟨hf, hn⟩ := candsOf_facts shapeW_valid H k.rW
  refine (card_filter_mono (q := fun c ↦ ∃ W ∈ candsOf shapeW H k.rW, bad₁ k.st W c)
    fun c ⟨_, k', hk', hc⟩ ↦ ?_).trans (card_exists_le _ hf hn (fun W ↦ bad₁ k.st W) fun W ↦ h₁ _ W)
  rw [hk] at hk'
  cases hk'
  exact hc

include h₂ in
theorem card_badS (H : Evals) (x : Bytes) : (Finset.univ.filter (BadS bad₂ H x)).card ≤
    2 * 2 ^ 11 * (2 * 2 ^ 11 * 2 ^ 27) := by
  rcases hk : ctxS H x with _ | k
  · rw [card_filter_false fun c ⟨_, k', hk', _⟩ ↦ by rw [hk] at hk'; cases hk']
    exact Nat.zero_le _
  obtain ⟨hfW, hnW⟩ := candsOf_facts shapeW_valid H k.rW
  obtain ⟨hfT, hnT⟩ := candsOf_facts shapeT_valid H k.rT
  refine (card_filter_mono (q := fun c ↦ ∃ W ∈ candsOf shapeW H k.rW, ∃ T ∈ candsOf shapeT H k.rT,
      bad₂ k.st W k.α T c) fun c ⟨_, k', hk', hc⟩ ↦ ?_).trans
    (card_exists_le _ hfW hnW (fun W c ↦ ∃ T ∈ candsOf shapeT H k.rT, bad₂ k.st W k.α T c) fun W ↦
      by convert card_exists_le _ hfT hnT (fun T ↦ bad₂ k.st W k.α T) fun T ↦ h₂ _ W _ T)
  rw [hk] at hk'
  cases hk'
  exact hc

include h₃ in
theorem card_badT (H : Evals) (x : Bytes) : (Finset.univ.filter (BadT bad₃t H x)).card ≤
    2 * 2 ^ 11 * (2 * 2 ^ 11 * 2 ^ 27) := by
  rcases hk : ctxT H x with _ | k
  · rw [card_filter_false fun c ⟨_, k', hk', _⟩ ↦ by rw [hk] at hk'; cases hk']
    exact Nat.zero_le _
  obtain ⟨hfW, hnW⟩ := candsOf_facts shapeW_valid H k.rW
  obtain ⟨hfT, hnT⟩ := candsOf_facts shapeT_valid H k.rT
  refine (card_filter_mono (q := fun c ↦ ∃ W ∈ candsOf shapeW H k.rW, ∃ T ∈ candsOf shapeT H k.rT,
      bad₃t k.st W k.α T k.s k.stream c) fun c ⟨_, k', hk', hc⟩ ↦ ?_).trans
    (card_exists_le _ hfW hnW (fun W c ↦ ∃ T ∈ candsOf shapeT H k.rT, bad₃t k.st W k.α T k.s k.stream c)
      fun W ↦ by convert card_exists_le _ hfT hnT (fun T ↦ bad₃t k.st W k.α T k.s k.stream) fun T ↦ h₃ _ W _ T _ _)
  rw [hk] at hk'
  cases hk'
  exact hc

include h₄ in
theorem card_badR (H : Evals) (x : Bytes) : (Finset.univ.filter (BadR bad₃r H x)).card ≤
    2 * 2 ^ 11 * (2 * 2 ^ 11 * 2 ^ 27) := by
  rcases hk : ctxR H x with _ | k
  · rw [card_filter_false fun c ⟨_, k', hk', _⟩ ↦ by rw [hk] at hk'; cases hk']
    exact Nat.zero_le _
  obtain ⟨hfW, hnW⟩ := candsOf_facts shapeW_valid H k.rW
  obtain ⟨hfT, hnT⟩ := candsOf_facts shapeT_valid H k.rT
  refine (card_filter_mono (q := fun c ↦ ∃ W ∈ candsOf shapeW H k.rW, ∃ T ∈ candsOf shapeT H k.rT,
      bad₃r k.st W k.α T k.s k.stream c) fun c ⟨_, k', hk', hc⟩ ↦ ?_).trans
    (card_exists_le _ hfW hnW (fun W c ↦ ∃ T ∈ candsOf shapeT H k.rT, bad₃r k.st W k.α T k.s k.stream c)
      fun W ↦ by convert card_exists_le _ hfT hnT (fun T ↦ bad₃r k.st W k.α T k.s k.stream) fun T ↦ h₄ _ W _ T _ _)
  rw [hk] at hk'
  cases hk'
  exact hc

include h₁ h₂ h₃ h₄ in
theorem card_chalBad (H : Evals) (x : Bytes) :
    (Finset.univ.filter (ChalBad bad₁ bad₂ bad₃t bad₃r H x)).card ≤ 2 ^ 53 := by
  have e : Finset.univ.filter (ChalBad bad₁ bad₂ bad₃t bad₃r H x) = Finset.univ.filter fun c ↦
      BadA bad₁ H x c ∨ BadS bad₂ H x c ∨ BadT bad₃t H x c ∨ BadR bad₃r H x c :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [e]
  refine (card_filter_or _ _).trans ?_
  refine (add_le_add (card_badA h₁ H x) ((card_filter_or _ _).trans (add_le_add (card_badS h₂ H x)
    ((card_filter_or _ _).trans (add_le_add (card_badT h₃ H x) (card_badR h₄ H x)))))).trans ?_
  norm_num

end Count

/-! ### Answers of one challenge, of one state -/

theorem take_stateOf (d : Digest320) : (stateOf d).take 8 = KeccakHash.wordBytes d[0] := by
  unfold stateOf KeccakHash.digestBytes LeanPcs.truncate256
  simp only [Vector.toList_mk, List.flatMap_cons]
  exact List.take_left' (PcsUse.length_wordBytes _)

theorem length_stateOf (d : Digest320) : (stateOf d).length = 32 := KeccakHash.digestBytes_length _

/-- **The answers of one challenge**: at most `2^128`, their first and last words free. -/
theorem card_chalOf_eq_le (e : E) : (Finset.univ.filter fun d : Digest320 ↦ chalOf d = e).card ≤ 2 ^ 128 := by
  rw [← Fintype.card_subtype]
  have hinj : Function.Injective fun d : {d : Digest320 // chalOf d = e} ↦ ((d.1 : Vector UInt64 5)[0],
      (d.1 : Vector UInt64 5)[4]) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [Prod.mk.injEq] at hab
    obtain ⟨h0, h4⟩ := hab
    have hc : chalOf a = chalOf b := ha.trans hb.symm
    have hd : (stateOf a).drop 8 = (stateOf b).drop 8 := by
      have := congrArg Spec.elementBytes hc
      unfold chalOf chalOfDigest at this
      rwa [Base.Keccak.elementBytes_elementOfBytes (by rw [List.length_drop]; exact (length_stateOf a) ▸ rfl),
        Base.Keccak.elementBytes_elementOfBytes (by rw [List.length_drop]; exact (length_stateOf b) ▸ rfl)] at this
    have hs : stateOf a = stateOf b := by
      rw [← List.take_append_drop 8 (stateOf a), ← List.take_append_drop 8 (stateOf b), take_stateOf,
        take_stateOf, h0, hd]
    have ht := KeccakHash.digestBytes_injective hs
    refine Subtype.ext (Vector.ext fun i hi ↦ ?_)
    simp only [LeanPcs.truncate256, Vector.mk.injEq, Array.mk.injEq, List.cons.injEq] at ht
    interval_cases i <;> simp_all
  refine (Fintype.card_le_of_injective _ hinj).trans (le_of_eq ?_)
  rw [Fintype.card_prod, LeanVM.Protocol.Compile.Rom.card_uint64]
  norm_num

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

/-- **The answers of one state**: at most `2^64`. -/
theorem card_stateOf_eq_le (s : Bytes) : (Finset.univ.filter fun d : Digest320 ↦ stateOf d = s).card ≤ 2 ^ 64 := by
  by_cases hs : ∃ d₀ : Digest320, stateOf d₀ = s
  · obtain ⟨d₀, rfl⟩ := hs
    refine (card_filter_mono (q := fun d ↦ LeanPcs.truncate256 d = LeanPcs.truncate256 d₀)
      fun d hd ↦ KeccakHash.digestBytes_injective hd).trans ?_
    rw [← Fintype.card_subtype]
    exact PcsUse.card_truncate256_le _
  · push Not at hs
    have h0 : Finset.univ.filter (fun d : Digest320 ↦ stateOf d = s) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun d _ ↦ hs d
    rw [h0, Finset.card_empty]
    exact Nat.zero_le _

/-! ### The bad answers -/

theorem card_rootBad_le (H : Evals) (m : Bytes) : (Finset.univ.filter (rootBad H m)).card ≤ H.length := by
  calc _ ≤ (H.filterMap fun p ↦ rootAt p.1.dropLast).toFinset.card := Finset.card_le_card fun d hd ↦ by
        obtain ⟨p, hp, hr⟩ := (Finset.mem_filter.mp hd).2
        exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨p, hp, hr⟩)
    _ ≤ (H.filterMap fun p ↦ rootAt p.1.dropLast).length := List.toFinset_card_le _
    _ ≤ H.length := List.length_filterMap_le _ _

theorem card_stateBad_le (H : Evals) (m : Bytes) :
    (Finset.univ.filter (stateBad H m)).card ≤ (H.length + 1) * 2 ^ 64 := by
  let S : List Bytes := m.take 32 :: H.map fun p ↦ p.1.take 32
  calc _ ≤ (Finset.univ.filter fun d : Digest320 ↦ ∃ s ∈ {s | s ∈ S}, stateOf d = s).card :=
        card_filter_mono fun d hd ↦ by
          rcases hd with ⟨p, hp, he⟩ | he
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩), he.symm⟩
          · exact ⟨_, List.mem_cons_self, he.symm⟩
    _ ≤ (H.length + 1) * 2 ^ 64 := by
          have hset : {s | s ∈ S} = (S.toFinset : Set Bytes) := by
            ext s
            simp
          refine card_exists_le _ S.finite_toSet ?_ _ fun s ↦ by convert card_stateOf_eq_le s
          rw [hset, Set.ncard_coe_finset]
          exact (List.toFinset_card_le _).trans (by simp [S])

section All

variable {bad₁ : Statement → WWords → E → Prop} {bad₂ : Statement → WWords → E → TWords → E → Prop}
  {bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop}
  (h₁ : ∀ st W, (Finset.univ.filter (bad₁ st W)).card ≤ 2 ^ 27)
  (h₂ : ∀ st W α T, (Finset.univ.filter (bad₂ st W α T)).card ≤ 2 ^ 27)
  (h₃ : ∀ st W α T s stream, (Finset.univ.filter (bad₃t st W α T s stream)).card ≤ 2 ^ 27)
  (h₄ : ∀ st W α T s stream, (Finset.univ.filter (bad₃r st W α T s stream)).card ≤ 2 ^ 27)

include h₁ h₂ h₃ h₄ in
/-- **The transcript's bad answers**: at most `2^181 + 4 |H| + (2 |H| + 1) · 2^64`. -/
theorem card_allBad_le (H : Evals) (m : Bytes) :
    Fintype.card {d // allBad bad₁ bad₂ bad₃t bad₃r H m d} ≤
      2 ^ 181 + 4 * H.length + (2 * H.length + 1) * 2 ^ 64 := by
  have e : Finset.univ.filter (allBad bad₁ bad₂ bad₃t bad₃r H m) = Finset.univ.filter fun d ↦
      chainBad bad₁ bad₂ bad₃t bad₃r H m d ∨ PcsUse.stableBad H m d ∨ rootBad H m d ∨ stateBad H m d ∨
        PcsUse.keccakBad H m d := Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [Fintype.card_subtype, e]
  have hc : (Finset.univ.filter (chainBad bad₁ bad₂ bad₃t bad₃r H m)).card ≤ 2 ^ 181 :=
    (card_chalOf_mem_le _).trans ((Nat.mul_le_mul_right _ (card_chalBad h₁ h₂ h₃ h₄ H m.dropLast)).trans
      (by norm_num))
  have hs := PcsUse.card_stableBad_le H m
  have hk := PcsUse.card_keccakBad_le H m
  rw [Fintype.card_subtype] at hs hk
  refine (card_filter_or _ _).trans ?_
  refine (add_le_add hc ((card_filter_or _ _).trans (add_le_add hs ((card_filter_or _ _).trans
    (add_le_add (card_rootBad_le H m) ((card_filter_or _ _).trans
      (add_le_add (card_stateBad_le H m) hk))))))).trans ?_
  nlinarith

end All

end Membership.Soundness

/-- info: 'Membership.Soundness.candsOf_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.candsOf_facts

/-- info: 'Membership.Soundness.card_chalOf_eq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.card_chalOf_eq_le

/-- info: 'Membership.Soundness.card_allBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.card_allBad_le

end
