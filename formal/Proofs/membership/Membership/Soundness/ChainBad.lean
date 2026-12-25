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
  (`stOfLabel`), the commitments the messages name (`rootAt`, and the out-of-domain answer `scalarAt x 2`), the words
  the extractor may read under them (`survOf`: the sole candidate of leanPCS's level-0 list that fits the answer on the
  out-of-domain point as far as `H` knows it, in each of two readings of the word; `listW = listT = 2`), the stream
  (`streamOf`);
* `PcsUse.ShakeChain.stateBad`: `d`'s state starts an earlier message or the message, or `d` answers an earlier one;
* `rootBad`: `d` is a root an earlier message or the message names (a root known before its tree);
* `PcsUse.stableBad`: the words under known roots change;
* `oodBad`: a coordinate's first answer makes two candidates of a reading agree (`collBad`), or a root is found after
  one of its coordinates was asked (`oodRootBad`).

**`card_allBad_le`**: at most `(count + oodCount) · 2^128 + 7 |H| + 2` answers, `count` the rounds' bad values, each
times its commitments' words (`card_chalBad`: `b₁ · listW + (b₂ + b₃ + b₄) · listW · listT`). The late fits
(`lateBad`, `ChainWords.lean`) are paid apart, on a budget (`OodCount.lean`).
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
def stOfLabel (lab : Bytes) : Statement := ⟨(lab.drop 112).take 24, (lab.drop 136).take 40, (lab.drop 80).take 32⟩

/-- The stream the chain's messages send: three scalars, three, five. -/
def streamOf (a b c : Bytes) : List E :=
  [scalarAt a 0, scalarAt a 1, scalarAt a 2, scalarAt b 0, scalarAt b 1, scalarAt b 2, scalarAt c 0, scalarAt c 1,
    scalarAt c 2, scalarAt c 3, scalarAt c 4]

/-- **The out-of-domain point of a root** at `n` variables, as far as `H` answers it. -/
abbrev ptOf (H : Evals) (n : ℕ) (r : Digest320) : List (Option E) :=
  LeanPcs.pointOf (LeanPcs.Protocol.Rpm.lookupEval H) n r

/-- A shape's candidates of a word, at level `0`'s threshold. -/
noncomputable abbrev candsW (sh : Spec.LeanPcs.Shape) (W : Spec.Prover.Word) :
    Set (LeanPcs.Protocol.Column sh.n) :=
  LeanPcs.Protocol.EndToEnd.Candidates sh.n sh.logInvRate (LeanPcs.thr0 sh) W

/-- **The sole survivor's words**: the words of the one candidate of `W` that fits `v` on `p`, if there is one. -/
def soleOf (shape : Spec.LeanPcs.Shape) (W : Spec.Prover.Word) (p : List (Option E)) (v : E) :
    Set (Vector K (2 ^ shape.n)) :=
  {w | ∃ q, LeanPcs.survivors shape.n shape.logInvRate (LeanPcs.thr0 shape) W p v = {q} ∧ q.values = w}

/-- **The words the extractor may read under a commitment** (root `r`, out-of-domain answer `v`), as far as `H`
answers: the sole survivor's of the word under the root, and of the word under no answer, on the out-of-domain point
as far as `H` knows it. -/
noncomputable def survOf (shape : Spec.LeanPcs.Shape) (H : Evals) (r : Digest320) (v : E) :
    Set (Vector K (2 ^ shape.n)) :=
  soleOf shape (LeanPcs.wordUnder (LeanPcs.Protocol.Rpm.lookupEval H) shape r) (ptOf H shape.n r) v ∪
    soleOf shape (LeanPcs.wordUnder (fun _ ↦ none) shape r) (ptOf H shape.n r) v

/-- A sole survivor's words are at most one. -/
theorem soleOf_subsingleton (shape : Spec.LeanPcs.Shape) (W : Spec.Prover.Word) (p : List (Option E)) (v : E) :
    (soleOf shape W p v).Subsingleton := by
  rintro w ⟨q, hq, rfl⟩ w' ⟨q', hq', rfl⟩
  rw [hq] at hq'
  rw [Set.singleton_eq_singleton_iff.mp hq']

/-- **At most two words under a commitment.** -/
theorem survOf_facts (shape : Spec.LeanPcs.Shape) (H : Evals) (r : Digest320) (v : E) :
    (survOf shape H r v).Finite ∧ (survOf shape H r v).ncard ≤ 2 := by
  have h : ∀ W, (soleOf shape W (ptOf H shape.n r) v).Finite ∧ (soleOf shape W (ptOf H shape.n r) v).ncard ≤ 1 :=
    fun W ↦ ⟨(soleOf_subsingleton _ _ _ _).finite, Set.ncard_le_one_iff_subsingleton.mpr (soleOf_subsingleton _ _ _ _)⟩
  obtain ⟨hf1, hn1⟩ := h (LeanPcs.wordUnder (LeanPcs.Protocol.Rpm.lookupEval H) shape r)
  obtain ⟨hf2, hn2⟩ := h (LeanPcs.wordUnder (fun _ ↦ none) shape r)
  exact ⟨hf1.union hf2, (Set.ncard_union_le _ _).trans (by omega)⟩

/-- leanPCS's level-0 list at `W`'s `2^26` words. -/
theorem listMax0_W : LeanPcs.listMax0 shapeW = 86 := by decide +kernel

/-- leanPCS's level-0 list at `T`'s `2^28` words. -/
theorem listMax0_T : LeanPcs.listMax0 shapeT = 58 := by decide +kernel

theorem shapeW_valid : shapeW.Valid := by decide

theorem shapeT_valid : shapeT.Valid := by decide

/-- **`W`'s words under a commitment**: at most `listW`. -/
theorem survOf_W (H : Evals) (r : Digest320) (v : E) :
    (survOf shapeW H r v).Finite ∧ (survOf shapeW H r v).ncard ≤ Security.Membership.listW :=
  survOf_facts shapeW H r v

/-- **`T`'s words under a commitment**: at most `listT`. -/
theorem survOf_T (H : Evals) (r : Digest320) (v : E) :
    (survOf shapeT H r v).Finite ∧ (survOf shapeT H r v).ncard ≤ Security.Membership.listT :=
  survOf_facts shapeT H r v

/-! ## The out-of-domain events -/

/-- **Coordinate `b`'s message** of the out-of-domain point of a root at `n` variables. -/
abbrev oodMsg (n : ℕ) (r : Digest320) (b : ℕ) : Bytes := LeanPcs.oodInput n r b ++ [LeanPcs.keccakTag]

/-- The chain's two commitments' shapes. -/
def memShapes : List Spec.LeanPcs.Shape := [shapeW, shapeT]

/-- **The two readings of the word under a root** at `H`: by its answers, and by none. -/
noncomputable def readings (sh : Spec.LeanPcs.Shape) (H : Evals) (r : Digest320) : List Spec.Prover.Word :=
  [LeanPcs.wordUnder (LeanPcs.Protocol.Rpm.lookupEval H) sh r, LeanPcs.wordUnder (fun _ ↦ none) sh r]

/-- **Two candidates made to agree**: a coordinate of a root at one of the chain's shapes gets its first answer, and
it makes two candidates of a reading of the word under the root agree on the point as far as known. -/
def collBad : BadSet := fun H m d ↦
  LeanPcs.Protocol.Rpm.lookupEval H m = none ∧ ∃ sh ∈ memShapes, ∃ r b, b < sh.n ∧ m = oodMsg sh.n r b ∧
    ∃ W ∈ readings sh H r, ∃ q ∈ candsW sh W, ∃ q' ∈ candsW sh W, ¬ LeanPcs.AgreeOn q q' (ptOf H sh.n r) ∧
      LeanPcs.AgreeOn q q' ((ptOf H sh.n r).set b (some (LeanPcs.coordinateOf d)))

/-- **A root found after one of its coordinates was asked.** -/
def oodRootBad : BadSet := fun H _ d ↦ ∃ x ∈ H.map Prod.fst, ∃ n b, n < 256 ∧ b < 256 ∧ x = oodMsg n d b

/-- **The out-of-domain events of a uniform count.** -/
def oodBad : BadSet := fun H m d ↦ collBad H m d ∨ oodRootBad H m d

/-- **A chain message `x` names a commitment at a shape**: `α`'s or `s`'s, `136` bytes and the suffix byte, at `W`'s or
`T`'s shape, its root and out-of-domain answer. -/
def Names (x : Bytes) (sh : Spec.LeanPcs.Shape) (r : Digest320) (v : E) : Prop :=
  x.getLast? = some LeanPcs.shakeTag ∧ x.dropLast.length = 136 ∧ sh ∈ memShapes ∧ rootAt x.dropLast = some r ∧
    scalarAt x.dropLast 2 = v

/-- **A candidate made to fit late**: a coordinate of a commitment an earlier chain message names gets its first
answer, and it makes a candidate of a reading of the word under the root fit the commitment's answer. -/
def lateBad : BadSet := fun H m d ↦
  LeanPcs.Protocol.Rpm.lookupEval H m = none ∧ ∃ x ∈ H.map Prod.fst, ∃ sh r v, Names x sh r v ∧
    ∃ b < sh.n, m = oodMsg sh.n r b ∧ ∃ W ∈ readings sh H r, ∃ q ∈ candsW sh W,
      ¬ LeanPcs.FitsOn q (ptOf H sh.n r) v ∧ LeanPcs.FitsOn q ((ptOf H sh.n r).set b (some (LeanPcs.coordinateOf d))) v

/-! ## The chain's bad answers -/

section Bad

variable (bad₁ : Statement → WWords → E → Prop) (bad₂ : Statement → WWords → E → TWords → E → Prop)
  (bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop)

/-- **What came before a chain message**, as far as `H` says: the statement, `W`'s commitment, `α`, `T`'s commitment,
`s` and the stream. -/
structure Ctx where
  st : Statement
  rW : Digest320
  vW : E
  α : E
  rT : Digest320
  vT : E
  s : E
  stream : List E

/-- Before `α`'s message: the label (found by the message's state) and `W`'s root (in the message). -/
def ctxA (H : Evals) (x : Bytes) : Option Ctx := do
  let ℓ ← prevOf H (x.take 40)
  let rW ← rootAt x
  pure ⟨stOfLabel ℓ.1.dropLast, rW, scalarAt x 2, 0, rW, scalarAt x 2, 0, []⟩

/-- Before `s`'s message: `α`'s message, the label, the roots. -/
def ctxS (H : Evals) (x : Bytes) : Option Ctx := do
  let pα ← prevOf H (x.take 40)
  let ℓ ← prevOf H (pα.1.take 40)
  let rW ← rootAt pα.1.dropLast
  let rT ← rootAt x
  pure ⟨stOfLabel ℓ.1.dropLast, rW, scalarAt pα.1.dropLast 2, chalOf pα.2, rT, scalarAt x 2, 0, []⟩

/-- Before `t`'s message: `s`'s message, `α`'s, the label, the roots, the stream. -/
def ctxT (H : Evals) (x : Bytes) : Option Ctx := do
  let ps ← prevOf H (x.take 40)
  let pα ← prevOf H (ps.1.take 40)
  let ℓ ← prevOf H (pα.1.take 40)
  let rW ← rootAt pα.1.dropLast
  let rT ← rootAt ps.1.dropLast
  pure ⟨stOfLabel ℓ.1.dropLast, rW, scalarAt pα.1.dropLast 2, chalOf pα.2, rT, scalarAt ps.1.dropLast 2, chalOf ps.2,
    streamOf pα.1.dropLast ps.1.dropLast x⟩

/-- Before `r`'s message: `t`'s message, then what came before it. -/
def ctxR (H : Evals) (x : Bytes) : Option Ctx := do
  let pt ← prevOf H (x.take 40)
  ctxT H pt.1.dropLast

/-- `α` in its bad set. -/
def BadA (H : Evals) (x : Bytes) (c : E) : Prop :=
  x.length = 136 ∧ ∃ k, ctxA H x = some k ∧ ∃ W ∈ survOf shapeW H k.rW k.vW, bad₁ k.st W c

/-- `s` in its bad set. -/
def BadS (H : Evals) (x : Bytes) (c : E) : Prop :=
  x.length = 136 ∧ ∃ k, ctxS H x = some k ∧
    ∃ W ∈ survOf shapeW H k.rW k.vW, ∃ T ∈ survOf shapeT H k.rT k.vT, bad₂ k.st W k.α T c

/-- `t` in its bad set. -/
def BadT (H : Evals) (x : Bytes) (c : E) : Prop :=
  x.length = 200 ∧ ∃ k, ctxT H x = some k ∧
    ∃ W ∈ survOf shapeW H k.rW k.vW, ∃ T ∈ survOf shapeT H k.rT k.vT, bad₃t k.st W k.α T k.s k.stream c

/-- `r` in its bad set. -/
def BadR (H : Evals) (x : Bytes) (c : E) : Prop :=
  x.length = 40 ∧ ∃ k, ctxR H x = some k ∧
    ∃ W ∈ survOf shapeW H k.rW k.vW, ∃ T ∈ survOf shapeT H k.rT k.vT, bad₃r k.st W k.α T k.s k.stream c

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
  chainBad bad₁ bad₂ bad₃t bad₃r H m d ∨ PcsUse.stableBad H m d ∨ rootBad H m d ∨ stateBad H m d ∨ oodBad H m d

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
  obtain ⟨hf, hn⟩ := survOf_W H k.rW k.vW
  refine (card_filter_mono (q := fun c ↦ ∃ W ∈ survOf shapeW H k.rW k.vW, bad₁ k.st W c)
    fun c ⟨_, k', hk', hc⟩ ↦ ?_).trans (card_exists_le _ hf hn (fun W ↦ bad₁ k.st W) fun W ↦ h₁ _ W)
  rw [hk] at hk'
  cases hk'
  exact hc

/-- A round after both roots: at most `listW · listT` times its bad values. -/
theorem card_two_roots {H : Evals} {rW rT : Digest320} {vW vT : E} {B : WWords → TWords → E → Prop} {b : ℕ}
    (hB : ∀ W T, (Finset.univ.filter (B W T)).card ≤ b) :
    (Finset.univ.filter fun c ↦ ∃ W ∈ survOf shapeW H rW vW, ∃ T ∈ survOf shapeT H rT vT, B W T c).card ≤
      listW * (listT * b) := by
  obtain ⟨hfW, hnW⟩ := survOf_W H rW vW
  obtain ⟨hfT, hnT⟩ := survOf_T H rT vT
  exact card_exists_le _ hfW hnW (fun W c ↦ ∃ T ∈ survOf shapeT H rT vT, B W T c) fun W ↦
    by convert card_exists_le _ hfT hnT (fun T ↦ B W T) fun T ↦ hB W T

include h₂ in
theorem card_badS (H : Evals) (x : Bytes) : (Finset.univ.filter (BadS bad₂ H x)).card ≤ listW * (listT * b₂) := by
  rcases hk : ctxS H x with _ | k
  · rw [card_filter_false fun c ⟨_, k', hk', _⟩ ↦ by rw [hk] at hk'; cases hk']
    exact Nat.zero_le _
  refine (card_filter_mono (q := fun c ↦ ∃ W ∈ survOf shapeW H k.rW k.vW, ∃ T ∈ survOf shapeT H k.rT k.vT,
      bad₂ k.st W k.α T c) fun c ⟨_, k', hk', hc⟩ ↦ ?_).trans (card_two_roots fun W T ↦ h₂ _ W _ T)
  rw [hk] at hk'
  cases hk'
  exact hc

include h₃ in
theorem card_badT (H : Evals) (x : Bytes) : (Finset.univ.filter (BadT bad₃t H x)).card ≤ listW * (listT * b₃) := by
  rcases hk : ctxT H x with _ | k
  · rw [card_filter_false fun c ⟨_, k', hk', _⟩ ↦ by rw [hk] at hk'; cases hk']
    exact Nat.zero_le _
  refine (card_filter_mono (q := fun c ↦ ∃ W ∈ survOf shapeW H k.rW k.vW, ∃ T ∈ survOf shapeT H k.rT k.vT,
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
  refine (card_filter_mono (q := fun c ↦ ∃ W ∈ survOf shapeW H k.rW k.vW, ∃ T ∈ survOf shapeT H k.rT k.vT,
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

/-! ### The out-of-domain events -/

/-- **A coordinate's message names its root and index.** -/
theorem oodMsg_inj {n n' : ℕ} {r r' : Digest320} {b b' : ℕ} (hn : n < 256) (hn' : n' < 256) (hb : b < 256)
    (hb' : b' < 256) (h : oodMsg n r b = oodMsg n' r' b') : n = n' ∧ r = r' ∧ b = b' :=
  LeanPcs.oodInput_inj hn hn' hb hb' (List.append_cancel_right h)

/-- A coordinate with no answer is unknown in the point. -/
theorem ptOf_fresh {H : Evals} {n : ℕ} {r : Digest320} {b : ℕ} (hb : b < n)
    (hm : LeanPcs.Protocol.Rpm.lookupEval H (oodMsg n r b) = none) : (ptOf H n r)[b]? = some none :=
  LeanPcs.partialPoint_getElem?_fresh hb (by
    change (LeanPcs.Protocol.Rpm.lookupEval H (oodMsg n r b)).map LeanPcs.truncate256 = none
    rw [hm]
    rfl)

/-- A valid shape has fewer than `256` variables. -/
theorem n_lt_of_valid {sh : Spec.LeanPcs.Shape} (h : sh.Valid) : sh.n < 256 := by
  have := h.2.1
  unfold Spec.LeanPcs.maxVariables at this
  omega

/-- The chain's shapes: valid, of at most `86` candidates and `28` variables. -/
theorem memShapes_facts {sh : Spec.LeanPcs.Shape} (h : sh ∈ memShapes) :
    sh.Valid ∧ LeanPcs.listMax0 sh ≤ 86 ∧ sh.n ≤ 28 := by
  simp only [memShapes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨shapeW_valid, listMax0_W.le, by decide⟩
  · exact ⟨shapeT_valid, by rw [listMax0_T]; omega, by decide⟩

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- **One shape's collisions**: two readings, `C(86, 2)` pairs of candidates, one coordinate a pair. -/
theorem card_collShape_le {sh : Spec.LeanPcs.Shape} (hsh : sh ∈ memShapes) (H : Evals) (m : Bytes) :
    (Finset.univ.filter fun d : Digest320 ↦ ∃ r b, b < sh.n ∧ m = oodMsg sh.n r b ∧
      LeanPcs.Protocol.Rpm.lookupEval H m = none ∧ ∃ W ∈ readings sh H r, ∃ q ∈ candsW sh W, ∃ q' ∈ candsW sh W,
        ¬ LeanPcs.AgreeOn q q' (ptOf H sh.n r) ∧
          LeanPcs.AgreeOn q q' ((ptOf H sh.n r).set b (some (LeanPcs.coordinateOf d)))).card ≤
      2 * 3655 * 2 ^ 128 := by
  obtain ⟨hv, hL, -⟩ := memShapes_facts hsh
  by_cases hex : ∃ r b, b < sh.n ∧ m = oodMsg sh.n r b ∧ LeanPcs.Protocol.Rpm.lookupEval H m = none
  · obtain ⟨r0, b0, hb0, rfl, hm⟩ := hex
    have hn := n_lt_of_valid hv
    let G : E → Prop := fun c ↦ ∃ W ∈ readings sh H r0, ∃ q ∈ candsW sh W, ∃ q' ∈ candsW sh W,
      ¬ LeanPcs.AgreeOn q q' (ptOf H sh.n r0) ∧ LeanPcs.AgreeOn q q' ((ptOf H sh.n r0).set b0 (some c))
    have hfresh := ptOf_fresh hb0 hm
    have hW : ∀ W, (Finset.univ.filter fun c ↦ ∃ q ∈ candsW sh W, ∃ q' ∈ candsW sh W,
        ¬ LeanPcs.AgreeOn q q' (ptOf H sh.n r0) ∧
          LeanPcs.AgreeOn q q' ((ptOf H sh.n r0).set b0 (some c))).card ≤ 3655 := fun W ↦ by
      obtain ⟨hf, hc⟩ := LeanPcs.candidates_facts hv W
      have h86 : Nat.choose 86 2 = 3655 := by rw [Nat.choose_two_right]
      exact (LeanPcs.card_colliding_le hf hfresh).trans (h86 ▸ Nat.choose_le_choose 2 (hc.trans hL))
    have hW1 := hW (LeanPcs.wordUnder (LeanPcs.Protocol.Rpm.lookupEval H) sh r0)
    have hW2 := hW (LeanPcs.wordUnder (fun _ ↦ none) sh r0)
    have hG : (Finset.univ.filter G).card ≤ 2 * 3655 := by
      refine (Finset.card_le_card (t := (Finset.univ.filter fun c ↦
        ∃ q ∈ candsW sh (LeanPcs.wordUnder (LeanPcs.Protocol.Rpm.lookupEval H) sh r0),
          ∃ q' ∈ candsW sh (LeanPcs.wordUnder (LeanPcs.Protocol.Rpm.lookupEval H) sh r0),
            ¬ LeanPcs.AgreeOn q q' (ptOf H sh.n r0) ∧ LeanPcs.AgreeOn q q' ((ptOf H sh.n r0).set b0 (some c))) ∪
        (Finset.univ.filter fun c ↦ ∃ q ∈ candsW sh (LeanPcs.wordUnder (fun _ ↦ none) sh r0),
          ∃ q' ∈ candsW sh (LeanPcs.wordUnder (fun _ ↦ none) sh r0),
            ¬ LeanPcs.AgreeOn q q' (ptOf H sh.n r0) ∧ LeanPcs.AgreeOn q q' ((ptOf H sh.n r0).set b0 (some c))))
        fun c hc ↦ ?_).trans ((Finset.card_union_le _ _).trans (by rw [two_mul]; exact add_le_add hW1 hW2))
      obtain ⟨W, hW', hrest⟩ := (Finset.mem_filter.mp hc).2
      simp only [readings, List.mem_cons, List.not_mem_nil, or_false] at hW'
      rcases hW' with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest⟩)
    refine (card_filter_mono (q := fun d ↦ LeanPcs.coordinateOf d ∈ Finset.univ.filter G)
      fun d ⟨r, b, hb, he, _, hrest⟩ ↦ ?_).trans ((LeanPcs.card_coordinateOf_preimage_le _).trans
        (Nat.mul_le_mul_right _ hG))
    obtain ⟨-, rfl, rfl⟩ := oodMsg_inj hn hn (by omega) (by omega) he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest⟩
  · rw [card_filter_false fun d ⟨r, b, hb, he, hm, _⟩ ↦ hex ⟨r, b, hb, he, hm⟩]
    exact Nat.zero_le _

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- **`oodBad`'s answers of a message**: `4 C(86, 2) · 2^128` collisions (`C(86, 2) = 3655`), `|H|` roots. -/
theorem card_oodBad_le (H : Evals) (m : Bytes) :
    (Finset.univ.filter (oodBad H m)).card ≤ 4 * 3655 * 2 ^ 128 + H.length := by
  have h1 : (Finset.univ.filter (collBad H m)).card ≤ 4 * 3655 * 2 ^ 128 := by
    let X : Spec.LeanPcs.Shape → Digest320 → Prop := fun sh d ↦ ∃ r b, b < sh.n ∧ m = oodMsg sh.n r b ∧
      LeanPcs.Protocol.Rpm.lookupEval H m = none ∧ ∃ W ∈ readings sh H r, ∃ q ∈ candsW sh W, ∃ q' ∈ candsW sh W,
        ¬ LeanPcs.AgreeOn q q' (ptOf H sh.n r) ∧
          LeanPcs.AgreeOn q q' ((ptOf H sh.n r).set b (some (LeanPcs.coordinateOf d)))
    refine (card_filter_mono (q := fun d ↦ X shapeW d ∨ X shapeT d) fun d ⟨hm, sh, hsh, r, b, hb, he, hrest⟩ ↦ ?_).trans
      ((card_filter_or _ _).trans ((add_le_add (card_collShape_le (by simp [memShapes]) H m)
        (card_collShape_le (by simp [memShapes]) H m)).trans (le_of_eq (by ring))))
    simp only [memShapes, List.mem_cons, List.not_mem_nil, or_false] at hsh
    rcases hsh with rfl | rfl
    · exact Or.inl ⟨r, b, hb, he, hm, hrest⟩
    · exact Or.inr ⟨r, b, hb, he, hm, hrest⟩
  have h2 : (Finset.univ.filter (oodRootBad H m)).card ≤ H.length := by
    have hx : ∀ x : Bytes, (Finset.univ.filter fun d : Digest320 ↦
        ∃ n b, n < 256 ∧ b < 256 ∧ x = oodMsg n d b).card ≤ 1 := fun x ↦
      Finset.card_le_one.mpr fun d hd d' hd' ↦ by
        obtain ⟨n, b, hn, hb, he⟩ := (Finset.mem_filter.mp hd).2
        obtain ⟨n', b', hn', hb', he'⟩ := (Finset.mem_filter.mp hd').2
        exact (oodMsg_inj hn hn' hb hb' (he.symm.trans he')).2.1
    refine (Finset.card_le_card (t := (H.map Prod.fst).toFinset.biUnion fun x ↦
      Finset.univ.filter fun d : Digest320 ↦ ∃ n b, n < 256 ∧ b < 256 ∧ x = oodMsg n d b) fun d hd ↦ ?_).trans
      ((Finset.card_biUnion_le_card_mul _ _ 1 fun x _ ↦ hx x).trans ?_)
    · obtain ⟨x, hx', hrest⟩ := (Finset.mem_filter.mp hd).2
      exact Finset.mem_biUnion.mpr ⟨x, List.mem_toFinset.mpr hx', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest⟩⟩
    · rw [mul_one]
      exact (List.toFinset_card_le _).trans (by rw [List.length_map])
  have e : Finset.univ.filter (oodBad H m) = Finset.univ.filter fun d ↦ collBad H m d ∨ oodRootBad H m d :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [e]
  exact (card_filter_or _ _).trans (add_le_add h1 h2)

section All

variable {bad₁ : Statement → WWords → E → Prop} {bad₂ : Statement → WWords → E → TWords → E → Prop}
  {bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop} {b₁ b₂ b₃ b₄ : ℕ}
  (h₁ : ∀ st W, (Finset.univ.filter (bad₁ st W)).card ≤ b₁)
  (h₂ : ∀ st W α T, (Finset.univ.filter (bad₂ st W α T)).card ≤ b₂)
  (h₃ : ∀ st W α T s stream, (Finset.univ.filter (bad₃t st W α T s stream)).card ≤ b₃)
  (h₄ : ∀ st W α T s stream, (Finset.univ.filter (bad₃r st W α T s stream)).card ≤ b₄)

include h₁ h₂ h₃ h₄ in
/-- **The transcript's bad answers**: at most `(count + 4 · 3655) · 2^128 + 7 |H| + 2`. -/
theorem card_allBad_le (H : Evals) (m : Bytes) :
    Fintype.card {d // allBad bad₁ bad₂ bad₃t bad₃r H m d} ≤
      (chainCountOf b₁ b₂ b₃ b₄ + 4 * 3655) * 2 ^ 128 + (7 * H.length + 2) := by
  have e : Finset.univ.filter (allBad bad₁ bad₂ bad₃t bad₃r H m) = Finset.univ.filter fun d ↦
      chainBad bad₁ bad₂ bad₃t bad₃r H m d ∨ PcsUse.stableBad H m d ∨ rootBad H m d ∨ stateBad H m d ∨
        oodBad H m d :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [Fintype.card_subtype, e]
  have hc : (Finset.univ.filter (chainBad bad₁ bad₂ bad₃t bad₃r H m)).card ≤ chainCountOf b₁ b₂ b₃ b₄ * 2 ^ 128 :=
    (card_chalOf_mem_le _).trans (Nat.mul_le_mul_right _ (card_chalBad h₁ h₂ h₃ h₄ H m.dropLast))
  have hs := PcsUse.card_stableBad_le H m
  rw [Fintype.card_subtype] at hs
  refine (card_filter_or _ _).trans ?_
  refine (add_le_add hc ((card_filter_or _ _).trans (add_le_add hs ((card_filter_or _ _).trans
    (add_le_add (card_rootBad_le H m) ((card_filter_or _ _).trans (add_le_add (card_stateBad_le H m)
      (card_oodBad_le H m)))))))).trans (le_of_eq ?_)
  ring

end All

end Membership.Soundness

end
