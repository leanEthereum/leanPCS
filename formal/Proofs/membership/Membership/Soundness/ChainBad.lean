module

public import Membership.Soundness.Runs
public import PcsUse.WordChain
public import PcsUse.Rate.Count

/-!
# The transcript's bad answers

The chain's bound (`ChainBound.lean`) applies `PcsUse.fresh_le` to one set of bad answers (`allBad`): at a step of the
transcript a message gets its first answer `d`, bad given the evaluations `H` before it when

* `chainBad`: the message is `α`'s or `s`'s (`ChalBad`: `80` bytes, a state and a root) and the challenge of `d`
  falls in the bad set of what `H` says came before it: the earlier messages of the chain, found by their 40-byte
  states (`PcsUse.TranscriptChain.prevOf`), the statement the label names (the kit's `stOfLabel`), the roots the
  messages name (`rootAt`), the words the extractor may read under them (`survOf`: the sole candidate of the word
  under the root, leanPCS's level `0` in the unique-decoding regime, in each of two readings of the word;
  `listW = listT = 2`);
* `PcsUse.TranscriptChain.stateBad`: `d`'s state starts an earlier message or the message, or `d` answers an earlier
  one;
* `rootBad`: `d` is a root an earlier message or the message names (a root known before its tree);
* `PcsUse.stableBad`: the words under known roots change.

**`card_allBad_le`**: at most `count · 2^128 + 6 |H| + 2` answers, `count` the two rounds' bad values, each times its
commitments' words (`card_chalBad`: `b₁ · listW + b₂ · listW · listT`).

The last step's message (`160` bytes: a state and the five revealed values, the stream `streamOf`) draws `t` and `r`
from one rate answer, past the 40-byte digest: its bad answers are rate blocks (`wideBad`, for
`PcsUse.Rate.freshRate_le`), `t` in its bad set or `r` in its, at most `(b₃ + b₄) · listW · listT · 2^896`
(`card_wideBad_le`, by `PcsUse.Rate.card_chals_le`).

All of it is stated at a chain kit (`ChainKit`: the statement a label names and both shapes), v5g's `memKit` and v5p's
`Plain.Soundness.plainKit`.
-/

@[expose] public section

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanPcs.Protocol.Compile.instFintypeDigest instFintypeVector

namespace Membership.Soundness

open PcsUse.Chain (card_filter_mono card_filter_or card_filter_false card_exists_le)
open PcsUse.TranscriptChain (stateOf chalOf prevOf stateBad card_chalOf_mem_le card_stateBad_le)

open Spec Spec.Membership LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol
open PcsUse (Evals BadSet)
open Spec.LeanPcs (Digest320)

/-! ## Reading the evaluations -/

/-- The root a commitment's chain message names after its 40-byte state. -/
def rootAt (x : Bytes) : Option Digest320 := some (Spec.LeanPcs.digestOfBytes ((x.drop 40).take 40))

/-- The `i`-th revealed value the last step's message sends after its state. -/
def valueAt (x : Bytes) (i : ℕ) : E := elementOfBytes ((x.drop (40 + 24 * i)).take 24)

/-- The statement a label names: `piop`, `msg` after the name, the IV and the lengths. -/
def stOfLabel (lab : Bytes) : Statement := ⟨(lab.drop 88).take 40, (lab.drop 56).take 32⟩

/-- The stream the chain's messages send: a root's two scalars, the same, five values. -/
def streamOf (a b c : Bytes) : List E :=
  [(rootHalves ((a.drop 40).take 40)).1, (rootHalves ((a.drop 40).take 40)).2,
    (rootHalves ((b.drop 40).take 40)).1, (rootHalves ((b.drop 40).take 40)).2, valueAt c 0, valueAt c 1,
    valueAt c 2, valueAt c 3, valueAt c 4]

/-- **The words the extractor may read under a root** `r`, as far as `H` answers (`PcsUse.Words.survOf`). -/
noncomputable abbrev survOf (shape : Spec.LeanPcs.Shape) (H : Evals) (r : Digest320) :
    Set (Vector K (2 ^ shape.n)) :=
  PcsUse.Words.survOf shape (Rpm.lookupEval H) r

/-! ## What the chain's bad answers depend on -/

/-- **A chain kit**: what the chain's bad answers depend on of the protocol (v5g's `memKit`, v5p's
`Plain.Soundness.plainKit`): the statement its label names and the shapes of `W` and `T`. -/
structure ChainKit where
  stOfLabel : Bytes → Statement
  shapeW : Spec.LeanPcs.Shape
  shapeT : Spec.LeanPcs.Shape

/-- `W`'s words at a kit's shape. -/
abbrev ChainKit.WWords (c : ChainKit) : Type := Vector K (2 ^ c.shapeW.n)

/-- `T`'s words at a kit's shape. -/
abbrev ChainKit.TWords (c : ChainKit) : Type := Vector K (2 ^ c.shapeT.n)

/-- **v5g's chain kit**: its label's statement (`stOfLabel`), `W`'s `2^26` words and `T`'s `2^28`. -/
def memKit : ChainKit := ⟨stOfLabel, shapeW, shapeT⟩

variable (kit : ChainKit)

/-- **`W`'s words under a root**: at most `listW`. -/
theorem survOf_W (H : Evals) (r : Digest320) :
    (survOf kit.shapeW H r).Finite ∧ (survOf kit.shapeW H r).ncard ≤ Security.Membership.listW :=
  PcsUse.Words.survOf_facts kit.shapeW _ r

/-! ## The chain's bad answers -/

section Bad

variable (bad₁ : Statement → kit.WWords → E → Prop) (bad₂ : Statement → kit.WWords → E → kit.TWords → E → Prop)
  (bad₃t bad₃r : Statement → kit.WWords → E → kit.TWords → E → List E → E → Prop)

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
  pure ⟨kit.stOfLabel ℓ.1.dropLast, rW, 0, rW, 0, []⟩

/-- Before `s`'s message: `α`'s message, the label, the roots. -/
def ctxS (H : Evals) (x : Bytes) : Option Ctx := do
  let pα ← prevOf H (x.take 40)
  let ℓ ← prevOf H (pα.1.take 40)
  let rW ← rootAt pα.1.dropLast
  let rT ← rootAt x
  pure ⟨kit.stOfLabel ℓ.1.dropLast, rW, chalOf pα.2, rT, 0, []⟩

/-- Before the last step's message: `s`'s message, `α`'s, the label, the roots, the stream. -/
def ctxT (H : Evals) (x : Bytes) : Option Ctx := do
  let ps ← prevOf H (x.take 40)
  let pα ← prevOf H (ps.1.take 40)
  let ℓ ← prevOf H (pα.1.take 40)
  let rW ← rootAt pα.1.dropLast
  let rT ← rootAt ps.1.dropLast
  pure ⟨kit.stOfLabel ℓ.1.dropLast, rW, chalOf pα.2, rT, chalOf ps.2, streamOf pα.1.dropLast ps.1.dropLast x⟩

/-- `α` in its bad set. -/
def BadA (H : Evals) (x : Bytes) (c : E) : Prop :=
  x.length = 80 ∧ ∃ k, ctxA kit H x = some k ∧ ∃ W ∈ survOf kit.shapeW H k.rW, bad₁ k.st W c

/-- `s` in its bad set. -/
def BadS (H : Evals) (x : Bytes) (c : E) : Prop :=
  x.length = 80 ∧ ∃ k, ctxS kit H x = some k ∧
    ∃ W ∈ survOf kit.shapeW H k.rW, ∃ T ∈ survOf kit.shapeT H k.rT, bad₂ k.st W k.α T c

/-- **A chain message's challenge in its bad set**: `α`'s or `s`'s. -/
def ChalBad (H : Evals) (x : Bytes) (c : E) : Prop :=
  BadA kit bad₁ H x c ∨ BadS kit bad₂ H x c

/-- **The chain's bad answers** (on digests). -/
def chainBad : BadSet := fun H m d ↦ ChalBad kit bad₁ bad₂ H m.dropLast (chalOf d)

/-- `t` or `r` of the last step in its bad set, given the context `k`: `t` the rate's challenge 0, `r` its 1. -/
def BadTR (H : Evals) (k : Ctx) (a : PcsUse.Rate.RateAns) : Prop :=
  ∃ W ∈ survOf kit.shapeW H k.rW, ∃ T ∈ survOf kit.shapeT H k.rT,
    bad₃t k.st W k.α T k.s k.stream (PcsUse.Rate.chalAtRate a 0) ∨
      bad₃r k.st W k.α T k.s k.stream (PcsUse.Rate.chalAtRate a 1)

/-- **The last step's bad rate answers**: the message is the last step's (`160` bytes and the chain's suffix byte),
and `t` or `r` falls in its bad set given what the rate evaluations before it say (their digests). -/
def wideBad : PcsUse.Rate.RateBadSet := fun L m a ↦
  m.getLast? = some LeanPcs.chainTag ∧ m.dropLast.length = 160 ∧
    ∃ k, ctxT kit (L.map fun e ↦ (e.1, e.2.digest)) m.dropLast = some k ∧
      BadTR kit bad₃t bad₃r (L.map fun e ↦ (e.1, e.2.digest)) k a

end Bad

/-- **A root named before its tree**: by an earlier message, or by the message itself. -/
def rootBad : BadSet := fun H m d ↦ (∃ p ∈ H, rootAt p.1.dropLast = some d) ∨ rootAt m.dropLast = some d

/-- **The transcript's bad answers** (on digests; the last step's are `wideBad`'s). -/
def allBad (bad₁ : Statement → kit.WWords → E → Prop) (bad₂ : Statement → kit.WWords → E → kit.TWords → E → Prop) :
    BadSet := fun H m d ↦
  chainBad kit bad₁ bad₂ H m d ∨ PcsUse.stableBad H m d ∨ rootBad H m d ∨ stateBad H m d

/-! ## Counting -/

open Classical

section Count

variable {bad₁ : Statement → kit.WWords → E → Prop} {bad₂ : Statement → kit.WWords → E → kit.TWords → E → Prop}
  {bad₃t bad₃r : Statement → kit.WWords → E → kit.TWords → E → List E → E → Prop} {b₁ b₂ b₃ b₄ : ℕ}
  (h₁ : ∀ st W, (Finset.univ.filter (bad₁ st W)).card ≤ b₁)
  (h₂ : ∀ st W α T, (Finset.univ.filter (bad₂ st W α T)).card ≤ b₂)
  (h₃ : ∀ st W α T s stream, (Finset.univ.filter (bad₃t st W α T s stream)).card ≤ b₃)
  (h₄ : ∀ st W α T s stream, (Finset.univ.filter (bad₃r st W α T s stream)).card ≤ b₄)

open Security.Membership (listW listT)

include h₁ in
theorem card_badA (H : Evals) (x : Bytes) : (Finset.univ.filter (BadA kit bad₁ H x)).card ≤ listW * b₁ := by
  rcases hk : ctxA kit H x with _ | k
  · rw [card_filter_false fun c ⟨_, k', hk', _⟩ ↦ by rw [hk] at hk'; cases hk']
    exact Nat.zero_le _
  obtain ⟨hf, hn⟩ := survOf_W kit H k.rW
  refine (card_filter_mono (q := fun c ↦ ∃ W ∈ survOf kit.shapeW H k.rW, bad₁ k.st W c)
    fun c ⟨_, k', hk', hc⟩ ↦ ?_).trans (card_exists_le _ hf hn (fun W ↦ bad₁ k.st W) fun W ↦ h₁ _ W)
  rw [hk] at hk'
  cases hk'
  exact hc

/-- A round after both roots: at most `listW · listT` times its bad values. -/
theorem card_two_roots {H : Evals} {rW rT : Digest320} {B : kit.WWords → kit.TWords → E → Prop} {b : ℕ}
    (hB : ∀ W T, (Finset.univ.filter (B W T)).card ≤ b) :
    (Finset.univ.filter fun c ↦ ∃ W ∈ survOf kit.shapeW H rW, ∃ T ∈ survOf kit.shapeT H rT, B W T c).card ≤
      listW * (listT * b) := by
  obtain ⟨hfW, hnW⟩ := survOf_W kit H rW
  obtain ⟨hfT, hnT⟩ := PcsUse.Words.survOf_facts kit.shapeT (Rpm.lookupEval H) rT
  exact card_exists_le _ hfW hnW (fun W c ↦ ∃ T ∈ survOf kit.shapeT H rT, B W T c) fun W ↦
    by convert card_exists_le _ hfT (n := listT) hnT (fun T ↦ B W T) fun T ↦ hB W T

include h₂ in
theorem card_badS (H : Evals) (x : Bytes) : (Finset.univ.filter (BadS kit bad₂ H x)).card ≤ listW * (listT * b₂) := by
  rcases hk : ctxS kit H x with _ | k
  · rw [card_filter_false fun c ⟨_, k', hk', _⟩ ↦ by rw [hk] at hk'; cases hk']
    exact Nat.zero_le _
  refine (card_filter_mono (q := fun c ↦ ∃ W ∈ survOf kit.shapeW H k.rW, ∃ T ∈ survOf kit.shapeT H k.rT,
      bad₂ k.st W k.α T c) fun c ⟨_, k', hk', hc⟩ ↦ ?_).trans (card_two_roots kit fun W T ↦ h₂ _ W _ T)
  rw [hk] at hk'
  cases hk'
  exact hc

/-- **The bad challenges of one message**: each round's bad values times its roots' candidates. -/
def chainCountOf (b₁ b₂ : ℕ) : ℕ := b₁ * listW + b₂ * (listW * listT)

include h₁ h₂ in
theorem card_chalBad (H : Evals) (x : Bytes) :
    (Finset.univ.filter (ChalBad kit bad₁ bad₂ H x)).card ≤ chainCountOf b₁ b₂ := by
  have e : Finset.univ.filter (ChalBad kit bad₁ bad₂ H x) =
      Finset.univ.filter fun c ↦ BadA kit bad₁ H x c ∨ BadS kit bad₂ H x c :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [e]
  refine (card_filter_or _ _).trans ((add_le_add (card_badA kit h₁ H x) (card_badS kit h₂ H x)).trans (le_of_eq ?_))
  unfold chainCountOf
  ring

/-- **The last step's bad values**: `t`'s and `r`'s, each times its roots' candidates. -/
def wideCountOf (b₃ b₄ : ℕ) : ℕ := (b₃ + b₄) * (listW * listT)

/-- A rate block's first challenge is its challenge list of one, its first two its list of two. -/
theorem chalsOf_one (a : PcsUse.Rate.RateAns) : PcsUse.Rate.chalsOf 1 a = [PcsUse.Rate.chalAtRate a 0] := rfl

theorem chalsOf_two (a : PcsUse.Rate.RateAns) :
    PcsUse.Rate.chalsOf 2 a = [PcsUse.Rate.chalAtRate a 0, PcsUse.Rate.chalAtRate a 1] := rfl

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
include h₃ h₄ in
/-- **The last step's bad rate answers of a message**: at most `(b₃ + b₄) · listW · listT · 2^896`, `t`'s by its
challenge 0 in a set of `listW · listT · b₃` values, `r`'s by its challenges 0 and 1 in `2^192 · listW · listT · b₄`
pairs (`PcsUse.Rate.card_chals_le`). -/
theorem card_wideBad_le (L : PcsUse.Rate.RateEvals) (m : Bytes) :
    Fintype.card {a // wideBad kit bad₃t bad₃r L m a} ≤ wideCountOf b₃ b₄ * 2 ^ 896 := by
  set H : Evals := L.map fun e ↦ (e.1, e.2.digest)
  rw [Fintype.card_subtype]
  rcases hk : ctxT kit H m.dropLast with _ | k
  · rw [card_filter_false fun a ⟨_, _, k', hk', _⟩ ↦ by rw [hk] at hk'; cases hk']
    exact Nat.zero_le _
  set St : Finset E := Finset.univ.filter fun c ↦ ∃ W ∈ survOf kit.shapeW H k.rW, ∃ T ∈ survOf kit.shapeT H k.rT,
    bad₃t k.st W k.α T k.s k.stream c
  set Sr : Finset E := Finset.univ.filter fun c ↦ ∃ W ∈ survOf kit.shapeW H k.rW, ∃ T ∈ survOf kit.shapeT H k.rT,
    bad₃r k.st W k.α T k.s k.stream c
  have hSt : St.card ≤ listW * (listT * b₃) := card_two_roots kit fun W T ↦ h₃ _ W _ T _ _
  have hSr : Sr.card ≤ listW * (listT * b₄) := card_two_roots kit fun W T ↦ h₄ _ W _ T _ _
  have h1 := PcsUse.Rate.card_chals_le (count := 1) (by omega) (St.image fun c ↦ [c])
  have h2 := PcsUse.Rate.card_chals_le (count := 2) (by omega)
    ((Finset.univ ×ˢ Sr).image fun p : E × E ↦ [p.1, p.2])
  have hi1 : (St.image fun c ↦ [c]).card ≤ listW * (listT * b₃) := Finset.card_image_le.trans hSt
  have hi2 : ((Finset.univ ×ˢ Sr).image fun p : E × E ↦ [p.1, p.2]).card ≤ 2 ^ 192 * (listW * (listT * b₄)) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_univ, LeanVM.Parameters.E.card]
    exact Nat.mul_le_mul_left _ hSr
  refine (card_filter_mono (q := fun a ↦ PcsUse.Rate.chalsOf 1 a ∈ St.image (fun c ↦ [c]) ∨
      PcsUse.Rate.chalsOf 2 a ∈ (Finset.univ ×ˢ Sr).image fun p : E × E ↦ [p.1, p.2])
    fun a ⟨_, _, k', hk', W, hW, T, hT, hb⟩ ↦ ?_).trans ((card_filter_or _ _).trans ?_)
  · refine (add_le_add (h1.trans (Nat.mul_le_mul_right _ hi1)) (h2.trans (Nat.mul_le_mul_right _ hi2))).trans
      (le_of_eq ?_)
    unfold wideCountOf
    norm_num
    ring
  · rw [hk] at hk'
    cases hk'
    rcases hb with hb | hb
    · exact Or.inl (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, W, hW, T, hT, hb⟩,
        (chalsOf_one a).symm⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨(PcsUse.Rate.chalAtRate a 0, PcsUse.Rate.chalAtRate a 1),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, W, hW, T, hT, hb⟩⟩,
        (chalsOf_two a).symm⟩)

end Count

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

variable {bad₁ : Statement → kit.WWords → E → Prop} {bad₂ : Statement → kit.WWords → E → kit.TWords → E → Prop}
  {b₁ b₂ : ℕ} (h₁ : ∀ st W, (Finset.univ.filter (bad₁ st W)).card ≤ b₁)
  (h₂ : ∀ st W α T, (Finset.univ.filter (bad₂ st W α T)).card ≤ b₂)

include h₁ h₂ in
/-- **The transcript's bad answers**: at most `count · 2^128 + 6 |H| + 2`. -/
theorem card_allBad_le (H : Evals) (m : Bytes) :
    Fintype.card {d // allBad kit bad₁ bad₂ H m d} ≤ chainCountOf b₁ b₂ * 2 ^ 128 + (6 * H.length + 2) := by
  have e : Finset.univ.filter (allBad kit bad₁ bad₂ H m) = Finset.univ.filter fun d ↦
      chainBad kit bad₁ bad₂ H m d ∨ PcsUse.stableBad H m d ∨ rootBad H m d ∨ stateBad H m d :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [Fintype.card_subtype, e]
  have hc : (Finset.univ.filter (chainBad kit bad₁ bad₂ H m)).card ≤ chainCountOf b₁ b₂ * 2 ^ 128 :=
    (card_chalOf_mem_le _).trans (Nat.mul_le_mul_right _ (card_chalBad kit h₁ h₂ H m.dropLast))
  have hs := PcsUse.card_stableBad_le H m
  rw [Fintype.card_subtype] at hs
  refine (card_filter_or _ _).trans ?_
  refine (add_le_add hc ((card_filter_or _ _).trans (add_le_add hs ((card_filter_or _ _).trans
    (add_le_add (card_rootBad_le H m) (card_stateBad_le H m)))))).trans ?_
  omega

end All

end Membership.Soundness

end
