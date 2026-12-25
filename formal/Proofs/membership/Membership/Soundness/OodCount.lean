-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The digests' version of
-- `Proofs/pi1/Pi1/Sound/Chain/OodCount.lean` (`lateCap`, `latePot` and their lemmas), on membership's chain messages.
module

public import Membership.Soundness.ChainBad

/-!
# The late fits' count, paid by a potential

`lateBad`'s answers of a message `m` are at most `lateCap`: `2L · 2^128` (`L = 86`, two readings) for each commitment a
chain message of `H` names at `W`'s or `T`'s shape of which `m` is a coordinate (`ncard_latePair_le`,
`LeanPcs.card_fitting_le`). `lateCap` is paid by the potential `latePot`, `2L · 2^128` for each commitment named and
each of its coordinates not yet answered (`lateCap_add_latePot_le`, `latePot_cons_le`), each new message raising it
by at most `2 · 2L · 2^128 · 28` (two shapes, `28` coordinates at most): `PcsUse.fresh_budget_le`'s budget.
-/

@[expose] public section

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanPcs.Protocol.Compile.instFintypeDigest instFintypeVector

namespace Membership.Soundness

open PcsUse.Chain (card_filter_mono card_filter_or card_filter_false)

open Spec Spec.Membership Spec.Field LeanPcs.Protocol
open PcsUse (Evals BadSet)
open Spec.LeanPcs (Digest320)

/-! ## The commitments a message names -/

/-- **The commitment a chain message `x` names**, if any: its root and out-of-domain answer, when it is `136` bytes
and the suffix byte. -/
noncomputable def named (x : Bytes) : Option (Digest320 × E) :=
  if x.getLast? = some LeanPcs.shakeTag ∧ x.dropLast.length = 136 then
    (rootAt x.dropLast).map fun r ↦ (r, scalarAt x.dropLast 2)
  else none

theorem named_of_names {x : Bytes} {sh : Spec.LeanPcs.Shape} {r : Digest320} {v : E} (h : Names x sh r v) :
    named x = some (r, v) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := h
  unfold named
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩), h4, h5]
  rfl

open Classical in
/-- **A message's cost against a named commitment at a shape**: one if it is one of the commitment's coordinates. -/
noncomputable def pairCost (x : Bytes) (sh : Spec.LeanPcs.Shape) (m : Bytes) : ℕ :=
  match named x with
  | none => 0
  | some (r, _) => if ∃ b < sh.n, m = oodMsg sh.n r b then 1 else 0

/-- **A named commitment's coordinates not answered** among the messages `keys`, at a shape. -/
noncomputable def unknownAt (x : Bytes) (sh : Spec.LeanPcs.Shape) (keys : List Bytes) : ℕ :=
  match named x with
  | none => 0
  | some (r, _) => (List.range sh.n).countP fun b ↦ oodMsg sh.n r b ∉ keys

/-- **`lateBad`'s count of a message**: `Lw` for each commitment a chain message of `H` names at `W`'s or `T`'s
shape of which the message is a coordinate. -/
noncomputable def lateCap (Lw : ℕ) (H : Evals) (m : Bytes) : ℕ :=
  ((H.map Prod.fst).map fun x ↦ (memShapes.map fun sh ↦ Lw * pairCost x sh m).sum).sum

/-- `Lw` for each commitment a message of `xs` names and each of its coordinates not in `keys`. -/
noncomputable def potSum (Lw : ℕ) (xs keys : List Bytes) : ℕ :=
  (xs.map fun x ↦ (memShapes.map fun sh ↦ Lw * unknownAt x sh keys).sum).sum

/-- **The potential**: `Lw` for each commitment a message of `keys` names and each of its coordinates not in
`keys`. -/
noncomputable def latePot (Lw : ℕ) (keys : List Bytes) : ℕ := potSum Lw keys keys

theorem latePot_cons (Lw : ℕ) (m : Bytes) (keys : List Bytes) :
    latePot Lw (m :: keys) =
      (memShapes.map fun sh ↦ Lw * unknownAt m sh (m :: keys)).sum + potSum Lw keys (m :: keys) := by
  simp only [latePot, potSum, List.map_cons, List.sum_cons]

/-! ## The count -/

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
open Classical in
/-- **`lateBad` against one named commitment at a shape**: at most `2 · 86 · 2^128` answers if the message is one of
its coordinates, none otherwise. -/
theorem card_latePair_le (H : Evals) (m x : Bytes) {sh : Spec.LeanPcs.Shape} (hsh : sh ∈ memShapes) :
    (Finset.univ.filter fun d : Digest320 ↦ ∃ r v, named x = some (r, v) ∧ ∃ b < sh.n, m = oodMsg sh.n r b ∧
      LeanPcs.Protocol.Rpm.lookupEval H m = none ∧ ∃ W ∈ readings sh H r, ∃ q ∈ candsW sh W,
        ¬ LeanPcs.FitsOn q (ptOf H sh.n r) v ∧
          LeanPcs.FitsOn q ((ptOf H sh.n r).set b (some (LeanPcs.coordinateOf d))) v).card ≤
      2 * 86 * 2 ^ 128 * pairCost x sh m := by
  obtain ⟨hv, hL, -⟩ := memShapes_facts hsh
  unfold pairCost
  rcases hn : named x with _ | ⟨r, v⟩
  · rw [card_filter_false fun d ⟨r, v, h, _⟩ ↦ by cases h]
    exact Nat.zero_le _
  · dsimp only
    by_cases hex : (∃ b < sh.n, m = oodMsg sh.n r b) ∧ LeanPcs.Protocol.Rpm.lookupEval H m = none
    · obtain ⟨⟨b0, hb0, rfl⟩, hm⟩ := hex
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨b0, hb0, rfl⟩), mul_one]
      have hnl := n_lt_of_valid hv
      let G : E → Prop := fun c ↦ ∃ W ∈ readings sh H r, ∃ q ∈ candsW sh W,
        ¬ LeanPcs.FitsOn q (ptOf H sh.n r) v ∧ LeanPcs.FitsOn q ((ptOf H sh.n r).set b0 (some c)) v
      have hfresh := ptOf_fresh hb0 hm
      have hW : ∀ W, (Finset.univ.filter fun c ↦ ∃ q ∈ candsW sh W, ¬ LeanPcs.FitsOn q (ptOf H sh.n r) v ∧
          LeanPcs.FitsOn q ((ptOf H sh.n r).set b0 (some c)) v).card ≤ 86 := fun W ↦ by
        obtain ⟨hf, hc⟩ := LeanPcs.candidates_facts hv W
        exact (LeanPcs.card_fitting_le hf hfresh v).trans (hc.trans hL)
      have hW1 := hW (LeanPcs.wordUnder (LeanPcs.Protocol.Rpm.lookupEval H) sh r)
      have hW2 := hW (LeanPcs.wordUnder (fun _ ↦ none) sh r)
      have hG : (Finset.univ.filter G).card ≤ 2 * 86 := by
        refine (Finset.card_le_card (t := (Finset.univ.filter fun c ↦
          ∃ q ∈ candsW sh (LeanPcs.wordUnder (LeanPcs.Protocol.Rpm.lookupEval H) sh r),
            ¬ LeanPcs.FitsOn q (ptOf H sh.n r) v ∧ LeanPcs.FitsOn q ((ptOf H sh.n r).set b0 (some c)) v) ∪
          (Finset.univ.filter fun c ↦ ∃ q ∈ candsW sh (LeanPcs.wordUnder (fun _ ↦ none) sh r),
            ¬ LeanPcs.FitsOn q (ptOf H sh.n r) v ∧ LeanPcs.FitsOn q ((ptOf H sh.n r).set b0 (some c)) v))
          fun c hc ↦ ?_).trans ((Finset.card_union_le _ _).trans (by rw [two_mul]; exact add_le_add hW1 hW2))
        obtain ⟨W, hW', hrest⟩ := (Finset.mem_filter.mp hc).2
        simp only [readings, List.mem_cons, List.not_mem_nil, or_false] at hW'
        rcases hW' with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest⟩)
      refine (card_filter_mono (q := fun d ↦ LeanPcs.coordinateOf d ∈ Finset.univ.filter G)
        fun d ⟨r', v', h, b, hb, he, _, hrest⟩ ↦ ?_).trans ((LeanPcs.card_coordinateOf_preimage_le _).trans
          (Nat.mul_le_mul_right _ hG))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨-, -, rfl⟩ := oodMsg_inj hnl hnl (by omega) (by omega) he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest⟩
    · rw [card_filter_false fun d ⟨r', v', h, b, hb, he, hm, _⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact hex ⟨⟨b, hb, he⟩, hm⟩]
      exact Nat.zero_le _

/-- A weaker predicate holds of at least as many digests. -/
theorem ncard_mono' {p q : Digest320 → Prop} (h : ∀ a, p a → q a) : {a | p a}.ncard ≤ {a | q a}.ncard :=
  Set.ncard_le_ncard h (Set.toFinite _)

/-- The count of `p ∨ q` is at most the counts of `p` and `q` summed. -/
theorem ncard_or_le' (p q : Digest320 → Prop) : {a | p a ∨ q a}.ncard ≤ {a | p a}.ncard + {a | q a}.ncard := by
  rw [Set.ofPred_or]
  exact Set.ncard_union_le _ _

/-- **A union over a list**, each part of its own count. -/
theorem ncard_exists_mem_le_sum {ι : Type} (B : ι → Digest320 → Prop) (c : ι → ℕ)
    (hB : ∀ i, {a | B i a}.ncard ≤ c i) : ∀ l : List ι, {a | ∃ i ∈ l, B i a}.ncard ≤ (l.map c).sum
  | [] => by simp
  | x :: l => by
    have hsub : ∀ a, (∃ i ∈ x :: l, B i a) → B x a ∨ ∃ i ∈ l, B i a := fun a ⟨i, hi, hb⟩ ↦ by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Or.inl hb
      · exact Or.inr ⟨i, hi, hb⟩
    rw [List.map_cons, List.sum_cons]
    exact (ncard_mono' hsub).trans ((ncard_or_le' _ _).trans (add_le_add (hB x) (ncard_exists_mem_le_sum B c hB l)))

/-- A set of digests' count is its filter's. -/
theorem ncard_eq_card (p : Digest320 → Prop) [DecidablePred p] : {a | p a}.ncard = (Finset.univ.filter p).card := by
  rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]

open Classical in
/-- **`lateBad`'s answers of a message**, at most `lateCap`. -/
theorem card_lateBad_le (H : Evals) (m : Bytes) :
    Fintype.card {d // lateBad H m d} ≤ lateCap (2 * 86 * 2 ^ 128) H m := by
  rw [Fintype.card_eq_nat_card]
  refine (Nat.card_coe_set_eq {d | lateBad H m d}).trans_le ?_
  refine (ncard_mono' (q := fun d ↦ ∃ x ∈ H.map Prod.fst, ∃ sh ∈ memShapes, sh ∈ memShapes ∧
      ∃ r v, named x = some (r, v) ∧ ∃ b < sh.n, m = oodMsg sh.n r b ∧ LeanPcs.Protocol.Rpm.lookupEval H m = none ∧
        ∃ W ∈ readings sh H r, ∃ q ∈ candsW sh W, ¬ LeanPcs.FitsOn q (ptOf H sh.n r) v ∧
          LeanPcs.FitsOn q ((ptOf H sh.n r).set b (some (LeanPcs.coordinateOf d))) v)
    fun d ⟨hm, x, hx, sh, r, v, hN, b, hb, he, hrest⟩ ↦
      ⟨x, hx, sh, hN.2.2.1, hN.2.2.1, r, v, named_of_names hN, b, hb, he, hm, hrest⟩).trans ?_
  refine (ncard_exists_mem_le_sum _ (fun x ↦ (memShapes.map fun sh ↦ 2 * 86 * 2 ^ 128 * pairCost x sh m).sum)
    (fun x ↦ ncard_exists_mem_le_sum _ (fun sh ↦ 2 * 86 * 2 ^ 128 * pairCost x sh m) (fun sh ↦ ?_) _) _).trans le_rfl
  by_cases hsh : sh ∈ memShapes
  · refine (ncard_mono' fun d hd ↦ hd.2).trans ?_
    rw [ncard_eq_card]
    convert card_latePair_le H m x hsh
  · refine (ncard_mono' (q := fun _ ↦ False) fun d hd ↦ hsh hd.1).trans ?_
    simp

/-! ## The potential -/

/-- **One more element fails a narrower predicate**: if `q` implies `p` on `l`, and `x₀ ∈ l` has `p` and not `q`,
`q` holds of at least one fewer element. -/
theorem countP_add_one_le {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, q x → p x) → ∀ {x₀}, x₀ ∈ l → p x₀ → ¬ q x₀ → l.countP q + 1 ≤ l.countP p
  | [], _, _, hx, _, _ => by cases hx
  | y :: l, h, x₀, hx, hp, hq => by
    have h' : ∀ x ∈ l, q x → p x := fun x hx' ↦ h x (List.mem_cons_of_mem _ hx')
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · have := List.countP_mono_left h'
      have hq' : q x₀ = false := by simpa using hq
      simp [hp, hq']
      omega
    · have := countP_add_one_le h' hx hp hq
      cases hqy : q y
      · cases p y <;> simp <;> omega
      · have hpy : p y = true := h y List.mem_cons_self hqy
        simp [hpy]
        omega

/-- A narrower predicate holds of at most as many unanswered coordinates. -/
theorem unknownAt_cons_le (x : Bytes) (sh : Spec.LeanPcs.Shape) (m : Bytes) (keys : List Bytes) :
    unknownAt x sh (m :: keys) ≤ unknownAt x sh keys := by
  unfold unknownAt
  rcases named x with _ | ⟨r, v⟩
  · exact le_rfl
  · exact List.countP_mono_left fun b _ h ↦ by simp_all

/-- **A fresh message pays its cost against a commitment out of that commitment's unanswered coordinates.** -/
theorem pairCost_add_le {x : Bytes} {sh : Spec.LeanPcs.Shape} {m : Bytes} {keys : List Bytes} (hm : m ∉ keys) :
    pairCost x sh m + unknownAt x sh (m :: keys) ≤ unknownAt x sh keys := by
  unfold pairCost unknownAt
  rcases named x with _ | ⟨r, v⟩
  · exact le_rfl
  · dsimp only
    split_ifs with hex
    · obtain ⟨b0, hb0, rfl⟩ := hex
      rw [add_comm]
      exact countP_add_one_le (fun b _ h ↦ by simp_all) (List.mem_range.mpr hb0) (by simpa using hm) (by simp)
    · rw [zero_add]
      exact List.countP_mono_left fun b _ h ↦ by simp_all

/-- The unanswered coordinates of a named commitment at one of the chain's shapes are at most `28`. -/
theorem unknownAt_le (x : Bytes) {sh : Spec.LeanPcs.Shape} (hsh : sh ∈ memShapes) (keys : List Bytes) :
    unknownAt x sh keys ≤ 28 := by
  unfold unknownAt
  rcases named x with _ | ⟨r, v⟩
  · exact Nat.zero_le _
  · exact (List.countP_le_length).trans ((List.length_range).le.trans (memShapes_facts hsh).2.2)

/-- A new message's own commitments raise the potential by at most `2 · Lw · 28`. -/
theorem own_le (Lw : ℕ) (m : Bytes) (keys : List Bytes) :
    (memShapes.map fun sh ↦ Lw * unknownAt m sh keys).sum ≤ 2 * (Lw * 28) := by
  simp only [memShapes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h1 := Nat.mul_le_mul_left Lw (unknownAt_le m (sh := shapeW) (by simp [memShapes]) keys)
  have h2 := Nat.mul_le_mul_left Lw (unknownAt_le m (sh := shapeT) (by simp [memShapes]) keys)
  omega

/-- **A fresh message's `lateCap` is paid by the potential**, up to `2 · Lw · 28`. -/
theorem lateCap_add_latePot_le (Lw : ℕ) (H : Evals) {m : Bytes} (hm : m ∉ H.map Prod.fst) :
    lateCap Lw H m + latePot Lw (m :: H.map Prod.fst) ≤ latePot Lw (H.map Prod.fst) + 2 * (Lw * 28) := by
  rw [latePot_cons]
  have hown := own_le Lw m (m :: H.map Prod.fst)
  have hrest : lateCap Lw H m + potSum Lw (H.map Prod.fst) (m :: H.map Prod.fst) ≤ latePot Lw (H.map Prod.fst) := by
    unfold lateCap latePot potSum
    rw [← List.sum_map_add]
    refine List.sum_le_sum fun x _ ↦ ?_
    rw [← List.sum_map_add]
    refine List.sum_le_sum fun sh _ ↦ ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (pairCost_add_le hm)
  omega

/-- **Any message raises the potential by at most `2 · Lw · 28`.** -/
theorem latePot_cons_le (Lw : ℕ) (m : Bytes) (keys : List Bytes) :
    latePot Lw (m :: keys) ≤ latePot Lw keys + 2 * (Lw * 28) := by
  rw [latePot_cons]
  have hown := own_le Lw m (m :: keys)
  have hrest : potSum Lw keys (m :: keys) ≤ latePot Lw keys :=
    List.sum_le_sum fun x _ ↦ List.sum_le_sum fun sh _ ↦ Nat.mul_le_mul_left _ (unknownAt_cons_le x sh m keys)
  omega

end Membership.Soundness

end
