-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Chain.Ood

/-!
# Counting the out-of-domain events

A coordinate is the last 24 bytes of the first 256 bits of a digest (`coordinateOf`): a set of `c` coordinates is at
most `c · 2^896` rate answers (`ncard_coord_le`). For a message `m`, off the chain's shapes (`ShapesBound S L nmax`):

* `ncard_oodBad_le`: `collBad` at most `|shapes| · 2 C(L, 2) · 2^896` answers (two readings, `C(L, 2)` pairs of
  candidates, one coordinate a pair, `LeanPcs.card_colliding_le`), `oodRootBad` at most `|H| · 2^768` (one root an
  input);
* `ncard_lateBad_le`: `lateBad` at most `lateCap`: `2L · 2^896` for each commitment a chain message of `H` names of
  which `m` is a coordinate (`LeanPcs.card_fitting_le`); and `lateCap` is paid by the potential `latePot`, `2L · 2^896`
  for each commitment named and each of its coordinates not yet answered (`lateCap_add_latePot_le`,
  `latePot_cons_le`), each new message raising it by at most `|rounds| · nmax · 2L · 2^896`.
-/

@[expose] public section

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

namespace Pi1.Sound.Chain

open Spec Spec.Field LeanPcs.Protocol LeanPcs Spec.LeanPcs Pi1.Sound.Rate Pi1.Rounds
open LeanPcs.Protocol.Compile LeanPcs.Protocol.EndToEnd

/-! ## Unions of rate answers -/

/-- A weaker predicate holds of at least as many rate answers. -/
theorem ncard_mono {p q : RateAns → Prop} (h : ∀ a, p a → q a) : {a | p a}.ncard ≤ {a | q a}.ncard :=
  Set.ncard_le_ncard h (Set.toFinite _)

/-- The count of `p ∨ q` is at most the counts of `p` and `q` summed. -/
theorem ncard_or_le (p q : RateAns → Prop) : {a | p a ∨ q a}.ncard ≤ {a | p a}.ncard + {a | q a}.ncard := by
  rw [Set.ofPred_or]
  exact Set.ncard_union_le _ _

/-- **A union over a list**, each part of its own count. -/
theorem ncard_exists_mem_le_sum {ι : Type} (B : ι → RateAns → Prop) (c : ι → ℕ) (hB : ∀ i, {a | B i a}.ncard ≤ c i) :
    ∀ l : List ι, {a | ∃ i ∈ l, B i a}.ncard ≤ (l.map c).sum
  | [] => by simp
  | x :: l => by
    have hsub : ∀ a, (∃ i ∈ x :: l, B i a) → B x a ∨ ∃ i ∈ l, B i a := fun a ⟨i, hi, hb⟩ ↦ by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Or.inl hb
      · exact Or.inr ⟨i, hi, hb⟩
    rw [List.map_cons, List.sum_cons]
    exact (ncard_mono hsub).trans ((ncard_or_le _ _).trans (add_le_add (hB x) (ncard_exists_mem_le_sum B c hB l)))

/-- **A union over a list.** -/
theorem ncard_exists_mem_le {ι : Type} (B : ι → RateAns → Prop) {b : ℕ} (hB : ∀ i, {a | B i a}.ncard ≤ b)
    (l : List ι) : {a | ∃ i ∈ l, B i a}.ncard ≤ l.length * b := by
  have h := ncard_exists_mem_le_sum B (fun _ ↦ b) hB l
  rwa [List.map_const', List.sum_replicate, smul_eq_mul] at h

/-- **The rate answers of one digest**: `2^768`. -/
theorem ncard_digest_eq_le (r : Digest320) : {a : RateAns | a.digest = r}.ncard ≤ 2 ^ 768 := by
  have hinj : Set.InjOn (fun a : RateAns ↦ a.2) {a | a.digest = r} := by
    intro a ha b hb hab
    have h1 : a.1 = b.1 := pcsKit.digest.symm.injective (by
      show RateAns.digest a = RateAns.digest b
      rw [show a.digest = r from ha, show b.digest = r from hb])
    exact Prod.ext h1 hab
  refine (Set.ncard_le_ncard_of_injOn _ (Set.mapsTo_univ _ _) hinj (Set.toFinite _)).trans (le_of_eq ?_)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_kRest320]

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- **A set of `c` coordinates is at most `c · 2^896` rate answers.** -/
theorem ncard_coord_le (G : E → Prop) [DecidablePred G] {c : ℕ} (hG : (Finset.univ.filter G).card ≤ c) :
    {a : RateAns | G (coordinateOf a.digest)}.ncard ≤ c * 2 ^ 896 := by
  have hinj : Set.InjOn (fun a : RateAns ↦ (a.digest, a.2)) {a | G (coordinateOf a.digest)} := by
    intro a _ b _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (pcsKit.digest.symm.injective h1) h2
  let F : Finset (Digest320 × Common.KRest320) :=
    (Finset.univ.filter fun d : Digest320 ↦ coordinateOf d ∈ Finset.univ.filter G) ×ˢ Finset.univ
  refine (Set.ncard_le_ncard_of_injOn (t := (F : Set (Digest320 × Common.KRest320))) _ (fun a ha ↦ ?_) hinj
    (Finset.finite_toSet F)).trans ?_
  · simpa [F] using ha
  rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_univ, card_kRest320]
  calc _ ≤ (Finset.univ.filter G).card * 2 ^ 128 * 2 ^ 768 :=
        Nat.mul_le_mul_right _ (card_coordinateOf_preimage_le _)
    _ ≤ c * 2 ^ 128 * 2 ^ 768 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hG)
    _ = c * 2 ^ 896 := by ring

/-! ## The coordinates' messages -/

/-- **A coordinate's message names its root and index.** -/
theorem oodMsg_inj {n n' : ℕ} {r r' : Digest320} {b b' : ℕ} (hn : n < 256) (hn' : n' < 256) (hb : b < 256)
    (hb' : b' < 256) (h : oodMsg n r b = oodMsg n' r' b') : n = n' ∧ r = r' ∧ b = b' :=
  oodInput_inj hn hn' hb hb' (List.append_cancel_right h)

/-- A coordinate with no answer is unknown in the point. -/
theorem ptOf_fresh {H : RateEvals} {n : ℕ} {r : Digest320} {b : ℕ} (hb : b < n)
    (hm : ansOf H (oodMsg n r b) = none) : (ptOf H n r)[b]? = some none :=
  partialPoint_getElem?_fresh hb (by
    change (ansOf H (oodMsg n r b)).map truncate256 = none
    rw [hm]
    rfl)

variable {St : Type} (S : ChainSpec St) {L nmax : ℕ} (hsb : ShapesBound S L nmax)

/-! ## `oodBad` -/

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
open Classical in
/-- **One shape's collisions.** -/
theorem ncard_collShape_le {sh : Spec.LeanPcs.Shape} (hv : sh.Valid) (hL : listMax0 sh ≤ L) (H : RateEvals)
    (m : Bytes) :
    {a : RateAns | ∃ r b, b < sh.n ∧ m = oodMsg sh.n r b ∧ ansOf H m = none ∧ ∃ W ∈ readings sh H r,
      ∃ q ∈ candsW sh W, ∃ q' ∈ candsW sh W, ¬ AgreeOn q q' (ptOf H sh.n r) ∧
        AgreeOn q q' ((ptOf H sh.n r).set b (some (coordinateOf a.digest)))}.ncard ≤ 2 * L.choose 2 * 2 ^ 896 := by
  by_cases hex : ∃ r b, b < sh.n ∧ m = oodMsg sh.n r b ∧ ansOf H m = none
  · obtain ⟨r0, b0, hb0, rfl, hm⟩ := hex
    have hn := n_lt_of_valid hv
    let G : E → Prop := fun c ↦ ∃ W ∈ readings sh H r0, ∃ q ∈ candsW sh W, ∃ q' ∈ candsW sh W,
      ¬ AgreeOn q q' (ptOf H sh.n r0) ∧ AgreeOn q q' ((ptOf H sh.n r0).set b0 (some c))
    refine (ncard_mono (q := fun a ↦ G (coordinateOf a.digest)) fun a ⟨r, b, hb, he, _, hrest⟩ ↦ by
      obtain ⟨-, rfl, rfl⟩ := oodMsg_inj hn hn (by omega) (by omega) he
      exact hrest).trans (ncard_coord_le G ?_)
    have hfresh := ptOf_fresh hb0 hm
    have hW : ∀ W, (Finset.univ.filter fun c ↦ ∃ q ∈ candsW sh W, ∃ q' ∈ candsW sh W,
        ¬ AgreeOn q q' (ptOf H sh.n r0) ∧ AgreeOn q q' ((ptOf H sh.n r0).set b0 (some c))).card ≤ L.choose 2 :=
      fun W ↦ by
        obtain ⟨hf, hc⟩ := candidates_facts hv W
        exact (card_colliding_le hf hfresh).trans (Nat.choose_le_choose 2 (hc.trans hL))
    have hW1 := hW (wordUnder (ansOf H) sh r0)
    have hW2 := hW (wordUnder (fun _ ↦ none) sh r0)
    refine (Finset.card_le_card (t := (Finset.univ.filter fun c ↦ ∃ q ∈ candsW sh (wordUnder (ansOf H) sh r0),
      ∃ q' ∈ candsW sh (wordUnder (ansOf H) sh r0), ¬ AgreeOn q q' (ptOf H sh.n r0) ∧
        AgreeOn q q' ((ptOf H sh.n r0).set b0 (some c))) ∪ (Finset.univ.filter fun c ↦
          ∃ q ∈ candsW sh (wordUnder (fun _ ↦ none) sh r0), ∃ q' ∈ candsW sh (wordUnder (fun _ ↦ none) sh r0),
            ¬ AgreeOn q q' (ptOf H sh.n r0) ∧ AgreeOn q q' ((ptOf H sh.n r0).set b0 (some c)))) fun c hc ↦ ?_).trans
      ((Finset.card_union_le _ _).trans (by rw [two_mul]; exact add_le_add hW1 hW2))
    obtain ⟨W, hW', hrest⟩ := (Finset.mem_filter.mp hc).2
    simp only [readings, List.mem_cons, List.not_mem_nil, or_false] at hW'
    rcases hW' with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest⟩)
  · refine (ncard_mono (q := fun _ ↦ False) fun a ⟨r, b, hb, he, hm, _⟩ ↦ hex ⟨r, b, hb, he, hm⟩).trans ?_
    simp

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
include hsb in
/-- **`oodBad`'s answers of a message.** -/
theorem ncard_oodBad_le (H : RateEvals) (m : Bytes) :
    {a | oodBad S H m a}.ncard ≤ S.shapes.length * (2 * L.choose 2 * 2 ^ 896) + H.length * 2 ^ 768 := by
  have h1 : {a | collBad S H m a}.ncard ≤ S.shapes.length * (2 * L.choose 2 * 2 ^ 896) := by
    let X : Spec.LeanPcs.Shape → RateAns → Prop := fun sh a ↦ sh ∈ S.shapes ∧ ∃ r b, b < sh.n ∧
      m = oodMsg sh.n r b ∧ ansOf H m = none ∧ ∃ W ∈ readings sh H r, ∃ q ∈ candsW sh W, ∃ q' ∈ candsW sh W,
        ¬ AgreeOn q q' (ptOf H sh.n r) ∧ AgreeOn q q' ((ptOf H sh.n r).set b (some (coordinateOf a.digest)))
    refine (ncard_mono (q := fun a ↦ ∃ sh ∈ S.shapes, X sh a)
      fun a ⟨hm, sh, hsh, r, b, hb, he, hrest⟩ ↦ ⟨sh, hsh, hsh, r, b, hb, he, hm, hrest⟩).trans
      (ncard_exists_mem_le X (fun sh ↦ ?_) S.shapes)
    by_cases h : sh ∈ S.shapes
    · obtain ⟨hv, hL, -⟩ := hsb.2 sh h
      exact (ncard_mono fun a ha ↦ ha.2).trans (ncard_collShape_le hv hL H m)
    · refine (ncard_mono (q := fun _ ↦ False) fun a ha ↦ h ha.1).trans ?_
      simp
  have h2 : {a | oodRootBad H m a}.ncard ≤ H.length * 2 ^ 768 := by
    have hx : ∀ x : Bytes, {a : RateAns | ∃ n b, n < 256 ∧ b < 256 ∧ x = oodMsg n a.digest b}.ncard ≤ 2 ^ 768 :=
      fun x ↦ by
        by_cases hex : ∃ n r b, n < 256 ∧ b < 256 ∧ x = oodMsg n r b
        · obtain ⟨n0, r0, b0, hn0, hb0, rfl⟩ := hex
          refine (ncard_mono fun a ⟨n, b, hn, hb, he⟩ ↦ ?_).trans (ncard_digest_eq_le r0)
          exact (oodMsg_inj hn0 hn hb0 hb he).2.1.symm
        · refine (ncard_mono (q := fun _ ↦ False) fun a ⟨n, b, hn, hb, he⟩ ↦ hex ⟨n, _, b, hn, hb, he⟩).trans ?_
          simp
    have := ncard_exists_mem_le _ hx (H.map Prod.fst)
    rwa [List.length_map] at this
  exact (ncard_or_le _ _).trans (add_le_add h1 h2)


/-! ## `lateBad` -/

/-- **The commitment a chain message `x` names at round `k`**, if any. -/
noncomputable def named (x : Bytes) (k : ℕ) : Option (Spec.LeanPcs.Shape × Spec.LeanPcs.Commitment) :=
  if x.getLast? = some shakeTag then S.commit k (x.dropLast.drop Spec.Pi1.stateBytes) else none

theorem named_eq_some {x : Bytes} {k : ℕ} {sh : Spec.LeanPcs.Shape} {cm : Spec.LeanPcs.Commitment} :
    named S x k = some (sh, cm) ↔ Names S x k sh cm := by
  unfold named Names
  split_ifs with h <;> simp [h]

open Classical in
/-- **A message's cost against a named commitment**: one if it is one of the commitment's coordinates. -/
noncomputable def pairCost (x : Bytes) (k : ℕ) (m : Bytes) : ℕ :=
  match named S x k with
  | none => 0
  | some (sh, cm) => if ∃ b < sh.n, m = oodMsg sh.n cm.root b then 1 else 0

/-- **A named commitment's coordinates not answered** among the messages `keys`. -/
noncomputable def unknownAt (x : Bytes) (k : ℕ) (keys : List Bytes) : ℕ :=
  match named S x k with
  | none => 0
  | some (sh, cm) => (List.range sh.n).countP fun b ↦ oodMsg sh.n cm.root b ∉ keys

/-- **`lateBad`'s count of a message**: `Lw` for each commitment a chain message of `H` names of which the message is
a coordinate. -/
noncomputable def lateCap (Lw : ℕ) (H : RateEvals) (m : Bytes) : ℕ :=
  ((H.map Prod.fst).map fun x ↦ ((List.range S.rounds.length).map fun k ↦ Lw * pairCost S x k m).sum).sum

/-- `Lw` for each commitment a message of `xs` names and each of its coordinates not in `keys`. -/
noncomputable def potSum (Lw : ℕ) (xs keys : List Bytes) : ℕ :=
  (xs.map fun x ↦ ((List.range S.rounds.length).map fun k ↦ Lw * unknownAt S x k keys).sum).sum

/-- **The potential**: `Lw` for each commitment a message of `keys` names and each of its coordinates not in `keys`. -/
noncomputable def latePot (Lw : ℕ) (keys : List Bytes) : ℕ := potSum S Lw keys keys

theorem latePot_cons (Lw : ℕ) (m : Bytes) (keys : List Bytes) :
    latePot S Lw (m :: keys) =
      ((List.range S.rounds.length).map fun k ↦ Lw * unknownAt S m k (m :: keys)).sum +
        potSum S Lw keys (m :: keys) := by
  simp only [latePot, potSum, List.map_cons, List.sum_cons]

include hsb in
/-- A named commitment's shape is one of the chain's. -/
theorem named_shape {x : Bytes} {k : ℕ} (hk : k < S.rounds.length) {sh : Spec.LeanPcs.Shape}
    {cm : Spec.LeanPcs.Commitment} (h : named S x k = some (sh, cm)) : sh.Valid ∧ listMax0 sh ≤ L ∧ sh.n ≤ nmax :=
  hsb.2 sh (hsb.1 k hk _ sh cm ((named_eq_some S).1 h).2)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
open Classical in
include hsb in
/-- **`lateBad` against one named commitment**: at most `2L · 2^896` answers if the message is one of its
coordinates, none otherwise. -/
theorem ncard_latePair_le (H : RateEvals) (m x : Bytes) {k : ℕ} (hk : k < S.rounds.length) :
    {a : RateAns | ∃ sh cm, named S x k = some (sh, cm) ∧ ∃ b < sh.n, m = oodMsg sh.n cm.root b ∧ ansOf H m = none ∧
      ∃ W ∈ readings sh H cm.root, ∃ q ∈ candsW sh W, ¬ FitsOn q (ptOf H sh.n cm.root) cm.oodValue ∧
        FitsOn q ((ptOf H sh.n cm.root).set b (some (coordinateOf a.digest))) cm.oodValue}.ncard ≤
      2 * L * 2 ^ 896 * pairCost S x k m := by
  rcases hn : named S x k with _ | ⟨sh, cm⟩
  · refine (ncard_mono (q := fun _ ↦ False) fun a ⟨sh, cm, h, _⟩ ↦ by cases h).trans ?_
    simp
  · obtain ⟨hv, hL, -⟩ := named_shape S hsb hk hn
    have hsome : ∀ {sh' cm'}, (some (sh, cm) : Option (Spec.LeanPcs.Shape × Spec.LeanPcs.Commitment)) =
        some (sh', cm') → sh' = sh ∧ cm' = cm := fun h ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, rfl⟩
    unfold pairCost
    rw [hn]
    dsimp only
    by_cases hex : (∃ b < sh.n, m = oodMsg sh.n cm.root b) ∧ ansOf H m = none
    · obtain ⟨⟨b0, hb0, rfl⟩, hm⟩ := hex
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨b0, hb0, rfl⟩), mul_one]
      have hnl := n_lt_of_valid hv
      let G : E → Prop := fun c ↦ ∃ W ∈ readings sh H cm.root, ∃ q ∈ candsW sh W,
        ¬ FitsOn q (ptOf H sh.n cm.root) cm.oodValue ∧
          FitsOn q ((ptOf H sh.n cm.root).set b0 (some c)) cm.oodValue
      refine (ncard_mono (q := fun a ↦ G (coordinateOf a.digest)) fun a ⟨sh', cm', h, b, hb, he, _, hrest⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := hsome h
        obtain ⟨-, -, rfl⟩ := oodMsg_inj hnl hnl (by omega) (by omega) he
        exact hrest).trans (ncard_coord_le G (c := 2 * L) ?_)
      have hfresh := ptOf_fresh hb0 hm
      have hW : ∀ W, (Finset.univ.filter fun c ↦ ∃ q ∈ candsW sh W, ¬ FitsOn q (ptOf H sh.n cm.root) cm.oodValue ∧
          FitsOn q ((ptOf H sh.n cm.root).set b0 (some c)) cm.oodValue).card ≤ L := fun W ↦ by
        obtain ⟨hf, hc⟩ := candidates_facts hv W
        exact (card_fitting_le hf hfresh cm.oodValue).trans (hc.trans hL)
      have hW1 := hW (wordUnder (ansOf H) sh cm.root)
      have hW2 := hW (wordUnder (fun _ ↦ none) sh cm.root)
      refine (Finset.card_le_card (t := (Finset.univ.filter fun c ↦ ∃ q ∈ candsW sh (wordUnder (ansOf H) sh cm.root),
        ¬ FitsOn q (ptOf H sh.n cm.root) cm.oodValue ∧
          FitsOn q ((ptOf H sh.n cm.root).set b0 (some c)) cm.oodValue) ∪ (Finset.univ.filter fun c ↦
            ∃ q ∈ candsW sh (wordUnder (fun _ ↦ none) sh cm.root), ¬ FitsOn q (ptOf H sh.n cm.root) cm.oodValue ∧
              FitsOn q ((ptOf H sh.n cm.root).set b0 (some c)) cm.oodValue)) fun c hc ↦ ?_).trans
        ((Finset.card_union_le _ _).trans (by rw [two_mul]; exact add_le_add hW1 hW2))
      obtain ⟨W, hW', hrest⟩ := (Finset.mem_filter.mp hc).2
      simp only [readings, List.mem_cons, List.not_mem_nil, or_false] at hW'
      rcases hW' with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest⟩)
    · refine (ncard_mono (q := fun _ ↦ False) fun a ⟨sh', cm', h, b, hb, he, hm, _⟩ ↦ ?_).trans (by simp)
      obtain ⟨rfl, rfl⟩ := hsome h
      exact hex ⟨⟨b, hb, he⟩, hm⟩

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
include hsb in
/-- **`lateBad`'s answers of a message**, at most `lateCap`. -/
theorem ncard_lateBad_le (H : RateEvals) (m : Bytes) :
    {a | lateBad S H m a}.ncard ≤ lateCap S (2 * L * 2 ^ 896) H m := by
  refine (ncard_mono (q := fun a ↦ ∃ x ∈ H.map Prod.fst, ∃ k ∈ List.range S.rounds.length,
      k < S.rounds.length ∧ ∃ sh cm, named S x k = some (sh, cm) ∧ ∃ b < sh.n, m = oodMsg sh.n cm.root b ∧
        ansOf H m = none ∧
        ∃ W ∈ readings sh H cm.root, ∃ q ∈ candsW sh W, ¬ FitsOn q (ptOf H sh.n cm.root) cm.oodValue ∧
          FitsOn q ((ptOf H sh.n cm.root).set b (some (coordinateOf a.digest))) cm.oodValue)
    fun a ⟨hm, x, hx, k, hk, sh, cm, hN, b, hb, he, hrest⟩ ↦
      ⟨x, hx, k, List.mem_range.mpr hk, hk, sh, cm, (named_eq_some S).2 hN, b, hb, he, hm, hrest⟩).trans ?_
  refine (ncard_exists_mem_le_sum _
    (fun x ↦ ((List.range S.rounds.length).map fun k ↦ 2 * L * 2 ^ 896 * pairCost S x k m).sum)
    (fun x ↦ ncard_exists_mem_le_sum _ (fun k ↦ 2 * L * 2 ^ 896 * pairCost S x k m)
      (fun k ↦ ?_) _) _).trans le_rfl
  by_cases hk : k < S.rounds.length
  · exact (ncard_mono fun a ha ↦ ha.2).trans (ncard_latePair_le S hsb H m x hk)
  · refine (ncard_mono (q := fun _ ↦ False) fun a ha ↦ hk ha.1).trans ?_
    simp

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
theorem unknownAt_cons_le (x : Bytes) (k : ℕ) (m : Bytes) (keys : List Bytes) :
    unknownAt S x k (m :: keys) ≤ unknownAt S x k keys := by
  unfold unknownAt
  rcases named S x k with _ | ⟨sh, cm⟩
  · exact le_rfl
  · exact List.countP_mono_left fun b _ h ↦ by simp_all

/-- **A fresh message pays its cost against a commitment out of that commitment's unanswered coordinates.** -/
theorem pairCost_add_le {x : Bytes} {k : ℕ} {m : Bytes} {keys : List Bytes} (hm : m ∉ keys) :
    pairCost S x k m + unknownAt S x k (m :: keys) ≤ unknownAt S x k keys := by
  unfold pairCost unknownAt
  rcases named S x k with _ | ⟨sh, cm⟩
  · exact le_rfl
  · dsimp only
    split_ifs with hex
    · obtain ⟨b0, hb0, rfl⟩ := hex
      rw [add_comm]
      exact countP_add_one_le (fun b _ h ↦ by simp_all) (List.mem_range.mpr hb0) (by simpa using hm) (by simp)
    · rw [zero_add]
      exact List.countP_mono_left fun b _ h ↦ by simp_all

include hsb in
/-- The unanswered coordinates of a named commitment are at most `nmax`. -/
theorem unknownAt_le (x : Bytes) {k : ℕ} (hk : k < S.rounds.length) (keys : List Bytes) :
    unknownAt S x k keys ≤ nmax := by
  unfold unknownAt
  rcases hn : named S x k with _ | ⟨sh, cm⟩
  · exact Nat.zero_le _
  · exact (List.countP_le_length).trans ((List.length_range).le.trans (named_shape S hsb hk hn).2.2)

include hsb in
/-- A new message's own commitments raise the potential by at most `|rounds| · Lw · nmax`. -/
theorem own_le (Lw : ℕ) (m : Bytes) (keys : List Bytes) :
    ((List.range S.rounds.length).map fun k ↦ Lw * unknownAt S m k keys).sum ≤ S.rounds.length * (Lw * nmax) := by
  refine (List.sum_le_length_nsmul _ _ fun y hy ↦ ?_).trans (by rw [List.length_map, List.length_range, smul_eq_mul])
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
  exact Nat.mul_le_mul_left _ (unknownAt_le S hsb m (List.mem_range.mp hk) keys)

include hsb in
/-- **A fresh message's `lateCap` is paid by the potential**, up to `|rounds| · Lw · nmax`. -/
theorem lateCap_add_latePot_le (Lw : ℕ) (H : RateEvals) {m : Bytes} (hm : m ∉ H.map Prod.fst) :
    lateCap S Lw H m + latePot S Lw (m :: H.map Prod.fst) ≤
      latePot S Lw (H.map Prod.fst) + S.rounds.length * (Lw * nmax) := by
  rw [latePot_cons]
  have hown := own_le S hsb Lw m (m :: H.map Prod.fst)
  have hrest : lateCap S Lw H m + potSum S Lw (H.map Prod.fst) (m :: H.map Prod.fst) ≤
      latePot S Lw (H.map Prod.fst) := by
    unfold lateCap latePot potSum
    rw [← List.sum_map_add]
    refine List.sum_le_sum fun x _ ↦ ?_
    rw [← List.sum_map_add]
    refine List.sum_le_sum fun k _ ↦ ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (pairCost_add_le S hm)
  omega

include hsb in
/-- **Any message raises the potential by at most `|rounds| · Lw · nmax`.** -/
theorem latePot_cons_le (Lw : ℕ) (m : Bytes) (keys : List Bytes) :
    latePot S Lw (m :: keys) ≤ latePot S Lw keys + S.rounds.length * (Lw * nmax) := by
  rw [latePot_cons]
  have hown := own_le S hsb Lw m (m :: keys)
  have hrest : potSum S Lw keys (m :: keys) ≤ latePot S Lw keys :=
    List.sum_le_sum fun x _ ↦ List.sum_le_sum fun k _ ↦ Nat.mul_le_mul_left _ (unknownAt_cons_le S x k m keys)
  omega

end Pi1.Sound.Chain

end
