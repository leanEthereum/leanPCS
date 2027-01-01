module

public import Pi1.Proof.Honest
public import Pi1.Proof.WitnessValues

/-!
# The honest `C2` makes the identities zero

A column written in basis `B` (`basisWords`) is the polynomial of degree below `2^v` that takes its values at
`ω_0 … ω_(2^v − 1)` (`polyAt_basisWords`), and a column written on the coset (`cosetWords`) the one that takes its
values at `ω_(2^v) … ω_(2^(v+1) − 1)` (`polyAt_cosetWords`). The words of `C2` are writes to columns that are apart
(`c2Words_eq`, `writes_spec`), so the honest stacks hold the words of each column (`honestStacks_words`). So
`b_X (α + σ_X) + V_X + w_v q_X` is a polynomial of degree below `2^(v+1)` that is zero on `V_v`, where
`b_X = V_X / (α + σ_X)` and `w_v = 0`, and on `β_v + V_v`, where `q_X = b_X (α + σ_X) + V_X` and `w_v = 1`. It is zero
(`blockIdentity_honest`). The same holds for the shuffle (`shuffleIdentity_honest`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Pi1.Statement Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The columns of `C2`, `b` and `q` of each block and of the shuffle, and `Q_W`. -/
def c2Columns (L : Layout) : List Column :=
  L.blocks.flatMap (fun X ↦ X.b ++ X.q) ++ L.records.b ++ L.records.q ++ L.quotient

/-- **The columns of `C2` as `Setup.new` places them.** They are in `C2`, they share no word, a block's and the
shuffle's have the block's variables, each element has at most three limbs, and the columns that `I_X`, `I_T` read
besides are not in `C2` and have the block's variables. -/
structure C2Layout (L : Layout) : Prop where
  stack : ∀ c ∈ c2Columns L, c.stack = c2
  apart : (c2Columns L).Pairwise ColumnsApart
  vars : (∀ X ∈ L.blocks, (∀ c ∈ X.b ++ X.q ++ X.value, c.vars = X.vars) ∧ X.sigma.vars = X.vars ∧ X.vars < 36) ∧
    (∀ c ∈ L.records.b ++ L.records.q, c.vars = L.records.vars) ∧ L.records.ord.vars = L.records.vars ∧
    (∀ c ∈ L.records.lev :: L.records.fields.flatten, c.vars = L.records.vars + 1) ∧ L.records.vars < 36 ∧
    ∀ c ∈ L.quotient, c.vars = L.gateVars
  limbs : (∀ X ∈ L.blocks, X.b.length = 3 ∧ X.q.length = 3 ∧ X.value.length ≤ 3) ∧ L.records.b.length = 3 ∧
    L.records.q.length = 3 ∧ L.quotient.length = 3 ∧ ∀ f ∈ L.records.fields, f.length ≤ 3
  fixed : ∀ c ∈ L.records.ord :: L.records.lev :: L.records.fields.flatten ++
    L.blocks.flatMap (fun X ↦ X.sigma :: X.value), c.stack ≠ c2

variable (s : Setup) (S : ℕ → ℕ → E) (α ζ γ : E)

/-- The stacks with the honest `C2` after `α, ζ, γ`. -/
def honestStacks : ℕ → ℕ → E := fun g ↦ if g = c2 then fun x ↦ ofK (c2Words s S α ζ γ x) else S g

/-! ## Columns at the tags -/

/-- `polyAt` reads only the column's words. -/
theorem polyAt_congr {T T' : ℕ → ℕ → E} {col : Column}
    (h : ∀ k < 2 ^ col.vars, T col.stack (col.offset + k) = T' col.stack (col.offset + k)) :
    polyAt T col = polyAt T' col := by
  funext z
  simp only [polyAt, columnAt, rowValue, List.length_map, List.length_range]
  exact sum_congr rfl fun k hk ↦ by rw [h k (mem_range.mp hk)]

/-- Limbs read only their columns. -/
theorem limbsAt_congr {T T' : ℕ → ℕ → E} {limbs : Limbs} (h : ∀ cj ∈ limbs.zipIdx, polyAt T cj.1 = polyAt T' cj.1) :
    limbsAt T limbs = limbsAt T' limbs :=
  funext fun _ ↦ congrArg List.sum (List.map_congr_left fun ⟨c, j⟩ hcj ↦ by simp only [h (c, j) hcj])

/-- The basis-`B` coefficients of values on `o + V_r` give them back at `o + ω_x`, as `gv_bCoefficients` at `0`. -/
theorem gv_subsetSums {r : ℕ} (hr : r ≤ 36) (o : K) (v : Array K) (hv : v.size = 2 ^ r) {x : ℕ} (hx : x < 2 ^ r) :
    Pi1.Stack.gv r (fun l b ↦ if b then Spec.Membership.sMap^[l] (o + Spec.Membership.point x)
      else 1 + Spec.Membership.sMap^[l] (o + Spec.Membership.point x))
      (fun k ↦ (Spec.Pi1.subsetSums r (Spec.Membership.coefficients r o v)).getD k 0) = v.getD x 0 := by
  have hr36 : r ≤ Spec.Membership.basisSize := hr
  set d := Spec.Membership.coefficients r o v with hd_def
  have hd : d.size = 2 ^ r := by rw [hd_def, Base.Ntt.coefficients_size, hv]
  set y : ℕ → K := fun l ↦ Spec.Membership.sMap^[l] (o + Spec.Membership.point x) with hy
  rw [Pi1.Stack.subsetSums_eq, Pi1.Stack.stages_gv r d hd r le_rfl, Pi1.Stack.gv]
  have h2 : ∀ k ∈ range (2 ^ r), d.getD k 0 * ∏ l ∈ range r,
      Pi1.Stack.conv r (fun l b ↦ if b then y l else 1 + y l) l (k.testBit l) =
        Base.Ntt.X r k (o + Spec.Membership.point x) * d.getD k 0 := fun k _ ↦ by
    rw [mul_comm, Base.Ntt.X]
    congr 1
    refine prod_congr rfl fun l hl ↦ ?_
    have hl' : l < r := mem_range.mp hl
    cases k.testBit l
    · simp only [Pi1.Stack.conv, hl', ↓reduceIte, Bool.false_eq_true]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · simp only [Pi1.Stack.conv, hl', ↓reduceIte, hy]
  rw [sum_congr rfl h2, ← Base.Ntt.values_getD_K (Base.Ntt.cantorUpTo hr36) hr36 o d hd hx, hd_def,
    Base.Ntt.values_coefficients_K r o v hv]

/-- A column of the basis-`B` coefficients of values on `o + V_v` takes value `i` at `o + ω_i`. -/
theorem polyAt_subsetSums (T : ℕ → ℕ → E) (col : Column) (o : K) (values : ℕ → K)
    (hT : ∀ k < 2 ^ col.vars, T col.stack (col.offset + k) = ofK ((Spec.Pi1.subsetSums col.vars
      (Spec.Membership.coefficients col.vars o (Array.ofFn fun i : Fin (2 ^ col.vars) ↦ values i))).getD k 0))
    (hv : col.vars ≤ 36) {i : ℕ} (hi : i < 2 ^ col.vars) :
    polyAt T col (ofK (o + Spec.Membership.point i)) = ofK (values i) := by
  set words := Spec.Pi1.subsetSums col.vars
    (Spec.Membership.coefficients col.vars o (Array.ofFn fun i : Fin (2 ^ col.vars) ↦ values i))
  rw [polyAt_congr (T' := fun _ x ↦ ofK (words.getD (x - col.offset) 0)) fun k hk ↦ by
    rw [hT k hk, Nat.add_sub_cancel_left], polyAt_ofK (fun _ x ↦ words.getD (x - col.offset) 0)]
  simp only [columnK, Nat.add_sub_cancel_left]
  rw [gv_subsetSums hv o _ (Array.size_ofFn) hi, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hi]

theorem toList_getD (a : Array K) (k : ℕ) : a.toList.getD k 0 = a.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

/-- **A column in basis `B`** takes its values at the tags of `V_v`. -/
theorem polyAt_basisWords (T : ℕ → ℕ → E) (col : Column) (values : ℕ → K)
    (hT : ∀ i < 2 ^ col.vars, T col.stack (col.offset + i) = ofK ((basisWords col.vars values).getD i 0))
    (hv : col.vars < 36) {i : ℕ} (hi : i < 2 ^ col.vars) : polyAt T col (ofK (tag i)) = ofK (values i) := by
  rw [tag_eq_point, ← zero_add (Spec.Membership.point i)]
  exact polyAt_subsetSums T col 0 values (fun k hk ↦ by rw [hT k hk, basisWords, toList_getD]; rfl) hv.le hi

/-- **A column in basis `B` of values on the coset** takes them at the tags of `β_v + V_v`. -/
theorem polyAt_cosetWords (T : ℕ → ℕ → E) (col : Column) (values : ℕ → K)
    (hT : ∀ i < 2 ^ col.vars, T col.stack (col.offset + i) = ofK ((cosetWords col.vars values).getD i 0))
    (hv : col.vars < 36) {i : ℕ} (hi : i < 2 ^ col.vars) :
    polyAt T col (ofK (tag (2 ^ col.vars + i))) = ofK (values i) := by
  rw [ofK_tag_add (dvd_refl _) hi, tag_eq_point i, ← LeanVM.Parameters.ofK_add]
  exact polyAt_subsetSums T col _ values (fun k hk ↦ by rw [hT k hk, cosetWords, toList_getD]) hv.le hi

/-- Limbs that read the limbs of `x` give `x`. -/
theorem limbsAt_limbOf {T : ℕ → ℕ → E} {limbs : Limbs} (h3 : limbs.length = 3) {z x : E}
    (h : ∀ cj ∈ limbs.zipIdx, polyAt T cj.1 z = ofK (limbOf x cj.2)) : limbsAt T limbs z = x := by
  match limbs, h3 with
  | [a, b, c], _ =>
    have ha := h (a, 0) (by simp)
    have hb := h (b, 1) (by simp)
    have hc := h (c, 2) (by simp)
    simp only [limbsAt, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, zero_add, Nat.reduceAdd] at ha hb hc ⊢
    rw [ha, hb, hc, show yPowers.getD 0 0 = 1 from rfl, show yPowers.getD 1 0 = LeanVM.Parameters.y from rfl,
         yPowers_two]
    show _ = E.ofLimbs x.c0 x.c1 x.c2
    rw [LeanVM.Parameters.ofLimbs_eq]
    simp only [limbOf, List.getD_cons_zero, List.getD_cons_succ]
    ring

/-- A polynomial of degree below `2^v` that is zero on `V_v` is zero. -/
theorem eq_zero_of_polyLt {v : ℕ} (hv : v ≤ 36) {g : E → E} (hg : PolyLt (2 ^ v) g)
    (h : ∀ i < 2 ^ v, g (ofK (tag i)) = 0) (z : E) : g z = 0 := by
  obtain ⟨f, hf, hfg⟩ := hg
  have hf0 : f = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' f _ (fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [hfg, h i (mem_range.mp hi)]) (by rwa [card_image_tag hv])
  rw [← hfg, hf0, Polynomial.eval_zero]

/-- `w_v(ω_(2^v + i)) = 1`. -/
theorem digitAt_tag_high {v i : ℕ} (hv : v < 36) (hi : i < 2 ^ v) : digitAt (ofK (tag (2 ^ v + i))) v = 1 := by
  have hlt : 2 ^ v + i < 2 ^ 36 := by
    have := Nat.pow_le_pow_right two_pos (show v + 1 ≤ 36 by omega); rw [pow_succ] at this; omega
  rw [digitAt_tag hlt, Nat.shiftRight_eq_div_pow, Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt hi,
    ofK_tag_one]

/-! ## The words of `C2` -/

/-- The columns and words that `putLimbs` writes. -/
def limbWrites (limbs : Limbs) (words : (ℕ → K) → List K) (values : ℕ → E) : List (Column × List K) :=
  limbs.zipIdx.map fun cj ↦ (cj.1, words fun i ↦ limbOf (values i) cj.2)

/-- `W` with the words of each write in turn. -/
def putAll (writes : List (Column × List K)) (W : ℕ → K) : ℕ → K := writes.foldl (fun W w ↦ put w.1 w.2 W) W

theorem putLimbs_eq (limbs : Limbs) (words : (ℕ → K) → List K) (values : ℕ → E) (W : ℕ → K) :
    putLimbs limbs words values W = putAll (limbWrites limbs words values) W := by
  rw [putAll, limbWrites, List.foldl_map]; rfl

theorem foldl_putAll {α : Type} (f : α → List (Column × List K)) (l : List α) (W : ℕ → K) :
    l.foldl (fun W a ↦ putAll (f a) W) W = putAll (l.flatMap f) W := by
  rw [putAll, List.foldl_flatMap]; rfl

theorem putAll_append (l₁ l₂ : List (Column × List K)) (W : ℕ → K) :
    putAll (l₁ ++ l₂) W = putAll l₂ (putAll l₁ W) := List.foldl_append

/-- Writes that miss `x` keep it. -/
theorem putAll_apart {writes : List (Column × List K)} {x : ℕ}
    (h : ∀ w ∈ writes, x < w.1.offset ∨ w.1.offset + w.2.length ≤ x) (W : ℕ → K) : putAll writes W x = W x := by
  induction writes generalizing W with
  | nil => rfl
  | cons w rest ih =>
    rw [putAll, List.foldl_cons, ← putAll, ih (fun w' hw' ↦ h w' (List.mem_cons_of_mem _ hw')), put,
      ite_eq_right (by have := h w List.mem_cons_self; omega)]

/-- **Writes to columns apart** leave each column with its words. -/
theorem putAll_getD {writes : List (Column × List K)} (hp : (writes.map Prod.fst).Pairwise ColumnsApart)
    (hw : ∀ w ∈ writes, w.1.stack = c2 ∧ w.2.length = 2 ^ w.1.vars) {c : Column} {ws : List K}
    (hmem : (c, ws) ∈ writes) (W : ℕ → K) {k : ℕ} (hk : k < 2 ^ c.vars) :
    putAll writes W (c.offset + k) = ws.getD k 0 := by
  induction writes generalizing W with
  | nil => simp at hmem
  | cons w rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hp
    rw [putAll, List.foldl_cons, ← putAll]
    by_cases hr : (c, ws) ∈ rest
    · exact ih hp.2 (fun w' h ↦ hw w' (List.mem_cons_of_mem _ h)) hr _
    obtain rfl : w = (c, ws) := ((List.mem_cons.mp hmem).resolve_right hr).symm
    have hc := hw _ List.mem_cons_self
    dsimp only at hc ⊢
    rw [putAll_apart fun w' hw' ↦ ?_, put, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    have ha := hp.1 w'.1 (List.mem_map_of_mem hw')
    have hw' := hw w' (List.mem_cons_of_mem _ hw')
    rcases ha with ha | ha
    · dsimp only at ha; omega
    · dsimp only at ha; omega

theorem length_basisWords (v : ℕ) (values : ℕ → K) : (basisWords v values).length = 2 ^ v := by
  rw [basisWords, Array.length_toList, Pi1.Stack.bCoefficients_size, Array.size_ofFn]

theorem length_cosetWords (v : ℕ) (values : ℕ → K) : (cosetWords v values).length = 2 ^ v := by
  rw [cosetWords, Array.length_toList, Pi1.Stack.subsetSums_eq, Pi1.Stack.foldl_ssStage_size,
    Base.Ntt.coefficients_size, Array.size_ofFn]

theorem length_limbWrites {limbs : Limbs} {words : (ℕ → K) → List K} {v : ℕ} (hw : ∀ f, (words f).length = 2 ^ v)
    (hv : ∀ c ∈ limbs, c.vars = v) (values : ℕ → E) :
    ∀ w ∈ limbWrites limbs words values, w.2.length = 2 ^ w.1.vars := fun _ h ↦ by
  obtain ⟨cj, hcj, rfl⟩ := List.mem_map.mp h
  rw [hw, hv _ (List.fst_mem_of_mem_zipIdx hcj)]

theorem map_fst_limbWrites (limbs : Limbs) (words : (ℕ → K) → List K) (values : ℕ → E) :
    (limbWrites limbs words values).map Prod.fst = limbs := by
  rw [limbWrites, List.map_map]; exact List.zipIdx_map_fst 0 limbs

/-- The writes of `b` of each block and of the shuffle. -/
def bWrites : List (Column × List K) :=
  s.layout.blocks.flatMap (fun X ↦ limbWrites X.b (basisWords X.vars) (bValue S α X)) ++
    limbWrites s.layout.records.b (basisWords s.layout.records.vars) (bShuffle s S α ζ)

/-- The stacks with `b` of each block and of the shuffle in `C2`, as `qValue` and `qShuffle` read them. -/
def bStacks : ℕ → ℕ → E := fun g ↦ if g = c2 then fun x ↦ ofK (putAll (bWrites s S α ζ) (fun _ ↦ 0) x) else S g

/-- The writes of `q` of each block and of the shuffle, then of `Q_W`. -/
def qWrites : List (Column × List K) :=
  s.layout.blocks.flatMap (fun X ↦ limbWrites X.q (cosetWords X.vars) (qValue S α (bStacks s S α ζ) X)) ++
    limbWrites s.layout.records.q (cosetWords s.layout.records.vars) (qShuffle s S α ζ (bStacks s S α ζ)) ++
    limbWrites s.layout.quotient (cosetWords s.layout.gateVars)
      (fun i ↦ gateIdentity S s.layout ⟨α, ζ, γ, ofK (tag (2 ^ s.layout.gateVars + i)), 0⟩)

/-- `C2` is the writes of `b`, then of `q` and `Q_W`. -/
theorem c2Words_eq : c2Words s S α ζ γ = putAll (bWrites s S α ζ ++ qWrites s S α ζ γ) fun _ ↦ 0 := by
  simp only [c2Words, bWrites, qWrites, putLimbs_eq, foldl_putAll]
  unfold bStacks
  simp only [bWrites, putAll_append]

/-- The columns of the writes are the columns of `C2` in another order. -/
theorem perm_c2Columns :
    ((bWrites s S α ζ ++ qWrites s S α ζ γ).map Prod.fst).Perm (c2Columns s.layout) := by
  simp only [bWrites, qWrites, c2Columns, List.map_append, List.map_flatMap, map_fst_limbWrites]
  have h := List.flatMap_append_perm s.layout.blocks (fun X : Block ↦ X.b) fun X : Block ↦ X.q
  refine List.Perm.trans ?_ (((h.append_right _).append_right _).append_right _)
  exact List.perm_iff_count.2 fun a ↦ by simp only [List.count_append]; omega

variable {s S α ζ γ}

/-- The writes go to columns of `C2` that are apart, each with the word count of its column. -/
theorem writes_spec (hL : C2Layout s.layout) :
    ((bWrites s S α ζ ++ qWrites s S α ζ γ).map Prod.fst).Pairwise ColumnsApart ∧
      ∀ w ∈ bWrites s S α ζ ++ qWrites s S α ζ γ, w.1.stack = c2 ∧ w.2.length = 2 ^ w.1.vars := by
  have hperm := perm_c2Columns s S α ζ γ
  refine ⟨hL.apart.perm hperm.symm fun {a b} h ↦ ?_, fun w hw ↦ ⟨hL.stack _ (hperm.mem_iff.mp
    (List.mem_map_of_mem hw)), ?_⟩⟩
  · exact h.symm
  obtain ⟨hX, hr, -, -, -, hq⟩ := hL.vars
  simp only [bWrites, qWrites, List.mem_append, List.mem_flatMap] at hw
  rcases hw with (⟨X, hXm, hw⟩ | hw) | (⟨X, hXm, hw⟩ | hw) | hw
  · exact length_limbWrites (length_basisWords _) (fun c hc ↦ (hX X hXm).1 c (by simp [hc])) _ _ hw
  · exact length_limbWrites (length_basisWords _) (fun c hc ↦ hr c (by simp [hc])) _ _ hw
  · exact length_limbWrites (length_cosetWords _) (fun c hc ↦ (hX X hXm).1 c (by simp [hc])) _ _ hw
  · exact length_limbWrites (length_cosetWords _) (fun c hc ↦ hr c (by simp [hc])) _ _ hw
  · exact length_limbWrites (length_cosetWords _) hq _ _ hw

/-- The honest stacks hold each write's words. -/
theorem honestStacks_words (hL : C2Layout s.layout) {c : Column} {ws : List K}
    (h : (c, ws) ∈ bWrites s S α ζ ++ qWrites s S α ζ γ) {k : ℕ} (hk : k < 2 ^ c.vars) :
    honestStacks s S α ζ γ c.stack (c.offset + k) = ofK (ws.getD k 0) := by
  obtain ⟨hp, hw⟩ := writes_spec hL
  rw [(hw _ h).1]
  simp only [honestStacks, ↓reduceIte, c2Words_eq]
  rw [putAll_getD hp hw h _ hk]

/-- The stacks with `b` hold the words of each `b`. -/
theorem bStacks_words (hL : C2Layout s.layout) {c : Column} {ws : List K} (h : (c, ws) ∈ bWrites s S α ζ)
    {k : ℕ} (hk : k < 2 ^ c.vars) : bStacks s S α ζ c.stack (c.offset + k) = ofK (ws.getD k 0) := by
  obtain ⟨hp, hw⟩ := writes_spec (γ := 0) hL
  rw [(hw _ (List.mem_append_left _ h)).1]
  simp only [bStacks, ↓reduceIte]
  rw [putAll_getD (hp.sublist (by rw [List.map_append]; exact List.sublist_append_left _ _))
    (fun w hw' ↦ hw w (List.mem_append_left _ hw')) h _ hk]

/-- The honest stacks read `S` off `C2`. -/
theorem honestStacks_off {c : Column} (hc : c.stack ≠ c2) : honestStacks s S α ζ γ c.stack = S c.stack :=
  ite_eq_right hc

/-- A column off `C2` reads `S`. -/
theorem polyAt_honestStacks {c : Column} (hc : c.stack ≠ c2) : polyAt (honestStacks s S α ζ γ) c = polyAt S c :=
  polyAt_congr fun k _ ↦ by rw [honestStacks_off hc]

/-- Limbs in basis `B` take their values at the tags of `V_v`. -/
theorem limbsAt_basis (hL : C2Layout s.layout) {limbs : Limbs} (h3 : limbs.length = 3) {v : ℕ} (hv : v < 36)
    (hvars : ∀ c ∈ limbs, c.vars = v) {values : ℕ → E}
    (hmem : ∀ cj ∈ limbs.zipIdx, (cj.1, basisWords v fun i ↦ limbOf (values i) cj.2) ∈
      bWrites s S α ζ ++ qWrites s S α ζ γ) {i : ℕ} (hi : i < 2 ^ v) :
    limbsAt (honestStacks s S α ζ γ) limbs (ofK (tag i)) = values i :=
  limbsAt_limbOf h3 fun cj hcj ↦ by
    have hc := hvars _ (List.fst_mem_of_mem_zipIdx hcj)
    have hw := hmem cj hcj
    rw [← hc] at hw hi hv
    exact polyAt_basisWords _ cj.1 _ (fun k hk ↦ honestStacks_words hL hw hk) hv hi

/-- Limbs in basis `B` of values on the coset take them at the tags of `β_v + V_v`. -/
theorem limbsAt_coset (hL : C2Layout s.layout) {limbs : Limbs} (h3 : limbs.length = 3) {v : ℕ} (hv : v < 36)
    (hvars : ∀ c ∈ limbs, c.vars = v) {values : ℕ → E}
    (hmem : ∀ cj ∈ limbs.zipIdx, (cj.1, cosetWords v fun i ↦ limbOf (values i) cj.2) ∈
      bWrites s S α ζ ++ qWrites s S α ζ γ) {i : ℕ} (hi : i < 2 ^ v) :
    limbsAt (honestStacks s S α ζ γ) limbs (ofK (tag (2 ^ v + i))) = values i :=
  limbsAt_limbOf h3 fun cj hcj ↦ by
    have hc := hvars _ (List.fst_mem_of_mem_zipIdx hcj)
    have hw := hmem cj hcj
    rw [← hc] at hw hi hv ⊢
    exact polyAt_cosetWords _ cj.1 _ (fun k hk ↦ honestStacks_words hL hw hk) hv hi

/-- The stacks with `b` and the honest stacks agree on the columns of `b`. -/
theorem limbsAt_bStacks (hL : C2Layout s.layout) {limbs : Limbs} {words : (ℕ → K) → List K} {values : ℕ → E}
    (hmem : ∀ cj ∈ limbs.zipIdx, (cj.1, words fun i ↦ limbOf (values i) cj.2) ∈ bWrites s S α ζ) :
    limbsAt (bStacks s S α ζ) limbs = limbsAt (honestStacks s S α ζ γ) limbs :=
  limbsAt_congr fun cj hcj ↦ polyAt_congr fun k hk ↦ by
    rw [bStacks_words hL (hmem cj hcj) hk, honestStacks_words hL (List.mem_append_left _ (hmem cj hcj)) hk]

theorem mem_flatten_of_getD {l : List (List Column)} {k : ℕ} {c : Column} (h : c ∈ l.getD k []) : c ∈ l.flatten := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hk : l[k]? with
  | none => simp [hk] at h
  | some a => rw [hk, Option.getD_some] at h; exact List.mem_flatten.mpr ⟨a, List.mem_of_getElem? hk, h⟩

/-- The fields read only the record table's columns. -/
theorem fieldsAt_congr {T T' : ℕ → ℕ → E} (L : Layout) (d : Draws E) (p : List E)
    (h : ∀ c ∈ L.records.lev :: L.records.fields.flatten, T c.stack = T' c.stack) :
    fieldsAt T L d p = fieldsAt T' L d p := by
  have hcol (c : Column) (hc : c ∈ L.records.lev :: L.records.fields.flatten) : columnAt T c p = columnAt T' c p := by
    simp only [columnAt, h c hc]
  have hlimbs (k : ℕ) : (L.records.fields.getD k []).zipIdx.map (fun cj ↦ yPowers.getD cj.2 0 * columnAt T cj.1 p) =
      (L.records.fields.getD k []).zipIdx.map fun cj ↦ yPowers.getD cj.2 0 * columnAt T' cj.1 p :=
    List.map_congr_left fun cj hcj ↦ by
      rw [hcol cj.1 (List.mem_cons_of_mem _ (mem_flatten_of_getD (List.fst_mem_of_mem_zipIdx hcj)))]
  simp only [fieldsAt]
  rw [hcol _ List.mem_cons_self, hlimbs 0, hlimbs 1]

/-- **The honest `C2` makes each block's identity zero** at every `t`, if `α` is not a pole of the block. -/
theorem blockIdentity_honest (hL : C2Layout s.layout)
    (hpole : ∀ X ∈ s.layout.blocks, ∀ i < 2 ^ X.vars, α + polyAt S X.sigma (ofK (tag i)) ≠ 0) (t η : E) :
    ∀ X ∈ s.layout.blocks, blockIdentity (honestStacks s S α ζ γ) ⟨α, ζ, γ, t, η⟩ X = 0 := by
  intro X hX
  obtain ⟨hvars, hσv, hv⟩ := hL.vars.1 X hX
  obtain ⟨hb3, hq3, -⟩ := hL.limbs.1 X hX
  set Sh := honestStacks s S α ζ γ
  have hfix (c : Column) (hc : c ∈ X.sigma :: X.value) : polyAt Sh c = polyAt S c :=
    polyAt_honestStacks (hL.fixed c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨X, hX, hc⟩)))
  have hσ := hfix X.sigma List.mem_cons_self
  have hV : limbsAt Sh X.value = limbsAt S X.value :=
    limbsAt_congr fun cj hcj ↦ hfix cj.1 (List.mem_cons_of_mem _ (List.fst_mem_of_mem_zipIdx hcj))
  have hmemb : ∀ cj ∈ X.b.zipIdx, (cj.1, basisWords X.vars fun i ↦ limbOf (bValue S α X i) cj.2) ∈
      bWrites s S α ζ := fun cj hcj ↦ List.mem_append_left _ (List.mem_flatMap.mpr ⟨X, hX, List.mem_map_of_mem hcj⟩)
  have hb (i : ℕ) (hi : i < 2 ^ X.vars) : limbsAt Sh X.b (ofK (tag i)) = bValue S α X i :=
    limbsAt_basis hL hb3 hv (fun c hc ↦ hvars c (by simp [hc]))
      (fun cj hcj ↦ List.mem_append_left _ (hmemb cj hcj)) hi
  have hq (i : ℕ) (hi : i < 2 ^ X.vars) :
      limbsAt Sh X.q (ofK (tag (2 ^ X.vars + i))) = qValue S α (bStacks s S α ζ) X i :=
    limbsAt_coset hL hq3 hv (fun c hc ↦ hvars c (by simp [hc])) (fun cj hcj ↦ List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨X, hX, List.mem_map_of_mem hcj⟩)))) hi
  have hpow : 2 ^ (X.vars + 1) = 2 * 2 ^ X.vars := by rw [pow_succ, mul_comm]
  have hP : PolyLt (2 ^ (X.vars + 1)) fun t ↦ blockIdentity Sh ⟨α, ζ, γ, t, η⟩ X :=
    (((polyLt_limbsAt_of_le Sh fun c h ↦ (hvars c (by simp [h])).le).mul ((PolyLt.const (by positivity) α).add
      (polyLt_polyAt Sh hσv.le)) (by omega)).add
      ((polyLt_limbsAt_of_le Sh (limbs := X.value) fun c h ↦ (hvars c (by simp [h])).le).mono (by omega))).add
      ((polyLt_digitAt X.vars).mul (polyLt_limbsAt_of_le Sh fun c h ↦ (hvars c (by simp [h])).le) (by omega))
  refine eq_zero_of_polyLt (v := X.vars + 1) (by omega) hP (fun i hi ↦ ?_) t
  show limbsAt Sh X.b _ * (α + polyAt Sh X.sigma _) + limbsAt Sh X.value _ + digitAt _ X.vars * limbsAt Sh X.q _ = 0
  rw [hσ, hV]
  rcases lt_or_ge i (2 ^ X.vars) with hi' | hi'
  · rw [hb i hi', (digitAt_eq_zero_iff (by omega) _).mpr ⟨i, hi', rfl⟩, zero_mul, add_zero, bValue,
      inv_mul_cancel_right₀ (hpole X hX i hi')]
    exact CharTwo.add_self_eq_zero _
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi'
    rw [hq i (by omega), digitAt_tag_high hv (by omega), one_mul, qValue, limbsAt_bStacks hL hmemb]
    exact CharTwo.add_self_eq_zero _

/-- **The honest `C2` makes the shuffle's identity zero** at every `t`, if `α` is not a pole of `ord`. -/
theorem shuffleIdentity_honest (hL : C2Layout s.layout)
    (hpole : ∀ y < 2 ^ s.layout.records.vars, α + polyAt S s.layout.records.ord (ofK (tag y)) ≠ 0) (t η : E) :
    shuffleIdentity (honestStacks s S α ζ γ) s.layout ⟨α, ζ, γ, t, η⟩ = 0 := by
  obtain ⟨-, hvars, hord, -, hm, -⟩ := hL.vars
  obtain ⟨-, hb3, hq3, -⟩ := hL.limbs
  set m := s.layout.records.vars
  set Sh := honestStacks s S α ζ γ
  have hfix (c : Column) (hc : c ∈ s.layout.records.ord :: s.layout.records.lev :: s.layout.records.fields.flatten) :
      Sh c.stack = S c.stack := honestStacks_off (hL.fixed c (List.mem_append_left _ hc))
  have hordS : polyAt Sh s.layout.records.ord = polyAt S s.layout.records.ord :=
    polyAt_congr fun k _ ↦ by rw [hfix _ List.mem_cons_self]
  let upper (t : E) := (List.range m).map (digitAt (t + ofK (tag (2 ^ m)))) ++ [1]
  have hF (t : E) : fieldsAt Sh s.layout ⟨α, ζ, γ, t, η⟩ (upper t) = fieldsT s S α ζ t :=
    fieldsAt_congr _ _ _ fun c hc ↦ hfix c (List.mem_cons_of_mem _ hc)
  have hmemb : ∀ cj ∈ s.layout.records.b.zipIdx, (cj.1, basisWords m fun i ↦ limbOf (bShuffle s S α ζ i) cj.2) ∈
      bWrites s S α ζ := fun cj hcj ↦ List.mem_append_right _ (List.mem_map_of_mem hcj)
  have hb (y : ℕ) (hy : y < 2 ^ m) : limbsAt Sh s.layout.records.b (ofK (tag y)) = bShuffle s S α ζ y :=
    limbsAt_basis hL hb3 (by omega) (fun c hc ↦ hvars c (List.mem_append_left _ hc))
      (fun cj hcj ↦ List.mem_append_left _ (hmemb cj hcj)) hy
  have hq (y : ℕ) (hy : y < 2 ^ m) :
      limbsAt Sh s.layout.records.q (ofK (tag (2 ^ m + y))) = qShuffle s S α ζ (bStacks s S α ζ) y :=
    limbsAt_coset hL hq3 (by omega) (fun c hc ↦ hvars c (List.mem_append_right _ hc)) (fun cj hcj ↦
      List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hcj)))) hy
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
  have hup (c : Column) : PolyLt (2 ^ (m + 1)) fun t ↦ columnAt Sh c (upper t) := polyLt_columnAt_shift Sh c _ _
  have hlimbs (k : ℕ) : PolyLt (2 ^ (m + 1)) fun t ↦ ((s.layout.records.fields.getD k []).zipIdx.map fun cj ↦
      yPowers.getD cj.2 0 * columnAt Sh cj.1 (upper t)).sum :=
    PolyLt.list_sum (by positivity) _ _ fun cj _ ↦ (hup cj.1).const_mul _
  have hfields : PolyLt (2 ^ (m + 1)) fun t ↦ fieldsAt Sh s.layout ⟨α, ζ, γ, t, η⟩ (upper t) :=
    (((PolyLt.const (by positivity) 1).add ((hup s.layout.records.lev).const_mul ζ)).add
      ((hlimbs 0).const_mul (ζ ^ 2))).add ((hlimbs 1).const_mul (ζ ^ 3))
  have hP : PolyLt (2 ^ (m + 1)) fun t ↦ shuffleIdentity Sh s.layout ⟨α, ζ, γ, t, η⟩ :=
    (((polyLt_limbsAt_of_le Sh fun c h ↦ (hvars c (List.mem_append_left _ h)).le).mul
      ((PolyLt.const (by positivity) α).add (polyLt_polyAt Sh hord.le)) (by omega)).add hfields).add
      ((polyLt_digitAt m).mul (polyLt_limbsAt_of_le Sh fun c h ↦ (hvars c (List.mem_append_right _ h)).le) (by omega))
  refine eq_zero_of_polyLt (v := m + 1) (by omega) hP (fun i hi ↦ ?_) t
  show limbsAt Sh s.layout.records.b _ * (α + polyAt Sh s.layout.records.ord _) +
    fieldsAt Sh s.layout ⟨α, ζ, γ, _, η⟩ (upper _) + digitAt _ m * limbsAt Sh s.layout.records.q _ = 0
  rw [hordS, hF]
  rcases lt_or_ge i (2 ^ m) with hi' | hi'
  · rw [hb i hi', (digitAt_eq_zero_iff (by omega) _).mpr ⟨i, hi', rfl⟩, zero_mul, add_zero, bShuffle,
      inv_mul_cancel_right₀ (hpole i hi')]
    exact CharTwo.add_self_eq_zero _
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi'
    rw [hq i (by omega), digitAt_tag_high (by omega) (by omega), one_mul, qShuffle, limbsAt_bStacks hL hmemb]
    exact CharTwo.add_self_eq_zero _

end Pi1.Proof.Honest

end
