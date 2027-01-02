module

public import Pi1.Proof.CopyLayout
public import Pi1.Proof.Identities
public import Pi1.Proof.Shuffle
public import Pi1.Proof.Sound

/-!
# The copy argument with the shuffle is sound

At the rows of a block `I_X = 0` gives `b_X`, and at the rows of the record table `I_T = 0` gives `b_T`. With the pulls'
sums on `V_v` and the sums of the `b`, `I_glob` over its denominators is `Σ_k r_k / (α + p_k)` over the terms of the
positions and of the record table (`sum_terms_eq_zero`). If every residue is zero as a polynomial in `ζ`, `shuffleSound`
gives `CopyHolds` (`copyHolds_of_residues`). Otherwise `coverSound` and `poleSound` count the pairs (**`copySound`**).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Finset Polynomial
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

variable (layout : Layout) (S : ℕ → ℕ → E) (ports : List E) (σ : ℕ → ℕ)

/-! ## The terms -/

/-- The fields `1 + ζ lev + ζ² f_0 + ζ³ f_1` of record row `r`. -/
def rowFields (ζ : E) (r : ℕ) : E :=
  1 + ζ * recordField layout S r 0 + ζ ^ 2 * recordField layout S r 1 + ζ ^ 3 * recordField layout S r 2

/-- The terms of `I_glob`. Kind `0` pulls and kind `1` pushes a position's value, kind `2` pulls and kind `3` pushes
a record row's fields. -/
def copyTerms : Finset (Fin 4 × ℕ) := ({0, 1} ×ˢ positions layout) ∪ ({2, 3} ×ˢ range (2 ^ layout.records.vars))

/-- The pole of a term. -/
def copyPole (k : Fin 4 × ℕ) : E :=
  ![ofK (tag k.2), ofK (tag (σ k.2)), ofK (tag (layout.records.offset + k.2)),
    polyAt S layout.records.ord (ofK (tag k.2))] k.1

/-- The coefficients of `1, ζ, ζ², ζ³` in a term's numerator. -/
def copyCoeff (k : Fin 4 × ℕ) : Fin 4 → E :=
  ![![positionValue layout S ports k.2, 0, 0, 0], ![positionValue layout S ports k.2, 0, 0, 0],
    Fin.cons 1 (recordField layout S k.2), Fin.cons 1 (recordField layout S (2 ^ layout.records.vars + k.2))] k.1

/-- A term's numerator at `ζ`. -/
def copyNumer (ζ : E) (k : Fin 4 × ℕ) : E :=
  copyCoeff layout S ports k 0 + ζ * copyCoeff layout S ports k 1 + ζ ^ 2 * copyCoeff layout S ports k 2 +
    ζ ^ 3 * copyCoeff layout S ports k 3

/-- The coefficient of `ζ^i` in the residue at the pole `q`. -/
def residueCoeff (q : E) (i : Fin 4) : E :=
  ∑ k ∈ copyTerms layout with copyPole layout S σ k = q, copyCoeff layout S ports k i

/-- The copy residue at `q`, the values pulled or pushed at `q`. -/
def copyResidue (q : E) : E :=
  ∑ n ∈ positions layout, ((if ofK (tag n) = q then positionValue layout S ports n else 0) +
    if ofK (tag (σ n)) = q then positionValue layout S ports n else 0)

/-- A sum over the terms is a sum over the positions and over the record rows. -/
theorem sum_copyTerms (F : Fin 4 × ℕ → E) : ∑ k ∈ copyTerms layout, F k =
    ∑ n ∈ positions layout, (F (0, n) + F (1, n)) + ∑ n ∈ range (2 ^ layout.records.vars), (F (2, n) + F (3, n)) := by
  have hdisj : Disjoint (({0, 1} : Finset (Fin 4)) ×ˢ positions layout) ({2, 3} ×ˢ range (2 ^ layout.records.vars)) :=
    disjoint_left.mpr fun k hk hk' ↦ by
      simp only [mem_product, mem_insert, mem_singleton] at hk hk'
      rcases hk.1 with h | h <;> rcases hk'.1 with h' | h' <;> rw [h] at h' <;> exact absurd h' (by decide)
  rw [copyTerms, sum_union hdisj, sum_product, sum_product, sum_pair (by decide), sum_pair (by decide),
    ← sum_add_distrib, ← sum_add_distrib]

theorem copyNumer_position (ζ : E) (n : ℕ) :
    copyNumer layout S ports ζ (0, n) = positionValue layout S ports n ∧
      copyNumer layout S ports ζ (1, n) = positionValue layout S ports n := by
  simp [copyNumer, copyCoeff]

theorem copyNumer_record (ζ : E) (n : ℕ) : copyNumer layout S ports ζ (2, n) = rowFields layout S ζ n ∧
    copyNumer layout S ports ζ (3, n) = rowFields layout S ζ (2 ^ layout.records.vars + n) := ⟨rfl, rfl⟩

/-- **The residue at `q`** is a polynomial in `ζ` of degree at most `3`. -/
theorem sum_copyNumer (ζ q : E) :
    ∑ k ∈ copyTerms layout with copyPole layout S σ k = q, copyNumer layout S ports ζ k =
      residueCoeff layout S ports σ q 0 + ζ * residueCoeff layout S ports σ q 1 +
        ζ ^ 2 * residueCoeff layout S ports σ q 2 + ζ ^ 3 * residueCoeff layout S ports σ q 3 := by
  simp only [copyNumer, residueCoeff, sum_add_distrib, mul_sum]

theorem copyPole_eq (n : ℕ) : copyPole layout S σ (0, n) = ofK (tag n) ∧
    copyPole layout S σ (1, n) = ofK (tag (σ n)) ∧
    copyPole layout S σ (2, n) = ofK (tag (layout.records.offset + n)) ∧
    copyPole layout S σ (3, n) = polyAt S layout.records.ord (ofK (tag n)) := ⟨rfl, rfl, rfl, rfl⟩

theorem rowFields_eq (ζ : E) (r : ℕ) : rowFields layout S ζ r =
    1 + ζ * polyAt S layout.records.lev (ofK (tag r)) +
      ζ ^ 2 * limbsAt S (layout.records.fields.getD 0 []) (ofK (tag r)) +
      ζ ^ 3 * limbsAt S (layout.records.fields.getD 1 []) (ofK (tag r)) := rfl

/-! ## The layout -/

theorem mem_flatten_of_mem_getD {l : List Limbs} {k : ℕ} {c : Column} (h : c ∈ l.getD k []) : c ∈ l.flatten := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hk : l[k]? with
  | none => rw [hk] at h; simp at h
  | some L => rw [hk, Option.getD_some] at h; exact List.mem_flatten.mpr ⟨L, List.mem_of_getElem? hk, h⟩

section Layout

variable {layout S σ} (hL : CopyLayout layout S σ)
include hL

theorem block_vars_le {X : Block} (hX : X ∈ layout.blocks) : X.vars ≤ 36 := by
  have h := hL.disjoint.2 _ (List.mem_append.mpr (Or.inl (List.mem_map_of_mem hX)))
  have h2 : 2 ^ X.vars ≤ 2 ^ 36 := by simp only at h; omega
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

/-- The positions are below `2^36` and apart from the shuffle tags. -/
theorem position_bounds {p : ℕ} (hp : p ∈ positions layout) : p < 2 ^ 36 ∧
    (p < layout.records.offset ∨ layout.records.offset + 2 ^ layout.records.vars ≤ p) := by
  rcases (mem_positions layout p).mp hp with ⟨X, hX, h1, h2⟩ | ⟨h1, h2⟩
  · have hle := hL.disjoint.2 _ (List.mem_append.mpr (Or.inl (List.mem_map_of_mem hX)))
    have ha := apart_records hL.disjoint.1 hX
    simp only [Apart] at hle ha
    omega
  · have hle := hL.disjoint.2 (layout.«public», layout.«public» + layout.ports.length) (by simp [ranges])
    have ha := apart_ports_records hL.disjoint.1
    simp only [Apart] at ha
    omega

theorem shuffle_lt {x : ℕ} (hx : x < 2 ^ layout.records.vars) : layout.records.offset + x < 2 ^ 36 := by
  have h := hL.disjoint.2 (layout.records.offset, layout.records.offset + 2 ^ layout.records.vars) (by simp [ranges])
  simp only at h
  omega

omit hL in
theorem block_row_mem {X : Block} (hX : X ∈ layout.blocks) {i : ℕ} (hi : i < 2 ^ X.vars) :
    X.offset + i ∈ positions layout :=
  (mem_positions layout _).mpr (Or.inl ⟨X, hX, by omega, by omega⟩)

omit hL in
theorem port_mem {j : ℕ} (hj : j < layout.ports.length) : layout.«public» + j ∈ positions layout :=
  (mem_positions layout _).mpr (Or.inr ⟨by omega, by omega⟩)

theorem ord_fixed : layout.records.ord.stack ≠ c2 := hL.fixed _ (by simp)

theorem records_fixed : ∀ c ∈ layout.records.lev :: layout.records.fields.flatten, c.stack ≠ c2 := fun c hc ↦
  hL.fixed c (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ hc)))

theorem sigma_fixed {X : Block} (hX : X ∈ layout.blocks) : X.sigma.stack ≠ c2 :=
  hL.fixed _ (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨X, hX, List.mem_cons_self⟩)))

theorem value_fixed {X : Block} (hX : X ∈ layout.blocks) : ∀ c ∈ X.value, c.stack ≠ c2 := fun _ hc ↦
  hL.fixed _ (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨X, hX, List.mem_cons_of_mem _ hc⟩)))

/-- The record table at the digits of `ω_r` is the fields of row `r`. -/
theorem fieldsAt_tag (draws : Draws E) (r : ℕ) :
    fieldsAt S layout draws ((List.range (layout.records.vars + 1)).map (digitAt (ofK (tag r)))) =
      rowFields layout S draws.zeta r := by
  have hlev := hL.fits.records _ List.mem_cons_self
  have e : ∀ k, (layout.records.fields.getD k []).zipIdx.map (fun x : Column × ℕ ↦
      yPowers.getD x.2 0 * columnAt S x.1 ((List.range (layout.records.vars + 1)).map (digitAt (ofK (tag r))))) =
      (layout.records.fields.getD k []).zipIdx.map
        (fun x : Column × ℕ ↦ yPowers.getD x.2 0 * polyAt S x.1 (ofK (tag r))) :=
    fun k ↦ List.map_congr_left fun cj hcj ↦ by
      rw [polyAt, hL.fits.records _ (List.mem_cons_of_mem _ (mem_flatten_of_mem_getD (List.fst_mem_of_mem_zipIdx hcj)))]
  rw [rowFields_eq, polyAt, hlev]
  simp only [fieldsAt, limbsAt, e]

omit hL in
/-- The record table at a last coordinate `0` is a polynomial of degree below `2^m`. -/
theorem polyLt_fieldsAt_low (draws : Draws E) : PolyLt (2 ^ layout.records.vars) fun z ↦
    fieldsAt S layout draws ((List.range layout.records.vars).map (digitAt z) ++ [0]) := by
  simp only [fieldsAt, columnAt, rowValue_append_zero]
  have hn : 0 < 2 ^ layout.records.vars := by positivity
  exact (((PolyLt.const hn 1).add ((polyLt_rowValue _ _).const_mul _)).add
    ((PolyLt.list_sum hn _ _ fun _ _ ↦ (polyLt_rowValue _ _).const_mul _).const_mul _)).add
    ((PolyLt.list_sum hn _ _ fun _ _ ↦ (polyLt_rowValue _ _).const_mul _).const_mul _)

end Layout

/-! ## The columns outside `C2` -/

section Fixed

variable {layout S} {S' : ℕ → ℕ → E} (hS : ∀ g, g ≠ c2 → S' g = S g)
include hS

/-- A column outside `C2` reads the same words of `S'` and `S`. -/
theorem columnAt_fixed {c : Column} (hc : c.stack ≠ c2) (p : List E) : columnAt S' c p = columnAt S c p := by
  simp only [columnAt, hS c.stack hc]

theorem polyAt_fixed {c : Column} (hc : c.stack ≠ c2) (z : E) : polyAt S' c z = polyAt S c z :=
  columnAt_fixed hS hc _

theorem limbsAt_fixed {limbs : Limbs} (h : ∀ c ∈ limbs, c.stack ≠ c2) (z : E) :
    limbsAt S' limbs z = limbsAt S limbs z := by
  unfold limbsAt
  exact congrArg List.sum (List.map_congr_left fun ⟨c, j⟩ hcj ↦ by
    simp only [polyAt_fixed hS (h c (List.fst_mem_of_mem_zipIdx hcj))])

theorem fieldsAt_fixed (h : ∀ c ∈ layout.records.lev :: layout.records.fields.flatten, c.stack ≠ c2)
    (draws : Draws E) (p : List E) : fieldsAt S' layout draws p = fieldsAt S layout draws p := by
  have e : ∀ k, (layout.records.fields.getD k []).zipIdx.map
      (fun x : Column × ℕ ↦ yPowers.getD x.2 0 * columnAt S' x.1 p) =
      (layout.records.fields.getD k []).zipIdx.map (fun x : Column × ℕ ↦ yPowers.getD x.2 0 * columnAt S x.1 p) :=
    fun k ↦ List.map_congr_left fun cj hcj ↦ by
      rw [columnAt_fixed hS (h _ (List.mem_cons_of_mem _ (mem_flatten_of_mem_getD (List.fst_mem_of_mem_zipIdx hcj))))]
  simp only [fieldsAt, e, columnAt_fixed hS (h _ List.mem_cons_self)]

end Fixed

/-! ## The poles -/

section Poles

variable {layout S σ} {α : E} (hpole : ∀ k ∈ copyTerms layout, α + copyPole layout S σ k ≠ 0)
include hpole

/-- No pole is `α`, so neither the tag of a position nor the tag of its `σ` is `α`. -/
theorem pole_position {p : ℕ} (hp : p ∈ positions layout) : α + ofK (tag p) ≠ 0 ∧ α + ofK (tag (σ p)) ≠ 0 :=
  ⟨hpole (0, p) (mem_union.mpr (Or.inl (mem_product.mpr ⟨by simp, hp⟩))),
    hpole (1, p) (mem_union.mpr (Or.inl (mem_product.mpr ⟨by simp, hp⟩)))⟩

/-- No pole is `α`, so neither a shuffle tag nor a value of `ord` is `α`. -/
theorem pole_record {x : ℕ} (hx : x < 2 ^ layout.records.vars) :
    α + ofK (tag (layout.records.offset + x)) ≠ 0 ∧ α + polyAt S layout.records.ord (ofK (tag x)) ≠ 0 :=
  ⟨hpole (2, x) (mem_union.mpr (Or.inr (mem_product.mpr ⟨by simp, mem_range.mpr hx⟩))),
    hpole (3, x) (mem_union.mpr (Or.inr (mem_product.mpr ⟨by simp, mem_range.mpr hx⟩)))⟩

omit hpole in
/-- `w_v(α + ω_o) ≠ 0` if `α` is none of the tags `ω_(o + i)`. -/
theorem pull_ne_zero {o v : ℕ} (ho : 2 ^ v ∣ o) (hv : v ≤ 36) (h : ∀ i < 2 ^ v, α + ofK (tag (o + i)) ≠ 0) :
    digitAt (α + ofK (tag o)) v ≠ 0 := fun h0 ↦ by
  obtain ⟨i, hi, he⟩ := (digitAt_eq_zero_iff hv _).mp h0
  exact h i hi (by rw [ofK_tag_add ho hi, ← add_assoc, he, CharTwo.add_self_eq_zero])

end Poles

/-! ## The rows and the pulls -/

section Rows

variable {layout S σ} (hL : CopyLayout layout S σ) {S' : ℕ → ℕ → E} (hS : ∀ g, g ≠ c2 → S' g = S g) {α ζ : E}
include hL hS

/-- At a row `ω_i` of block `X`, `I_X = 0` gives `b_X(ω_i) (α + σ_X(ω_i)) = V_X(ω_i)`. -/
theorem block_row (hblock : ∀ t, ∀ X ∈ layout.blocks, blockIdentity S' ⟨α, ζ, 0, t, 0⟩ X = 0) {X : Block}
    (hX : X ∈ layout.blocks) {i : ℕ} (hi : i < 2 ^ X.vars) :
    limbsAt S' X.b (ofK (tag i)) * (α + ofK (tag (σ (X.offset + i)))) = limbsAt S X.value (ofK (tag i)) := by
  have h := hblock (ofK (tag i)) X hX
  simp only [blockIdentity] at h
  rw [(digitAt_eq_zero_iff (block_vars_le hL hX) _).mpr ⟨i, hi, rfl⟩, zero_mul, add_zero,
    polyAt_fixed hS (sigma_fixed hL hX), hL.sigma X hX i hi, limbsAt_fixed hS (value_fixed hL hX)] at h
  exact CharTwo.add_eq_zero.mp h

/-- **The terms of a block**, its pull over `w_v(α + ω_o)` and the sum of its `b`, are the values of its rows over
their tags and over their `σ`. -/
theorem block_part (ports : List E) (hblock : ∀ t, ∀ X ∈ layout.blocks, blockIdentity S' ⟨α, ζ, 0, t, 0⟩ X = 0)
    (hpole : ∀ k ∈ copyTerms layout, α + copyPole layout S σ k ≠ 0) {X : Block} (hX : X ∈ layout.blocks) :
    limbsAt S' X.value (α + ofK (tag X.offset)) / digitAt (α + ofK (tag X.offset)) X.vars + limbsSum S' X.b =
      ∑ i ∈ range (2 ^ X.vars), (positionValue layout S ports (X.offset + i) / (α + ofK (tag (X.offset + i))) +
        positionValue layout S ports (X.offset + i) / (α + ofK (tag (σ (X.offset + i))))) := by
  have hv := block_vars_le hL hX
  have halign := hL.aligned.2 X hX
  rw [limbsAt_fixed hS (value_fixed hL hX), ← sum_div_tag hv (polyLt_limbsAt S (hL.fits.blocks X hX).2)
      (pull_ne_zero halign hv fun i hi ↦ (pole_position hpole (block_row_mem hX hi)).1),
    ← sum_limbs_tag S' hv (hL.sizes.1 X hX), ← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi := mem_range.mp hi
  rw [positionValue_block hL.disjoint.1 S ports hX hi, ofK_tag_add halign hi, ← add_assoc,
    eq_div_of_mul_eq (pole_position hpole (block_row_mem hX hi)).2 (block_row hL hS hblock hX hi)]

/-- At a row `ω_y` of the second half, `I_T = 0` gives `b_T(ω_y) (α + ord(ω_y))` as the fields of row `2^m + y`. -/
theorem shuffle_row (hshuf : ∀ t, shuffleIdentity S' layout ⟨α, ζ, 0, t, 0⟩ = 0) {y : ℕ}
    (hy : y < 2 ^ layout.records.vars) :
    limbsAt S' layout.records.b (ofK (tag y)) * (α + polyAt S layout.records.ord (ofK (tag y))) =
      rowFields layout S ζ (2 ^ layout.records.vars + y) := by
  have h := hshuf (ofK (tag y))
  simp only [shuffleIdentity] at h
  rw [(digitAt_eq_zero_iff hL.records.le _).mpr ⟨y, hy, rfl⟩, zero_mul, add_zero, polyAt_fixed hS (ord_fixed hL),
    fieldsAt_fixed hS (records_fixed hL), ← digits_tag_high hL.records hy, fieldsAt_tag hL] at h
  exact CharTwo.add_eq_zero.mp h

/-- **The sum of `b_T`** is the fields of the second half over `α + ord`. -/
theorem push_part (hshuf : ∀ t, shuffleIdentity S' layout ⟨α, ζ, 0, t, 0⟩ = 0)
    (hpole : ∀ k ∈ copyTerms layout, α + copyPole layout S σ k ≠ 0) :
    limbsSum S' layout.records.b = ∑ y ∈ range (2 ^ layout.records.vars),
      rowFields layout S ζ (2 ^ layout.records.vars + y) / (α + polyAt S layout.records.ord (ofK (tag y))) := by
  rw [← sum_limbs_tag S' hL.records.le hL.sizes.2]
  exact sum_congr rfl fun y hy ↦
    eq_div_of_mul_eq (pole_record hpole (mem_range.mp hy)).2 (shuffle_row hL hS hshuf (mem_range.mp hy))

/-- **The pull of the record table** is the fields of the first half over the shuffle tags. -/
theorem pull_part (hpole : ∀ k ∈ copyTerms layout, α + copyPole layout S σ k ≠ 0) :
    fieldsAt S' layout ⟨α, ζ, 0, 0, 0⟩
        ((List.range layout.records.vars).map (digitAt (α + ofK (tag layout.records.offset))) ++ [0]) /
      digitAt (α + ofK (tag layout.records.offset)) layout.records.vars =
    ∑ x ∈ range (2 ^ layout.records.vars), rowFields layout S ζ x / (α + ofK (tag (layout.records.offset + x))) := by
  have hsum := sum_div_tag hL.records.le (polyLt_fieldsAt_low (layout := layout) (S := S) ⟨α, ζ, 0, 0, 0⟩)
    (pull_ne_zero hL.aligned.1 hL.records.le fun x hx ↦ (pole_record hpole hx).1)
  rw [fieldsAt_fixed hS (records_fixed hL), ← hsum]
  refine sum_congr rfl fun x hx ↦ ?_
  have hx := mem_range.mp hx
  rw [← digits_tag_low hL.records hx, fieldsAt_tag hL, ofK_tag_add hL.aligned.1 hx, add_assoc]

end Rows

/-! ## `I_glob` -/

/-- **`I_glob` over its denominators** is the pulls and the `b` of each block and of the shuffle, and the ports'
pairs. -/
theorem global_eq {layout : Layout} {S' : ℕ → ℕ → E} {α ζ : E} (ports : List E)
    (hD : ∀ d ∈ denominators layout ⟨α, ζ, 0, 0, 0⟩, d ≠ 0) :
    globalIdentity S' layout ⟨α, ζ, 0, 0, 0⟩ ports = (denominators layout ⟨α, ζ, 0, 0, 0⟩).prod *
      ((layout.blocks.map fun X ↦ limbsAt S' X.value (α + ofK (tag X.offset)) /
          digitAt (α + ofK (tag X.offset)) X.vars + limbsSum S' X.b).sum +
        (fieldsAt S' layout ⟨α, ζ, 0, 0, 0⟩
            ((List.range layout.records.vars).map (digitAt (α + ofK (tag layout.records.offset))) ++ [0]) /
          digitAt (α + ofK (tag layout.records.offset)) layout.records.vars + limbsSum S' layout.records.b) +
        ∑ j ∈ range layout.ports.length, (ports.getD j 0 / (α + ofK (tag (layout.«public» + j))) +
          ports.getD j 0 / (α + ofK (layout.ports.getD j 0)))) := by
  have hlen := length_denominators (layout := layout) (⟨α, ζ, 0, 0, 0⟩ : Draws E)
  have hothers : ∀ i < layout.blocks.length + 1 + 2 * layout.ports.length, others layout ⟨α, ζ, 0, 0, 0⟩ i =
      (denominators layout ⟨α, ζ, 0, 0, 0⟩).prod / (denominators layout ⟨α, ζ, 0, 0, 0⟩).getD i 0 := fun i hi ↦
    eq_div_of_mul_eq (hD _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _))
      (others_mul _ (by omega))
  have hblocks : ∀ a ∈ layout.blocks.zipIdx,
      limbsAt S' a.1.value (α + ofK (tag a.1.offset)) * others layout ⟨α, ζ, 0, 0, 0⟩ a.2 =
        (fun X : Block ↦ (denominators layout ⟨α, ζ, 0, 0, 0⟩).prod * (limbsAt S' X.value (α + ofK (tag X.offset)) /
          digitAt (α + ofK (tag X.offset)) X.vars)) a.1 := fun a ha ↦ by
    rw [hothers a.2 (by have := (List.mem_zipIdx' ha).1; omega), denominators_block _ ha]
    dsimp only
    ring
  have hports : ∀ j ∈ range layout.ports.length, ports.getD j 0 *
      (others layout ⟨α, ζ, 0, 0, 0⟩ (layout.blocks.length + 1 + 2 * j) +
        others layout ⟨α, ζ, 0, 0, 0⟩ (layout.blocks.length + 2 + 2 * j)) =
      (denominators layout ⟨α, ζ, 0, 0, 0⟩).prod * (ports.getD j 0 / (α + ofK (tag (layout.«public» + j))) +
        ports.getD j 0 / (α + ofK (layout.ports.getD j 0))) := fun j hj ↦ by
    have hj := mem_range.mp hj
    rw [hothers _ (by omega), hothers _ (by omega), (denominators_port _ hj).1, (denominators_port _ hj).2]
    dsimp only
    ring
  simp only [globalIdentity]
  rw [sum_zipIdx_eq _ _ (fun X : Block ↦ (denominators layout ⟨α, ζ, 0, 0, 0⟩).prod *
      (limbsAt S' X.value (α + ofK (tag X.offset)) / digitAt (α + ofK (tag X.offset)) X.vars)) hblocks,
    List.sum_map_mul_left, hothers _ (by omega), denominators_records,
    sum_zip_range _ (fun _ ↦ zero_mul _), sum_congr rfl hports, ← mul_sum, List.sum_map_add]
  dsimp only
  ring

section Regroup

variable {layout S σ} (hL : CopyLayout layout S σ) {S' : ℕ → ℕ → E} (hS : ∀ g, g ≠ c2 → S' g = S g) {α ζ : E}
include hL hS

/-- If `α` is no pole, `I_X = 0`, `I_T = 0` and `I_glob = 0` make `Σ_k r_k / (α + p_k)` zero over the terms. -/
theorem sum_terms_eq_zero (ports : List E)
    (hblock : ∀ t, ∀ X ∈ layout.blocks, blockIdentity S' ⟨α, ζ, 0, t, 0⟩ X = 0)
    (hshuf : ∀ t, shuffleIdentity S' layout ⟨α, ζ, 0, t, 0⟩ = 0)
    (hglob : globalIdentity S' layout ⟨α, ζ, 0, 0, 0⟩ ports = 0)
    (hpole : ∀ k ∈ copyTerms layout, α + copyPole layout S σ k ≠ 0) :
    ∑ k ∈ copyTerms layout, copyNumer layout S ports ζ k / (α + copyPole layout S σ k) = 0 := by
  have hD : ∀ d ∈ denominators layout ⟨α, ζ, 0, 0, 0⟩, d ≠ 0 := fun d hd ↦ by
    rcases mem_denominators _ hd with ⟨X, hX, rfl⟩ | rfl | ⟨j, hj, rfl | rfl⟩
    · exact pull_ne_zero (hL.aligned.2 X hX) (block_vars_le hL hX) fun i hi ↦
        (pole_position hpole (block_row_mem hX hi)).1
    · exact pull_ne_zero hL.aligned.1 hL.records.le fun x hx ↦ (pole_record hpole hx).1
    · exact (pole_position hpole (port_mem hj)).1
    · rw [hL.ports j hj]
      exact (pole_position hpole (port_mem hj)).2
  have hports : ∑ j ∈ range layout.ports.length, (ports.getD j 0 / (α + ofK (tag (layout.«public» + j))) +
      ports.getD j 0 / (α + ofK (layout.ports.getD j 0))) = ∑ j ∈ range layout.ports.length,
      (positionValue layout S ports (layout.«public» + j) / (α + ofK (tag (layout.«public» + j))) +
        positionValue layout S ports (layout.«public» + j) / (α + ofK (tag (σ (layout.«public» + j))))) :=
    sum_congr rfl fun j hj ↦ by
      rw [positionValue_port hL.disjoint.1 S ports (mem_range.mp hj), hL.ports j (mem_range.mp hj)]
  rw [global_eq ports hD] at hglob
  rw [← (mul_eq_zero.mp hglob).resolve_left (List.prod_ne_zero fun h0 ↦ hD 0 h0 rfl),
    List.map_congr_left fun X hX ↦ block_part hL hS ports hblock hpole hX, pull_part hL hS hpole,
    push_part hL hS hshuf hpole, hports, sum_copyTerms]
  simp only [copyNumer_position, copyNumer_record, copyPole_eq]
  rw [sum_positions hL.disjoint.1 fun p ↦ positionValue layout S ports p / (α + ofK (tag p)) +
    positionValue layout S ports p / (α + ofK (tag (σ p)))]
  simp only [sum_add_distrib]
  ring

end Regroup

/-! ## The residues -/

theorem copyCoeff_zero (n : ℕ) : copyCoeff layout S ports (0, n) 0 = positionValue layout S ports n ∧
    copyCoeff layout S ports (1, n) 0 = positionValue layout S ports n ∧ copyCoeff layout S ports (2, n) 0 = 1 ∧
    copyCoeff layout S ports (3, n) 0 = 1 := ⟨rfl, rfl, rfl, rfl⟩

theorem copyCoeff_succ (n : ℕ) (i : Fin 3) : copyCoeff layout S ports (0, n) i.succ = 0 ∧
    copyCoeff layout S ports (1, n) i.succ = 0 ∧ copyCoeff layout S ports (2, n) i.succ = recordField layout S n i ∧
    copyCoeff layout S ports (3, n) i.succ = recordField layout S (2 ^ layout.records.vars + n) i := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The constant coefficient at `q` is the copy residue and the counts of the record rows at `q`. -/
theorem residueCoeff_zero (q : E) : residueCoeff layout S ports σ q 0 = copyResidue layout S ports σ q +
    ((range (2 ^ layout.records.vars)).filter fun x ↦ ofK (tag (layout.records.offset + x)) = q).card +
    ((range (2 ^ layout.records.vars)).filter fun y ↦ polyAt S layout.records.ord (ofK (tag y)) = q).card := by
  rw [residueCoeff, sum_filter, sum_copyTerms, copyResidue, card_filter, card_filter]
  simp only [copyPole_eq, copyCoeff_zero, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_add_distrib]
  ring

/-- The coefficient of `ζ^(i+1)` at `q` is the sum of field `i` of the record rows at `q`. -/
theorem residueCoeff_succ (q : E) (i : Fin 3) : residueCoeff layout S ports σ q i.succ =
    ∑ x ∈ range (2 ^ layout.records.vars) with ofK (tag (layout.records.offset + x)) = q, recordField layout S x i +
      ∑ y ∈ range (2 ^ layout.records.vars) with polyAt S layout.records.ord (ofK (tag y)) = q,
        recordField layout S (2 ^ layout.records.vars + y) i := by
  rw [residueCoeff, sum_filter, sum_copyTerms, sum_filter, sum_filter]
  simp only [copyPole_eq, copyCoeff_succ, ite_self, add_zero, sum_const_zero, zero_add, sum_add_distrib]

/-- **Zero residues give the copy constraints and the shuffle.** -/
theorem copyHolds_of_residues {layout : Layout} {S : ℕ → ℕ → E} {ports : List E} {σ : ℕ → ℕ}
    (hL : CopyLayout layout S σ) (h : ∀ q i, residueCoeff layout S ports σ q i = 0) : CopyHolds layout S ports σ := by
  have hs : Set.InjOn (fun x ↦ ofK (tag (layout.records.offset + x))) (range (2 ^ layout.records.vars)) :=
    fun a ha b hb hab ↦ by
      have := ofK_tag_inj (shuffle_lt hL (mem_range.mp ha)) (shuffle_lt hL (mem_range.mp hb)) hab
      omega
  have hc : ∀ x < 2 ^ layout.records.vars, copyResidue layout S ports σ (ofK (tag (layout.records.offset + x))) = 0 :=
    fun x hx ↦ sum_eq_zero fun n hn ↦ by
      have hb := position_bounds hL hn
      have hb' := position_bounds hL (hL.perm.mapsTo hn)
      have h1 : ofK (tag n) ≠ ofK (tag (layout.records.offset + x)) := fun he ↦ by
        have := ofK_tag_inj hb.1 (shuffle_lt hL hx) he; omega
      have h2 : ofK (tag (σ n)) ≠ ofK (tag (layout.records.offset + x)) := fun he ↦ by
        have := ofK_tag_inj hb'.1 (shuffle_lt hL hx) he; omega
      simp only [h1, h2, ↓reduceIte, add_zero]
  obtain ⟨⟨π, hπ, hπ'⟩, hc0⟩ := shuffleSound E layout.records.vars (fun x ↦ ofK (tag (layout.records.offset + x)))
    (fun y ↦ polyAt S layout.records.ord (ofK (tag y))) (recordField layout S)
    (fun y ↦ recordField layout S (2 ^ layout.records.vars + y)) (copyResidue layout S ports σ) hs hc
    (fun q ↦ by rw [← residueCoeff_zero]; exact h q 0) (fun q i ↦ by rw [← residueCoeff_succ]; exact h q i.succ)
  refine ⟨fun p hp ↦ ?_, π, hπ, hπ'⟩
  have hσp := hL.perm.mapsTo hp
  have key : ∀ n ∈ positions layout, ((if ofK (tag n) = ofK (tag (σ p)) then positionValue layout S ports n else 0) +
      if ofK (tag (σ n)) = ofK (tag (σ p)) then positionValue layout S ports n else 0) =
      (if n = σ p then positionValue layout S ports n else 0) + if n = p then positionValue layout S ports n else 0 :=
    fun n hn ↦ by
      have e1 : ofK (tag n) = ofK (tag (σ p)) ↔ n = σ p :=
        ⟨ofK_tag_inj (position_bounds hL hn).1 (position_bounds hL hσp).1, fun e ↦ e ▸ rfl⟩
      have e2 : ofK (tag (σ n)) = ofK (tag (σ p)) ↔ n = p :=
        ⟨fun e ↦ hL.perm.injOn hn hp (ofK_tag_inj (position_bounds hL (hL.perm.mapsTo hn)).1
          (position_bounds hL hσp).1 e), fun e ↦ e ▸ rfl⟩
      simp only [e1, e2]
  have h0 := hc0 (ofK (tag (σ p)))
  rw [copyResidue, sum_congr rfl key, sum_add_distrib, sum_ite_eq', sum_ite_eq'] at h0
  simp only [hp, mem_coe.mp hσp, ↓reduceIte] at h0
  exact (CharTwo.add_eq_zero.mp h0).symm

/-! ## The count -/

/-- The poles are the positions' tags, the shuffle tags and the values of `ord`, at most `N`. -/
theorem card_poles {layout : Layout} {S : ℕ → ℕ → E} {σ : ℕ → ℕ} (hL : CopyLayout layout S σ) :
    ((copyTerms layout).image (copyPole layout S σ)).card ≤
      (positions layout).card + 2 ^ (layout.records.vars + 1) := by
  have hsub : (copyTerms layout).image (copyPole layout S σ) ⊆
      ((positions layout).image fun n ↦ ofK (tag n)) ∪
        ((range (2 ^ layout.records.vars)).image fun n ↦ ofK (tag (layout.records.offset + n))) ∪
        ((range (2 ^ layout.records.vars)).image fun n ↦ polyAt S layout.records.ord (ofK (tag n))) := by
    intro q hq
    obtain ⟨⟨a, n⟩, hk, rfl⟩ := mem_image.mp hq
    simp only [copyTerms, mem_union, mem_product, mem_insert, mem_singleton] at hk
    rcases hk with ⟨rfl | rfl, hn⟩ | ⟨rfl | rfl, hn⟩
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hn))
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem (fun n ↦ ofK (tag n)) (hL.perm.mapsTo hn)))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hn))
    · exact mem_union_right _ (mem_image_of_mem _ hn)
  refine (card_le_card hsub).trans
    ((card_union_le _ _).trans (add_le_add (card_union_le _ _) card_image_le) |>.trans ?_)
  rw [card_range, pow_succ]
  have := (card_image_le (s := range (2 ^ layout.records.vars)) (f := fun n ↦ ofK (tag (layout.records.offset + n))))
  rw [card_range] at this
  have := card_image_le (s := positions layout) (f := fun n ↦ ofK (tag n))
  omega

/-- **The copy argument with the shuffle is sound.** -/
theorem copySound : CopySound := by
  intro layout S ports σ hL hN
  obtain ⟨q, i, hqi⟩ : ∃ q i, residueCoeff layout S ports σ q i ≠ 0 := by
    by_contra h
    push Not at h
    exact hN (copyHolds_of_residues hL h)
  set N := (positions layout).card + 2 ^ (layout.records.vars + 1)
  set R : E → E := fun ζ ↦ residueCoeff layout S ports σ q 0 + ζ * residueCoeff layout S ports σ q 1 +
    ζ ^ 2 * residueCoeff layout S ports σ q 2 + ζ ^ 3 * residueCoeff layout S ports σ q 3
  have hZ : (univ.filter fun ζ ↦ R ζ = 0).card ≤ 3 :=
    coverSound _ (fun j ↦ residueCoeff layout S ports σ q j.succ) (by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact Or.inl hqi
      · exact Or.inr ⟨j, hqi⟩)
  have hbad (ζ : E) (hζ : R ζ ≠ 0) := (poleSound E (Fin 4 × ℕ) (copyTerms layout) (copyPole layout S σ)
    (copyNumer layout S ports ζ) ⟨q, by rw [sum_copyNumer]; exact hζ⟩).trans
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (card_poles hL)) 1)
  have hN1 : 1 ≤ N := le_add_left Nat.one_le_two_pow
  calc _ ≤ (univ.filter fun αζ : E × E ↦ R αζ.2 = 0 ∨
          (∃ k ∈ copyTerms layout, αζ.1 + copyPole layout S σ k = 0) ∨
            ∑ k ∈ copyTerms layout, copyNumer layout S ports αζ.2 k / (αζ.1 + copyPole layout S σ k) = 0).card := by
        refine card_le_card fun αζ h ↦ ?_
        obtain ⟨α, ζ⟩ := αζ
        simp only [mem_filter, mem_univ, true_and] at h ⊢
        obtain ⟨words, hblock, hshuf, hglob⟩ := h
        by_cases hζ : R ζ = 0
        · exact Or.inl hζ
        by_cases hpole : ∃ k ∈ copyTerms layout, α + copyPole layout S σ k = 0
        · exact Or.inr (Or.inl hpole)
        push Not at hpole
        exact Or.inr (Or.inr (sum_terms_eq_zero hL (fun g hg ↦ by simp only [hg, ↓reduceIte]) ports hblock hshuf
          hglob hpole))
    _ = ∑ ζ : E, (univ.filter fun α : E ↦ R ζ = 0 ∨ (∃ k ∈ copyTerms layout, α + copyPole layout S σ k = 0) ∨
          ∑ k ∈ copyTerms layout, copyNumer layout S ports ζ k / (α + copyPole layout S σ k) = 0).card := by
        simp only [card_filter]
        exact Fintype.sum_prod_type_right _
    _ ≤ ∑ ζ : E, ((if R ζ = 0 then Fintype.card E else 0) + (2 * N - 1)) := sum_le_sum fun ζ _ ↦ by
        split_ifs with hζ
        · exact (card_le_univ _).trans (by omega)
        · refine (card_le_card fun α hα ↦ ?_).trans ((hbad ζ hζ).trans (by omega))
          simp only [mem_filter, mem_univ, true_and, hζ, false_or] at hα ⊢
          exact hα
    _ = (univ.filter fun ζ ↦ R ζ = 0).card * Fintype.card E + Fintype.card E * (2 * N - 1) := by
        rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, sum_const, card_univ, smul_eq_mul]
    _ ≤ 3 * Fintype.card E + Fintype.card E * (2 * N - 1) := by gcongr
    _ = (3 + 2 * N - 1) * Fintype.card E := by
        rw [show 3 + 2 * N - 1 = 3 + (2 * N - 1) by omega, add_mul, mul_comm (2 * N - 1)]

end Pi1.Proof

end
