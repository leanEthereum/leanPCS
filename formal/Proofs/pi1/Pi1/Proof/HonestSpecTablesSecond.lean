module

public import Spec.Pi1.Prover.Second
public import Pi1.Proof.HonestSpecBasic
public import Pi1.Proof.HonestFront
public import Pi1.Proof.HonestSpecTablesWrite

/-!
# The Spec prover's values of `C2` are the model's

The Spec prover reads a column at `o + ω_i` by the additive transform (`Prover.columnOn`), and the model by `polyAt`.
The turn of the factors undoes itself in characteristic `2` (`conv_conv`), so the words' polynomial at `o + ω_i` is
entry `i` of `values` of their subset sums (`gv_values`, `polyAt_columnOn`). A sweep reads the cosets of a column one
after the other (`polyAt_sweep`). So each value that the Spec prover writes to `C2` is the model's (`blockB_getD`,
`blockQ_getD`, `shuffleB_getD`, `shuffleQ_getD`, `gateQuotient_getD`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Finset Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The stacks of `K` words as words of `E`, zero past each array's end. -/
def arrayStacks (S : ℕ → Array K) (g y : ℕ) : E := ofK ((S g).getD y 0)

/-! ## A column at the points -/

/-- Turning the factors twice gives them back, in characteristic `2`. -/
theorem conv_conv (r : ℕ) (f : ℕ → Bool → K) : Pi1.Stack.conv r (Pi1.Stack.conv r f) = f := by
  funext m b
  unfold Pi1.Stack.conv
  by_cases hm : m < r
  · cases b <;> simp [hm, add_assoc, CharTwo.add_self_eq_zero]
  · simp [hm]

/-- Words read at the bits of `o + ω_x` are entry `x` of `values` of their subset sums. -/
theorem gv_values {r : ℕ} (hr : r ≤ 36) (o : K) (a : Array K) (ha : a.size = 2 ^ r) {x : ℕ} (hx : x < 2 ^ r) :
    Pi1.Stack.gv r (fun l b ↦ if b then Spec.Membership.sMap^[l] (o + Spec.Membership.point x)
      else 1 + Spec.Membership.sMap^[l] (o + Spec.Membership.point x)) (fun k ↦ a.getD k 0) =
      (Spec.Membership.values r o (Spec.Pi1.subsetSums r a)).getD x 0 := by
  have hr36 : r ≤ Spec.Membership.basisSize := hr
  set y : ℕ → K := fun l ↦ Spec.Membership.sMap^[l] (o + Spec.Membership.point x) with hy
  set f : ℕ → Bool → K := fun l b ↦ if b then y l else 1 + y l
  have hd : (Spec.Pi1.subsetSums r a).size = 2 ^ r := by
    rw [Pi1.Stack.subsetSums_eq, Pi1.Stack.foldl_ssStage_size, ha]
  calc Pi1.Stack.gv r f (fun k ↦ a.getD k 0)
      = Pi1.Stack.gv r (Pi1.Stack.conv r (Pi1.Stack.conv r f)) (fun k ↦ a.getD k 0) := by rw [conv_conv]
    _ = Pi1.Stack.gv r (Pi1.Stack.conv r f) (fun k ↦ (Spec.Pi1.subsetSums r a).getD k 0) :=
      (Pi1.Stack.stages_gv r a ha r le_rfl _).symm
    _ = _ := by
      rw [Pi1.Stack.gv, Base.Ntt.values_getD_K (Base.Ntt.cantorUpTo hr36) hr36 o _ hd hx]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm, Base.Ntt.X]
      congr 1
      refine prod_congr rfl fun l hl ↦ ?_
      have hl' : l < r := mem_range.mp hl
      cases k.testBit l
      · simp only [Pi1.Stack.conv, f, hl', ↓reduceIte, Bool.false_eq_true]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · simp only [Pi1.Stack.conv, f, hl', ↓reduceIte, hy]

theorem columnWords_getD (S : ℕ → Array K) (col : Column) {k : ℕ} (hk : k < 2 ^ col.vars) :
    (Prover.columnWords S col).getD k 0 = (S col.stack).getD (col.offset + k) 0 :=
  getD_ofFn_lt _ _ hk

theorem size_columnOn (S : ℕ → Array K) (col : Column) (o : K) : (Prover.columnOn S col o).size = 2 ^ col.vars := by
  rw [Prover.columnOn, Prover.valuesOn, Base.Ntt.values_size, Pi1.Stack.subsetSums_eq, Pi1.Stack.foldl_ssStage_size,
    Prover.columnWords, Array.size_ofFn]

/-- **A column at `o + ω_i`** is entry `i` of its values on `o + V_v`. -/
theorem polyAt_columnOn (S : ℕ → Array K) (col : Column) (o : K) (hv : col.vars ≤ 36) {i : ℕ}
    (hi : i < 2 ^ col.vars) :
    polyAt (arrayStacks S) col (ofK (o + Spec.Membership.point i)) = ofK ((Prover.columnOn S col o).getD i 0) := by
  show polyAt (fun g y ↦ ofK ((S g).getD y 0)) col _ = _
  rw [polyAt_ofK (fun g y ↦ (S g).getD y 0), Prover.columnOn, Prover.valuesOn,
    ← gv_values hv o _ (by rw [Prover.columnWords, Array.size_ofFn]) hi, columnK]
  exact congrArg ofK (sum_congr rfl fun k hk ↦ by beta_reduce; rw [columnWords_getD S col (mem_range.mp hk)])

/-- A column of `v` variables at `ω_i`. -/
theorem polyAt_columnOn_tag (S : ℕ → Array K) {col : Column} {v : ℕ} (hcv : col.vars = v) (hv : v ≤ 36) {i : ℕ}
    (hi : i < 2 ^ v) : polyAt (arrayStacks S) col (ofK (tag i)) = ofK ((Prover.columnOn S col 0).getD i 0) := by
  subst hcv
  rw [← polyAt_columnOn S col 0 hv hi, zero_add, tag_eq_point]

/-- A column of `v` variables at `ω_(2^v + i)`. -/
theorem polyAt_columnOn_high (S : ℕ → Array K) {col : Column} {v : ℕ} (hcv : col.vars = v) (hv : v ≤ 36) {i : ℕ}
    (hi : i < 2 ^ v) :
    polyAt (arrayStacks S) col (ofK (tag (2 ^ v + i))) = ofK ((Prover.columnOn S col (tag (2 ^ v))).getD i 0) := by
  subst hcv
  rw [← polyAt_columnOn S col _ hv hi, ofK_tag_add (dvd_refl _) hi, tag_eq_point i, LeanVM.Parameters.ofK_add]

/-- Entry `k m + r` of arrays of `m` entries put one after the other. -/
theorem foldl_append_getD {m : ℕ} (F : ℕ → Array K) (hF : ∀ k, (F k).size = m) :
    ∀ {n k r : ℕ}, k < n → r < m → ((List.range n).foldl (fun acc k ↦ acc ++ F k) #[]).getD (k * m + r) 0 =
      (F k).getD r 0 := by
  have hsize : ∀ n, ((List.range n).foldl (fun acc k ↦ acc ++ F k) #[]).size = n * m := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.size_append, ih,
        hF, Nat.succ_mul]
  intro n
  induction n with
  | zero => intro k r hk; omega
  | succ n ih =>
    intro k r hk hr
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.getD_eq_getD_getElem?,
      Array.getElem?_append, hsize]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · have hlt : k * m + r < n * m :=
        lt_of_lt_of_le (Nat.add_lt_add_left hr _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk)
      rw [ite_eq_left hlt, ← Array.getD_eq_getD_getElem?, ih hk hr]
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ← Array.getD_eq_getD_getElem?]

/-- **A sweep** reads the column at `ω_(2^g + i)`. -/
theorem polyAt_sweep (S : ℕ → Array K) {g : ℕ} (col : Column) (hv : col.vars ≤ g) (hg : g ≤ 36) {i : ℕ}
    (hi : i < 2 ^ g) : polyAt (arrayStacks S) col (ofK (tag (2 ^ g + i))) = ofK ((Prover.sweep S g col).getD i 0) := by
  have hpos : 0 < 2 ^ col.vars := by positivity
  have hgv : 2 ^ g = 2 ^ (g - col.vars) * 2 ^ col.vars := by rw [← pow_add, Nat.sub_add_cancel hv]
  have hk : i / 2 ^ col.vars < 2 ^ (g - col.vars) := (Nat.div_lt_iff_lt_mul hpos).mpr (hgv ▸ hi)
  have hr : i % 2 ^ col.vars < 2 ^ col.vars := Nat.mod_lt _ hpos
  have hdvd : 2 ^ col.vars ∣ 2 ^ g + i / 2 ^ col.vars * 2 ^ col.vars :=
    dvd_add (pow_dvd_pow 2 hv) (dvd_mul_left _ _)
  rw [Prover.sweep, ← Nat.div_add_mod' i (2 ^ col.vars), foldl_append_getD _ (fun k ↦ size_columnOn S col _) hk hr,
    ← polyAt_columnOn S col _ (hv.trans hg) hr, ← tag_eq_point, LeanVM.Parameters.ofK_add, ← ofK_tag_add hdvd hr,
    add_assoc]

/-! ## Elements and fields -/

theorem limbsOn_map (T : ℕ → ℕ → E) (limbs : Limbs) (F : Column → Array K) (z : E) {i : ℕ}
    (h : ∀ c ∈ limbs, polyAt T c z = ofK ((F c).getD i 0)) :
    Prover.limbsOn (limbs.map F) i = limbsAt T limbs z := by
  unfold Prover.limbsOn limbsAt
  rw [List.zipIdx_map, List.map_map]
  congr 1
  refine List.map_congr_left fun ⟨c, j⟩ hcj ↦ ?_
  simp only [Function.comp_apply, Prod.map_apply, id_eq, h c (List.fst_mem_of_mem_zipIdx hcj)]

theorem fieldsAt_eq (S : ℕ → Array K) (L : Layout) (d : Draws E) (p : List E) :
    Prover.fieldsAt S L d.zeta p = fieldsAt (arrayStacks S) L d p := by
  simp only [Prover.fieldsAt, fieldsAt, wordsAt_eq]
  rfl

theorem fieldsT_eq (s : Setup) (S : ℕ → Array K) (α ζ z : E) :
    Prover.fieldsT S s.layout ζ z = fieldsT s (arrayStacks S) α ζ z := by
  rw [Prover.fieldsT, chain_eq]
  exact fieldsAt_eq S s.layout ⟨α, ζ, 0, 0, 0⟩ _

/-- The ratio `w_G / w_h` at the gate table's points, `Π_(h ≤ j < G) (1 + w_j)`. -/
theorem ratio_eq (t : E) (h g : ℕ) :
    (((Spec.Membership.chain t (g + 1)).drop h).take (g - h)).foldl (fun acc x ↦ acc * (1 + x)) 1 =
      ∏ j ∈ Ico h g, (1 + digitAt t j) := by
  rw [chain_eq, ← List.map_drop, ← List.map_take, List.range_eq_range', List.drop_range',
    List.take_range'_of_length_ge (by omega), zero_add, mul_one, List.range'_eq_map_range, List.map_map,
    List.foldl_map, Finset.prod_Ico_eq_prod_range, ← foldl_mul_range_one]
  rfl

/-! ## The values of `C2` -/

variable (S : ℕ → Array K) (α ζ : E)

/-- `b_X` at `ω_i`. The hypothesis on `X` is `C2Layout`'s. -/
theorem blockB_getD {X : Block}
    (hX : (∀ c ∈ X.b ++ X.q ++ X.value, c.vars = X.vars) ∧ X.sigma.vars = X.vars ∧ X.vars < 36) {i : ℕ}
    (hi : i < 2 ^ X.vars) : (Prover.blockB S α X).getD i 0 = bValue (arrayStacks S) α X i := by
  simp only [Prover.blockB]
  rw [getD_ofFn_lt _ _ hi, bValue, limbsOn_map (arrayStacks S) X.value _ _ fun c hc ↦
    polyAt_columnOn_tag S (hX.1 c (by simp [hc])) hX.2.2.le hi, polyAt_columnOn_tag S hX.2.1 hX.2.2.le hi]

/-- `q_X` at `β_v + ω_i`, with `b_X` read from `Sb` that the model reads from `T`. -/
theorem blockQ_getD (Sb : ℕ → Array K) {T : ℕ → ℕ → E} {X : Block}
    (hX : (∀ c ∈ X.b ++ X.q ++ X.value, c.vars = X.vars) ∧ X.sigma.vars = X.vars ∧ X.vars < 36)
    (hb : ∀ c ∈ X.b, polyAt T c = polyAt (arrayStacks Sb) c) {i : ℕ} (hi : i < 2 ^ X.vars) :
    (Prover.blockQ S α Sb X).getD i 0 = qValue (arrayStacks S) α T X i := by
  simp only [Prover.blockQ]
  rw [getD_ofFn_lt _ _ hi, qValue, limbsOn_map T X.b _ _ fun c hc ↦ by
      rw [hb c hc]; exact polyAt_columnOn_high Sb (hX.1 c (by simp [hc])) hX.2.2.le hi,
    limbsOn_map (arrayStacks S) X.value _ _ fun c hc ↦ polyAt_columnOn_high S (hX.1 c (by simp [hc])) hX.2.2.le hi,
    polyAt_columnOn_high S hX.2.1 hX.2.2.le hi]

/-- `b_T` at `ω_y`. -/
theorem shuffleB_getD (s : Setup) (hord : s.layout.records.ord.vars = s.layout.records.vars)
    (hm : s.layout.records.vars < 36) {y : ℕ} (hy : y < 2 ^ s.layout.records.vars) :
    (Prover.shuffleB S α ζ s.layout).getD y 0 = bShuffle s (arrayStacks S) α ζ y := by
  simp only [Prover.shuffleB]
  rw [getD_ofFn_lt _ _ hy, bShuffle, fieldsT_eq s S α, polyAt_columnOn_tag S hord hm.le hy]

/-- `q_T` at `β_m + ω_y`, with `b_T` read from `Sb` that the model reads from `T`. -/
theorem shuffleQ_getD (s : Setup) (Sb : ℕ → Array K) {T : ℕ → ℕ → E}
    (hbq : ∀ c ∈ s.layout.records.b ++ s.layout.records.q, c.vars = s.layout.records.vars)
    (hord : s.layout.records.ord.vars = s.layout.records.vars) (hm : s.layout.records.vars < 36)
    (hb : ∀ c ∈ s.layout.records.b, polyAt T c = polyAt (arrayStacks Sb) c) {y : ℕ}
    (hy : y < 2 ^ s.layout.records.vars) :
    (Prover.shuffleQ S α ζ Sb s.layout).getD y 0 = qShuffle s (arrayStacks S) α ζ T y := by
  simp only [Prover.shuffleQ]
  rw [getD_ofFn_lt _ _ hy, qShuffle, fieldsT_eq s S α, limbsOn_map T _ _ _ fun c hc ↦ by
      rw [hb c hc]; exact polyAt_columnOn_high Sb (hbq c (List.mem_append_left _ hc)) hm.le hy,
    polyAt_columnOn_high S hord hm.le hy]

/-- `Q_W` at `β_G + ω_i` is `I_0` with zero words in `C2`. -/
theorem gateQuotient_getD (L : Layout) (γ : E) (hG : L.gateVars ≤ 36)
    (hvars : ∀ c ∈ L.operands.flatten ++ L.masks ++ L.lanes, c.vars ≤ L.gateVars)
    (hq : ∀ c ∈ L.quotient, c.vars = L.gateVars) (hraw : ∀ c ∈ L.raw, c.vars = L.packs.log + 4) {i : ℕ}
    (hi : i < 2 ^ L.gateVars) :
    (Prover.gateQuotient S L γ).getD i 0 =
      gateIdentity (arrayStacks S) L ⟨α, ζ, γ, ofK (tag (2 ^ L.gateVars + i)), 0⟩ := by
  set g := L.gateVars
  set t := ofK (tag (2 ^ g + i))
  have hsw (c : Column) (hc : c.vars ≤ g) : ofK ((Prover.sweep S g c).getD i 0) = polyAt (arrayStacks S) c t :=
    (polyAt_sweep S c hc hG hi).symm
  have hop (x : ℕ) : Prover.limbsOn ((L.operands.getD x []).map fun c ↦ Prover.sweep S g c) i =
      limbsAt (arrayStacks S) (L.operands.getD x []) t :=
    limbsOn_map _ _ _ _ fun c hc ↦
      (hsw c (hvars c (List.mem_append_left _ (List.mem_append_left _ (mem_flatten_of_getD hc))))).symm
  have hdef (operand : Limbs) (ho : operand ∈ L.operands) (j : ℕ) : (operand.getD j default).vars ≤ g := by
    rw [List.getD_eq_getElem?_getD]
    cases h : operand[j]? with
    | none => exact Nat.zero_le _
    | some a => exact hvars a (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatten.mpr ⟨operand, ho, List.mem_of_getElem? h⟩)))
  have hlen : (coordinatesAt t (L.packs.log + 4)).length = L.packs.log + 4 := by
    rw [coordinatesAt, List.length_map, functionals_eq, List.length_map, List.length_range]
  have hrawv (raw : Column) (hr : raw ∈ L.raw) :
      Prover.kernelDot (Prover.eqKernel (Prover.coordinatesAt (functionals (L.packs.log + 4)) t))
        (fun k ↦ (Prover.columnWords S raw).getD k 0) = valuesAt (arrayStacks S) raw t := by
    rw [show Prover.kernelDot _ _ = Prover.wordsAt _ _ from rfl, wordsAt_eq, valuesAt, columnAt, hraw raw hr]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [hlen] at hk
    beta_reduce
    rw [columnWords_getD S raw (by rw [hraw raw hr]; exact mem_range.mp hk)]
    rfl
  simp only [Prover.gateQuotient, gateIdentity]
  rw [getD_ofFn_lt _ _ hi]
  dsimp only
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · rw [hop 0, hop 1, hop 2, hop 3]
  · rw [List.zipIdx_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun ⟨⟨mask, operand⟩, x⟩ h ↦ ?_)
    obtain ⟨hm, ho⟩ := List.of_mem_zip (List.fst_mem_of_mem_zipIdx h)
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [hsw mask (hvars mask (List.mem_append_left _ (List.mem_append_right _ hm))), hsw _ (hdef operand ho 1),
      hsw _ (hdef operand ho 2)]
  · rw [List.zipIdx_map, List.map_map, ratio_eq]
    refine congrArg List.sum (List.map_congr_left fun ⟨⟨lane, raw⟩, l⟩ h ↦ ?_)
    obtain ⟨hl, hr⟩ := List.of_mem_zip (List.fst_mem_of_mem_zipIdx h)
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [hsw lane (hvars lane (List.mem_append_right _ hl)), hrawv raw hr]
  · rw [chain_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_self g),
      Option.map_some, Option.getD_some, limbsOn_map _ _ _ _ fun c hc ↦ (hsw c (hq c hc).le).symm]

end Pi1.Proof.Honest

end
