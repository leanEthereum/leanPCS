-- New here: on the honest run, the values the verifier's claims claim are the data's, read through the layouts.
module

public import Membership.Zk.Compose.EndClose.Close
public import Membership.Zk.Compose.Coupling.Deployed
public import Membership.Completeness.Quotient
public import Membership.Completeness.Cells

/-!
# The claimed values are the data's

On the honest run of `hybT2`, where the verifier's claims are `claimsAt` at the prover's `α ∉ alphaBad` and `s` and
the revealed values of the witness's columns, `T`'s data exists and the values the witness and copy claims claim are
the data's at `W`'s and `T`'s data points (`claims_good`, given the evaluated `wiringCheck`), as `ZkLayout.value` of
`W`'s and `T`'s layouts reads them. Completeness's algebra (`Completeness.consistentHonest`,
`Completeness.holds_of_consistentAt`) gives the claims of the committed tables (`wWords`, `tWords`); the layouts'
`layoutEval` and points (`w_isWLayout`, `t_isTLayout`) read them as the data's values.

* `tTable_congr_word`, `tDataOf_word`: `T`'s table reads its data through `TData.word`, which the words `tWordsOf`
  keep;
* `wTable_zero`, `tTable_zero`: the layouts' tables with zero masks are `wWords`, `tWords`;
* `wValue_eq`, `tValue_eq`: the layouts' values at the claims' data points are the tables' at the claims' points.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)

/-! ## `T`'s table and its data -/

/-- **`T`'s table reads its data through `TData.word`** at slots `f < 3` and in-group positions. -/
theorem tTable_congr_word (m : Nat) {dt dt' : TData} (masks : Nat → Nat → Array K)
    (h : ∀ f g x, f < 3 → x < 2 ^ kernelBits m → dt.word m f g x = dt'.word m f g x) :
    tTable m dt masks = tTable m dt' masks := by
  unfold tTable
  refine congrArg (Array.ofFn (n := 2 ^ (m + 4))) (funext fun i ↦ ?_)
  dsimp only
  by_cases hf : i.val / 2 ^ kernelBits m % 4 = 3
  · simp only [hf, ↓reduceIte]
  · rw [h]
    · omega
    · exact Nat.mod_lt _ (by positivity)

/-- An entry of an array of a function, below its size. -/
theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) {i : Nat} (h : i < n) (d : α) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- `T`'s words of some data, read back at a column's word. -/
theorem tWordsOf_getD (d : TData) {i : Nat} (hi : i < 9 * 2 ^ 23) :
    (tWordsOf (some d)).toArray.getD i 0 =
      ((d.columns.getD (i / 2 ^ 23 / 3) #[]).getD (i / 2 ^ 23 % 3) #[]).getD (i % 2 ^ 23) 0 := by
  have hi' : i < tDataLen := by unfold tDataLen; rw [Membership.Zk.T.kernelBits_t]; omega
  unfold tWordsOf
  rw [Vector.toArray_ofFn, getD_ofFn _ hi']
  simp only [Membership.Zk.T.kernelBits_t, show (20 : ℕ) + 3 = 23 from rfl]
  split_ifs
  rfl

/-- `T`'s words of some data, read back at `B₁`'s limbs. -/
theorem tWordsOf_getD_b1 (d : TData) {l : Nat} (hl : l < 3) :
    (tWordsOf (some d)).toArray.getD (9 * 2 ^ 23 + l) 0 = d.b1.getD l 0 := by
  have hi' : 9 * 2 ^ 23 + l < tDataLen := by unfold tDataLen; rw [Membership.Zk.T.kernelBits_t]; omega
  unfold tWordsOf
  rw [Vector.toArray_ofFn, getD_ofFn _ hi']
  simp only [Membership.Zk.T.kernelBits_t, show (20 : ℕ) + 3 = 23 from rfl]
  split_ifs with h
  · exact absurd h (by omega)
  · rw [Nat.add_sub_cancel_left]
    rfl

theorem slotLimb_lt (f : Nat) : slotLimb f < 3 := by unfold slotLimb; split_ifs <;> omega

/-- `tDataOf` reads a column's limb's word at its position. -/
theorem tDataOf_getD (words : Array K) {col limb w : Nat} (hc : col < 3) (hl : limb < 3)
    (hw : w < 2 ^ (kernelBits tKernel + 3)) :
    (((tDataOf words).columns.getD col #[]).getD limb #[]).getD w 0 =
      words.getD ((3 * col + limb) * 2 ^ (kernelBits tKernel + 3) + w) 0 := by
  unfold tDataOf
  rw [getD_ofFn _ hc, getD_ofFn _ hl, getD_ofFn _ hw]

/-- `tDataOf` reads `B₁`'s limbs after the columns. -/
theorem tDataOf_getD_b1 (words : Array K) {l : Nat} (hl : l < 3) :
    (tDataOf words).b1.getD l 0 = words.getD (9 * 2 ^ (kernelBits tKernel + 3) + l) 0 := by
  unfold tDataOf
  rw [getD_ofFn _ hl]

/-- **The words `tWordsOf` keep `T`'s data** as `T`'s table reads it. -/
theorem tDataOf_word (d : TData) {f g x : Nat} (hx : x < 2 ^ 20) :
    (tDataOf (tWordsOf (some d)).toArray).word tKernel f g x = d.word tKernel f g x := by
  have hs := slotLimb_lt f
  have hk : kernelBits tKernel + 3 = 23 := by rw [Membership.Zk.T.kernelBits_t]
  unfold TData.word
  rw [Membership.Zk.T.kernelBits_t]
  split_ifs with hg hb
  · have hidx : (3 * (g / 8) + slotLimb f) * 2 ^ 23 + ((g % 8) * 2 ^ 20 + x) < 9 * 2 ^ 23 := by omega
    have hread := tWordsOf_getD d hidx
    have e1 : ((3 * (g / 8) + slotLimb f) * 2 ^ 23 + ((g % 8) * 2 ^ 20 + x)) / 2 ^ 23 / 3 = g / 8 := by omega
    have e2 : ((3 * (g / 8) + slotLimb f) * 2 ^ 23 + ((g % 8) * 2 ^ 20 + x)) / 2 ^ 23 % 3 = slotLimb f := by omega
    have e3 : ((3 * (g / 8) + slotLimb f) * 2 ^ 23 + ((g % 8) * 2 ^ 20 + x)) % 2 ^ 23 = (g % 8) * 2 ^ 20 + x := by
      omega
    rw [e1, e2, e3] at hread
    have h23 : (g % 8) * 2 ^ 20 + x < 2 ^ 23 := by clear hread e1 e2 e3 hidx; omega
    have hw : (g % 8) * 2 ^ 20 + x < 2 ^ (kernelBits tKernel + 3) := hk ▸ h23
    rw [← hread, tDataOf_getD _ (show g / 8 < 3 by omega) hs hw, hk]
  · rw [← tWordsOf_getD_b1 d hs, tDataOf_getD_b1 _ hs, hk]
  · rfl

/-- `T`'s table of the words of some data is its table of the data. -/
theorem tTable_tWordsOf (d : TData) (masks : Nat → Nat → Array K) :
    tTable tKernel (tDataOf (tWordsOf (some d)).toArray) masks = tTable 24 d masks :=
  tTable_congr_word tKernel masks fun _ _ _ _ hx ↦ tDataOf_word d (by
    rw [Membership.Zk.T.kernelBits_t] at hx; exact hx)

/-- **`T`'s layout's table of some data's words with zero masks is `tWords`.** -/
theorem tTable_zero (d : TData) :
    @ZkLayout.table tZkLayout tDataVars (tWordsOf (some d)) (Vector.replicate _ 0) =
      Membership.Completeness.tWords d
        (tMaskWords tKernel (Vector.replicate (2 ^ (tDataVars + 2)) (0 : K)).toArray) := by
  have h := @IsTLayout.table tZkLayout Membership.Zk.T.t_isTLayout (tWordsOf (some d)) (Vector.replicate _ 0)
  rw [tTable_tWordsOf] at h
  rw [Membership.Completeness.tWords_eq, ← toWords_toArray (@ZkLayout.table tZkLayout tDataVars (tWordsOf (some d))
    (Vector.replicate _ 0)), h]
  rfl

/-! ## `W`'s table -/

/-- The words of an array of `2^n` words are the array. -/
theorem toWords_toArray_of_size {n : Nat} {A : Array K} (h : A.size = 2 ^ n) : (toWords n A).toArray = A := by
  apply Array.ext
  · simp [toWords, h]
  · intro i h1 h2
    simp [toWords, Array.getD_eq_getD_getElem?, h2]

/-- **`W`'s layout's table of the columns' data with zero masks is `wWords`.** -/
theorem wTable_zero (cols : Columns) (hu : cols.uC = coefficients 23 0 cols.u) (hv : cols.vC = coefficients 23 0 cols.v)
    (hus : cols.u.size = 2 ^ 23) (hvs : cols.v.size = 2 ^ 23) :
    @ZkLayout.table wZkLayout wDataVars (wDataOf cols) (Vector.replicate _ 0) =
      Membership.Completeness.wWords cols.u cols.v
        (wMaskLow (wDataVars + 2) (Vector.replicate (2 ^ (wDataVars + 2)) (0 : K)).toArray)
        (wMaskHigh (wDataVars + 2) (Vector.replicate (2 ^ (wDataVars + 2)) (0 : K)).toArray) := by
  have h := @IsWLayout.table wZkLayout Membership.Zk.W.w_isWLayout (wDataOf cols) (Vector.replicate _ 0)
  have hd : (wDataOf cols).toArray = coefficients 23 0 cols.u ++ coefficients 23 0 cols.v := by
    have h1 := Membership.Completeness.coefficients23_size cols.u hus
    have h2 := Membership.Completeness.coefficients23_size cols.v hvs
    rw [wDataOf, hu, hv]
    exact toWords_toArray_of_size (by rw [Array.size_append, h1, h2]; rfl)
  rw [hd] at h
  rw [Membership.Completeness.wWords_eq, ← toWords_toArray (@ZkLayout.table wZkLayout wDataVars (wDataOf cols)
    (Vector.replicate _ 0)), h]
  rfl

/-! ## The values at the claims' points -/

/-- A point read from a list of its length is the list. -/
theorem toPoint_toList {n : Nat} {l : List E} (h : l.length = n) : (toPoint n l).toList = l := by
  apply List.ext_getElem
  · simp [toPoint, h]
  · intro i h1 h2
    simp [toPoint, List.getElem?_eq_getElem h2]

/-- `W`'s data point of an embedded point is the point. -/
theorem wPointOf_embedPoint {q : List E} (hq : q.length = 24) : (wPointOf (embedPoint q)).toList = q := by
  have he : embedPoint q = q.take 19 ++ ([1, 0] ++ q.drop 19) := by
    simp [embedPoint, hq, inLane, laneFold]
  have hl : (embedPoint q).take 19 ++ (embedPoint q).drop 21 = q := by
    rw [he]
    simp [List.drop_append, hq, List.drop_eq_nil_of_le]
  unfold wPointOf
  rw [hl]
  exact toPoint_toList (by rw [hq]; rfl)

/-- **`W`'s layout's value at the data point of an embedded point** is the table's at the point. -/
theorem wValue_eq (cols : Columns) (hu : cols.uC = coefficients 23 0 cols.u) (hv : cols.vC = coefficients 23 0 cols.v)
    (hus : cols.u.size = 2 ^ 23) (hvs : cols.v.size = 2 ^ 23) {q : List E} (hq : q.length = 24) :
    @ZkLayout.value wZkLayout wDataVars (wDataOf cols) (wPointOf (embedPoint q)) =
      evalWords (Membership.Completeness.wWords cols.u cols.v
        (wMaskLow (wDataVars + 2) (Vector.replicate (2 ^ (wDataVars + 2)) (0 : K)).toArray)
        (wMaskHigh (wDataVars + 2) (Vector.replicate (2 ^ (wDataVars + 2)) (0 : K)).toArray)) (embedPoint q) := by
  have h := @ZkLayoutFacts.layoutEval wZkLayout Membership.Zk.W.w_facts wDataVars Spec.Frame.logInvRate ⟨rfl, rfl⟩
    (wDataOf cols) (Vector.replicate _ 0) (wPointOf (embedPoint q))
  rw [← h, wTable_zero cols hu hv hus hvs, @IsWLayout.point wZkLayout Membership.Zk.W.w_isWLayout,
    wPointOf_embedPoint hq]
  rfl

/-- A point read from a list one shorter is the list and `0`. -/
theorem toPoint_toList_pad {n : Nat} {l : List E} (h : l.length + 1 = n) : (toPoint n l).toList = l ++ [0] := by
  apply List.ext_getElem
  · simp [toPoint, h]
  · intro i h1 h2
    simp only [toPoint, Vector.toList_ofFn, List.getElem_ofFn]
    by_cases hi : i < l.length
    · rw [List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]
    · have hi' : i = l.length := by simp at h2; omega
      subst hi'
      simp

/-- **`T`'s data point of a copy claim's point**, read back by `T`'s layout, is the point. -/
theorem tEmbed_tPointOf {p : List E} (hp : p.length = 23) (e0 e1 z k : E)
    (he : (e0, e1) = limbCoordinates.1) :
    tEmbedPoint (tPointOf (p.take 20 ++ [e0, e1, 0] ++ p.drop 20 ++ [z, k])).toList =
      p.take 20 ++ [e0, e1, 0] ++ p.drop 20 ++ [z, k] := by
  have h20 : (p.take 20).length = 20 := by simp [hp]
  have hd : (p.drop 20 ++ [z, k]).length = 5 := by simp [hp]
  have e : p.take 20 ++ [e0, e1, 0] ++ p.drop 20 ++ [z, k] = (p.take 20 ++ [e0, e1, 0]) ++ (p.drop 20 ++ [z, k]) := by
    simp only [List.append_assoc]
  have l1 : (p.take 20 ++ [e0, e1, 0]).length = 23 := by simp [h20]
  have hl : (p.take 20 ++ [e0, e1, 0] ++ p.drop 20 ++ [z, k]).take 20 ++
      (p.take 20 ++ [e0, e1, 0] ++ p.drop 20 ++ [z, k]).drop 23 = p ++ [z, k] := by
    rw [e, List.drop_left' l1, List.take_append_of_le_length (by omega), List.take_left' h20, ← List.append_assoc,
      List.take_append_drop]
  have hq : (tPointOf (p.take 20 ++ [e0, e1, 0] ++ p.drop 20 ++ [z, k])).toList =
      p.take 20 ++ ((p.drop 20 ++ [z, k]) ++ [0]) := by
    unfold tPointOf
    rw [hl, toPoint_toList_pad (by simp [hp, tDataVars, logRows])]
    conv_lhs => rw [← List.take_append_drop 20 p]
    simp only [List.append_assoc]
  have hc : limbCoordinates.1.1 = e0 ∧ limbCoordinates.1.2 = e1 := by rw [← he]; exact ⟨rfl, rfl⟩
  unfold tEmbedPoint
  rw [Membership.Zk.T.kernelBits_t, hc.1, hc.2, hq]
  dsimp only
  rw [List.take_left' h20, List.drop_left' h20, show (25 : ℕ) - 20 = 5 from rfl, List.take_left' hd, e]

/-- **`T`'s layout's value at the data point of a copy claim's point** is the table's at the point. -/
theorem tValue_eq (d : TData) {p : List E} (hp : p.length = 23) (e0 e1 z k : E) (he : (e0, e1) = limbCoordinates.1) :
    @ZkLayout.value tZkLayout tDataVars (tWordsOf (some d))
        (tPointOf (p.take 20 ++ [e0, e1, 0] ++ p.drop 20 ++ [z, k])) =
      evalWords (Membership.Completeness.tWords d
        (tMaskWords tKernel (Vector.replicate (2 ^ (tDataVars + 2)) (0 : K)).toArray))
        (p.take 20 ++ [e0, e1, 0] ++ p.drop 20 ++ [z, k]) := by
  show evalWords (@ZkLayout.table tZkLayout tDataVars (tWordsOf (some d)) (Vector.replicate _ 0)) _ = _
  rw [tTable_zero, Membership.Zk.T.t_point, tEmbed_tPointOf hp e0 e1 z k he]
  rfl

/-! ## The claims -/

/-- The witness claim's point of `claimsAt` is an embedded point of `24` coordinates, and the copy claim's is `T`'s
shape of `23` coordinates with the limb coordinates and two more. -/
theorem claims_points {words : List K} {α s t r x c sum nU nV : E} {cl : Claims}
    (h : claimsAt logRows words α s t r x c sum nU nV = some cl) :
    (∃ q : List E, q.length = 24 ∧ cl.witness.point = embedPoint q) ∧
      ∃ (p : List E) (z k : E), p.length = 23 ∧
        cl.copy.point = p.take 20 ++ [limbCoordinates.1.1, limbCoordinates.1.2, 0] ++ p.drop 20 ++ [z, k] := by
  rw [Membership.Claims.claimsAt_eq] at h
  split_ifs at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨⟨_, by simp, rfl⟩, ⟨_, _, _, by simp, rfl⟩⟩

/-- **On the honest run, the claims claim the data's values.** For a well-formed statement and a witness in the
relation, with the padding words `pad`: where `claimsAt` returns claims at the prover's `α ∉ alphaBad`, its `s`, and
the revealed values of the witness's columns, `T`'s data exists and the values the witness and copy claims claim are
the data's at `W`'s and `T`'s data points, as their layouts read them (given the evaluated `wiringCheck`). -/
theorem claims_good (hW : Membership.Completeness.wiringCheck = true) {st : Statement} {w : Witness}
    (hrel : Relation st w) (pad : Array K) {α s t r : E} {cl : Claims} (hα : α ∉ Membership.Completeness.alphaBad)
    {X C S NU NV : E}
    (hrv : revealedAt deployedIndex (columnsFrom w pad).uC (columnsFrom w pad).vC s = [X, C, S, NU, NV])
    (hcl : claimsAt logRows st.words α s t r X C S NU NV = some cl) :
    (tDataAt st (columnsFrom w pad) α).isSome ∧
      @ZkLayout.value wZkLayout wDataVars (wDataOf (columnsFrom w pad)) (wPointOf cl.witness.point) =
        cl.witness.value ∧
      @ZkLayout.value tZkLayout tDataVars (tWordsOf (tDataAt st (columnsFrom w pad) α)) (tPointOf cl.copy.point) =
        cl.copy.value := by
  have hcu : (columnsFrom w pad).u = (columnsOf deployedIndex (cells deployedIndex.circuit w) pad).1 := by
    simp only [columnsFrom]
  have hcv : (columnsFrom w pad).v = (columnsOf deployedIndex (cells deployedIndex.circuit w) pad).2 := by
    simp only [columnsFrom]
  have hus : (columnsFrom w pad).u.size = 2 ^ 23 := by
    rw [hcu]; exact Membership.Completeness.cols_fst_size _ _
  have hvs : (columnsFrom w pad).v.size = 2 ^ 23 := by
    rw [hcv]; exact Membership.Completeness.cols_snd_size _ _
  set cols := columnsFrom w pad with hcols
  have hu : cols.uC = coefficients 23 0 cols.u := by
    simp only [hcols, columnsFrom, Membership.Completeness.vars_sub_one]
  have hv : cols.vC = coefficients 23 0 cols.v := by
    simp only [hcols, columnsFrom, Membership.Completeness.vars_sub_one]
  have hrev := Membership.Completeness.revealedAt_eq cols.u cols.v s
  rw [← hu, ← hv, hrv] at hrev
  simp only [List.cons.injEq] at hrev
  obtain ⟨hX, hC, hS, hNU, hNV, -⟩ := hrev
  have hsat := Membership.Completeness.sat_msg₁ Membership.Completeness.sat_honest hrel pad
  rw [← Membership.Completeness.deployedIndex_circuit, ← hcu, ← hcv] at hsat
  obtain ⟨d, hd, hcons⟩ := Membership.Completeness.consistentHonest hW st cols.u cols.v hus hvs hsat α hα
  have htd : tDataAt st cols α = some d := by
    rw [← hd]
    simp only [tDataAt, Membership.Completeness.tData, Membership.Completeness.vars_sub_one,
      Membership.Completeness.sigmaTop, hcols, columnsFrom]
  set W := Membership.Completeness.wWords cols.u cols.v
    (wMaskLow (wDataVars + 2) (Vector.replicate (2 ^ (wDataVars + 2)) (0 : K)).toArray)
    (wMaskHigh (wDataVars + 2) (Vector.replicate (2 ^ (wDataVars + 2)) (0 : K)).toArray) with hW_def
  set T := Membership.Completeness.tWords d
    (tMaskWords tKernel (Vector.replicate (2 ^ (tDataVars + 2)) (0 : K)).toArray) with hT_def
  have hRW : (Membership.Claims.readW Membership.F0.wiring W).1 = Membership.Completeness.msg₁ cols.u cols.v :=
    Membership.Completeness.readW_wWords _ _ hus hvs _ _
  have hRT : (Membership.Claims.readT Membership.F0.wiring T).1 = Membership.Completeness.msg₂ d :=
    Membership.Completeness.readT_tWords _ _
  have hat : Membership.F1.ConsistentAt5 y3 (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma)
      (Membership.F0.stmtOf st) (Membership.Claims.readW Membership.F0.wiring W).1
      (Membership.Claims.readT Membership.F0.wiring T).1 α s := by
    rw [hRW, hRT]
    unfold Membership.F1.ConsistentAt5
    rw [hcons, Polynomial.eval_zero]
  obtain ⟨hHW, -, hHT⟩ := Membership.Completeness.holds_of_consistentAt W T hcl (by rw [hRW, hX])
    (by rw [hRW, hC]) (by rw [hRW, hS]) hNU hNV hat
  obtain ⟨⟨q, hq, hwp⟩, ⟨p, z, k, hp, htp⟩⟩ := claims_points hcl
  refine ⟨by rw [htd]; rfl, ?_, ?_⟩
  · rw [hwp, wValue_eq cols hu hv hus hvs hq, ← hwp]
    exact hHW
  · rw [htd, htp, tValue_eq d hp limbCoordinates.1.1 limbCoordinates.1.2 z k rfl, ← htp]
    exact hHT

/-- info: 'Membership.Zk.Compose.claims_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms claims_good

end Membership.Zk.Compose

end
