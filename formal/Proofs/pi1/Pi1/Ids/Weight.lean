-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The bridge is legacy
-- `b928045d:formal/legacy/UniSound/UniSound/Ids/Bridges.lean`'s `WeightAtLinear`, on the code link's `weightAtE`.
module

public import Pi1.Ids.Combine

@[expose] public section

/-!
# `weightAtE` is a sum over its claim's terms

`weightAtE` reads its claim's terms through caches: the eq products of the rows (`cacheRowE`, by point id, length and
twist), of the slots' points (`cacheRowFromE`), the twisted points (`twistedPointE`), the selectors (`selectorE`, by
start and shifted offset) and the columns' sums (`weightPartE`). Every cache entry is the value it names
(`CacheOK`, `PartsOK`), given that the point has at most `64` coordinates (the selectors' fuel) and every limb's
variables are below `2^62` (the rows' keys apart from the slots'). So `weightAtE` is the sum of its terms'
contributions (`weightAtE_eq`), each its coefficient times the term's alone at its point: **`weightAtLinear`**.
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Pi1.Sound.Code

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: l, k, v, h => by
    by_cases hk : k = a
    · subst hk
      simp [List.lookup] at h
      simp [h]
    · have hb : (k == a) = false := by simp [hk]
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

/-! ## The values the caches name -/

/-- `1 + r`. -/
def opr (r : List E) : List E := r.map fun x ↦ 1 + x

/-- A point squared `k` times. -/
def sqIter : ℕ → List E → List E
  | 0, p => p
  | k + 1, p => (sqIter k p).map fun x ↦ x * x

/-- A row's eq product. -/
def rowProd (r pt : List E) (len : ℕ) : E :=
  (List.range len).foldl (fun product k ↦ product * ((opr r)[k]! + pt[k]!)) 1

/-- A slot point's eq product from coordinate `fr`. -/
def rowFromProd (r pt : List E) (fr : ℕ) : E :=
  (pt.zip ((opr r).drop fr)).foldl (fun acc (p, a) ↦ acc * (a + p)) 1

/-- A selector, uncached. -/
def selT (r : List E) : ℕ → ℕ → ℕ → E
  | _, _, 0 => 1
  | fr, offset, fuel + 1 =>
    if fr ≥ r.length then 1
    else (if offset.testBit fr then r[fr]! else 1 + r[fr]!) * selT r (fr + 1) offset fuel

/-- **A selector reads its offset's bits from its start, its fuel past the point's end.** -/
theorem selT_congr (r : List E) (fuel : ℕ) : ∀ (fuel' fr o o' : ℕ), o >>> fr = o' >>> fr → r.length ≤ fr + fuel →
    r.length ≤ fr + fuel' → selT r fr o fuel = selT r fr o' fuel' := by
  induction fuel with
  | zero =>
    intro fuel' fr o o' _ h1 _
    have e : ∀ o f, selT r fr o f = 1 := fun o f ↦ by
      cases f <;> simp [selT, show r.length ≤ fr by omega]
    rw [e, e]
  | succ k ih =>
    intro fuel' fr o o' h h1 h2
    by_cases hf : r.length ≤ fr
    · have e : ∀ o f, selT r fr o f = 1 := fun o f ↦ by cases f <;> simp [selT, hf]
      rw [e, e]
    · obtain ⟨k', rfl⟩ : ∃ k', fuel' = k' + 1 := ⟨fuel' - 1, by omega⟩
      have hb : o.testBit fr = o'.testBit fr := by
        have := congrArg (fun x ↦ Nat.testBit x 0) h
        simpa using this
      have hs : o >>> (fr + 1) = o' >>> (fr + 1) := by rw [Nat.shiftRight_add, Nat.shiftRight_add, h]
      simp only [selT, ge_iff_le, hf, ↓reduceIte, hb]
      rw [ih k' (fr + 1) o o' hs (by omega) (by omega)]

/-- **The caches hold what they name**: point ids `ptR` for the rows and twisted points, `ptF` for the slots. -/
structure CacheOK (r : List E) (ptR ptF : ℕ → List E) (c : EqCache E) : Prop where
  hr : c.r = r
  hopr : c.onePlusR = opr r
  htw : ∀ id k v, ((id, k), v) ∈ c.twisted → v = sqIter k (ptR id)
  hrows : ∀ id m tw v, ((id, m, tw), v) ∈ c.rows → (m < 2 ^ 63 → v = rowProd r (sqIter tw (ptR id)) m) ∧
    (2 ^ 63 ≤ m → v = rowFromProd r (ptF id) (2 ^ 64 - 1 - m))
  hsel : ∀ f s v, ((f, s), v) ∈ c.selectors → ∀ o fuel, o >>> f = s → r.length ≤ f + fuel → v = selT r f o fuel

theorem cacheNew_ok (r : List E) (ptR ptF : ℕ → List E) : CacheOK r ptR ptF (cacheNewE r) :=
  ⟨rfl, rfl, by simp [cacheNewE], by simp [cacheNewE], by simp [cacheNewE]⟩

section Caches

variable {r : List E} {ptR ptF : ℕ → List E}

theorem twisted_ok {c : EqCache E} (hc : CacheOK r ptR ptF c) (id : ℕ) : ∀ k,
    (twistedPointE c id (ptR id) k).1 = sqIter k (ptR id) ∧ CacheOK r ptR ptF (twistedPointE c id (ptR id) k).2
  | 0 => ⟨rfl, hc⟩
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := twisted_ok hc id k
    simp only [twistedPointE]
    rcases hl : c.twisted.lookup (id, k + 1) with _ | v
    · rcases hp : twistedPointE c id (ptR id) k with ⟨prev, c'⟩
      rw [hp] at ih1 ih2
      simp only at ih1 ih2 ⊢
      subst ih1
      refine ⟨rfl, ⟨ih2.hr, ih2.hopr, fun id' k' v hv ↦ ?_, ih2.hrows, ih2.hsel⟩⟩
      rcases List.mem_append.mp hv with hv | hv
      · exact ih2.htw _ _ _ hv
      · simp only [List.mem_singleton, Prod.mk.injEq] at hv
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
        rfl
    · exact ⟨hc.htw _ _ _ (lookup_mem hl), hc⟩

theorem cacheRow_ok {c : EqCache E} (hc : CacheOK r ptR ptF c) (id len tw : ℕ) (hlen : len < 2 ^ 63) :
    (cacheRowE c id (ptR id) len tw).1 = rowProd r (sqIter tw (ptR id)) len ∧
      CacheOK r ptR ptF (cacheRowE c id (ptR id) len tw).2 := by
  unfold cacheRowE
  rcases hl : c.rows.lookup (id, len, tw) with _ | v
  · obtain ⟨h1, h2⟩ := twisted_ok hc id tw
    rcases hp : twistedPointE c id (ptR id) tw with ⟨co, c'⟩
    rw [hp] at h1 h2
    simp only at h1 h2 ⊢
    subst h1
    have hrow : (List.range len).foldl (fun product k ↦ product * (c'.onePlusR[k]! + (sqIter tw (ptR id))[k]!)) 1 =
        rowProd r (sqIter tw (ptR id)) len := by rw [h2.hopr]; rfl
    refine ⟨hrow, ⟨h2.hr, h2.hopr, h2.htw, fun id' m tw' v hv ↦ ?_, h2.hsel⟩⟩
    rcases List.mem_append.mp hv with hv | hv
    · exact h2.hrows _ _ _ _ hv
    · simp only [List.mem_singleton, Prod.mk.injEq] at hv
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hv
      exact ⟨fun _ ↦ hrow, fun h ↦ absurd h (by omega)⟩
  · exact ⟨(hc.hrows _ _ _ _ (lookup_mem hl)).1 hlen, hc⟩

theorem cacheRowFrom_ok {c : EqCache E} (hc : CacheOK r ptR ptF c) (id fr : ℕ) (hfr : fr < 2 ^ 63) :
    (cacheRowFromE c id (ptF id) fr).1 = rowFromProd r (ptF id) fr ∧
      CacheOK r ptR ptF (cacheRowFromE c id (ptF id) fr).2 := by
  have hm : 2 ^ 64 - 1 - (2 ^ 64 - 1 - fr) = fr := by omega
  unfold cacheRowFromE
  dsimp only
  rcases hl : c.rows.lookup (id, 2 ^ 64 - 1 - fr, 0) with _ | v
  · refine ⟨by rw [hc.hopr]; rfl, ⟨hc.hr, hc.hopr, hc.htw, fun id' m tw' v hv ↦ ?_, hc.hsel⟩⟩
    rcases List.mem_append.mp hv with hv | hv
    · exact hc.hrows _ _ _ _ hv
    · simp only [List.mem_singleton, Prod.mk.injEq] at hv
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hv
      exact ⟨fun h ↦ absurd h (by omega), fun _ ↦ by rw [hm, hc.hopr]; rfl⟩
  · have := (hc.hrows _ _ _ _ (lookup_mem hl)).2 (by omega)
    rw [hm] at this
    exact ⟨this, hc⟩

theorem selector_ok {c : EqCache E} (hc : CacheOK r ptR ptF c) (offset : ℕ) : ∀ fuel fr, r.length ≤ fr + fuel →
    (selectorE c fr offset fuel).1 = selT r fr offset fuel ∧ CacheOK r ptR ptF (selectorE c fr offset fuel).2
  | 0, _, _ => ⟨rfl, hc⟩
  | fuel + 1, fr, h => by
    simp only [selectorE, hc.hr]
    by_cases hf : fr ≥ r.length
    · simp only [hf, ↓reduceIte]
      refine ⟨?_, hc⟩
      cases fuel <;> simp [selT, hf]
    · simp only [hf, ↓reduceIte]
      rcases hl : c.selectors.lookup (fr, offset >>> fr) with _ | v
      · obtain ⟨ih1, ih2⟩ := selector_ok hc offset fuel (fr + 1) (by omega)
        rcases hp : selectorE c (fr + 1) offset fuel with ⟨rest, c'⟩
        rw [hp] at ih1 ih2
        simp only at ih1 ih2 ⊢
        have hv : (if offset.testBit fr then c'.r[fr]! else 1 + c'.r[fr]!) * rest = selT r fr offset (fuel + 1) := by
          rw [ih1, ih2.hr]
          simp [selT, hf]
        refine ⟨hv, ⟨ih2.hr, ih2.hopr, ih2.htw, ih2.hrows, fun f s v hm o fuel' ho hfu ↦ ?_⟩⟩
        rcases List.mem_append.mp hm with hm | hm
        · exact ih2.hsel _ _ _ hm o fuel' ho hfu
        · simp only [List.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
          rw [hv]
          exact selT_congr r (fuel + 1) fuel' f offset o ho.symm (by omega) hfu
      · exact ⟨hc.hsel _ _ _ (lookup_mem hl) offset (fuel + 1) rfl (by omega), hc⟩

end Caches

/-! ## The columns' sums -/

/-- A column's variables (its first limb's). -/
def lv (L : StackLayout) (col : Column) : ℕ := ((L.limbs col).head?.map (·.2.1)).getD 0

/-- A limb's selector, times its basis element. -/
def limbVal (r : List E) (L : StackLayout) (col : Column) (x : ℕ × ℕ × ℕ) : E :=
  if x.1 = 0 then selT r (lv L col) x.2.2 64 else limbBasisE[x.1]! * selT r (lv L col) x.2.2 64

/-- A column's sum. -/
def partSum (r : List E) (L : StackLayout) (col : Column) : E := ((L.limbs col).map (limbVal r L col)).sum

/-- **The columns' sums so far are their sums.** -/
def PartsOK (r : List E) (L : StackLayout) (parts : List (Column × ℕ × E)) : Prop :=
  ∀ x ∈ parts, x.2.1 = lv L x.1 ∧ x.2.2 = partSum r L x.1

/-- `weightPart`'s step on a limb. -/
def limbStepE (vars : ℕ) (acc : E × EqCache E) : ℕ × ℕ × ℕ → E × EqCache E
  | (limb, _, offset) =>
    let (sum, cache) := acc
    let (selector, cache) := selectorE cache vars offset 64
    let v := if limb = 0 then selector else limbBasisE[limb]! * selector
    (sum + v, cache)

theorem limbFold_eq (L : StackLayout) (cache : EqCache E) (col : Column) :
    (L.limbs col).foldl (fun (acc : E × EqCache E) (x : ℕ × ℕ × ℕ) ↦
      (acc.1 + if x.1 = 0 then (selectorE acc.2 (((L.limbs col).head?.map (·.2.1)).getD 0) x.2.2 64).1
        else limbBasisE[x.1]! * (selectorE acc.2 (((L.limbs col).head?.map (·.2.1)).getD 0) x.2.2 64).1,
       (selectorE acc.2 (((L.limbs col).head?.map (·.2.1)).getD 0) x.2.2 64).2)) ((0 : E), cache) =
      (L.limbs col).foldl (limbStepE (lv L col)) (0, cache) := by
  refine congrArg (fun f ↦ List.foldl f ((0 : E), cache) (L.limbs col)) (funext fun acc ↦ funext fun x ↦ ?_)
  obtain ⟨limb, v, off⟩ := x
  obtain ⟨s, cc⟩ := acc
  simp only [limbStepE, lv]

theorem fold_add {α : Type} (P : EqCache E → Prop) (g : α → E) (f : E × EqCache E → α → E × EqCache E)
    (hf : ∀ acc x, P acc.2 → (f acc x).1 = acc.1 + g x ∧ P (f acc x).2) :
    ∀ (l : List α) (acc : E × EqCache E), P acc.2 → (l.foldl f acc).1 = acc.1 + (l.map g).sum ∧ P (l.foldl f acc).2
  | [], acc, h => ⟨by simp, h⟩
  | x :: l, acc, h => by
    obtain ⟨h1, h2⟩ := hf acc x h
    obtain ⟨h3, h4⟩ := fold_add P g f hf l (f acc x) h2
    refine ⟨?_, h4⟩
    rw [List.foldl_cons, h3, h1, List.map_cons, List.sum_cons]
    ring

theorem part_ok {r : List E} {ptR ptF : ℕ → List E} {c : EqCache E} (hc : CacheOK r ptR ptF c) {L : StackLayout}
    {parts : List (Column × ℕ × E)} (hp : PartsOK r L parts) (hr : r.length ≤ 64) (col : Column) :
    (weightPartE L limbBasisE parts c col).1 = (lv L col, partSum r L col) ∧
      PartsOK r L (weightPartE L limbBasisE parts c col).2.1 ∧
      CacheOK r ptR ptF (weightPartE L limbBasisE parts c col).2.2 := by
  unfold weightPartE
  rcases hf : parts.find? (·.1 == col) with _ | ⟨col', vars, sum⟩
  · have step : ∀ (acc : E × EqCache E) (x : ℕ × ℕ × ℕ), CacheOK r ptR ptF acc.2 →
        (limbStepE (lv L col) acc x).1 = acc.1 + limbVal r L col x ∧
          CacheOK r ptR ptF (limbStepE (lv L col) acc x).2 := by
      intro acc x hacc
      obtain ⟨limb, v, offset⟩ := x
      obtain ⟨s, cc⟩ := acc
      obtain ⟨h1, h2⟩ := selector_ok hacc offset 64 (lv L col) (by omega)
      simp only [limbStepE]
      rcases hs : selectorE cc (lv L col) offset 64 with ⟨sel, c'⟩
      rw [hs] at h1 h2
      simp only at h1 h2 ⊢
      refine ⟨?_, h2⟩
      subst h1
      rfl
    rw [hf]
    dsimp only
    rw [limbFold_eq L c col]
    obtain ⟨h1, h2⟩ := fold_add _ _ _ step (L.limbs col) (0, c) hc
    rcases hq : (L.limbs col).foldl (limbStepE (lv L col)) (0, c) with ⟨sum, c'⟩
    rw [hq] at h1 h2
    simp only at h1 h2 ⊢
    refine ⟨by rw [h1, zero_add]; rfl, fun x hx ↦ ?_, h2⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hp x hx
    · simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨rfl, by rw [h1, zero_add]; rfl⟩
  · have hm := List.mem_of_find?_eq_some hf
    have hb := List.find?_some hf
    simp only [beq_iff_eq] at hb
    subst hb
    obtain ⟨e1, e2⟩ := hp _ hm
    rw [hf]
    simp only at e1 e2 ⊢
    rw [e1, e2]
    exact ⟨rfl, hp, hc⟩

/-! ## Sums by key -/

/-- Adding `c` at key `k` (`weight_at`'s rows and slots). -/
def addKey {K : Type} [BEq K] [Inhabited K] (arr : Array (K × E)) (k : K) (c : E) : Array (K × E) :=
  match arr.findIdx? (·.1 == k) with
  | some i => arr.set! i (k, arr[i]!.2 + c)
  | none => arr.push (k, c)

theorem addKey_read {K : Type} [BEq K] [LawfulBEq K] [Inhabited K] (G : K → E) (arr : Array (K × E)) (k : K)
    (c : E) : ((addKey arr k c).toList.map fun x ↦ G x.1 * x.2).sum =
      (arr.toList.map fun x ↦ G x.1 * x.2).sum + G k * c := by
  unfold addKey
  split
  · rename_i i hi
    obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [beq_iff_eq] at hp
    rw [getElem!_pos arr i hlt]
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
    have := sum_map_set (fun x : K × E ↦ G x.1 * x.2) arr.toList i (k, arr[i].2 + c) (by simpa using hlt)
    simp only [Array.getElem_toList, hp] at this
    linear_combination this
  · simp [List.sum_append]

theorem addKey_mem {K : Type} [BEq K] [LawfulBEq K] [Inhabited K] (arr : Array (K × E)) (k : K) (c : E) :
    ∀ y ∈ (addKey arr k c).toList, y ∈ arr.toList ∨ y.1 = k := by
  intro y hy
  unfold addKey at hy
  split at hy
  · simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at hy
    rcases List.mem_or_eq_of_mem_set hy with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h])
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
    rcases hy with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h])

/-! ## A term's step -/

/-- `weight_at`'s step on a term of a column other than a `q_flock` slot. -/
def rowStep (L : StackLayout) (acc : WeightAcc) (col : Column) (p tw : ℕ) (c : E) : WeightAcc :=
  let ((vars, sum), parts, cache) := weightPartE L limbBasisE acc.2.2.2.1 acc.2.2.2.2 col
  (addKey acc.1 (p, vars, tw) (c * sum), acc.2.1, acc.2.2.1, parts, cache)

/-- `weight_at`'s step on a term of a `q_flock` slot. -/
def slotStep (claim : Combined E) (r : List E) (qv : ℕ) (acc : WeightAcc) (j p : ℕ) (c : E) : WeightAcc :=
  let slotBits := qv - (claim.points.getD p []).length
  let bits := (List.range slotBits).foldl (fun a b ↦
    a * (if j.testBit b then r[b]! else acc.2.2.2.2.onePlusR[b]!)) 1
  (acc.1, addKey acc.2.1 p (c * bits),
    if acc.2.2.1.any (·.1 == p) then acc.2.2.1 else acc.2.2.1 ++ [(p, slotBits)], acc.2.2.2.1, acc.2.2.2.2)

theorem termStep_row (claim : Combined E) (L : StackLayout) (r : List E) (qv : ℕ) (acc : WeightAcc) (col : Column)
    (p tw : ℕ) (c : E) (hcol : ∀ j, col ≠ .qflockSlot j) :
    weightTermStepE claim L r qv acc (col, p, tw, c) = rowStep L acc col p tw c := by
  obtain ⟨rows, slots, sbo, parts, cache⟩ := acc
  cases col <;> first | exact absurd rfl (hcol _) | rfl

theorem termStep_slot (claim : Combined E) (L : StackLayout) (r : List E) (qv : ℕ) (acc : WeightAcc) (j p tw : ℕ)
    (c : E) : weightTermStepE claim L r qv acc (.qflockSlot j, p, tw, c) = slotStep claim r qv acc j p c := by
  obtain ⟨rows, slots, sbo, parts, cache⟩ := acc
  rfl

/-! ## The terms' contributions -/

/-- A row's eq product (the ring's weight at the ring twist). -/
def rowVal (r rm pt : List E) (len tw : ℕ) : E :=
  if tw = ringTwist then Tower.ringWeightE (pt.take len) ((opr r).take len) rm else rowProd r (sqIter tw pt) len

/-- A slot's bits. -/
def bitsV (r : List E) (j sb : ℕ) : E :=
  (List.range sb).foldl (fun a b ↦ a * (if j.testBit b then r[b]! else (opr r)[b]!)) 1

/-- A slot point's factor. -/
def slotG (r : List E) (L : StackLayout) (pt : List E) : E :=
  rowFromProd r pt (lv L .qflock - pt.length) * partSum r L .qflock

/-- **A term's contribution** at its point. -/
def contrib (r rm : List E) (L : StackLayout) (col : Column) (pt : List E) (tw : ℕ) (c : E) : E :=
  match col with
  | .qflockSlot j => slotG r L pt * (c * bitsV r j (lv L .qflock - pt.length))
  | col => rowVal r rm pt (lv L col) tw * (c * partSum r L col)

theorem contrib_row (r rm : List E) (L : StackLayout) (col : Column) (pt : List E) (tw : ℕ) (c : E)
    (hcol : ∀ j, col ≠ .qflockSlot j) : contrib r rm L col pt tw c = rowVal r rm pt (lv L col) tw * (c * partSum r L col) := by
  cases col <;> first | exact absurd rfl (hcol _) | rfl

theorem contrib_linear (r rm : List E) (L : StackLayout) (col : Column) (pt : List E) (tw : ℕ) (c : E) :
    contrib r rm L col pt tw c = c * contrib r rm L col pt tw 1 := by
  cases col <;> simp only [contrib] <;> ring

/-- A row's factor. -/
def rowG (r rm : List E) (pt : ℕ → List E) (k : ℕ × ℕ × ℕ) : E := rowVal r rm (pt k.1) k.2.1 k.2.2

/-- The rows' reading. -/
def rowsRead (r rm : List E) (pt : ℕ → List E) (rows : Array ((ℕ × ℕ × ℕ) × E)) : E :=
  (rows.toList.map fun x ↦ rowG r rm pt x.1 * x.2).sum

/-- The slots' reading. -/
def slotsRead (r : List E) (L : StackLayout) (pt : ℕ → List E) (slots : Array (ℕ × E)) : E :=
  (slots.toList.map fun x ↦ (fun p ↦ slotG r L (pt p)) x.1 * x.2).sum

/-- **What `weight_at`'s accumulator holds.** -/
structure AccOK (r : List E) (L : StackLayout) (pt ptR ptF : ℕ → List E) (acc : WeightAcc) : Prop where
  cache : CacheOK r ptR ptF acc.2.2.2.2
  parts : PartsOK r L acc.2.2.2.1
  sbo : ∀ x ∈ acc.2.2.1, x.2 = lv L .qflock - (pt x.1).length
  slots : ∀ x ∈ acc.2.1.toList, ∃ b, (x.1, b) ∈ acc.2.2.1
  rows : ∀ x ∈ acc.1.toList, x.1.2.1 < 2 ^ 63

theorem lv_lt {L : StackLayout} (hL : LimbsSmall L) (col : Column) : lv L col < 2 ^ 62 := by
  unfold lv
  cases hl : L.limbs col with
  | nil => simp only [List.head?_nil, Option.map_none, Option.getD_none]; exact Nat.two_pow_pos 62
  | cons x l =>
    simp only [List.head?_cons, Option.map_some, Option.getD_some]
    exact hL col x (by rw [hl]; exact List.mem_cons_self)

section Terms

variable {claim : Combined E} {L : StackLayout} {r rm : List E} {pt ptR ptF : ℕ → List E}

theorem termStep_ok (hr : r.length ≤ 64) (hL : LimbsSmall L) (hpt : ∀ p, pt p = claim.points.getD p [])
    (acc : WeightAcc) (t : TermT) (h : AccOK r L pt ptR ptF acc) :
    AccOK r L pt ptR ptF (weightTermStepE claim L r (lv L .qflock) acc t) ∧
      rowsRead r rm pt (weightTermStepE claim L r (lv L .qflock) acc t).1 +
          slotsRead r L pt (weightTermStepE claim L r (lv L .qflock) acc t).2.1 =
        rowsRead r rm pt acc.1 + slotsRead r L pt acc.2.1 + contrib r rm L t.1 (pt t.2.1) t.2.2.1 t.2.2.2 := by
  obtain ⟨col, p, tw, c⟩ := t
  obtain ⟨rows, slots, sbo, parts, cache⟩ := acc
  by_cases hs : ∃ j, col = .qflockSlot j
  · obtain ⟨j, rfl⟩ := hs
    rw [termStep_slot]
    simp only [slotStep, ← hpt p]
    refine ⟨⟨h.cache, h.parts, fun x hx ↦ ?_, fun x hx ↦ ?_, h.rows⟩, ?_⟩
    · split_ifs at hx
      · exact h.sbo x hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact h.sbo x hx
        · rw [List.mem_singleton] at hx
          subst hx
          rfl
    · rcases addKey_mem _ _ _ x hx with hx | hx
      · obtain ⟨b, hb⟩ := h.slots x hx
        refine ⟨b, ?_⟩
        split_ifs
        · exact hb
        · exact List.mem_append_left _ hb
      · split_ifs with hany
        · obtain ⟨y, hy, hyp⟩ := List.any_eq_true.mp hany
          simp only [beq_iff_eq] at hyp
          exact ⟨y.2, by rw [hx, ← hyp]; exact hy⟩
        · exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr (by rw [hx]))⟩
    · simp only [slotsRead]
      rw [addKey_read (fun p ↦ slotG r L (pt p))]
      have hopr : cache.onePlusR = opr r := h.cache.hopr
      simp only [contrib, bitsV, hopr]
      ring
  · have hcol : ∀ j, col ≠ .qflockSlot j := fun j hj ↦ hs ⟨j, hj⟩
    rw [termStep_row _ _ _ _ _ _ _ _ _ hcol]
    obtain ⟨e1, e2, e3⟩ := part_ok h.cache h.parts hr col
    unfold rowStep
    rcases hw : weightPartE L limbBasisE parts cache col with ⟨⟨vars, sum⟩, parts', cache'⟩
    simp only [hw] at e1 e2 e3 ⊢
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    refine ⟨⟨e3, e2, h.sbo, h.slots, fun x hx ↦ ?_⟩, ?_⟩
    · rcases addKey_mem _ _ _ x hx with hx | hx
      · exact h.rows x hx
      · rw [hx]
        exact lt_trans (lv_lt hL col) (by norm_num)
    · simp only [rowsRead]
      rw [addKey_read, contrib_row _ _ _ _ _ _ _ hcol]
      simp only [rowG]
      ring

end Terms

/-! ## The rows and the slots -/

section Phases

variable {claim : Combined E} {L : StackLayout} {r rm : List E} {pt ptR ptF : ℕ → List E} {b : ℕ}

theorem rowPhase_ok (hptR : ∀ p, ptR (b + p) = claim.points.getD p []) (hpt : ∀ p, pt p = claim.points.getD p []) :
    ∀ (l : List ((ℕ × ℕ × ℕ) × E)) (acc : E × EqCache E), CacheOK r ptR ptF acc.2 → (∀ x ∈ l, x.1.2.1 < 2 ^ 63) →
      (l.foldl (weightRowStepE claim b rm) acc).1 = acc.1 + (l.map fun x ↦ rowG r rm pt x.1 * x.2).sum ∧
        CacheOK r ptR ptF (l.foldl (weightRowStepE claim b rm) acc).2
  | [], acc, h, _ => ⟨by simp, h⟩
  | x :: l, acc, h, hl => by
    have step : (weightRowStepE claim b rm acc x).1 = acc.1 + rowG r rm pt x.1 * x.2 ∧
        CacheOK r ptR ptF (weightRowStepE claim b rm acc x).2 := by
      obtain ⟨⟨p, len, tw⟩, s⟩ := x
      obtain ⟨total, cache⟩ := acc
      have hc : CacheOK r ptR ptF cache := h
      have hlen : len < 2 ^ 63 := hl _ List.mem_cons_self
      by_cases htw : tw = ringTwist
      · have hopr : cache.onePlusR = opr r := hc.hopr
        simp only [weightRowStepE, htw, ↓reduceIte, rowG, rowVal, ← hpt p, hopr]
        exact ⟨trivial, hc⟩
      · simp only [weightRowStepE, htw, ↓reduceIte, ← hptR p]
        obtain ⟨h1, h2⟩ := cacheRow_ok hc (b + p) len tw hlen
        rcases hq : cacheRowE cache (b + p) (ptR (b + p)) len tw with ⟨row, c'⟩
        rw [hq] at h1 h2
        simp only at h1 h2 ⊢
        refine ⟨?_, h2⟩
        rw [h1, hptR p, ← hpt p]
        simp only [rowG, rowVal, htw, ↓reduceIte]
    obtain ⟨h1, h2⟩ := step
    obtain ⟨h3, h4⟩ := rowPhase_ok hptR hpt l _ h2 (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
    refine ⟨?_, h4⟩
    rw [List.foldl_cons, h3, h1, List.map_cons, List.sum_cons]
    ring

theorem slotPhase_ok (hr : r.length ≤ 64) (hL : LimbsSmall L)
    (hptF : ∀ p, ptF (b + 1000 + p) = claim.points.getD p []) (hpt : ∀ p, pt p = claim.points.getD p [])
    (sbo : List (ℕ × ℕ)) (hsbo : ∀ y ∈ sbo, y.2 = lv L .qflock - (pt y.1).length) :
    ∀ (l : List (ℕ × E)) (acc : E × List (Column × ℕ × E) × EqCache E), CacheOK r ptR ptF acc.2.2 →
      PartsOK r L acc.2.1 → (∀ x ∈ l, ∃ bb, (x.1, bb) ∈ sbo) →
      (l.foldl (weightSlotStepE claim L b sbo) acc).1 = acc.1 + (l.map fun x ↦ slotG r L (pt x.1) * x.2).sum ∧
        PartsOK r L (l.foldl (weightSlotStepE claim L b sbo) acc).2.1 ∧
        CacheOK r ptR ptF (l.foldl (weightSlotStepE claim L b sbo) acc).2.2
  | [], acc, hc, hp, _ => ⟨by simp, hp, hc⟩
  | x :: l, acc, hc, hp, hl => by
    have step : (weightSlotStepE claim L b sbo acc x).1 = acc.1 + slotG r L (pt x.1) * x.2 ∧
        PartsOK r L (weightSlotStepE claim L b sbo acc x).2.1 ∧
        CacheOK r ptR ptF (weightSlotStepE claim L b sbo acc x).2.2 := by
      obtain ⟨p, s⟩ := x
      obtain ⟨total, parts, cache⟩ := acc
      have hc' : CacheOK r ptR ptF cache := hc
      have hp' : PartsOK r L parts := hp
      obtain ⟨e1, e2, e3⟩ := part_ok hc' hp' hr .qflock
      have hsb : ((sbo.find? (·.1 == p)).map (·.2)).getD 0 = lv L .qflock - (pt p).length := by
        obtain ⟨bb, hbb⟩ := hl _ List.mem_cons_self
        rcases hf : sbo.find? (·.1 == p) with _ | y
        · have := List.find?_eq_none.mp hf (p, bb) hbb
          simp at this
        · have hy := List.find?_some hf
          simp only [beq_iff_eq] at hy
          rw [hf]
          show y.2 = _
          rw [hsbo y (List.mem_of_find?_eq_some hf), hy]
      simp only [weightSlotStepE]
      rcases hw : weightPartE L limbBasisE parts cache .qflock with ⟨⟨vq, qs⟩, parts', c'⟩
      simp only [hw] at e1 e2 e3 ⊢
      simp only [Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      rw [hsb, ← hptF p]
      obtain ⟨f1, f2⟩ := cacheRowFrom_ok e3 (b + 1000 + p) (lv L .qflock - (pt p).length)
        (by have := lv_lt hL .qflock; omega)
      rcases hq : cacheRowFromE c' (b + 1000 + p) (ptF (b + 1000 + p)) (lv L .qflock - (pt p).length) with
        ⟨inst, c''⟩
      rw [hq] at f1 f2
      simp only at f1 f2 ⊢
      refine ⟨?_, e2, f2⟩
      rw [f1, hptF p, ← hpt p]
      simp only [slotG]
      ring
    obtain ⟨h1, h2, h3⟩ := step
    obtain ⟨h4, h5, h6⟩ := slotPhase_ok hr hL hptF hpt sbo hsbo l _ h3 h2
      (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
    refine ⟨?_, h5, h6⟩
    rw [List.foldl_cons, h4, h1, List.map_cons, List.sum_cons]
    ring

end Phases

/-! ## The sum over the terms -/

theorem weightAtE_def (claim : Combined E) (L : StackLayout) (r : List E) (b : ℕ) (rm : List E) :
    weightAtE claim L r b rm =
      (let acc := claim.terms.foldl (weightTermStepE claim L r (lv L .qflock)) (#[], #[], [], [], cacheNewE r)
      let rowsDone := acc.1.foldl (weightRowStepE claim b rm) (0, acc.2.2.2.2)
      (acc.2.1.foldl (weightSlotStepE claim L b acc.2.2.1) (rowsDone.1, acc.2.2.2.1, rowsDone.2)).1) := rfl

/-- **`weightAtE` is the sum of its terms' contributions**, at points of at most `64` coordinates. -/
theorem weightAtE_eq (claim : Combined E) (L : StackLayout) (r : List E) (b : ℕ) (rm : List E)
    (hr : r.length ≤ 64) (hL : LimbsSmall L) :
    weightAtE claim L r b rm =
      (claim.terms.map fun tm ↦ contrib r rm L tm.1 (claim.points.getD tm.2.1 []) tm.2.2.1 tm.2.2.2).sum := by
  obtain ⟨pt, hpt⟩ : ∃ pt : ℕ → List E, ∀ p, pt p = claim.points.getD p [] := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨ptR, hptR⟩ : ∃ ptR : ℕ → List E, ∀ p, ptR (b + p) = claim.points.getD p [] :=
    ⟨fun id ↦ claim.points.getD (id - b) [], fun p ↦ by simp⟩
  obtain ⟨ptF, hptF⟩ : ∃ ptF : ℕ → List E, ∀ p, ptF (b + 1000 + p) = claim.points.getD p [] :=
    ⟨fun id ↦ claim.points.getD (id - b - 1000) [], fun p ↦ by
      show claim.points.getD (b + 1000 + p - b - 1000) [] = _
      rw [show b + 1000 + p - b - 1000 = p by omega]⟩
  have hterm : ∀ (l : List TermT) (acc : WeightAcc), AccOK r L pt ptR ptF acc →
      AccOK r L pt ptR ptF (l.foldl (weightTermStepE claim L r (lv L .qflock)) acc) ∧
        rowsRead r rm pt (l.foldl (weightTermStepE claim L r (lv L .qflock)) acc).1 +
            slotsRead r L pt (l.foldl (weightTermStepE claim L r (lv L .qflock)) acc).2.1 =
          rowsRead r rm pt acc.1 + slotsRead r L pt acc.2.1 +
            (l.map fun tm ↦ contrib r rm L tm.1 (pt tm.2.1) tm.2.2.1 tm.2.2.2).sum := by
    intro l
    induction l with
    | nil => intro acc h; exact ⟨h, by simp⟩
    | cons t l ih =>
      intro acc h
      obtain ⟨h1, h2⟩ := termStep_ok (rm := rm) hr hL hpt acc t h
      obtain ⟨h3, h4⟩ := ih _ h1
      refine ⟨h3, ?_⟩
      rw [List.foldl_cons, h4, h2, List.map_cons, List.sum_cons]
      ring
  have h0 : AccOK r L pt ptR ptF (#[], #[], [], [], cacheNewE r) :=
    ⟨cacheNew_ok r ptR ptF, by simp [PartsOK], by simp, by simp, by simp⟩
  obtain ⟨hA, hR⟩ := hterm claim.terms _ h0
  rw [weightAtE_def]
  generalize claim.terms.foldl (weightTermStepE claim L r (lv L .qflock)) (#[], #[], [], [], cacheNewE r) = A at hA hR
  dsimp only
  simp only [← Array.foldl_toList]
  obtain ⟨r1, r2⟩ := rowPhase_ok (rm := rm) hptR hpt A.1.toList (0, A.2.2.2.2) hA.cache (fun x hx ↦ hA.rows x hx)
  generalize A.1.toList.foldl (weightRowStepE claim b rm) (0, A.2.2.2.2) = RD at r1 r2
  obtain ⟨s1, -⟩ := slotPhase_ok hr hL hptF hpt A.2.2.1 hA.sbo A.2.1.toList (RD.1, A.2.2.2.1, RD.2) r2 hA.parts
    (fun x hx ↦ hA.slots x hx)
  rw [s1, r1]
  have hpt' : pt = fun p ↦ claim.points.getD p [] := funext hpt
  subst hpt'
  simp only [rowsRead, slotsRead, List.map_nil, List.sum_nil, add_zero] at hR
  linear_combination hR

/-- **`weightAtLinear`**: the bridge `WeightAtLinear` holds. -/
theorem weightAtLinear : WeightAtLinear := by
  intro claim L r b rm hr hL
  rw [weightAtE_eq claim L r b rm hr hL]
  congr 1
  refine List.map_congr_left fun tm _ ↦ ?_
  rw [weightAtE_eq _ L r 0 rm hr hL]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.getD_cons_zero]
  exact contrib_linear _ _ _ _ _ _ _

/-- info: 'Pi1.Ids.weightAtLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Ids.weightAtLinear

end Pi1.Ids

end
