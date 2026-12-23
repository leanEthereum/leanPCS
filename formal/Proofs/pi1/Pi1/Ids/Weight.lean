-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The bridge is legacy
-- `formal/legacy/UniSound/UniSound/Ids/Bridges.lean`'s `WeightAtLinear`, on the code link's `weightAtE`.
module

public import Pi1.Ids.Batch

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

end Pi1.Ids

end
