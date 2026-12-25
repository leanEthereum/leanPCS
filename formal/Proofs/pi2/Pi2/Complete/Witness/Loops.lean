module

public import Pi2.Complete.Witness.Check
import Base.Facts

/-!
# π2's honest witness: the plan's loops

`Plan.words` is a fold pushing each value's word in value order (`words_getD`: value `v`'s word is `stepWord` on the
words before it); `Plan.witness` a fold setting each creation position's final position
(`witness_getD`: at final position `k`, the word of the value `k` pulls, `pullF`, given `rowsOk`).
-/

@[expose] public section

namespace Pi2.Complete

open LeanVM.Parameters Spec Spec.Pi2 Spec.Pi2.Compile Pi2.Circuit

/-! ## Folds -/

/-- The fold pushing `f a v` for `v < n`. -/
def pushFold (f : Array K → Nat → K) (n : Nat) : Array K := (List.range n).foldl (fun a v ↦ a.push (f a v)) #[]

theorem pushFold_succ (f : Array K → Nat → K) (n : Nat) :
    pushFold f (n + 1) = (pushFold f n).push (f (pushFold f n) n) := by
  unfold pushFold; rw [List.range_succ, List.foldl_append]; rfl

theorem pushFold_size (f : Array K → Nat → K) : ∀ n, (pushFold f n).size = n
  | 0 => rfl
  | n + 1 => by rw [pushFold_succ, Array.size_push, pushFold_size f n]

theorem pushFold_getD_lt (f : Array K → Nat → K) {n m : Nat} (h : n ≤ m) {u : Nat} (hu : u < n) :
    (pushFold f m).getD u 0 = (pushFold f n).getD u 0 := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [pushFold_succ, ← ih]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, pushFold_size]
    rw [ite_eq_right (by omega)]

theorem pushFold_getD (f : Array K → Nat → K) {m v : Nat} (hv : v < m) :
    (pushFold f m).getD v 0 = f (pushFold f v) v := by
  rw [pushFold_getD_lt f (Nat.succ_le_of_lt hv) (Nat.lt_succ_self v), pushFold_succ]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, pushFold_size, ↓reduceIte, Option.getD_some]

/-- The fold setting `g q` at `f q` for `q < n` with `c q`. -/
def setFold (c : Nat → Bool) (f : Nat → Nat) (g : Nat → K) (init : Array K) (n : Nat) : Array K :=
  (List.range n).foldl (fun r q ↦ if c q then r.set! (f q) (g q) else r) init

theorem setFold_succ (c : Nat → Bool) (f : Nat → Nat) (g : Nat → K) (init : Array K) (n : Nat) :
    setFold c f g init (n + 1) = (if c n then (setFold c f g init n).set! (f n) (g n) else setFold c f g init n) := by
  unfold setFold; rw [List.range_succ, List.foldl_append]; rfl

theorem setFold_size (c : Nat → Bool) (f : Nat → Nat) (g : Nat → K) (init : Array K) :
    ∀ n, (setFold c f g init n).size = init.size
  | 0 => rfl
  | n + 1 => by rw [setFold_succ]; split <;> simp [Array.set!, setFold_size c f g init n]

theorem setFold_getD_none (c : Nat → Bool) (f : Nat → Nat) (g : Nat → K) (init : Array K) {k : Nat} :
    ∀ n, (∀ q < n, c q = true → f q ≠ k) → (setFold c f g init n).getD k 0 = init.getD k 0
  | 0, _ => rfl
  | n + 1, h => by
    rw [setFold_succ]
    split
    · rename_i hc
      rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (h n (by omega) hc),
        ← Array.getD_eq_getD_getElem?]
      exact setFold_getD_none c f g init n fun q hq ↦ h q (by omega)
    · exact setFold_getD_none c f g init n fun q hq ↦ h q (by omega)

theorem setFold_getD (c : Nat → Bool) (f : Nat → Nat) (g : Nat → K) (init : Array K) {n : Nat}
    (hinj : ∀ q < n, ∀ q' < n, c q = true → c q' = true → f q = f q' → q = q') {q : Nat} (hq : q < n)
    (hc : c q = true) (hf : f q < init.size) : (setFold c f g init n).getD (f q) 0 = g q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [setFold_succ]
    by_cases hqn : q = n
    · subst hqn
      rw [ite_eq_left hc, Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds_self_of_lt (by rw [setFold_size]; exact hf), Option.getD_some]
    · have ih' := ih (fun a ha b hb ↦ hinj a (by omega) b (by omega)) (by omega)
      split
      · rename_i hcn
        rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne
          (fun e ↦ hqn (hinj n (by omega) q (by omega) hcn hc e).symm), ← Array.getD_eq_getD_getElem?, ih']
      · exact ih'

/-! ## `Plan.words` -/

/-- `κ`'s map (`Plan.words`'). -/
def kappaMap (s : St) : Std.HashMap Nat K := s.kappa.foldl (fun m (q, k) ↦ m.insert q k) {}

/-- **Value `v`'s word** on the words before it (`Plan.words`' loop body). -/
def stepWord (p : Plan) (P S : Array UInt8) (a : Array K) (v : Nat) : K :=
  match (givenMap p).get? v with
  | some g => g.word P S a
  | none =>
    let s := p.state
    let q := s.producer.getD v noneV
    match s.formulaAt q with
    | .expr poly =>
      poly.eval (fun c ↦ a.getD (s.cell.getD (q / 2 ^ s.logWidth * 2 ^ s.logWidth + c) noneV) 0) +
        (kappaMap s).getD q 0
    | _ => 0

/-- A given value's word is read from the public input, stream and earlier words. -/
theorem stepWord_some {p : Plan} {P S : Array UInt8} {a : Array K} {v : Nat} {g : Given}
    (h : (givenMap p).get? v = some g) : stepWord p P S a v = g.word P S a := by
  unfold stepWord; rw [h]

/-- An expression value's word is its producer's formula on its row's words, plus `κ`. -/
theorem stepWord_expr {p : Plan} {P S : Array UInt8} {a : Array K} {v : Nat} {Pl : Layout.Poly}
    (h : (givenMap p).get? v = none) (hf : p.state.formulaAt (p.state.producer.getD v noneV) = .expr Pl) :
    stepWord p P S a v = Pl.eval (fun c ↦ a.getD (p.state.cell.getD (p.state.producer.getD v noneV /
      2 ^ p.state.logWidth * 2 ^ p.state.logWidth + c) noneV) 0) +
        (kappaMap p.state).getD (p.state.producer.getD v noneV) 0 := by
  unfold stepWord; rw [h]; dsimp only; rw [hf]

theorem words_eq (p : Plan) (P S : Bytes) :
    p.words P S = pushFold (stepWord p P.toArray S.toArray) p.state.producer.size := by
  unfold Plan.words
  simp only [Id.run]
  rw [Base.forIn_range_id, Base.forIn_id_yield _ _ _ (fun a v ↦ a.push (stepWord p P.toArray S.toArray a v))]
  · rfl
  · intro v a
    unfold stepWord givenMap kappaMap
    split
    · rename_i heq; rw [heq]
    · rename_i heq; simp only [heq]; rfl

/-- **Value `v`'s word is `stepWord` on the words before it.** -/
theorem words_getD (p : Plan) (P S : Bytes) {v : Nat} (hv : v < p.state.producer.size) :
    (p.words P S).getD v 0 = stepWord p P.toArray S.toArray (pushFold (stepWord p P.toArray S.toArray) v) v := by
  rw [words_eq, pushFold_getD _ hv]

/-- The words before `v` are the words' first `v`. -/
theorem words_prefix (p : Plan) (P S : Bytes) {v u : Nat} (hv : v ≤ p.state.producer.size) (hu : u < v) :
    (pushFold (stepWord p P.toArray S.toArray) v).getD u 0 = (p.words P S).getD u 0 := by
  rw [words_eq, pushFold_getD_lt _ hv hu]

/-! ## `Plan.witness` -/

theorem witness_eq (p : Plan) (ws : Array K) :
    p.witness ws = setFold (fun q ↦ pullC p.state (freeEndValues p.state) q != noneV)
      (fposOf p.state (rowMap p.state)) (fun q ↦ ws.getD (pullC p.state (freeEndValues p.state) q) 0)
      (Array.replicate (2 ^ p.layout.logN) 0) (p.state.rowRegion.size * 2 ^ p.state.logWidth) := by
  unfold Plan.witness
  simp only [Id.run]
  rw [Base.forIn_range_id, Base.forIn_id_yield _ _ _ (fun r q ↦
    if pullC p.state (freeEndValues p.state) q != noneV then
      r.set! (fposOf p.state (rowMap p.state) q) (ws.getD (pullC p.state (freeEndValues p.state) q) 0) else r)]
  · rfl
  · intro q r
    dsimp only [pullC, fposOf]
    split_ifs <;> rfl

/-- The plan's witness has `2^logN` words. -/
theorem witness_size (p : Plan) (ws : Array K) : (p.witness ws).size = 2 ^ p.layout.logN := by
  rw [witness_eq, setFold_size, Array.size_replicate]

/-- `rowsOk`, read. -/
theorem rowsOk_spec {p : Plan} {rows invRow : Array Nat} (h : rowsOk p rows invRow = true) :
    p.layout.logWidth = p.state.logWidth ∧ p.state.logWidth ≤ p.layout.logN ∧ p.state.rowRegion.size < noneV ∧
      (∀ r < p.state.rowRegion.size, rows.getD r 0 < 2 ^ (p.layout.logN - p.state.logWidth) ∧
        invRow.getD (rows.getD r 0) noneV = r) ∧
      ∀ y < 2 ^ (p.layout.logN - p.state.logWidth), invRow.getD y noneV = noneV ∨
        (invRow.getD y noneV < p.state.rowRegion.size ∧ rows.getD (invRow.getD y noneV) 0 = y) := by
  unfold rowsOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h5⟩, -⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h5, fun r hr ↦ h3 r hr, fun y hy ↦ h4 y hy⟩

/-- `2^(a−b) · 2^b = 2^a` when `b ≤ a`. -/
theorem two_pow_sub_mul {a b : Nat} (h : b ≤ a) : 2 ^ (a - b) * 2 ^ b = 2 ^ a := by
  rw [← pow_add, Nat.sub_add_cancel h]

/-- **A creation position read back from its final position `k'`**: when `invRow` inverts `rows` on the row region,
the row of `q` is `invRow`'s at `k' / W` and its column is `k' % W`. -/
theorem invRow_of_fposOf {s : St} {rows invRow : Array Nat}
    (hrows : ∀ r < s.rowRegion.size, invRow.getD (rows.getD r 0) noneV = r) {q : Nat}
    (hq : q < s.rowRegion.size * 2 ^ s.logWidth) {k' : Nat} (e : fposOf s rows q = k') :
    invRow.getD (k' / 2 ^ s.logWidth) noneV = q / 2 ^ s.logWidth ∧ q % 2 ^ s.logWidth = k' % 2 ^ s.logWidth := by
  have hW : 0 < 2 ^ s.logWidth := Nat.two_pow_pos _
  have hqr : q / 2 ^ s.logWidth < s.rowRegion.size := by rw [Nat.div_lt_iff_lt_mul hW]; exact hq
  have hm : q % 2 ^ s.logWidth < 2 ^ s.logWidth := Nat.mod_lt _ hW
  have e' : rows.getD (q / 2 ^ s.logWidth) 0 * 2 ^ s.logWidth + q % 2 ^ s.logWidth = k' := e
  have hd : k' / 2 ^ s.logWidth = rows.getD (q / 2 ^ s.logWidth) 0 := by
    rw [← e', Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hm, Nat.zero_add]
  have hmod : k' % 2 ^ s.logWidth = q % 2 ^ s.logWidth := by
    rw [← e', Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  rw [hd, hrows _ hqr]
  exact ⟨rfl, hmod.symm⟩

/-- Two creation positions of the row region with one final position are one. -/
theorem fposOf_injOn {s : St} {rows invRow : Array Nat}
    (hrows : ∀ r < s.rowRegion.size, invRow.getD (rows.getD r 0) noneV = r) {q q' : Nat}
    (hq : q < s.rowRegion.size * 2 ^ s.logWidth) (hq' : q' < s.rowRegion.size * 2 ^ s.logWidth)
    (e : fposOf s rows q = fposOf s rows q') : q = q' := by
  obtain ⟨a1, b1⟩ := invRow_of_fposOf hrows hq rfl
  obtain ⟨a2, b2⟩ := invRow_of_fposOf hrows hq' e.symm
  rw [a1] at a2
  rw [← Nat.div_add_mod q (2 ^ s.logWidth), ← Nat.div_add_mod q' (2 ^ s.logWidth), a2, b2, b1]

/-- **The witness at a final position** is the word of the value it pulls (`pullF`), zero if none. -/
theorem witness_getD (p : Plan) (ws : Array K)
    (hr : rowsOk p (rowMap p.state) (invRowOf (rowMap p.state) (2 ^ (p.layout.logN - p.state.logWidth))) = true)
    {k : Nat} (hk : k < 2 ^ p.layout.logN) :
    (p.witness ws).getD k 0 =
      let v := pullF p.state (freeEndValues p.state)
        (invRowOf (rowMap p.state) (2 ^ (p.layout.logN - p.state.logWidth))) k
      if v = noneV then 0 else ws.getD v 0 := by
  obtain ⟨-, hle, hRn, hrows, hinv⟩ := rowsOk_spec hr
  set s := p.state
  set rows := rowMap s
  set invRow := invRowOf rows (2 ^ (p.layout.logN - s.logWidth))
  set ends := freeEndValues s
  set W := 2 ^ s.logWidth
  set R := s.rowRegion.size
  set FR := 2 ^ (p.layout.logN - s.logWidth)
  have hW : 0 < W := Nat.two_pow_pos _
  have hN : FR * W = 2 ^ p.layout.logN := two_pow_sub_mul hle
  have hrows' : ∀ r < R, invRow.getD (rows.getD r 0) noneV = r := fun r hr ↦ (hrows r hr).2
  have hfpos : ∀ q, fposOf s rows q = rows.getD (q / W) 0 * W + q % W := fun _ ↦ rfl
  have hat : ∀ q < R * W, ∀ k', fposOf s rows q = k' → invRow.getD (k' / W) noneV = q / W ∧ q % W = k' % W :=
    fun q hq k' e ↦ invRow_of_fposOf hrows' hq e
  have hinj : ∀ q < R * W, ∀ q' < R * W, (pullC s ends q != noneV) = true → (pullC s ends q' != noneV) = true →
      fposOf s rows q = fposOf s rows q' → q = q' := fun q hq q' hq' _ _ e ↦ fposOf_injOn hrows' hq hq' e
  rw [witness_eq]
  dsimp only
  unfold pullF
  dsimp only
  by_cases hr0 : invRow.getD (k / W) noneV = noneV
  · have hpf : (if (invRow.getD (k / W) noneV == noneV) = true then noneV
        else pullC s ends (invRow.getD (k / W) noneV * W + k % W)) = noneV := by simp [hr0]
    rw [hpf, ite_eq_left rfl, setFold_getD_none]
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> rfl
    · intro q hq _ e
      have := (hat q hq k e).1
      rw [hr0] at this
      have hqr : q / W < R := by rw [Nat.div_lt_iff_lt_mul hW]; exact hq
      have : q / W < noneV := by unfold noneV at *; omega
      omega
  · have hkr : k / W < FR := by rw [Nat.div_lt_iff_lt_mul hW, hN]; exact hk
    rcases hinv _ hkr with h0 | ⟨hrR, hrk⟩
    · exact absurd h0 hr0
    set r := invRow.getD (k / W) noneV
    set q := r * W + k % W
    have hpf : (if (r == noneV) = true then noneV else pullC s ends q) = pullC s ends q := by simp [hr0]
    rw [hpf]
    have hq : q < R * W := by
      have := Nat.mod_lt k hW
      calc q < (r + 1) * W := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ R * W := Nat.mul_le_mul_right _ hrR
    have hqd : q / W = r := by
      show (r * W + k % W) / W = r
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt (Nat.mod_lt _ hW), Nat.zero_add]
    have hqm : q % W = k % W := by
      show (r * W + k % W) % W = k % W
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
    have hqk : fposOf s rows q = k := by rw [hfpos, hqd, hqm, hrk, Nat.div_add_mod']
    by_cases hc : pullC s ends q = noneV
    · rw [ite_eq_left hc, setFold_getD_none]
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
        split <;> rfl
      · intro q' hq' hc' e
        obtain ⟨a, b⟩ := hat q' hq' k e
        have : q' = q := by
          rw [← Nat.div_add_mod q' W, ← a, b]
          show W * r + k % W = r * W + k % W
          rw [Nat.mul_comm]
        rw [this, hc] at hc'
        simp at hc'
    · rw [ite_eq_right hc, ← hqk, setFold_getD _ _ _ _ hinj hq (by simpa using hc)
        (by rw [Array.size_replicate, hqk]; exact hk)]

end Pi2.Complete

end

/-- info: 'Pi2.Complete.words_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.words_getD

/-- info: 'Pi2.Complete.witness_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.witness_getD
