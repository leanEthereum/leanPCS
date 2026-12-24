module

public import Pi2.Piop.Cells
public import Pi2.Piop.FormulaPoly
public import Pi2.Piop.Values
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The sum plan only reassociates

`crates/leanvm/rec/src/pi2/verifier.rs`'s `SumPlan::new` (rows of 32 or more): a group's formula is read as a sum of
shared atoms — the row's cells, products of two cells (interned by their sorted key), and sums of two earlier atoms (the
greedy pairing). On the diagonal `p = q = v` **the atoms of every planned group sum, with its constant, to its formula**
(`planDiag_of`, `PlanDiag`), the formulas reading their row: `cancelPairs` cancels equal atoms in pairs
(characteristic 2) and leaves them distinct, a pair `(a, b)` replaced by the fresh atom `a + b` keeps every sum.
-/

@[expose] public section

namespace Pi2.Piop

open LeanVM.Parameters Spec.Pi2

/-! ## `cancelPairs` -/

/-- One step of `cancelPairs`: an atom equal to the last kept cancels it. -/
def cancelStep (kept : List Nat) (a : Nat) : List Nat :=
  match kept with
  | b :: rest => if a = b then rest else a :: kept
  | [] => [a]

theorem cancelPairs_eq (l : List Nat) : cancelPairs l = (l.foldl cancelStep []).reverse := rfl

theorem cancelStep_sum (val : Nat → E) (kept : List Nat) (a : Nat) :
    ((cancelStep kept a).map val).sum = (kept.map val).sum + val a := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  cases kept with
  | nil => simp [cancelStep]
  | cons b rest =>
    by_cases hab : a = b
    · subst hab
      simp only [cancelStep, ite_true, List.map_cons, List.sum_cons]
      linear_combination (-val a) * h2
    · simp only [cancelStep, hab, ite_false, List.map_cons, List.sum_cons]
      ring

theorem foldl_cancelStep_sum (val : Nat → E) :
    ∀ (l kept : List Nat), ((l.foldl cancelStep kept).map val).sum = (kept.map val).sum + (l.map val).sum
  | [], _ => by simp
  | a :: l, kept => by
    rw [List.foldl_cons, foldl_cancelStep_sum val l, cancelStep_sum, List.map_cons, List.sum_cons]
    ring

/-- **`cancelPairs` keeps the sum** (characteristic 2). -/
theorem sum_cancelPairs (val : Nat → E) (l : List Nat) : ((cancelPairs l).map val).sum = (l.map val).sum := by
  rw [cancelPairs_eq, List.map_reverse, List.sum_reverse, foldl_cancelStep_sum]
  simp

theorem mem_cancelStep {kept : List Nat} {a x : Nat} (h : x ∈ cancelStep kept a) : x ∈ kept ∨ x = a := by
  unfold cancelStep at h
  split at h
  · split at h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inr h
      · exact Or.inl h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact Or.inr h

theorem mem_foldl_cancelStep {x : Nat} : ∀ (l kept : List Nat), x ∈ l.foldl cancelStep kept → x ∈ kept ∨ x ∈ l
  | [], _, h => Or.inl h
  | a :: l, kept, h => by
    rw [List.foldl_cons] at h
    rcases mem_foldl_cancelStep l _ h with h | h
    · rcases mem_cancelStep h with h | rfl
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem mem_of_mem_cancelPairs {l : List Nat} {x : Nat} (h : x ∈ cancelPairs l) : x ∈ l := by
  rw [cancelPairs_eq, List.mem_reverse] at h
  rcases mem_foldl_cancelStep l [] h with h | h
  · simp at h
  · exact h

theorem cancelStep_pairwise {kept : List Nat} {a : Nat} (hk : kept.Pairwise (· > ·)) (hle : ∀ x ∈ kept, x ≤ a) :
    (cancelStep kept a).Pairwise (· > ·) ∧ ∀ x ∈ cancelStep kept a, x ≤ a := by
  cases kept with
  | nil => simp [cancelStep]
  | cons b rest =>
    by_cases hab : a = b
    · simp only [cancelStep, hab, ite_true]
      exact ⟨(List.pairwise_cons.mp hk).2, fun x hx ↦ hab ▸ hle x (List.mem_cons_of_mem _ hx)⟩
    · simp only [cancelStep, hab, ite_false]
      refine ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hk⟩, fun x hx ↦ ?_⟩
      · have hba : b < a := lt_of_le_of_ne (hle b (List.mem_cons_self ..)) (Ne.symm hab)
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hba
        · exact lt_trans ((List.pairwise_cons.mp hk).1 x hx) hba
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact hle x hx

theorem foldl_cancelStep_pairwise : ∀ (l kept : List Nat), l.Pairwise (· ≤ ·) → kept.Pairwise (· > ·) →
    (∀ x ∈ kept, ∀ y ∈ l, x ≤ y) → (l.foldl cancelStep kept).Pairwise (· > ·)
  | [], _, _, hk, _ => hk
  | a :: l, kept, hl, hk, hle => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := cancelStep_pairwise hk (fun x hx ↦ hle x hx a (List.mem_cons_self ..))
    exact foldl_cancelStep_pairwise l _ (List.pairwise_cons.mp hl).2 h1
      (fun x hx y hy ↦ (h2 x hx).trans ((List.pairwise_cons.mp hl).1 y hy))

/-- **On a sorted list `cancelPairs` leaves distinct atoms.** -/
theorem nodup_cancelPairs {l : List Nat} (hl : l.Pairwise (· ≤ ·)) : (cancelPairs l).Nodup := by
  rw [cancelPairs_eq]
  have := foldl_cancelStep_pairwise l [] hl List.Pairwise.nil (by simp)
  exact List.nodup_reverse.mpr (this.imp fun h ↦ Nat.ne_of_gt h)

/-! ## Arrays grown by pushes -/

section Push

variable {α : Type} (f : Array E → α → E)

/-- One push of a value computed from the array so far. -/
def pushStep (A : Array E) (x : α) : Array E := A.push (f A x)

theorem at!_push_lt (A : Array E) (y : E) {j : Nat} (hj : j < A.size) : at! (A.push y) j = at! A j := by
  unfold at!
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hj, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hj]

theorem at!_push_size (A : Array E) (y : E) : at! (A.push y) A.size = y := by
  unfold at!
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]

theorem size_foldl_pushStep : ∀ (l : List α) (A : Array E), (l.foldl (pushStep f) A).size = A.size + l.length
  | [], _ => rfl
  | x :: l, A => by
    rw [List.foldl_cons, size_foldl_pushStep l, pushStep, Array.size_push, List.length_cons]; omega

theorem at!_foldl_pushStep_lt : ∀ (l : List α) (A : Array E) {j : Nat}, j < A.size →
    at! (l.foldl (pushStep f) A) j = at! A j
  | [], _, _, _ => rfl
  | x :: l, A, j, hj => by
    rw [List.foldl_cons, at!_foldl_pushStep_lt l _ (by rw [pushStep, Array.size_push]; omega), pushStep,
      at!_push_lt _ _ hj]

theorem at!_foldl_pushStep_new : ∀ (l : List α) (A : Array E) {k : Nat} (hk : k < l.length),
    at! (l.foldl (pushStep f) A) (A.size + k) = f ((l.take k).foldl (pushStep f) A) l[k]
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | x :: l, A, 0, _ => by
    rw [List.foldl_cons, at!_foldl_pushStep_lt f l _ (by rw [pushStep, Array.size_push]; omega), pushStep,
      Nat.add_zero, at!_push_size]
    rfl
  | x :: l, A, k + 1, hk => by
    rw [List.foldl_cons, show A.size + (k + 1) = (pushStep f A x).size + k by rw [pushStep, Array.size_push]; omega,
      at!_foldl_pushStep_new l _ (by simpa using hk)]
    rfl

end Push

/-! ## The atoms' values -/

/-- A product atom's push (`pushes_bilinear`'s first loop). -/
def prodVal (p q : Array E) (_ : Array E) (x : Nat × Nat) : E := at! p x.1 * at! q x.2

/-- A pair atom's push (its second loop). -/
def pairVal (A : Array E) (x : Nat × Nat) : E := at! A x.1 + at! A x.2

theorem planAtoms_eq (plan : SumPlan) (p q : Array E) :
    planAtoms plan p q = plan.pairs.foldl (pushStep pairVal) (plan.products.foldl (pushStep (prodVal p q)) p) := rfl

section Values

variable (plan : SumPlan) (v : Array E)

theorem size_prods : (plan.products.foldl (pushStep (prodVal v v)) v).size = v.size + plan.products.length :=
  size_foldl_pushStep _ _ _

/-- A cell atom is the cell. -/
theorem planAtoms_cell {x : Nat} (hx : x < v.size) : at! (planAtoms plan v v) x = at! v x := by
  rw [planAtoms_eq, at!_foldl_pushStep_lt _ _ _ (by rw [size_prods]; omega), at!_foldl_pushStep_lt _ _ _ hx]

/-- A product atom is its cells' product. -/
theorem planAtoms_prod {i : Nat} (hi : i < plan.products.length) :
    at! (planAtoms plan v v) (v.size + i) = at! v plan.products[i].1 * at! v plan.products[i].2 := by
  rw [planAtoms_eq, at!_foldl_pushStep_lt _ _ _ (by rw [size_prods]; omega), at!_foldl_pushStep_new _ _ _ hi]
  rfl

/-- A pair atom is its two atoms' sum, both earlier. -/
theorem planAtoms_pair {k : Nat} (hk : k < plan.pairs.length)
    (ha : plan.pairs[k].1 < v.size + plan.products.length + k)
    (hb : plan.pairs[k].2 < v.size + plan.products.length + k) :
    at! (planAtoms plan v v) (v.size + plan.products.length + k) =
      at! (planAtoms plan v v) plan.pairs[k].1 + at! (planAtoms plan v v) plan.pairs[k].2 := by
  set A1 := plan.products.foldl (pushStep (prodVal v v)) v
  set B := (plan.pairs.take k).foldl (pushStep pairVal) A1
  have hA1 : A1.size = v.size + plan.products.length := size_prods plan v
  have hB : B.size = v.size + plan.products.length + k := by
    rw [size_foldl_pushStep, hA1, List.length_take, min_eq_left hk.le]
  have hfin : planAtoms plan v v = (plan.pairs.drop k).foldl (pushStep pairVal) B := by
    rw [planAtoms_eq, ← List.foldl_append, List.take_append_drop]
  have hval : at! (planAtoms plan v v) (A1.size + k) = pairVal B plan.pairs[k] := by
    rw [planAtoms_eq]; exact at!_foldl_pushStep_new _ _ _ hk
  rw [← hA1, hval, hfin, at!_foldl_pushStep_lt pairVal (plan.pairs.drop k) B (by rw [hB]; exact ha),
    at!_foldl_pushStep_lt pairVal (plan.pairs.drop k) B (by rw [hB]; exact hb)]
  rfl

end Values

/-! ## A group's atoms (`groupAtoms`) -/

/-- One product of a group's formula in `SumPlan::new` (`groupAtoms`' step). -/
def atomStep (width : Nat) (acc : List (Nat × Nat) × Option (List Nat)) (prod : Coeff × Lin × Lin) :
    List (Nat × Nat) × Option (List Nat) :=
  match acc with
  | (products, none) => (products, none)
  | (products, some atoms) =>
    let (k, a, b) := prod
    match a.single, b.single with
    | some a, some b =>
      if !k.isOne then (products, none) else
        let key := (min a b, max a b)
        match products.idxOf? key with
        | some i => (products, some (atoms ++ [width + i]))
        | none => (products ++ [key], some (atoms ++ [width + products.length]))
    | _, _ => (products, none)

/-- A group's formula's products folded from its cells (`groupAtoms`' fold). -/
def atomFold (width : Nat) (products : List (Nat × Nat)) (g : Group) : List (Nat × Nat) × Option (List Nat) :=
  g.formula.products.foldl (atomStep width) (products, some (g.formula.lin.terms.map (·.2)))

/-- `groupAtoms` through its fold. -/
def groupAtoms' (width : Nat) (products : List (Nat × Nat)) (g : Group) : List (Nat × Nat) × Option (K × List Nat) :=
  if g.role ≠ 0 || !g.formula.isBase || !g.formula.lin.terms.all (·.1.isOne) then (products, none) else
    match (atomFold width products g).2 with
    | none => ((atomFold width products g).1, none)
    | some atoms => ((atomFold width products g).1,
        some ((match g.formula.lin.constant with | none => 0 | some c => c.value.c0),
          cancelPairs (atoms.mergeSort (· ≤ ·))))

theorem groupAtoms_eq (width : Nat) (products : List (Nat × Nat)) (g : Group) :
    groupAtoms width products g = groupAtoms' width products g := by
  unfold groupAtoms groupAtoms' atomFold
  rfl

/-! ## A group's atoms' sum -/

section Sum

variable {gammas : Nat → E} (hg0 : gammas 0 = 1)
include hg0

theorem coeff_eval_of_isOne {c : Coeff} (h : c.isOne = true) : c.eval gammas = 1 := by
  have hc : c = Coeff.one := beq_iff_eq.mp h
  subst hc
  show (1 : E) * gammas 0 = 1
  rw [hg0, one_mul]

theorem lin_eval_of_single {l : Lin} {x : Nat} (h : l.single = some x) (cell : Nat → E) :
    l.eval cell gammas = cell x := by
  obtain ⟨terms, constant⟩ := l
  cases terms with
  | nil => simp [Lin.single] at h
  | cons t rest =>
    cases rest with
    | cons t' rest' => simp [Lin.single] at h
    | nil =>
      cases constant with
      | some c' => simp [Lin.single] at h
      | none =>
        obtain ⟨k, x'⟩ := t
        simp only [Lin.single] at h
        split at h
        · rename_i hk
          cases h
          show 0 + k.eval gammas * cell x = cell x
          rw [coeff_eval_of_isOne hg0 hk, zero_add, one_mul]
        · cases h

theorem foldl_terms_one (cell : Nat → E) : ∀ (ts : List (Coeff × Nat)) (acc : E), (∀ t ∈ ts, t.1.isOne = true) →
    ts.foldl (fun acc (c, i) ↦ acc + c.eval gammas * cell i) acc = acc + (ts.map fun t ↦ cell t.2).sum
  | [], _, _ => by simp
  | ⟨c, i⟩ :: ts, acc, h => by
    rw [List.foldl_cons]
    show List.foldl _ (acc + c.eval gammas * cell i) ts = _
    rw [foldl_terms_one cell ts _ (fun t ht ↦ h t (List.mem_cons_of_mem _ ht)),
      coeff_eval_of_isOne hg0 (h ⟨c, i⟩ (List.mem_cons_self ..)), List.map_cons, List.sum_cons, one_mul, add_assoc]

/-- **A planned linear form**: its constant and cells. -/
theorem lin_eval_planned {l : Lin} (hb : l.isBase = true) (hone : l.terms.all (·.1.isOne) = true) (cell : Nat → E) :
    l.eval cell gammas = kE (match l.constant with | none => 0 | some c => c.value.c0) +
      ((l.terms.map (·.2)).map cell).sum := by
  obtain ⟨terms, constant⟩ := l
  unfold Lin.isBase at hb
  have hall : ∀ t ∈ terms, t.1.isOne = true := fun t ht ↦ List.all_eq_true.mp hone t ht
  cases constant with
  | none =>
    show terms.foldl _ 0 = kE 0 + _
    rw [foldl_terms_one hg0 cell _ _ hall, kE_zero, List.map_map]
    rfl
  | some c =>
    show terms.foldl _ (c.eval gammas) = kE c.value.c0 + _
    rw [foldl_terms_one hg0 cell _ _ hall, List.map_map]
    have hcb : c.isBase = true := ((Bool.and_eq_true _ _).mp hb).2
    unfold Coeff.isBase at hcb
    simp only [Bool.and_eq_true, beq_iff_eq] at hcb
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcb
    have hv : c.eval gammas = kE c.value.c0 := by
      show c.value * gammas c.gamma = _
      rw [h3, hg0, mul_one]
      exact E.ext_c rfl h1 h2
    rw [hv]
    rfl

end Sum

/-! ## The products' fold -/

theorem atomStep_prefix (width : Nat) (P : List (Nat × Nat)) (o : Option (List Nat)) (prod : Coeff × Lin × Lin) :
    P <+: (atomStep width (P, o) prod).1 := by
  obtain ⟨k, a, b⟩ := prod
  cases o with
  | none => exact List.prefix_refl _
  | some atoms =>
    unfold atomStep
    dsimp only
    split
    · split
      · exact List.prefix_refl _
      · split
        · exact List.prefix_refl _
        · exact List.prefix_append _ _
    · exact List.prefix_refl _

theorem foldl_atomStep_prefix (width : Nat) : ∀ (ps : List (Coeff × Lin × Lin)) (P : List (Nat × Nat))
    (o : Option (List Nat)), P <+: (ps.foldl (atomStep width) (P, o)).1
  | [], _, _ => List.prefix_refl _
  | p :: ps, P, o => by
    rw [List.foldl_cons]
    exact (atomStep_prefix width P o p).trans (foldl_atomStep_prefix width ps _ _)

theorem foldl_atomStep_none (width : Nat) : ∀ (ps : List (Coeff × Lin × Lin)) (P : List (Nat × Nat)),
    (ps.foldl (atomStep width) (P, none)).2 = none
  | [], _ => rfl
  | _ :: ps, P => by rw [List.foldl_cons]; exact foldl_atomStep_none width ps P

theorem mul_min_max (v : Array E) (x y : Nat) : at! v (min x y) * at! v (max x y) = at! v x * at! v y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

section Fold

variable (W : Nat) (v : Array E) {gammas : Nat → E} (hg0 : gammas 0 = 1) (val : Nat → E)
  (Ps : List (Nat × Nat)) (hprod : ∀ i (h : i < Ps.length), val (W + i) = at! v Ps[i].1 * at! v Ps[i].2)
include hg0 hprod

/-- **One product's atom**: its value is the product's, below the products' count. -/
theorem atomStep_inv (P : List (Nat × Nat)) (atoms : List Nat) (prod : Coeff × Lin × Lin) (acc : E)
    (hpre : (atomStep W (P, some atoms) prod).1 <+: Ps)
    (hinv : (atoms.map val).sum = acc ∧ ∀ x ∈ atoms, x < W + P.length) {atoms' : List Nat}
    (hs : (atomStep W (P, some atoms) prod).2 = some atoms') :
    (atoms'.map val).sum = acc + prod.1.eval gammas * prod.2.1.eval (fun c ↦ at! v c) gammas *
      prod.2.2.eval (fun c ↦ at! v c) gammas ∧ ∀ x ∈ atoms', x < W + (atomStep W (P, some atoms) prod).1.length := by
  obtain ⟨k, a, b⟩ := prod
  unfold atomStep at hs hpre ⊢
  dsimp only at hs hpre ⊢
  cases ha : a.single with
  | none => rw [ha] at hs; cases hs
  | some x =>
    cases hb : b.single with
    | none => rw [ha, hb] at hs; cases hs
    | some y =>
      simp only [ha, hb] at hs hpre ⊢
      by_cases hk : k.isOne = true
      · have hk' : (!k.isOne) = false := by rw [hk]; rfl
        simp only [hk', Bool.false_eq_true, ite_false] at hs hpre ⊢
        have hval : k.eval gammas * a.eval (fun c ↦ at! v c) gammas * b.eval (fun c ↦ at! v c) gammas =
            at! v x * at! v y := by
          rw [coeff_eval_of_isOne hg0 hk, lin_eval_of_single hg0 ha, lin_eval_of_single hg0 hb, one_mul]
        rw [hval]
        cases hidx : P.idxOf? (min x y, max x y) with
        | some i =>
          simp only [hidx] at hs hpre ⊢
          cases hs
          obtain ⟨hi, hPi, -⟩ := List.idxOf?_eq_some_iff.mp hidx
          have hPs : Ps[i]'(lt_of_lt_of_le hi hpre.length_le) = (min x y, max x y) := by
            rw [← hpre.getElem hi, hPi]
          refine ⟨?_, fun z hz ↦ ?_⟩
          · rw [List.map_append, List.sum_append, hinv.1, List.map_singleton, List.sum_singleton,
              hprod i (lt_of_lt_of_le hi hpre.length_le), hPs, mul_min_max]
          · rcases List.mem_append.mp hz with hz | hz
            · exact hinv.2 z hz
            · rw [List.mem_singleton] at hz; omega
        | none =>
          simp only [hidx] at hs hpre ⊢
          cases hs
          have hl : P.length < (P ++ [(min x y, max x y)]).length := by simp
          have hPs : Ps[P.length]'(lt_of_lt_of_le hl hpre.length_le) = (min x y, max x y) := by
            rw [← hpre.getElem hl]; simp
          refine ⟨?_, fun z hz ↦ ?_⟩
          · rw [List.map_append, List.sum_append, hinv.1, List.map_singleton, List.sum_singleton,
              hprod _ (lt_of_lt_of_le hl hpre.length_le), hPs, mul_min_max]
          · rw [List.length_append, List.length_singleton]
            rcases List.mem_append.mp hz with hz | hz
            · have := hinv.2 z hz; omega
            · rw [List.mem_singleton] at hz; omega
      · have hk' : (!k.isOne) = true := by simpa using hk
        rw [hk'] at hs
        simp at hs

theorem foldl_atomStep_inv : ∀ (ps : List (Coeff × Lin × Lin)) (P : List (Nat × Nat)) (atoms : List Nat) (acc : E),
    (ps.foldl (atomStep W) (P, some atoms)).1 <+: Ps →
    ((atoms.map val).sum = acc ∧ ∀ x ∈ atoms, x < W + P.length) → ∀ atoms',
    (ps.foldl (atomStep W) (P, some atoms)).2 = some atoms' →
    (atoms'.map val).sum = ps.foldl (fun acc (c, a, b) ↦ acc + c.eval gammas * a.eval (fun c ↦ at! v c) gammas *
        b.eval (fun c ↦ at! v c) gammas) acc ∧ ∀ x ∈ atoms', x < W + (ps.foldl (atomStep W) (P, some atoms)).1.length
  | [], P, atoms, acc, _, hinv, atoms', hs => by cases hs; exact hinv
  | p :: ps, P, atoms, acc, hpre, hinv, atoms', hs => by
    simp only [List.foldl_cons] at hpre hs ⊢
    rcases h1 : atomStep W (P, some atoms) p with ⟨P1, o1⟩
    rw [h1] at hpre hs
    cases o1 with
    | none => rw [foldl_atomStep_none] at hs; cases hs
    | some atoms1 =>
      have hpre1 : (atomStep W (P, some atoms) p).1 <+: Ps := by
        rw [h1]; exact (foldl_atomStep_prefix W ps P1 _).trans hpre
      have hstep := atomStep_inv W v hg0 val Ps hprod P atoms p acc hpre1 hinv (by rw [h1])
      rw [h1] at hstep
      exact foldl_atomStep_inv ps P1 atoms1 _ hpre hstep atoms' hs

/-- **A planned group's atoms** (`groupAtoms`): role `0`, distinct atoms below the products' end, summing with the
constant to the formula on the cells — its cells in the row. -/
theorem groupAtoms_planned (hcell : ∀ x < W, val x = at! v x) (P : List (Nat × Nat)) (g : Group)
    (hcellsW : ∀ x ∈ g.formula.lin.cells, x < W) (hpre : (groupAtoms W P g).1 <+: Ps) {k : K} {set : List Nat}
    (h : (groupAtoms W P g).2 = some (k, set)) :
    g.role = 0 ∧ set.Nodup ∧ (∀ x ∈ set, x < W + Ps.length) ∧
      kE k + (set.map val).sum = g.formula.eval (fun c ↦ at! v c) gammas := by
  rw [groupAtoms_eq] at h hpre
  unfold groupAtoms' at h hpre
  split at h
  · cases h
  rename_i hc
  rw [ite_eq_right hc] at hpre
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
  obtain ⟨⟨hrole, hbase⟩, hone⟩ := hc
  cases hF : (atomFold W P g).2 with
  | none => rw [hF] at h; cases h
  | some atoms =>
    rw [hF] at h hpre
    dsimp only at hpre
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlinb : g.formula.lin.isBase = true := ((Bool.and_eq_true _ _).mp hbase).1
    have hinit : ((g.formula.lin.terms.map (·.2)).map val).sum = ((g.formula.lin.terms.map (·.2)).map
        fun c ↦ at! v c).sum ∧ ∀ x ∈ g.formula.lin.terms.map (·.2), x < W + P.length := by
      refine ⟨congrArg List.sum (List.map_congr_left fun x hx ↦ hcell x (hcellsW x hx)), fun x hx ↦ ?_⟩
      have := hcellsW x hx; omega
    obtain ⟨hsum, hbd⟩ := foldl_atomStep_inv W v hg0 val Ps hprod g.formula.products P _ _ hpre hinit atoms hF
    refine ⟨of_not_not hrole, nodup_cancelPairs (List.pairwise_mergeSort' (fun x1 x2 ↦ x1 ≤ x2) atoms), fun x hx ↦ ?_, ?_⟩
    · have hx' := List.mem_mergeSort.mp (mem_of_mem_cancelPairs hx)
      have := hbd x hx'
      have := hpre.length_le
      unfold atomFold at *
      omega
    · rw [sum_cancelPairs, ((List.mergeSort_perm atoms _).map val).sum_eq, hsum]
      unfold Formula.eval
      rw [lin_eval_planned hg0 hlinb hone]
      have hfold : ∀ (ps : List (Coeff × Lin × Lin)) (x y : E), ps.foldl (fun acc (c, a, b) ↦ acc + c.eval gammas *
          a.eval (fun c ↦ at! v c) gammas * b.eval (fun c ↦ at! v c) gammas) (x + y) =
          x + ps.foldl (fun acc (c, a, b) ↦ acc + c.eval gammas * a.eval (fun c ↦ at! v c) gammas *
            b.eval (fun c ↦ at! v c) gammas) y := by
        intro ps
        induction ps with
        | nil => intro x y; rfl
        | cons p ps ih =>
          intro x y
          obtain ⟨c, a, b⟩ := p
          rw [List.foldl_cons, List.foldl_cons]
          dsimp only
          rw [add_assoc, ih]
      rw [hfold]

end Fold

/-! ## The groups' fold of `SumPlan::new` -/

/-- One group of `SumPlan::new`'s first fold. -/
def planStep (width : Nat) (st : List (Nat × Nat) × List (Option (K × List Nat))) (g : Group) :
    List (Nat × Nat) × List (Option (K × List Nat)) :=
  ((groupAtoms width st.1 g).1, st.2 ++ [(groupAtoms width st.1 g).2])

/-- `SumPlan::new` through its two stages. -/
theorem sumPlan_new_eq (groups : List Group) (width : Nat) :
    SumPlan.new groups width =
      let F := groups.foldl (planStep width) ([], [])
      let R := pairAtoms ((F.2.filterMap fun s ↦ s.map (·.2.length)).sum + 1) (width + F.1.length) [] F.2
      ⟨F.1, R.1, R.2⟩ := rfl

theorem groupAtoms_prefix (width : Nat) (P : List (Nat × Nat)) (g : Group) : P <+: (groupAtoms width P g).1 := by
  rw [groupAtoms_eq]
  unfold groupAtoms'
  split
  · exact List.prefix_refl _
  · split <;> exact foldl_atomStep_prefix width _ _ _

/-- **The groups' fold**: each group's entry is `groupAtoms` at products that the final ones extend. -/
theorem planFold_spec (width : Nat) : ∀ (l : List Group) (st : List (Nat × Nat) × List (Option (K × List Nat))),
    st.1 <+: (l.foldl (planStep width) st).1 ∧
    (l.foldl (planStep width) st).2.length = st.2.length + l.length ∧
    (∀ i < st.2.length, (l.foldl (planStep width) st).2[i]? = st.2[i]?) ∧
    ∀ j (hj : j < l.length), ∃ P, P <+: (l.foldl (planStep width) st).1 ∧
      (groupAtoms width P l[j]).1 <+: (l.foldl (planStep width) st).1 ∧
      (l.foldl (planStep width) st).2[st.2.length + j]? = some (groupAtoms width P l[j]).2
  | [], st => ⟨List.prefix_refl _, by simp, fun _ _ ↦ rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | x :: l, st => by
    obtain ⟨h1, h2, h3, h4⟩ := planFold_spec width l (planStep width st x)
    rw [List.foldl_cons]
    have hlen : (planStep width st x).2.length = st.2.length + 1 := by simp [planStep]
    refine ⟨(groupAtoms_prefix width st.1 x).trans h1, by rw [h2, hlen, List.length_cons]; omega,
      fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · rw [h3 i (by omega)]
      simp [planStep, List.getElem?_append_left hi]
    · cases j with
      | zero =>
        refine ⟨st.1, (groupAtoms_prefix width st.1 x).trans h1, h1, ?_⟩
        rw [h3 _ (by omega)]
        simp [planStep]
      | succ j =>
        obtain ⟨P, hP1, hP2, hP3⟩ := h4 j (by simpa using hj)
        refine ⟨P, hP1, hP2, ?_⟩
        rw [show st.2.length + (j + 1) = (planStep width st x).2.length + j by omega, hP3]
        rfl

/-! ## The greedy pairing (`pairAtoms`) -/

/-- The pairs `(a, b)`, `b` after `a`, of a set's atoms. -/
def pairsOf (set : List Nat) : List (Nat × Nat) :=
  set.zipIdx.flatMap fun (a, i) ↦ (set.drop (i + 1)).map fun b ↦ (a, b)

/-- One step of `mostShared`'s runs. -/
def runStep (acc : List ((Nat × Nat) × Nat)) (p : Nat × Nat) : List ((Nat × Nat) × Nat) :=
  match acc with
  | (q, n) :: rest => if q = p then (q, n + 1) :: rest else (p, 1) :: acc
  | [] => [(p, 1)]

/-- One step of `mostShared`'s choice. -/
def bestStep (best : Option ((Nat × Nat) × Nat)) (r : (Nat × Nat) × Nat) : Option ((Nat × Nat) × Nat) :=
  match best with
  | none => some r
  | some b => if r.2 ≥ b.2 then some r else some b

theorem mostShared_eq (sets : List (List Nat)) :
    mostShared sets = (((sets.flatMap pairsOf).mergeSort fun x y ↦ x.1 < y.1 || (x.1 = y.1 && x.2 ≤ y.2)).foldl
      runStep []).foldl bestStep none := rfl

theorem foldl_bestStep_mem : ∀ (rs : List ((Nat × Nat) × Nat)) (best : Option ((Nat × Nat) × Nat)) r,
    rs.foldl bestStep best = some r → r ∈ rs ∨ best = some r
  | [], _, _, h => Or.inr h
  | x :: rs, best, r, h => by
    rw [List.foldl_cons] at h
    rcases foldl_bestStep_mem rs _ r h with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · unfold bestStep at h
      split at h
      · cases h; exact Or.inl (List.mem_cons_self ..)
      · split at h
        · cases h; exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr h

theorem foldl_runStep_mem : ∀ (l : List (Nat × Nat)) (acc : List ((Nat × Nat) × Nat)) (q : Nat × Nat),
    q ∈ (l.foldl runStep acc).map (·.1) → q ∈ acc.map (·.1) ∨ q ∈ l
  | [], _, _, h => Or.inl h
  | p :: l, acc, q, h => by
    rw [List.foldl_cons] at h
    rcases foldl_runStep_mem l _ q h with h | h
    · unfold runStep at h
      split at h
      · split at h
        · simp only [List.map_cons, List.mem_cons] at h ⊢
          rcases h with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
        · simp only [List.map_cons, List.mem_cons] at h
          rcases h with h | h
          · exact Or.inr (h ▸ List.mem_cons_self ..)
          · exact Or.inl (by simpa using h)
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
        exact Or.inr (h ▸ List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- **The chosen pair is a pair of some set.** -/
theorem mostShared_mem {sets : List (List Nat)} {p : Nat × Nat} {n : Nat} (h : mostShared sets = some (p, n)) :
    ∃ set ∈ sets, p ∈ pairsOf set := by
  rw [mostShared_eq] at h
  rcases foldl_bestStep_mem _ none _ h with h | h
  · rcases foldl_runStep_mem _ [] p (List.mem_map_of_mem (f := (·.1)) h) with h | h
    · simp at h
    · exact List.mem_flatMap.mp (List.mem_mergeSort.mp h)
  · cases h

/-- A pair of a set of distinct atoms: two distinct atoms of it. -/
theorem pairsOf_ne {set : List Nat} (hn : set.Nodup) {a b : Nat} (h : (a, b) ∈ pairsOf set) :
    a ≠ b ∧ a ∈ set ∧ b ∈ set := by
  obtain ⟨⟨x, i⟩, hx, hab⟩ := List.mem_flatMap.mp h
  obtain ⟨y, hy, he⟩ := List.mem_map.mp hab
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨-, hi, hxe⟩ := List.mem_zipIdx hx
  simp only [Nat.sub_zero, zero_add] at hi hxe
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  rw [List.getElem_drop, hxe]
  refine ⟨fun he ↦ ?_, List.getElem_mem _, List.getElem_mem _⟩
  have := (hn.getElem_inj_iff).mp he
  omega

theorem pairAtoms_prefix : ∀ (fuel next : Nat) (pairs : List (Nat × Nat)) (sets : List (Option (K × List Nat))),
    pairs <+: (pairAtoms fuel next pairs sets).1
  | 0, _, _, _ => List.prefix_refl _
  | fuel + 1, next, pairs, sets => by
    rw [pairAtoms]
    split
    · exact List.prefix_refl _
    · split
      · exact List.prefix_refl _
      · exact (List.prefix_append _ _).trans (pairAtoms_prefix fuel _ _ _)

/-- Removing two distinct atoms of a set of distinct atoms. -/
theorem sum_filter_two (val : Nat → E) {l : List Nat} (hn : l.Nodup) {a b : Nat} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) : (l.map val).sum = ((l.filter fun x ↦ x ≠ a && x ≠ b).map val).sum + val a + val b := by
  have hsplit := List.sum_map_filter_add_sum_map_filter_not (fun x ↦ x ≠ a ∧ x ≠ b) val l
  have hf : (l.filter fun x ↦ decide (x ≠ a ∧ x ≠ b)) = l.filter fun x ↦ x ≠ a && x ≠ b :=
    List.filter_congr fun x _ ↦ by simp only [Bool.decide_and]
  have hperm : (l.filter fun x ↦ decide ¬(x ≠ a ∧ x ≠ b)).Perm [a, b] := by
    refine (List.perm_ext_iff_of_nodup (hn.filter _) (by simp [hab])).mpr fun x ↦ ?_
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨-, h⟩
      by_contra hx
      push Not at hx
      exact h hx
    · rintro (rfl | rfl)
      · exact ⟨ha, fun h ↦ h.1 rfl⟩
      · exact ⟨hb, fun h ↦ h.2 rfl⟩
  rw [← hsplit, hf, (hperm.map val).sum_eq]
  simp [add_assoc]

section Pairing

variable (v : Array E) (gammas : Nat → E) (val : Nat → E) (groups : List Group)

/-- **What the pairing keeps**: every planned set distinct atoms below `next`, its group of role `0`, its atoms
with the constant summing to the formula. -/
def SetsOK (next : Nat) (sets : List (Option (K × List Nat))) : Prop :=
  ∀ (gi : Nat) (k : K) (set : List Nat), sets[gi]? = some (some (k, set)) → set.Nodup ∧ (∀ x ∈ set, x < next) ∧
    ∀ g : Group, groups[gi]? = some g → g.role = 0 ∧ kE k + (set.map val).sum = g.formula.eval (fun c ↦ at! v c) gammas

/-- One pairing: the sets holding both atoms swap them for the fresh atom `next = a + b`. -/
theorem setsOK_pair {next : Nat} {sets : List (Option (K × List Nat))} (h : SetsOK v gammas val groups next sets)
    {a b : Nat} (hab : a ≠ b) (hnext : ∀ set : List Nat, (∃ (gi : Nat) (k : K), sets[gi]? = some (some (k, set))) → a ∈ set → b ∈ set →
      val next = val a + val b) :
    SetsOK v gammas val groups (next + 1) (sets.map fun s ↦ s.map fun (k, set) ↦
      if set.contains a && set.contains b then
        (k, ((set.filter fun x ↦ x ≠ a && x ≠ b) ++ [next]).mergeSort (· ≤ ·))
      else (k, set)) := by
  intro gi k set' hs
  rw [List.getElem?_map] at hs
  cases hgi : sets[gi]? with
  | none => rw [hgi] at hs; cases hs
  | some s =>
    rw [hgi] at hs
    cases s with
    | none => cases hs
    | some ks =>
      obtain ⟨k0, set⟩ := ks
      obtain ⟨hn, hbd, hsum⟩ := h gi k0 set hgi
      simp only [Option.map_some, Option.some.injEq] at hs
      by_cases hc : (set.contains a && set.contains b) = true
      · rw [ite_eq_left hc] at hs
        simp only [Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        have hperm := List.mergeSort_perm ((set.filter fun x ↦ x ≠ a && x ≠ b) ++ [next]) (fun x y ↦ x ≤ y)
        have hfn : ∀ x ∈ set.filter (fun x ↦ x ≠ a && x ≠ b), x < next := fun x hx ↦
          hbd x (List.mem_filter.mp hx).1
        refine ⟨hperm.nodup_iff.mpr (List.nodup_append.mpr ⟨hn.filter _, List.nodup_singleton _, ?_⟩),
          fun x hx ↦ ?_, fun g hg ↦ ⟨(hsum g hg).1, ?_⟩⟩
        · intro x hx y hy hxy
          rw [List.mem_singleton] at hy
          subst hy hxy
          exact absurd (hfn _ hx) (lt_irrefl _)
        · rcases List.mem_append.mp (hperm.mem_iff.mp hx) with hx | hx
          · have := hfn x hx; omega
          · rw [List.mem_singleton] at hx; omega
        · rw [(hperm.map val).sum_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            hnext set ⟨gi, k0, hgi⟩ hc.1 hc.2, ← (hsum g hg).2, sum_filter_two val hn hc.1 hc.2 hab]
          ring
      · rw [ite_eq_right hc] at hs
        simp only [Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨hn, fun x hx ↦ by have := hbd x hx; omega, hsum⟩

/-- **The pairing keeps every planned set's sum**, the pair atoms being their two atoms' sums. -/
theorem pairAtoms_ok (B : Nat) : ∀ (fuel next : Nat) (pairs : List (Nat × Nat)) (sets : List (Option (K × List Nat))),
    next = B + pairs.length →
    (∀ k (hk : k < (pairAtoms fuel next pairs sets).1.length),
      (pairAtoms fuel next pairs sets).1[k].1 < B + k → (pairAtoms fuel next pairs sets).1[k].2 < B + k →
      val (B + k) = val (pairAtoms fuel next pairs sets).1[k].1 + val (pairAtoms fuel next pairs sets).1[k].2) →
    SetsOK v gammas val groups next sets → ∃ next', SetsOK v gammas val groups next' (pairAtoms fuel next pairs sets).2
  | 0, next, _, _, _, _, hok => ⟨next, hok⟩
  | fuel + 1, next, pairs, sets, hnx, hval, hok => by
    rw [pairAtoms] at hval ⊢
    cases hm : mostShared (sets.filterMap fun s ↦ s.map (·.2)) with
    | none => exact ⟨next, hok⟩
    | some r =>
      obtain ⟨⟨a, b⟩, n⟩ := r
      rw [hm] at hval
      dsimp only at hval ⊢
      by_cases hn2 : n < 2
      · rw [ite_eq_left hn2]; exact ⟨next, hok⟩
      rw [ite_eq_right hn2] at hval ⊢
      obtain ⟨set0, hset0, hp⟩ := mostShared_mem hm
      obtain ⟨s0, hs0, hs0e⟩ := List.mem_filterMap.mp hset0
      obtain ⟨gi0, hgi0, rfl⟩ := List.mem_iff_getElem.mp hs0
      cases hs : sets[gi0] with
      | none => rw [hs] at hs0e; cases hs0e
      | some ks =>
        obtain ⟨k0, s1⟩ := ks
        rw [hs] at hs0e
        simp only [Option.map_some, Option.some.injEq] at hs0e
        subst hs0e
        have hn0 := (hok gi0 k0 s1 (by rw [List.getElem?_eq_getElem hgi0, hs])).1
        have hab := (pairsOf_ne hn0 hp).1
        set R := pairAtoms fuel (next + 1) (pairs ++ [(a, b)]) (sets.map fun s ↦ s.map fun (k, set) ↦
          if set.contains a && set.contains b then
            (k, ((set.filter fun x ↦ x ≠ a && x ≠ b) ++ [next]).mergeSort (· ≤ ·))
          else (k, set))
        have hpre : pairs ++ [(a, b)] <+: R.1 := pairAtoms_prefix _ _ _ _
        have hlt : pairs.length < R.1.length := by
          have := hpre.length_le; simp at this; omega
        have hRk : R.1[pairs.length] = (a, b) := by rw [← hpre.getElem (by simp)]; simp
        refine pairAtoms_ok B fuel (next + 1) (pairs ++ [(a, b)]) _ (by simp; omega) hval
          (setsOK_pair v gammas val groups hok hab fun set ⟨gi, k, hgi⟩ ha hb ↦ ?_)
        have hbd := (hok gi k set hgi).2.1
        have h1 := hval pairs.length hlt (by rw [hRk]; have := hbd a ha; omega) (by rw [hRk]; have := hbd b hb; omega)
        rw [hRk] at h1
        rw [hnx, h1]

end Pairing

/-! ## The plan is exact on the diagonal -/

theorem foldl_add_atoms (val : Nat → E) : ∀ (set : List Nat) (x : E),
    set.foldl (fun acc a ↦ acc + val a) x = x + (set.map val).sum
  | [], _ => by simp
  | a :: set, x => by rw [List.foldl_cons, foldl_add_atoms val set, List.map_cons, List.sum_cons, add_assoc]

theorem specOf_sums (c : Circuit) (hrel : 5 ≤ c.logRow) :
    (VerifierSpec.of c).sums = some (SumPlan.new (groupsOf c) (2 ^ c.logRow)) := by
  simp [VerifierSpec.of, VerifierSpec.withFold, hrel]

theorem specOf_sums_none (c : Circuit) (hrel : ¬ 5 ≤ c.logRow) : (VerifierSpec.of c).sums = none := by
  simp [VerifierSpec.of, VerifierSpec.withFold, hrel]

/-- **The sum plan is exact on the diagonal** (`SumPlan::new`), for the verifier's view of a circuit whose groups'
formulas read their row: fork A's `PlanDiag`. -/
theorem planDiag_of (c : Circuit) (gamma : E)
    (hcells : ∀ g ∈ (VerifierSpec.of c).groups, ∀ x ∈ g.formula.cells, x < 2 ^ c.logRow) :
    PlanDiag (VerifierSpec.of c) (gammasOf (VerifierSpec.of c) gamma) := by
  intro plan hs v hv gi g constant set hg hpg
  have hg0 : gammasOf (VerifierSpec.of c) gamma 0 = 1 := by
    rw [gammasOf, at_powers gamma (Nat.succ_pos _), pow_zero]
  by_cases hrel : 5 ≤ c.logRow
  swap
  · rw [specOf_sums_none c hrel] at hs; cases hs
  rw [specOf_sums c hrel, Option.some.injEq] at hs
  subst hs
  have hW : v.size = 2 ^ c.logRow := hv
  have hgroups : (VerifierSpec.of c).groups = groupsOf c := rfl
  rw [hgroups] at hcells hg
  set val := at! (planAtoms (SumPlan.new (groupsOf c) (2 ^ c.logRow)) v v)
  set F := (groupsOf c).foldl (planStep (2 ^ c.logRow)) ([], [])
  have hplan := sumPlan_new_eq (groupsOf c) (2 ^ c.logRow)
  have hprods : (SumPlan.new (groupsOf c) (2 ^ c.logRow)).products = F.1 := by rw [hplan]
  -- the atoms' values
  have hcell : ∀ x < 2 ^ c.logRow, val x = at! v x := fun x hx ↦ planAtoms_cell _ v (by omega)
  have hprod : ∀ i (h : i < F.1.length), val (2 ^ c.logRow + i) = at! v F.1[i].1 * at! v F.1[i].2 := by
    intro i hi
    have := planAtoms_prod (SumPlan.new (groupsOf c) (2 ^ c.logRow)) v (i := i) (by rw [hprods]; exact hi)
    rw [hW] at this
    simp only [hprods] at this
    exact this
  -- the groups' sets
  obtain ⟨-, hlen, -, hent⟩ := planFold_spec (2 ^ c.logRow) (groupsOf c) ([], [])
  have hok : SetsOK v (gammasOf (VerifierSpec.of c) gamma) val (groupsOf c) (2 ^ c.logRow + F.1.length) F.2 := by
    intro gj k set' hs'
    have hgj : gj < (groupsOf c).length := by
      have h1 := (List.getElem?_eq_some_iff.mp hs').1
      have h2 : F.2.length = 0 + (groupsOf c).length := hlen
      omega
    obtain ⟨P, -, hpre, hP⟩ := hent gj hgj
    simp only [List.length_nil, zero_add] at hP
    rw [hP, Option.some.injEq] at hs'
    have hlin : ∀ x ∈ (groupsOf c)[gj].formula.lin.cells, x < 2 ^ c.logRow := fun x hx ↦
      hcells _ (List.getElem_mem hgj) x (by
        unfold Formula.cells; rw [List.mem_mergeSort, List.mem_eraseDups]; exact List.mem_append_left _ hx)
    obtain ⟨hr, hn, hbd, hsum⟩ := groupAtoms_planned (2 ^ c.logRow) v hg0 val F.1 hprod hcell P _ hlin hpre hs'
    refine ⟨hn, hbd, fun g' hg' ↦ ?_⟩
    rw [List.getElem?_eq_getElem hgj, Option.some.injEq] at hg'
    subst hg'
    exact ⟨hr, hsum⟩
  set R := pairAtoms ((F.2.filterMap fun s ↦ s.map (·.2.length)).sum + 1) (2 ^ c.logRow + F.1.length) [] F.2
  have hpairs : (SumPlan.new (groupsOf c) (2 ^ c.logRow)).pairs = R.1 := by rw [hplan]
  have hgrs : (SumPlan.new (groupsOf c) (2 ^ c.logRow)).groups = R.2 := by rw [hplan]
  have hpv : ∀ k (hk : k < R.1.length), R.1[k].1 < 2 ^ c.logRow + F.1.length + k →
      R.1[k].2 < 2 ^ c.logRow + F.1.length + k →
      val (2 ^ c.logRow + F.1.length + k) = val R.1[k].1 + val R.1[k].2 := by
    intro k hk ha hb
    have hk' : k < (SumPlan.new (groupsOf c) (2 ^ c.logRow)).pairs.length := by rw [hpairs]; exact hk
    have he : (SumPlan.new (groupsOf c) (2 ^ c.logRow)).pairs[k] = R.1[k] := by
      simp only [hpairs]; rfl
    have := planAtoms_pair (SumPlan.new (groupsOf c) (2 ^ c.logRow)) v hk'
      (by rw [he, hW, hprods]; exact ha) (by rw [he, hW, hprods]; exact hb)
    rw [he, hW, hprods] at this
    exact this
  obtain ⟨next', hok'⟩ := pairAtoms_ok v (gammasOf (VerifierSpec.of c) gamma) val (groupsOf c)
    (2 ^ c.logRow + F.1.length) _ _ [] F.2 (by simp) hpv hok
  have hgrp : R.2[gi]? = some (some (constant, set)) := by
    rw [← hgrs]
    rw [List.getD_eq_getElem?_getD] at hpg
    cases h : (SumPlan.new (groupsOf c) (2 ^ c.logRow)).groups[gi]? with
    | none => rw [h] at hpg; cases hpg
    | some o => rw [h] at hpg; simp only [Option.getD_some] at hpg; rw [hpg]
  obtain ⟨-, -, hgs⟩ := hok' gi constant set hgrp
  obtain ⟨hr, hsum⟩ := hgs g hg
  rw [foldl_add_atoms, hsum, hr]
  simp only [Nat.xor_zero]

/-- info: 'Pi2.Piop.planDiag_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.planDiag_of

end Pi2.Piop

end
