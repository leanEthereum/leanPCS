module

public import Pi1.Proof.Bus
public import KeccakVmProofs.UniStatement.BasicFacts

/-!
# The value of a form as weights on the stacks

A form's value at the stacks is its constant plus each stack's words against the form's weights on them
(`formValue_eq`), if each read's column lies in its stack. On `E` `Aff.add` adds the other form's value times its
coefficient (`formValue_affAdd`), so the form of `Bus.combine` has the value of the `ρ` batch (`combineEq`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Finset Pi1.Flock
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Transcript (ChannelM)

/-- A read's value is its column's words against the read's weight on its stack. -/
theorem readValue_eq (bus : Bus E) (S : ℕ → ℕ → E) (j n : ℕ)
    (hn : bus.reads[j]!.column.offset + 2 ^ bus.reads[j]!.column.vars ≤ 2 ^ n) :
    readValue bus S j = ∑ x ∈ range (2 ^ n),
      (if bus.reads[j]!.column.offset ≤ x ∧ x < bus.reads[j]!.column.offset + 2 ^ bus.reads[j]!.column.vars then
        pointWeight (bus.points.getD bus.reads[j]!.point .sum) (x - bus.reads[j]!.column.offset) else 0) *
        S bus.reads[j]!.column.stack x := by
  set c := bus.reads[j]!.column
  simp only [ite_mul, zero_mul]
  rw [← sum_filter, show (range (2 ^ n)).filter (fun x ↦ c.offset ≤ x ∧ x < c.offset + 2 ^ c.vars) =
      Ico c.offset (c.offset + 2 ^ c.vars) by
    ext x; simp only [mem_filter, mem_range, mem_Ico]; omega, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp only [readValue, c, Nat.add_sub_cancel_left]

/-- One term's value is its weights against the stacks. -/
theorem term_eq (bus : Bus E) (S : ℕ → ℕ → E) (vars : ℕ → ℕ) (j : ℕ) (k : E)
    (hg : bus.reads[j]!.column.stack < 3)
    (hn : bus.reads[j]!.column.offset + 2 ^ bus.reads[j]!.column.vars ≤ 2 ^ vars bus.reads[j]!.column.stack) :
    k * readValue bus S j = ∑ g ∈ range 3, ∑ x ∈ range (2 ^ vars g),
      (if bus.reads[j]!.column.stack = g ∧ bus.reads[j]!.column.offset ≤ x ∧
          x < bus.reads[j]!.column.offset + 2 ^ bus.reads[j]!.column.vars then
        k * pointWeight (bus.points.getD bus.reads[j]!.point .sum) (x - bus.reads[j]!.column.offset) else 0) *
        S g x := by
  rw [sum_eq_single_of_mem _ (mem_range.mpr hg) fun g _ hne ↦ sum_eq_zero fun x _ ↦ by
    simp [show bus.reads[j]!.column.stack ≠ g from fun h ↦ hne h.symm], readValue_eq bus S j _ hn, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp_all [mul_assoc]

/-- **A form's value is its weights against the stacks**, if each read's column lies in its stack, one of three. -/
theorem formValue_eq (bus : Bus E) (form : Aff E) (S : ℕ → ℕ → E) (vars : ℕ → ℕ)
    (h : ∀ jk ∈ form.terms, bus.reads[jk.1]!.column.stack < 3 ∧
      bus.reads[jk.1]!.column.offset + 2 ^ bus.reads[jk.1]!.column.vars ≤ 2 ^ vars bus.reads[jk.1]!.column.stack) :
    formValue bus form S =
      form.constant + ∑ g ∈ range 3, ∑ x ∈ range (2 ^ vars g), formWeight bus form g x * S g x := by
  obtain ⟨constant, terms⟩ := form
  rw [formValue]
  refine congrArg (_ + ·) ?_
  simp only [formWeight] at h ⊢
  induction terms with
  | nil => simp
  | cons jk terms ih =>
    obtain ⟨j, k⟩ := jk
    obtain ⟨hg, hn⟩ := h (j, k) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    rw [ih fun jk hjk ↦ h jk (List.mem_cons_of_mem _ hjk), term_eq bus S vars j k hg hn]

/-! ## The combined form -/

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- `Aff.add` on `E`. -/
def affAdd (form other : Aff E) (k : E) : Aff E :=
  ⟨form.constant + k * other.constant, other.terms.foldl
    (fun terms e ↦ insertOrdered (e.1, (lookupOrdered terms e.1).getD 0 + k * e.2) terms) form.terms⟩

theorem affAdd_eq (form other : Aff E) (k : E) :
    (Aff.add form other k : ChannelM m (Aff E)) = pure (affAdd form other k) := by
  simp only [Aff.add, mul_eq, add_eq, entryAdd_eq, pure_bind, foldlM_pure']
  rfl

theorem formValue_def (bus : Bus E) (form : Aff E) (S : ℕ → ℕ → E) :
    formValue bus form S = form.constant + (form.terms.map fun e ↦ e.2 * readValue bus S e.1).sum := rfl

/-- A map built by `insertOrdered` from the terms `l` has its keys below `n` if the map and the terms have. -/
theorem key_foldl_insert {α : Type} (n : ℕ) (key : α → ℕ) (value : List (ℕ × E) → α → E) :
    ∀ (l : List α) (map : List (ℕ × E)), (∀ e ∈ map, e.1 < n) → (∀ a ∈ l, key a < n) →
      ∀ e ∈ l.foldl (fun map a ↦ insertOrdered (key a, value map a) map) map, e.1 < n
  | [], _, h, _ => h
  | a :: l, _, h, hl => key_foldl_insert n key value l _
      (fun e he ↦ (mem_insertOrdered he).elim (fun he ↦ he ▸ hl a List.mem_cons_self) (h e))
      fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)

/-- `affAdd` keeps the keys ascending and below `n`, and adds `k` times the other form's value. -/
theorem formValue_affAdd (bus : Bus E) (S : ℕ → ℕ → E) (n : ℕ) (form other : Aff E) (k : E)
    (h : Ascending form.terms) (hn : ∀ e ∈ form.terms, e.1 < n) (ho : ∀ e ∈ other.terms, e.1 < n) :
    Ascending (affAdd form other k).terms ∧ (∀ e ∈ (affAdd form other k).terms, e.1 < n) ∧
      formValue bus (affAdd form other k) S = formValue bus form S + k * formValue bus other S := by
  obtain ⟨hasc, hsum⟩ := sum_foldl_insert (readValue bus S) Prod.fst (fun e ↦ k * e.2) other.terms form.terms h
  refine ⟨hasc, key_foldl_insert n Prod.fst _ other.terms form.terms hn ho, ?_⟩
  rw [formValue_def, formValue_def, formValue_def, affAdd, hsum]
  simp only [mul_assoc, List.sum_map_mul_left]
  ring

/-- A fold whose step adds each pair's forms times the coefficients `cx`, `cy` of its index adds their values. -/
theorem formValue_foldl (bus : Bus E) (S : ℕ → ℕ → E) (n : ℕ) (cx cy : ℕ → E)
    (step : Aff E → (Aff E × Aff E) × ℕ → Aff E)
    (hstep : ∀ form p, step form p = affAdd (affAdd form p.1.1 (cx p.2)) p.1.2 (cy p.2)) :
    ∀ (l : List ((Aff E × Aff E) × ℕ)) (form : Aff E), Ascending form.terms → (∀ e ∈ form.terms, e.1 < n) →
      (∀ p ∈ l, ∀ e ∈ p.1.1.terms ++ p.1.2.terms, e.1 < n) →
      Ascending (l.foldl step form).terms ∧ (∀ e ∈ (l.foldl step form).terms, e.1 < n) ∧
        formValue bus (l.foldl step form) S = formValue bus form S +
          (l.map fun p ↦ cx p.2 * formValue bus p.1.1 S + cy p.2 * formValue bus p.1.2 S).sum
  | [], _, h, hn, _ => ⟨h, hn, by simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]⟩
  | p :: l, form, h, hn, hl => by
    have hp := hl p List.mem_cons_self
    obtain ⟨h₁, hn₁, hv₁⟩ := formValue_affAdd bus S n form p.1.1 (cx p.2) h hn fun e he ↦
      hp e (List.mem_append_left _ he)
    obtain ⟨h₂, hn₂, hv₂⟩ := formValue_affAdd bus S n _ p.1.2 (cy p.2) h₁ hn₁ fun e he ↦
      hp e (List.mem_append_right _ he)
    rw [← hstep] at h₂ hn₂ hv₂
    obtain ⟨h', hn', hv'⟩ := formValue_foldl bus S n cx cy step hstep l _ h₂ hn₂ fun q hq ↦
      hl q (List.mem_cons_of_mem _ hq)
    refine ⟨h', hn', ?_⟩
    rw [List.foldl_cons, hv', hv₂, hv₁, List.map_cons, List.sum_cons]
    ring

/-- A fold of the pairs with `y` on the new read `n` has the pairs' values and `y` times the value of read `n`, if
the pairs read below `n`. -/
theorem formValue_combine (bus : Bus E) (S : ℕ → ℕ → E) (n : ℕ) (cx cy : ℕ → E) (y : E)
    (step : Aff E → (Aff E × Aff E) × ℕ → Aff E)
    (hstep : ∀ form p, step form p = affAdd (affAdd form p.1.1 (cx p.2)) p.1.2 (cy p.2))
    (l : List ((Aff E × Aff E) × ℕ)) (hl : ∀ p ∈ l, ∀ e ∈ p.1.1.terms ++ p.1.2.terms, e.1 < n) :
    formValue bus ⟨(l.foldl step ⟨0, []⟩).constant, insertOrdered (n, y) (l.foldl step ⟨0, []⟩).terms⟩ S =
      (l.map fun p ↦ cx p.2 * formValue bus p.1.1 S + cy p.2 * formValue bus p.1.2 S).sum + y * readValue bus S n := by
  obtain ⟨hasc, hn, hv⟩ := formValue_foldl bus S n cx cy step hstep l ⟨0, []⟩ List.Pairwise.nil nofun hl
  have hsum := (insertOrdered_sum (readValue bus S) n y _ hasc).2
  rw [lookupOrdered_none _ _ fun e he ↦ (hn e he).ne, Option.getD_none, zero_mul, add_zero] at hsum
  rw [formValue_def, hsum]
  dsimp only
  rw [← add_assoc, ← formValue_def, hv, show formValue bus ⟨0, []⟩ S = 0 from zero_add 0, zero_add]

/-- A sum over a list with its indices from `s` is a sum over the indices. -/
theorem sum_zipIdx {β : Type} (f : β × ℕ → E) : ∀ (l : List β) (s : ℕ),
    ((l.zipIdx s).map f).sum = ∑ i ∈ range l.length, (l[i]?.map fun b ↦ f (b, s + i)).getD 0
  | [], _ => by simp only [List.zipIdx_nil, List.map_nil, List.sum_nil, List.length_nil, range_zero, sum_empty]
  | b :: l, s => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, sum_zipIdx f l, List.length_cons, sum_range_succ', add_comm]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, add_zero,
      add_assoc, add_comm 1]

/-- Pushing a point and a read keeps the value of a form of old reads at old points. -/
theorem formValue_push (bus : Bus E) (S : ℕ → ℕ → E) (point : Point E) (read : Read) (form : Aff E)
    (h : ∀ e ∈ form.terms, e.1 < bus.reads.size ∧ bus.reads[e.1]!.point < bus.points.size) :
    formValue ⟨bus.points.push point, bus.reads.push read, bus.pairs⟩ form S = formValue bus form S := by
  simp only [formValue_def]
  refine congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun e he ↦ ?_))
  have hread : (bus.reads.push read)[e.1]! = bus.reads[e.1]! := by
    simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push, (h e he).1.ne, ↓reduceIte]
  have hpoint : (bus.points.push point).getD bus.reads[e.1]!.point .sum =
      bus.points.getD bus.reads[e.1]!.point .sum := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, (h e he).2.ne, ↓reduceIte]
  simp only [readValue, hread, hpoint]

/-- **The combined form is the batch of the pairs.** -/
theorem combineEq : CombineEq := by
  intro m _ _ bus rb a rho bytecode point S hsize hrb hreads
  simp only [Bus.combine, eqKernel_eq, zero_eq, mul_eq, square_eq, affAdd_eq, ite_pure, pure_bind, foldlM_pure',
    Aff.ofConstant, Array.size_push, Nat.add_sub_cancel]
  refine ⟨_, _, rfl, rfl, (formValue_combine _ S _
    (fun i ↦ if i / 64 = 0 then eqAt rb (i % 64) * rho else eqAt rb (i % 64) * rho * rho)
    (fun i ↦ eqAt rb (i % 64) * rho * (rho * rho) * a.getD (i / 64) 0) _ _ (fun form p ↦ ?_) _
    fun p hp e he ↦ (hreads p.1 (List.fst_mem_of_mem_zipIdx hp) e he).1).trans ?_⟩
  · have heq : (KeccakVmProofs.UniStatement.eqKernel rb).size = 64 := by
      rw [KeccakVmProofs.UniStatement.size_eqKernel, hrb]; rfl
    have hat (i : ℕ) : (KeccakVmProofs.UniStatement.eqKernel rb)[i % 64]! = eqAt rb (i % 64) := by
      rw [Array.getElem!_eq_getD, default_E, KeccakVmProofs.UniStatement.eqKernel_getD _ _ (by
        rw [hrb]; exact Nat.mod_lt _ (by norm_num)), eqAt_eq_prod]
    simp only [heq, hat, beq_iff_eq, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD, default_E]
    split_ifs <;> rfl
  set bus' : Bus E := ⟨bus.points.push (.eq point), bus.reads.push ⟨bytecode, bus.points.size⟩, bus.pairs⟩
  have hbytecode : readValue bus' S bus.reads.size =
      ∑ i ∈ range (2 ^ bytecode.vars), eqAt point i * S bytecode.stack (bytecode.offset + i) := by
    simp only [bus', readValue, pointWeight, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_push, ↓reduceIte, Option.getD_some]
  have hpair (i : ℕ) (c d : E) : (bus.pairs.toList[i]?.map fun b ↦ c * formValue bus' b.1 S +
      d * formValue bus' b.2 S).getD 0 = c * pairForm bus S 0 i + d * pairForm bus S 1 i := by
    rw [pairForm, pairForm, ← Array.getElem?_toList]
    cases h : bus.pairs.toList[i]? with
    | none => simp only [Option.map_none, Option.getD_none, mul_zero, add_zero]
    | some b =>
      have hb := hreads b (List.mem_of_getElem? h)
      simp only [Option.map_some, Option.getD_some, bus', formValue_push bus S _ _ _ fun e he ↦
        hb e (List.mem_append_left _ he), formValue_push bus S _ _ _ fun e he ↦ hb e (List.mem_append_right _ he),
        ↓reduceIte, one_ne_zero]
  rw [sum_zipIdx, hbytecode, sum_subset (range_mono (show bus.pairs.toList.length ≤ 64 * 2 by simpa using hsize))
    fun i _ hi ↦ by rw [List.getElem?_eq_none (by simpa using hi)]; rfl]
  simp only [zero_add, hpair]
  rw [sum_range_mul 64 2, sum_range_succ, sum_range_one, ← sum_add_distrib,
    show rho * rho * (rho * rho) = rho ^ 4 by ring]
  congr 1
  simp only [Tail.pairValue, rowValue, hrb, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr : r < 64 := mem_range.mp hr
  simp only [Nat.mul_zero, Nat.mul_one, add_zero, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr,
    Nat.add_div_right _ (by norm_num : 0 < 64), Nat.add_mod_right, zero_add, one_ne_zero, ↓reduceIte, Nat.reducePow]
  ring

end Pi1.Proof

end
