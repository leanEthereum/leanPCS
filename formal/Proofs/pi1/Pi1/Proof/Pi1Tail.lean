module

public import Pi1.Proof.Pi1Bus
public import Pi1.Proof.BusEq

/-!
# π1's tail after the first seven challenges

The challenges of π1 split into the first seven and the tail's (`pr_split_le`). At the first seven the tail reads the
bus of `bus`, whose pairs sum to the identities at `t` batched by `η` (`tailOf_busSum`), and the combined form of
`Bus.combine`. So the tail's data are those of π1 (**`tailOf_valid`**), and `tailSound` bounds a tail with a false
start.
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Finset Pi1.Rounds
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open scoped ENNReal

/-! ## Splits of the challenges -/

open Classical in
/-- **A split of the challenges.** If the last `b` challenges make `P x` true with probability at most `ε` whenever
the first `a` challenges `x` miss `S`, then `P` holds with probability at most `Pr[S] + ε`. -/
theorem pr_split_le (a b : ℕ) (P : List E → List E → Prop) (S : List E → Prop) (ε : ℝ≥0∞)
    (h : ∀ x : List E, x.length = a → ¬ S x → Pr{let y ← Pi1.Rounds.draws E b}[P x y] ≤ ε) :
    Pr{let c ← Pi1.Rounds.draws E (a + b)}[P (c.take a) (c.drop a)] ≤
      Pr{let x ← Pi1.Rounds.draws E a}[S x] + ε := by
  have hN : (Fintype.card E : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNt : (Fintype.card E : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [prEvent_draws_card, prEvent_draws_card, card_filter_append, card_filter, Fintype.sum_prod_type]
  simp only [← card_filter, Nat.cast_sum]
  have hx (x : Fin a → E) : ((univ.filter fun y : Fin b → E ↦ P (List.ofFn x) (List.ofFn y)).card : ℝ≥0∞) ≤
      (if S (List.ofFn x) then 1 else 0) * (Fintype.card E : ℝ≥0∞) ^ b + ε * (Fintype.card E : ℝ≥0∞) ^ b := by
    by_cases hS : S (List.ofFn x)
    · simp only [hS, ↓reduceIte, one_mul]
      refine le_add_right ?_
      have := card_le_univ (univ.filter fun y : Fin b → E ↦ P (List.ofFn x) (List.ofFn y))
      rw [Fintype.card_fun, Fintype.card_fin] at this
      exact_mod_cast this
    · have := h (List.ofFn x) List.length_ofFn hS
      rw [prEvent_draws_card] at this
      simpa only [hS, ↓reduceIte, zero_mul, zero_add] using
        (ENNReal.div_le_iff_le_mul (Or.inl (pow_ne_zero _ hN)) (Or.inl (ENNReal.pow_ne_top hNt))).mp this
  refine ENNReal.div_le_of_le_mul ((sum_le_sum fun x _ ↦ hx x).trans (le_of_eq ?_))
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, ← natCast_card_filter, pow_add, add_mul, ← mul_assoc _ ((Fintype.card E : ℝ≥0∞) ^ a),
    ENNReal.div_mul_cancel (pow_ne_zero _ hN) (ENNReal.pow_ne_top hNt)]
  ring

/-- An event on the first `a` challenges. -/
theorem pr_take_le (a b : ℕ) (P : List E → Prop) :
    Pr{let c ← Pi1.Rounds.draws E (a + b)}[P (c.take a)] ≤ Pr{let x ← Pi1.Rounds.draws E a}[P x] := by
  classical
  simpa only [add_zero] using pr_split_le a b (fun x _ ↦ P x) P 0 fun x _ hx ↦ by
    rw [prEvent_draws_card]
    simp only [hx, filter_false, card_empty, CharP.cast_eq_zero, ENNReal.zero_div, le_refl]

/-- An event on the last `b` challenges. -/
theorem pr_drop_le (a b : ℕ) (Q : List E → Prop) :
    Pr{let c ← Pi1.Rounds.draws E (a + b)}[Q (c.drop a)] ≤ Pr{let y ← Pi1.Rounds.draws E b}[Q y] := by
  classical
  have h := pr_split_le a b (fun _ y ↦ Q y) (fun _ ↦ False) _ fun _ _ _ ↦ le_rfl
  rw [prEvent_draws_card a] at h
  simpa only [filter_false, card_empty, CharP.cast_eq_zero, ENNReal.zero_div, zero_add] using h

/-- An event on two challenges counted as pairs. -/
theorem pr_pair_le (Q : E → E → Prop) [∀ a b, Decidable (Q a b)] (k : ℕ)
    (h : (univ.filter fun p : E × E ↦ Q p.1 p.2).card ≤ k * Fintype.card E) :
    Pr{let y ← Pi1.Rounds.draws E 2}[Q (y.getD 0 0) (y.getD 1 0)] ≤ k / (Fintype.card E : ℝ≥0∞) := by
  refine prEvent_draws_le_of_card 1 _ k ?_
  rw [pow_one]
  refine Eq.trans_le ?_ h
  have hofFn (v : Fin (1 + 1) → E) : List.ofFn v = [v 0, v 1] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    rfl
  refine card_bij' (fun v _ ↦ (v 0, v 1)) (fun p _ ↦ ![p.1, p.2]) (fun v hv ↦ ?_) (fun p hp ↦ ?_)
    (fun v _ ↦ ?_) (fun p _ ↦ rfl)
  · simpa only [mem_filter, mem_univ, true_and, hofFn, List.getD_cons_zero, List.getD_cons_succ] using hv
  · simpa only [mem_filter, mem_univ, true_and, hofFn, List.getD_cons_zero, List.getD_cons_succ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using hp
  · funext i
    fin_cases i <;> rfl

/-- An event on one challenge counted on `E`. -/
theorem pr_one_le (Q : E → Prop) [DecidablePred Q] (k : ℕ) (h : (univ.filter Q).card ≤ k) :
    Pr{let y ← Pi1.Rounds.draws E 1}[Q (y.headD 0)] ≤ k / (Fintype.card E : ℝ≥0∞) :=
  prEvent_draws_le_of_card 0 _ k (by rw [pow_zero, mul_one]; exact (card_filter_fin_one Q).le.trans h)

/-! ## The tail after the first seven challenges -/

section Tails

variable (s : Setup) (ports : List E) (W1 : ℕ → K) (C2 : List E → ℕ → K)

/-- The words of the stacks after the first five challenges `x`. -/
def wordsAt (x : List E) (g : ℕ) : ℕ → K :=
  if g = c1 then W1 else if g = c2 then C2 x else fun y ↦ s.fixed.getD y 0

/-- The stacks as values of `E` after the first five challenges `x`. -/
def stacksAt (x : List E) (g y : ℕ) : E := ofK (wordsAt s W1 C2 x g y)

/-- The tail after the first seven challenges `x`. -/
def tailAt (x : List E) : Tail := tailOf s ports (wordsAt s W1 C2 (x.take 5)) x

/-- The tail starts from a true χ claim, a true bus claim and a true bytecode term. -/
def StartTrue (x : List E) : Prop :=
  let T := tailAt s ports W1 C2 x
  transition T.packs T.trace T.u T.v = 0 ∧ ∑ i ∈ range (2 ^ 7), T.X i * T.Y i = 0 ∧ T.bytecodeValue = T.bytecode

theorem getD_take {l : List E} {n i : ℕ} (h : i < n) : (l.take n).getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

theorem tailOf_take (W : ℕ → ℕ → K) (l : List E) : tailOf s ports W (l.take 7) = tailOf s ports W l := by
  simp only [tailOf, getD_take, Nat.reduceLT]

theorem pi1Accepts_iff (prover : List E → List E) (l : List E) :
    pi1Accepts s ports W1 C2 prover l ↔
      (tailAt s ports W1 C2 (l.take 7)).accepts (fun y ↦ prover (l.take 7 ++ y)) (l.drop 7) := by
  rw [pi1Accepts, tailAt, List.take_take, show min 5 7 = 5 from rfl, tailOf_take]
  rfl

end Tails

/-! ## The bus and the tail's data -/

/-- Identity `i` at `t`, `I_0`, then `I_X` of each block, `I_T` and `I_glob`. -/
def idFun (S : ℕ → ℕ → E) (L : Layout) (ports : List E) (α ζ γ : E) (i : ℕ) (t : E) : E :=
  let dr : Draws E := ⟨α, ζ, γ, t, 0⟩
  if i = 0 then gateIdentity S L dr
  else if i ≤ L.blocks.length then (L.blocks[i - 1]?.map (blockIdentity S dr)).getD 0
  else if i = L.blocks.length + 1 then shuffleIdentity S L dr
  else globalIdentity S L dr ports

/-- The bus's sum is the identities batched by `η`. -/
theorem busSum_eq (S : ℕ → ℕ → E) (L : Layout) (ports : List E) (α ζ γ t η : E) :
    gateIdentity S L ⟨α, ζ, γ, t, η⟩ +
        (L.blocks.zipIdx.map fun (block, x) ↦ η ^ (1 + x) * blockIdentity S ⟨α, ζ, γ, t, η⟩ block).sum +
        η ^ (1 + L.blocks.length) * shuffleIdentity S L ⟨α, ζ, γ, t, η⟩ +
        η ^ (2 + L.blocks.length) * globalIdentity S L ⟨α, ζ, γ, t, η⟩ ports =
      ∑ i ∈ range (L.blocks.length + 3), η ^ i * idFun S L ports α ζ γ i t := by
  rw [show L.blocks.length + 3 = L.blocks.length + 1 + 1 + 1 by rfl, sum_range_succ, sum_range_succ,
    sum_range_succ', sum_zipIdx]
  have hblock : ∀ x ∈ range L.blocks.length, (L.blocks[x]?.map fun b ↦ η ^ (1 + (0 + x)) *
      blockIdentity S ⟨α, ζ, γ, t, η⟩ b).getD 0 = η ^ (x + 1) * idFun S L ports α ζ γ (x + 1) t := fun x hx ↦ by
    have hx := mem_range.mp hx
    simp only [idFun, List.getElem?_eq_getElem hx, Option.map_some, Option.getD_some, Nat.add_one_ne_zero,
      ↓reduceIte, show x + 1 ≤ L.blocks.length by omega, Nat.add_sub_cancel, zero_add, add_comm 1 x]
    rfl
  have h0 : idFun S L ports α ζ γ 0 t = gateIdentity S L ⟨α, ζ, γ, t, η⟩ := rfl
  have hT : idFun S L ports α ζ γ (L.blocks.length + 1) t = shuffleIdentity S L ⟨α, ζ, γ, t, η⟩ := by
    simp only [idFun, Nat.add_one_ne_zero, ↓reduceIte, show ¬ L.blocks.length + 1 ≤ L.blocks.length by omega]
    rfl
  have hglob : idFun S L ports α ζ γ (L.blocks.length + 1 + 1) t = globalIdentity S L ⟨α, ζ, γ, t, η⟩ ports := by
    simp only [idFun, Nat.add_one_ne_zero, ↓reduceIte, show ¬ L.blocks.length + 1 + 1 ≤ L.blocks.length by omega,
      show L.blocks.length + 1 + 1 ≠ L.blocks.length + 1 by omega]
    rfl
  rw [sum_congr rfl hblock, h0, hT, hglob]
  ring

/-- A column that lies in its stack, one of three. -/
def Fits (L : Layout) (c : Column) : Prop := c.stack < 3 ∧ c.offset + 2 ^ c.vars ≤ 2 ^ L.stacks.getD c.stack 0

theorem fits_of_mem {s : Setup} (hfits : SetupFits s) {c : Column} (hc : c ∈ allColumns s.layout ∨ c = default) :
    Fits s.layout c := by
  rcases hc with hc | rfl
  · exact hfits.inStacks.2 c hc
  · exact ⟨by decide, Nat.one_le_two_pow⟩

theorem getElem!_push_read (reads : Array Read) (r : Read) (j : ℕ) :
    (reads.push r)[j]! = if j < reads.size then reads[j]! else if j = reads.size then r else default := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  by_cases h1 : j < reads.size
  · simp only [h1.ne, h1, ↓reduceIte]
  · by_cases h2 : j = reads.size
    · simp only [h2, lt_self_iff_false, ↓reduceIte, Option.getD_some]
    · simp only [h1, h2, ↓reduceIte, Array.getElem?_eq_none (show reads.size ≤ j by omega), Option.getD_none]

section Valid

variable (s : Setup) (ports : List E)

/-- **What the tail reads of the bus.** On `E` the bus is `pure` of a bus of at most `2^7` pairs, whose forms read
only its own reads at its own points, whose reads lie in their stacks, and whose pairs sum to the identities. -/
theorem tailOf_bus (hfits : SetupFits s) (draws : List E) :
    ∃ b : Bus E, runPure (bus s.layout ports
        ⟨draws.getD 0 0, draws.getD 1 0, draws.getD 2 0, draws.getD 5 0, draws.getD 6 0⟩) = some b ∧
      b.pairs.size ≤ 2 ^ 7 ∧
      (∀ p ∈ b.pairs.toList, ∀ jk ∈ p.1.terms ++ p.2.terms,
        jk.1 < b.reads.size ∧ b.reads[jk.1]!.point < b.points.size) ∧
      (∀ j : ℕ, Fits s.layout b.reads[j]!.column) ∧
      ∀ S : ℕ → ℕ → E, ∑ i ∈ range (2 ^ 7), pairForm b S 0 i * pairForm b S 1 i =
        ∑ i ∈ range (s.layout.blocks.length + 3), draws.getD 6 0 ^ i *
          idFun S s.layout ports (draws.getD 0 0) (draws.getD 1 0) (draws.getD 2 0) i (draws.getD 5 0) := by
  obtain ⟨b, hb, hsize, hterms, hreads⟩ := bus_shape (m := Id) s.layout ports
    ⟨draws.getD 0 0, draws.getD 1 0, draws.getD 2 0, draws.getD 5 0, draws.getD 6 0⟩
  have hread (j : ℕ) (hj : j < b.reads.size) := hreads b.reads[j] (Array.getElem_mem_toList hj)
  have hle : b.pairs.size ≤ 2 ^ 7 := by
    have := List.length_zip (l₁ := s.layout.masks) (l₂ := s.layout.operands)
    have := hfits.shape.1
    have := hfits.shape.2.2.2
    omega
  refine ⟨b, by rw [hb]; rfl, hle, fun p hp jk hjk ↦ ?_, fun j ↦ fits_of_mem hfits ?_, fun S ↦ ?_⟩
  · have hj := hterms p hp jk hjk
    exact ⟨hj, by rw [getElem!_pos b.reads jk.1 hj]; exact (hread _ hj).1⟩
  · by_cases hj : j < b.reads.size
    · rw [getElem!_pos b.reads j hj]; exact (hread j hj).2
    · rw [getElem!_neg b.reads j hj]; exact .inr rfl
  · obtain ⟨b', hb', hsum⟩ := busEq (m := Id) s.layout ports
      ⟨draws.getD 0 0, draws.getD 1 0, draws.getD 2 0, draws.getD 5 0, draws.getD 6 0⟩ S hfits.fits hfits.shape.1
    obtain rfl : b' = b := Option.some.inj (congrArg runPure (hb'.symm.trans hb))
    rw [← sum_subset (range_mono hle) fun i _ hi ↦ ?_, hsum, busSum_eq]
    rw [pairForm, Array.getElem?_eq_none (by simpa only [mem_range, not_lt] using hi), zero_mul]

/-- **The tail's data are those of π1.** -/
theorem tailOf_valid (hfits : SetupFits s) (hp : s.layout.packs.overflow → 3 ≤ s.layout.packs.log)
    (W : ℕ → ℕ → K) (draws : List E) : (tailOf s ports W draws).Valid := by
  obtain ⟨b, hrun, hsize, hterms, hreads, -⟩ := tailOf_bus s ports hfits draws
  refine ⟨hp, le_max_right _ _, fun g hg ↦ ?_, fun rb a ρ hrb ↦ ?_⟩
  · obtain ⟨x, y, z, hxyz⟩ := List.length_eq_three.mp hfits.inStacks.1
    show s.layout.stacks.getD g 0 ≤
      s.layout.packs.rowVars + max (s.layout.stacks.foldl max 0 - s.layout.packs.rowVars) _
    rw [hxyz]
    interval_cases g <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.foldl_cons, List.foldl_nil] <;> omega
  · obtain ⟨form, bus', hc, hbus', hval⟩ := combineEq (m := Id) b rb a ρ s.layout.bytecode
      (ports.drop inputPorts).dropLast (fun g y ↦ ofK (W g y)) hsize hrb hterms
    have hrun' : runPure (Bus.combine b rb a ρ s.layout.bytecode (ports.drop inputPorts).dropLast) =
        some (form, bus') := by rw [hc]; rfl
    have hfit : ∀ jk ∈ form.terms, Fits s.layout bus'.reads[jk.1]!.column := fun jk _ ↦ by
      rw [hbus', getElem!_push_read]
      split_ifs
      · exact hreads _
      · exact fits_of_mem hfits (.inl (by simp only [allColumns, List.append_assoc, List.cons_append, List.mem_append,
          List.mem_cons, true_or, or_true]))
      · exact fits_of_mem hfits (.inr rfl)
    simp only [tailOf, hrun, Option.getD_some, hrun', Tail.stack]
    rw [← hval, formValue_eq bus' form _ (fun g ↦ s.layout.stacks.getD g 0) hfit]
    refine congrArg (form.constant + ·) (sum_congr rfl fun g _ ↦ sum_congr rfl fun x hx ↦ ?_)
    simp only [mem_range.mp hx, ↓reduceIte]

/-- The tail's bus claim is the identities batched by `η`. -/
theorem tailOf_busSum (hfits : SetupFits s) (W : ℕ → ℕ → K) (draws : List E) :
    ∑ i ∈ range (2 ^ 7), (tailOf s ports W draws).X i * (tailOf s ports W draws).Y i =
      ∑ i ∈ range (s.layout.blocks.length + 3), draws.getD 6 0 ^ i * idFun (fun g y ↦ ofK (W g y)) s.layout ports
        (draws.getD 0 0) (draws.getD 1 0) (draws.getD 2 0) i (draws.getD 5 0) := by
  obtain ⟨b, hrun, -, -, -, hsum⟩ := tailOf_bus s ports hfits draws
  simp only [tailOf, hrun, Option.getD_some]
  exact hsum _

end Valid

end Pi1.Proof

end
