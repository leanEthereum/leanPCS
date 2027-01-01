module

public import Pi1.Proof.HonestSpecRoundsTables
public import Pi1.Proof.HonestSpecRoundsStages
public import Pi1.Proof.HonestTail
public import Pi1.Proof.HonestSpecWeights

/-!
# The Spec prover's messages are the honest tail's

The honest tail prover's message in each stage (`honest_bus`, `honest_a`, `honest_rows`, `honest_slots`) is the
coefficients of a true round polynomial or the cover's true values. If the Spec prover's arrays hold the model's tables
(`IsTable`), its message is the same in a bus round (`busMessage`), for `a` (`aMessage`), for the stacks' pairs
(`stacksMessage`) and for a table's joint sum (`tableMessage`, `foldl_live`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Finset Polynomial Pi1.Rounds Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Pi1.Proof.Knowledge (tailChalsOf)

/-! ## Lists -/

theorem sum_map_range {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f n, sum_range_succ]; simp

theorem length_flatten_const {w : ℕ} : ∀ (R : List (List E)), (∀ r ∈ R, r.length = w) → R.flatten.length = w * R.length
  | [], _ => by simp
  | r :: R, h => by
    rw [List.flatten_cons, List.length_append, length_flatten_const R fun r hr ↦ h r (List.mem_cons_of_mem _ hr),
      h r List.mem_cons_self, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem snd_length {D : Done} {w : ℕ} (hw : ∀ x ∈ D, x.2.length = w) : ∀ r ∈ D.map Prod.snd, r.length = w :=
  fun _ hr ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr; exact hw x hx

theorem chalsAt_eq (j : ℕ) (D : Done) : chalsAt j D = (D.map Prod.snd).map (·.getD j 0) := by
  simp [chalsAt, Function.comp_def]

/-- The challenges at `2 i + j` of rounds of two are challenge `j` of each round. -/
theorem chal_pairs (D : Done) (hw : ∀ x ∈ D, x.2.length = 2) {j : ℕ} (hj : j < 2) :
    Tail.chal (D.map Prod.snd).flatten (2 * · + j) D.length = chalsAt j D := by
  have h := chal_flatten [] (D.map Prod.snd) (w := 2) (j := j) (snd_length hw) hj (idx := (2 * · + j))
    fun i ↦ by simp
  rw [List.nil_append, List.length_map] at h
  rw [h, chalsAt_eq]

theorem chal_append_left {A B : List E} {idx : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, idx k < A.length) :
    Tail.chal (A ++ B) idx n = Tail.chal A idx n :=
  List.map_congr_left fun k hk ↦ List.getD_append _ _ _ _ (h k (List.mem_range.mp hk))

theorem chal_append_self (A r : List E) : Tail.chal (A ++ r) (A.length + ·) r.length = r := by
  refine List.ext_getElem (by simp [Tail.chal]) fun i h₁ h₂ ↦ ?_
  simp only [Tail.chal, List.getElem_map, List.getElem_range]
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ h₂]

/-! ## The honest messages -/

section Honest

variable (t : Tail) (hv : t.Valid) {pre : List E}
include hv

theorem honest_bus {k : ℕ} (hk : pre.length = 2 * k) (h6 : k < 6) : Tail.honest t pre =
    [((Tail.busSum t).H (Tail.chal pre (2 * ·) k)).coeff 0, ((Tail.busSum t).H (Tail.chal pre (2 * ·) k)).coeff 2,
      upperHalf (2 ^ (5 - k)) (foldsOf (bundle t.packs t.trace t.u t.v) (Tail.chal pre (2 * · + 1) k))] := by
  rw [Tail.honest_msgs hv]
  simp only [Tail.honestMsg, hk, show 2 * k < 12 by omega, ↓reduceIte, show 2 * k / 2 = k by omega, honestSent,
    List.cons_append, List.nil_append]

theorem honest_a (hk : pre.length = 12) : Tail.honest t pre = Tail.honestA t pre := by
  rw [Tail.honest_msgs hv]
  simp only [Tail.honestMsg, hk, lt_self_iff_false, ↓reduceIte]

omit hv in
/-- A function of the challenges that does not change from `m` challenges on. -/
theorem eq_append {α : Type} (F : List E → α) {m : ℕ}
    (h : ∀ (ch : List E) (y : E), m ≤ ch.length → F (ch ++ [y]) = F ch) :
    ∀ (x A : List E), m ≤ A.length → F (A ++ x) = F A
  | [], A, _ => by rw [List.append_nil]
  | y :: x, A, hA => by
    rw [show A ++ y :: x = (A ++ [y]) ++ x by simp, eq_append F h x _ (by simp only [List.length_append]; omega),
      h A y hA]

/-- **The honest message of the rows** after `ρ` is the joint sum's honest message of the rows. -/
theorem honest_rows {A : List E} (hA : A.length = 13) {x : List E}
    (hx : 8 + x.length < t.packs.rowAt t.packs.rowVars) :
    Tail.honest t (A ++ x) = (Tail.joint t A (msgs A (Tail.honest t))).honestRow (A.drop 5 ++ x)
      (fun c ↦ msgs (A ++ x) (Tail.honest t) (5 + c)) (Tail.startTarget t A (msgs A (Tail.honest t))) := by
  rw [Tail.honest_msgs hv]
  simp only [Tail.honestMsg, List.length_append, hA, show ¬13 + x.length < 12 by omega,
    show 13 + x.length ≠ 12 by omega, show 13 + x.length < 5 + t.packs.rowAt t.packs.rowVars by omega, ↓reduceIte]
  rw [eq_append (fun ch ↦ Tail.joint t ch (msgs ch (Tail.honest t))) (fun ch y h ↦ Tail.joint_append t _ h) x A
      (by omega),
    eq_append (fun ch ↦ Tail.startTarget t ch (msgs ch (Tail.honest t))) (fun ch y h ↦ Tail.startTarget_append t _ h)
      x A (by omega),
    List.drop_append_of_le_length (by omega)]

/-- **The honest message of a slot round** is the joint sum's, at the slot weights after the rows. -/
theorem honest_slots {A x : List E} (hA : A.length = 13) (hx : 8 + x.length = t.packs.rowAt t.packs.rowVars)
    (s : List E) :
    Tail.honest t (A ++ x ++ s) = (Tail.joint t A (msgs A (Tail.honest t))).honestSlot
      (Tail.rowsEnd t (A ++ x) (msgs (A ++ x) (Tail.honest t))).2 (rowPoint t.packs (A.drop 5 ++ x) t.packs.rowVars)
      s := by
  have hslot : t.slotAt = ((A ++ x).length + ·) := funext fun i ↦ by
    simp only [Tail.slotAt, List.length_append, hA]
    have := rowAt_rowVars hv.packs
    omega
  have hAx : 5 + t.packs.rowAt t.packs.rowVars ≤ (A ++ x).length := by simp only [List.length_append]; omega
  rw [Tail.honest_msgs hv]
  simp only [Tail.honestMsg, List.length_append, hA, show ¬13 + x.length + s.length < 12 by omega,
    show 13 + x.length + s.length ≠ 12 by omega,
    show ¬13 + x.length + s.length < 5 + t.packs.rowAt t.packs.rowVars by omega, ↓reduceIte]
  rw [eq_append (fun ch ↦ Tail.rowsEnd t ch (msgs ch (Tail.honest t))) (fun ch y h ↦ Tail.rowsEnd_append t _ hv h) s
      _ hAx,
    eq_append (fun ch ↦ rowPoint t.packs (ch.drop 5) t.packs.rowVars) (fun ch y h ↦ Tail.rowPoint_drop_append t hv h)
      s _ hAx, List.drop_append_of_le_length (by omega)]
  simp only [hslot, Nat.add_zero]
  rw [show 13 + x.length + s.length - (A ++ x).length = s.length by simp only [List.length_append, hA]; omega,
    chal_append_self, List.append_assoc,
    eq_append (fun ch ↦ Tail.joint t ch (msgs ch (Tail.honest t))) (fun ch y h ↦ Tail.joint_append t _ h) _ A
      (by omega)]

end Honest

/-! ## The bus rounds and `a` -/

section Bus

variable (t : Tail) {X₀ Y₀ : Array E} (hX : IsTable 7 X₀ t.X)

theorem busSum_H (r : List E) (i : ℕ) :
    ((Tail.busSum t).H r).coeff i = (pairPoly (foldAll t.X r) (foldAll t.Y r) (2 ^ (7 - r.length - 1))).coeff i := by
  simp only [ProdSum.H, Tail.busSum, sum_range_one, C_1, one_mul]
  rfl

include hX in
/-- **A bus round's message** is the honest one. -/
theorem busMessage (hv : t.Valid) (hY : IsTable 7 Y₀ t.Y) {T₀ : Array E} (hT₀ : T₀.size = 64)
    (hT : ∀ k < 64, T₀.getD k 0 = bundle t.packs t.trace t.u t.v k) (D : Done) (hD : D.length < 6)
    (hw : ∀ x ∈ D, x.2.length = 2) :
    Tail.honest t (D.map Prod.snd).flatten =
      [(Prover.pairMessage ((chalsAt 0 D).foldl Prover.fold X₀) ((chalsAt 0 D).foldl Prover.fold Y₀)).1,
        (Prover.pairMessage ((chalsAt 0 D).foldl Prover.fold X₀) ((chalsAt 0 D).foldl Prover.fold Y₀)).2,
        Prover.upper ((chalsAt 1 D).foldl Prover.halve T₀)] := by
  have hlen : (D.map Prod.snd).flatten.length = 2 * D.length := by
    rw [length_flatten_const _ (snd_length hw), List.length_map]
  have h0 := chal_pairs D hw (j := 0) (by norm_num)
  have h1 := chal_pairs D hw (j := 1) (by norm_num)
  simp only [add_zero] at h0
  rw [honest_bus t hv hlen hD, h0, h1]
  have hl : (chalsAt 0 D).length = D.length := chalsAt_length 0 D
  have hX' := hX.foldl (chalsAt 0 D) (V := 7 - D.length) (by rw [hl]; omega)
  have hY' := hY.foldl (chalsAt 0 D) (V := 7 - D.length) (by rw [hl]; omega)
  rw [show 7 - D.length = 6 - D.length + 1 by omega] at hX' hY'
  rw [hX'.pairMessage hY', busSum_H, busSum_H, hl, show 7 - D.length - 1 = 6 - D.length by omega]
  obtain ⟨hs, hT'⟩ := halve_foldl T₀ _ hT₀ hT (chalsAt 1 D) (by rw [chalsAt_length]; omega)
  rw [chalsAt_length] at hs hT'
  rw [upper_eq, hs, show 2 ^ (6 - D.length) / 2 = 2 ^ (5 - D.length) by
    rw [show 6 - D.length = 5 - D.length + 1 by omega, pow_succ, Nat.mul_div_cancel _ two_pos]]
  simp only [List.cons.injEq, and_true, true_and]
  refine upperHalf_congr fun i hi ↦ ?_
  rw [tableOf, hT' i (by rw [show 6 - D.length = 5 - D.length + 1 by omega, pow_succ]; omega)]

include hX in
theorem pairValue_foldl (rb : List E) (hrb : rb.length = 6) {j : ℕ}
    (hj : j < 2) : (rb.foldl Prover.fold X₀).getD j 0 = Tail.pairValue t.X rb j := by
  have h := hX.foldl rb (V := 1) (by omega)
  rw [← Tail.foldAll_pair _ _ hrb, ← h.2 j (by omega)]
  rfl

include hX in
/-- **`a`'s message** is the honest one. -/
theorem aMessage (hv : t.Valid) (D : Done) (hD : D.length = 6) (hw : ∀ x ∈ D, x.2.length = 2) :
    Tail.honest t (D.map Prod.snd).flatten =
      [((chalsAt 0 D).foldl Prover.fold X₀).getD 0 0, ((chalsAt 0 D).foldl Prover.fold X₀).getD 1 0] := by
  have hlen : (D.map Prod.snd).flatten.length = 12 := by
    rw [length_flatten_const _ (snd_length hw), List.length_map, hD]
  have h0 := chal_pairs D hw (j := 0) (by norm_num)
  simp only [add_zero, hD] at h0
  rw [honest_a t hv hlen, Tail.honestA, h0, pairValue_foldl t hX _ (by rw [chalsAt_length, hD]) (by norm_num),
    pairValue_foldl t hX _ (by rw [chalsAt_length, hD]) (by norm_num)]

end Bus

/-! ## Messages of joint sums -/

/-- **A joint sum's message** is the coefficients of the sum of its products' polynomials. -/
theorem message_of_forall₂ (J : Prover.Joint) {qp qt : List (Polynomial E)}
    (hp : List.Forall₂ (fun p q ↦ Prover.pairMessage p.1 p.2 = (q.coeff 0, q.coeff 2) ∧ q.coeff 3 = 0) J.pairs qp)
    (ht : List.Forall₂ (fun p q ↦ Prover.tripleMessage p.1 p.2.1 p.2.2 = (q.coeff 0, q.coeff 2, q.coeff 3))
      J.triples qt) :
    J.message = ((qp.sum + qt.sum).coeff 0, (qp.sum + qt.sum).coeff 2, (qp.sum + qt.sum).coeff 3) := by
  have h₁ : ∀ {ps qs}, List.Forall₂ (fun (p : Array E × Array E) (q : Polynomial E) ↦
      Prover.pairMessage p.1 p.2 = (q.coeff 0, q.coeff 2) ∧ q.coeff 3 = 0) ps qs →
      (ps.map fun p ↦ (Prover.pairMessage p.1 p.2).1).sum = qs.sum.coeff 0 ∧
        (ps.map fun p ↦ (Prover.pairMessage p.1 p.2).2).sum = qs.sum.coeff 2 ∧ qs.sum.coeff 3 = 0 := by
    intro ps qs h
    induction h with
    | nil => simp
    | cons h _ ih => simp [h.1, h.2, ih.1, ih.2.1, ih.2.2]
  have h₂ : ∀ {ts qs}, List.Forall₂ (fun (p : Array E × Array E × Array E) (q : Polynomial E) ↦
      Prover.tripleMessage p.1 p.2.1 p.2.2 = (q.coeff 0, q.coeff 2, q.coeff 3)) ts qs →
      (ts.map fun p ↦ (Prover.tripleMessage p.1 p.2.1 p.2.2).1).sum = qs.sum.coeff 0 ∧
        (ts.map fun p ↦ (Prover.tripleMessage p.1 p.2.1 p.2.2).2.1).sum = qs.sum.coeff 2 ∧
        (ts.map fun p ↦ (Prover.tripleMessage p.1 p.2.1 p.2.2).2.2).sum = qs.sum.coeff 3 := by
    intro ts qs h
    induction h with
    | nil => simp
    | cons h _ ih => simp [h, ih.1, ih.2.1, ih.2.2]
  replace h₁ := h₁ hp
  replace h₂ := h₂ ht
  rw [message_sum, h₁.1, h₁.2.1, h₂.1, h₂.2.1, h₂.2.2, coeff_add, coeff_add, coeff_add, h₁.2.2, zero_add]

/-- Two lists made from the same indices are related if each pair of entries is. -/
theorem forall₂_range {α β : Type} {R : α → β → Prop} {f : ℕ → α} {g : ℕ → β} {n : ℕ} (h : ∀ i < n, R (f i) (g i)) :
    List.Forall₂ R ((List.range n).map f) ((List.range n).map g) :=
  List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun i hi ↦ h i (List.mem_range.mp hi)))

theorem pairFits {V : ℕ} {a b : Array E} {f g : ℕ → E} (r : List E) (hr : r.length < V) (ha : IsTable V a f)
    (hb : IsTable V b g) :
    Prover.pairMessage (r.foldl Prover.fold a) (r.foldl Prover.fold b) =
        ((pairPoly (foldAll f r) (foldAll g r) (2 ^ (V - r.length - 1))).coeff 0,
          (pairPoly (foldAll f r) (foldAll g r) (2 ^ (V - r.length - 1))).coeff 2) ∧
      (pairPoly (foldAll f r) (foldAll g r) (2 ^ (V - r.length - 1))).coeff 3 = 0 :=
  ⟨(ha.foldl r (V := V - r.length - 1 + 1) (by omega)).pairMessage (hb.foldl r (by omega)),
    pairPoly_coeff_three _ _ _⟩

theorem tripleFits {V : ℕ} {a b c : Array E} {f g h : ℕ → E} (r : List E) (hr : r.length < V) (ha : IsTable V a f)
    (hb : IsTable V b g) (hc : IsTable V c h) :
    Prover.tripleMessage (r.foldl Prover.fold a) (r.foldl Prover.fold b) (r.foldl Prover.fold c) =
      ((triplePoly (foldAll f r) (foldAll g r) (foldAll h r) (2 ^ (V - r.length - 1))).coeff 0,
        (triplePoly (foldAll f r) (foldAll g r) (foldAll h r) (2 ^ (V - r.length - 1))).coeff 2,
        (triplePoly (foldAll f r) (foldAll g r) (foldAll h r) (2 ^ (V - r.length - 1))).coeff 3) :=
  (ha.foldl r (V := V - r.length - 1 + 1) (by omega)).tripleMessage (hb.foldl r (by omega)) (hc.foldl r (by omega))

/-! ## Round polynomials -/

theorem pairPoly_add_left (a a' b : ℕ → E) (n : ℕ) : pairPoly (a + a') b n = pairPoly a b n + pairPoly a' b n := by
  refine (sum_congr rfl fun i _ ↦ ?_).trans sum_add_distrib
  simp only [ProdSum.lin, Pi.add_apply, C_add]
  ring

theorem prodSum_H {P : ProdSum} (hn : P.n = 3) (hc : ∀ g, P.coef g = 1) (r : List E) :
    P.H r = ∑ g ∈ range 3, pairPoly (foldAll (P.A g) r) (foldAll (P.B g) r) (2 ^ (P.vars - r.length - 1)) := by
  simp only [ProdSum.H, hn, hc, C_1, one_mul]
  rfl

theorem slots_H (R : JointSum) (W r s : List E) : (R.slots W r).H s =
    pairPoly (foldAll (fun σ ↦ W.getD σ 0) s) (foldAll R.word (r ++ s)) (2 ^ (R.vars - r.length - s.length - 1)) := by
  simp only [ProdSum.H, JointSum.slots, sum_range_one, C_1, one_mul, foldAll, List.foldl_append]
  rfl

theorem raw_H (R : JointSum) (r : List E) : R.raw.H r =
    pairPoly (foldAll (rawWeight R.packs R.u R.v R.f) r) (foldAll (rawWord R.packs R.trace) r)
      (2 ^ (cut R.packs - r.length - 1)) := by
  simp only [ProdSum.H, JointSum.raw, sum_range_one, C_1, one_mul]
  rfl

/-! ## The stacks' pairs and a table's joint sum -/

/-- **The message of the stacks' pairs** and more pairs `extra`, the slot weights `Wf` added to `C1`'s weights. -/
theorem stacksMessage {P : ProdSum} (hn : P.n = 3) (hc : ∀ g, P.coef g = 1) {q : List E} (hq : q.length < P.vars)
    {a b : ℕ → Array E} {Wf : ℕ → E}
    (ha : ∀ g < 3, IsTable (P.vars - q.length) (a g) fun j ↦ foldAll (P.A g) q j + if g = 0 then Wf j else 0)
    (hb : ∀ g < 3, IsTable (P.vars - q.length) (b g) (foldAll (P.B g) q)) {extra : List (Array E × Array E)}
    {qe : List E[X]}
    (he : List.Forall₂ (fun p q ↦ Prover.pairMessage p.1 p.2 = (q.coeff 0, q.coeff 2) ∧ q.coeff 3 = 0) extra qe) :
    let H := pairPoly Wf (foldAll (P.B 0) q) (2 ^ (P.vars - q.length - 1)) + qe.sum + P.H q
    (⟨(List.range 3).map (fun g ↦ (a g, b g)) ++ extra, []⟩ : Prover.Joint).message =
      (H.coeff 0, H.coeff 2, H.coeff 3) := by
  intro H
  set n := 2 ^ (P.vars - q.length - 1)
  have hV : P.vars - q.length = P.vars - q.length - 1 + 1 := by omega
  have hsplit (g : ℕ) : pairPoly (fun j ↦ foldAll (P.A g) q j + if g = 0 then Wf j else 0) (foldAll (P.B g) q) n =
      pairPoly (foldAll (P.A g) q) (foldAll (P.B g) q) n + if g = 0 then pairPoly Wf (foldAll (P.B g) q) n else 0 := by
    split_ifs
    · exact pairPoly_add_left _ _ _ _
    · simp only [add_zero]
  refine (message_of_forall₂ _ (qp := (List.range 3).map (fun g ↦ pairPoly
      (fun j ↦ foldAll (P.A g) q j + if g = 0 then Wf j else 0) (foldAll (P.B g) q) n) ++ qe) (qt := [])
    (List.rel_append (forall₂_range fun j hj ↦ ⟨(hV ▸ ha j hj).pairMessage (hV ▸ hb j hj),
      pairPoly_coeff_three _ _ _⟩) he) List.Forall₂.nil).trans ?_
  · have hs : ((List.range 3).map (fun g ↦ pairPoly (fun j ↦ foldAll (P.A g) q j + if g = 0 then Wf j else 0)
        (foldAll (P.B g) q) n) ++ qe).sum + ([] : List E[X]).sum = H := by
      simp only [List.sum_append, List.sum_nil, add_zero, sum_map_range, hsplit, sum_add_distrib, sum_ite_eq',
        mem_range, show 0 < 3 by norm_num, ↓reduceIte, H, prodSum_H hn hc]
      ring
    rw [hs]

/-- **The message of a table's joint sum** after `r` is the coefficients of its round polynomial. -/
theorem tableMessage (R : JointSum) {t : Table} {r : List E} (hr : r.length < t.rowVars) {LN PR COL : ℕ → Array E}
    (hL : ∀ k < 5, IsTable t.rowVars (LN k) fun row ↦ R.f.getD 0 0 * linearWeight t R.u R.v k row)
    (hP : ∀ k < 5, IsTable t.rowVars (PR k) (productWeight t R.u R.v R.f k))
    (hS : ∀ σ < 5, IsTable t.rowVars (COL σ) (slotWord t R.trace σ)) :
    (r.foldl Prover.Joint.bind ⟨(List.range 5).map (fun k ↦ (LN k, COL k)),
      (List.range 5).map fun k ↦ (PR k, COL ((k + 1) % 5), COL ((k + 2) % 5))⟩).message =
      (((R.table t).H r).coeff 0, ((R.table t).H r).coeff 2, ((R.table t).H r).coeff 3) := by
  set n := 2 ^ (t.rowVars - r.length - 1)
  rw [foldl_bind]
  refine (message_of_forall₂ _
    (qp := (List.range 5).map fun k ↦ pairPoly (foldAll (fun row ↦ R.f.getD 0 0 * linearWeight t R.u R.v k row) r)
      (foldAll (slotWord t R.trace k) r) n)
    (qt := (List.range 5).map fun k ↦ triplePoly (foldAll (productWeight t R.u R.v R.f k) r)
      (foldAll (slotWord t R.trace ((k + 1) % 5)) r) (foldAll (slotWord t R.trace ((k + 2) % 5)) r) n) ?_ ?_).trans ?_
  · simp only [List.map_map]
    exact forall₂_range fun k hk ↦ pairFits r hr (hL k hk) (hS k hk)
  · simp only [List.map_map]
    exact forall₂_range fun k hk ↦ tripleFits r hr (hP k hk) (hS _ (by omega)) (hS _ (by omega))
  · have hH : (R.table t).H r = ∑ k ∈ range (5 + 5), triplePoly (foldAll ((R.table t).A k) r)
        (foldAll ((R.table t).B k) r) (foldAll ((R.table t).C k) r) n := rfl
    have h₁ : ∀ k ∈ range 5, triplePoly (foldAll ((R.table t).A k) r) (foldAll ((R.table t).B k) r)
        (foldAll ((R.table t).C k) r) n =
        pairPoly (foldAll (fun row ↦ R.f.getD 0 0 * linearWeight t R.u R.v k row) r)
          (foldAll (slotWord t R.trace k) r) n := fun k hk ↦ by
      simp only [JointSum.table, mem_range.mp hk, ↓reduceIte, foldAll_one, triplePoly_one]
    have h₂ : ∀ k ∈ range 5, triplePoly (foldAll ((R.table t).A (5 + k)) r) (foldAll ((R.table t).B (5 + k)) r)
        (foldAll ((R.table t).C (5 + k)) r) n =
        triplePoly (foldAll (productWeight t R.u R.v R.f k) r) (foldAll (slotWord t R.trace ((k + 1) % 5)) r)
          (foldAll (slotWord t R.trace ((k + 2) % 5)) r) n := fun k _ ↦ by
      simp only [JointSum.table, show ¬5 + k < 5 by omega, ↓reduceIte, show 5 + k - 5 = k by omega,
        show (5 + k - 4) % 5 = (k + 1) % 5 by omega, show (5 + k - 3) % 5 = (k + 2) % 5 by omega]
    rw [hH, sum_range_add, sum_congr rfl h₁, sum_congr rfl h₂, ← sum_map_range, ← sum_map_range]

/-- **The message of the live tables' joint sums** added to `m₀`, each the coefficients of its round polynomial. -/
theorem foldl_live (H : Table → E[X]) (K : Table → Prover.Joint) (k : ℕ)
    (F : E × E × E → Table × Prover.Joint → E × E × E)
    (hF : ∀ m t J, F m (t, J) = (m.1 + J.message.1, m.2.1 + J.message.2.1, m.2.2 + J.message.2.2))
    (p : Table × Prover.Joint → Bool) (hp : ∀ t J, p (t, J) = decide (k < t.rowVars)) :
    ∀ (l : List Table) (m₀ : E × E × E),
      (∀ t ∈ l, k < t.rowVars → (K t).message = ((H t).coeff 0, (H t).coeff 2, (H t).coeff 3)) →
      ((l.zip (l.map K)).filter p).foldl F m₀ =
        let S := (l.map fun t ↦ if k < t.rowVars then H t else 0).sum
        (m₀.1 + S.coeff 0, m₀.2.1 + S.coeff 2, m₀.2.2 + S.coeff 3)
  | [], m₀, _ => by simp
  | t :: l, m₀, h => by
    have ih := foldl_live H K k F hF p hp l
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, hp, List.sum_cons]
    by_cases hk : k < t.rowVars
    · simp only [hk, decide_true, ↓reduceIte, List.foldl_cons, hF, h t List.mem_cons_self hk]
      rw [ih _ fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')]
      simp only [coeff_add, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih m₀ fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')

/-! ## The Spec prover's χ tables -/

section Chi

variable (packs : Packs) (u v : E)

theorem foldl_inv {α β : Type} (P : β → Prop) {f : β → α → β} (h : ∀ b a, P b → P (f b a)) :
    ∀ (l : List α) {b : β}, P b → P (l.foldl f b)
  | [], _, hb => hb
  | a :: l, _, hb => foldl_inv P h l (h _ a hb)

/-- Five tables of `n` rows. -/
def IsTables (n : ℕ) (t : Array (Array E)) : Prop := ∃ F, t = tablesOf 5 n F

theorem IsTables.modify {n : ℕ} {t : Array (Array E)} (h : IsTables n t) (x row : ℕ) (a : E) :
    IsTables n (t.modify x (·.modify row (· + a))) := by
  obtain ⟨F, rfl⟩ := h
  exact ⟨_, modify_tablesOf _ _ _ _ _ _⟩

theorem IsTables.size {n : ℕ} {t : Array (Array E)} (h : IsTables n t) {x : ℕ} (hx : x < 5) :
    (t.getD x #[]).size = n := by
  obtain ⟨F, rfl⟩ := h
  rw [tablesOf, arrayOf_getD _ _ hx, arrayOf, Array.size_ofFn]

theorem linearTables_isTables (w : Prover.Weights) (t : Table) :
    IsTables (2 ^ t.rowVars) (Prover.linearTables packs u w t) := by
  unfold Prover.linearTables
  simp only [replicate_tablesOf]
  refine foldl_inv _ (fun t p ht ↦ foldl_inv _ (fun t j ht ↦ ?_) _ ht) _ ⟨0, rfl⟩
  refine foldl_inv _ (fun t y ht ↦ foldl_inv _ (fun t z ht ↦ foldl_inv _ (fun t x ht ↦ ht.modify _ _ _) _ ht) _ ht) _ ?_
  exact foldl_inv _ (fun t l ht ↦ foldl_inv _ (fun t z ht ↦ ht.modify _ _ _) _ ht) _ ht

theorem productTables_isTables (w : Prover.Weights) (t : Table) (f : List E) :
    IsTables (2 ^ t.rowVars) (Prover.productTables packs u w t f) := by
  unfold Prover.productTables
  simp only [replicate_tablesOf]
  exact foldl_inv _ (fun t j ht ↦ foldl_inv _ (fun t l ht ↦ foldl_inv _ (fun t z ht ↦ foldl_inv _
    (fun t p ht ↦ ht.modify _ _ _) _ ht) _ ht) _ ht) _ ⟨0, rfl⟩

variable {t : Table} (ht : t ∈ packs.tables) (hv : packs.overflow → 3 ≤ packs.log)
include ht hv

theorem isTable_linear (c : E) {k : ℕ} (hk : k < 5) :
    IsTable t.rowVars (((Prover.linearTables packs u (Prover.Weights.new v) t).getD k #[]).map (c * ·))
      fun row ↦ c * linearWeight t u v k row := by
  have hs := (linearTables_isTables packs u (Prover.Weights.new v) t).size hk
  refine ⟨by rw [Array.size_map, hs], fun i hi ↦ ?_⟩
  show _ = c * linearWeight t u v k i
  rw [← linearTables_eq packs u v ht hv hk hi]
  generalize (Prover.linearTables packs u (Prover.Weights.new v) t).getD k #[] = a at hs ⊢
  rw [tableOf, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by rw [hs]; exact hi)]
  rfl

theorem isTable_product (f : List E) {k : ℕ} (hk : k < 5) :
    IsTable t.rowVars ((Prover.productTables packs u (Prover.Weights.new v) t f).getD k #[])
      (productWeight t u v f k) :=
  ⟨((productTables_isTables packs u _ t f).size hk).le, fun _ hi ↦ productTables_eq packs u v ht hv f hk hi⟩

end Chi

theorem isTable_raw (packs : Packs) (u v : E) (f : List E) (hf : f.length ≤ 64) (n : ℕ) :
    IsTable n (Prover.rawTable packs u (Prover.Weights.new v) f n) (rawWeight packs u v f) := by
  refine ⟨?_, fun _ hi ↦ rawTable_eq packs u v f hf hi⟩
  have hc : packs.calls = 16 * packs.count := by simp only [Packs.calls, Packs.count, pack]
  simp only [Prover.rawTable, List.foldl_flatMap, List.foldl_map]
  rw [foldl_raw hc, arrayOf, Array.size_ofFn]

end Pi1.Proof.Honest

end
