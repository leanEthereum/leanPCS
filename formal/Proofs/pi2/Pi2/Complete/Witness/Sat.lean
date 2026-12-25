module

public import Pi2.Complete.Witness.Loops

/-!
# π2's honest witness satisfies the compiled circuit

On any public input and stream, the plan's witness (`hwOf`: `Plan.witness` of `Plan.words`) satisfies the compiled
layout (`Pi2.Circuit.Lay.Satisfied`, `satisfied`), given the plan's checks (`rowsOk`, `wordsOk`, `slotsOk`): a forward
passes on the value it pulls; a producing slot's formula, on its row's words, is its value's word (`Plan.words` makes
it so in value order); a given bit squares to itself; a dead slot reads only zeros and pushes zero. A position no push
reaches pulls nothing, so holds zero (`reachOk`, `unreached_zero`).
-/

@[expose] public section

namespace Pi2.Complete

open LeanVM.Parameters Spec Spec.Pi2 Spec.Pi2.Compile Pi2.Circuit Lay

/-- **The plan's witness** on a public input and a stream, as a function of positions. -/
def hwOf (p : Plan) (P S : Bytes) (k : Nat) : K := (p.witness (p.words P S)).getD k 0

section Sat

variable {p : Plan} {P S : Bytes}

/-- The plan's maps, named. -/
abbrev rowsP (p : Plan) : Array Nat := rowMap p.state
abbrev invRowP (p : Plan) : Array Nat := invRowOf (rowsP p) (2 ^ (p.layout.logN - p.state.logWidth))
abbrev endsP (p : Plan) : Std.HashMap Nat Nat := freeEndValues p.state
abbrev pullP (p : Plan) (k : Nat) : Nat := pullF p.state (endsP p) (invRowP p) k

theorem hwOf_eq (hr : rowsOk p (rowsP p) (invRowP p) = true) {k : Nat} (hk : k < 2 ^ p.layout.logN) :
    hwOf p P S k = if pullP p k = noneV then 0 else (p.words P S).getD (pullP p k) 0 :=
  witness_getD p _ hr hk

theorem hwOf_none (hr : rowsOk p (rowsP p) (invRowP p) = true) {k : Nat} (hk : k < 2 ^ p.layout.logN)
    (h : pullP p k = noneV) : hwOf p P S k = 0 := by
  rw [hwOf_eq hr hk, ite_eq_left h]

/-- Position `k`, pulling value `v`, holds `v`'s word in the honest witness. -/
theorem hwOf_some (hr : rowsOk p (rowsP p) (invRowP p) = true) {k : Nat} (hk : k < 2 ^ p.layout.logN)
    {v : Nat} (h : pullP p k = v) (hv : v ≠ noneV) : hwOf p P S k = (p.words P S).getD v 0 := by
  rw [hwOf_eq hr hk, h, ite_eq_right hv]

/-! ## A creation position's row at its final position -/

/-- A creation position's row cell `r` pulls, at its final position, what its creation row's cell `r` holds. -/
theorem pull_row (hr : rowsOk p (rowsP p) (invRowP p) = true) {q r : Nat}
    (hq : q < p.state.rowRegion.size * 2 ^ p.state.logWidth) (hrw : r < 2 ^ p.state.logWidth) :
    fposOf p.state (rowsP p) q / 2 ^ p.state.logWidth * 2 ^ p.state.logWidth + r =
        fposOf p.state (rowsP p) (q / 2 ^ p.state.logWidth * 2 ^ p.state.logWidth + r) ∧
      pullP p (fposOf p.state (rowsP p) q / 2 ^ p.state.logWidth * 2 ^ p.state.logWidth + r) =
        pullC p.state (endsP p) (q / 2 ^ p.state.logWidth * 2 ^ p.state.logWidth + r) ∧
      fposOf p.state (rowsP p) q / 2 ^ p.state.logWidth * 2 ^ p.state.logWidth + r < 2 ^ p.layout.logN := by
  obtain ⟨-, hle, -, hrows, -⟩ := rowsOk_spec hr
  set W := 2 ^ p.state.logWidth
  have hW : 0 < W := Nat.two_pow_pos _
  have hqr : q / W < p.state.rowRegion.size := by rw [Nat.div_lt_iff_lt_mul hW]; exact hq
  have hdiv : fposOf p.state (rowsP p) q / W = (rowsP p).getD (q / W) 0 := by
    show ((rowsP p).getD (q / W) 0 * W + q % W) / W = _
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt (Nat.mod_lt _ hW), Nat.zero_add]
  have hq' : (q / W * W + r) / W = q / W := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hrw, Nat.zero_add]
  have hm' : (q / W * W + r) % W = r := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrw]
  have e1 : fposOf p.state (rowsP p) q / W * W + r = fposOf p.state (rowsP p) (q / W * W + r) := by
    rw [hdiv]; show _ = (rowsP p).getD ((q / W * W + r) / W) 0 * W + (q / W * W + r) % W; rw [hq', hm']
  refine ⟨e1, ?_, ?_⟩
  · unfold pullP pullF
    dsimp only
    have hk1 : (fposOf p.state (rowsP p) q / W * W + r) / W = (rowsP p).getD (q / W) 0 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hrw, Nat.zero_add, hdiv]
    have hk2 : (fposOf p.state (rowsP p) q / W * W + r) % W = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrw]
    rw [hk1, hk2, (hrows _ hqr).2]
    have : (q / W == noneV) = false := by
      have := (rowsOk_spec hr).2.2.1
      simp only [beq_eq_false_iff_ne, ne_eq]; omega
    rw [this]
    rfl
  · have hfr := (hrows _ hqr).1
    rw [hdiv]
    have hN : 2 ^ (p.layout.logN - p.state.logWidth) * W = 2 ^ p.layout.logN := two_pow_sub_mul hle
    calc (rowsP p).getD (q / W) 0 * W + r < ((rowsP p).getD (q / W) 0 + 1) * W := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ 2 ^ (p.layout.logN - p.state.logWidth) * W := Nat.mul_le_mul_right _ hfr
      _ = 2 ^ p.layout.logN := hN

/-! ## Polynomials on zeros, bits -/

/-- **A polynomial on cells zero where it reads is its constant.** -/
theorem poly_eval_zero (P : Layout.Poly) {f : Nat → K} (h : ∀ r ∈ P.reads, f r = 0) : P.eval f = P.constant := by
  rw [poly_eval_congr P (g := fun _ ↦ 0) h]
  unfold Layout.Poly.eval
  rw [Base.foldl_add_eq (fun (x : Nat × Nat × K) ↦ x.2.2 * ((fun _ ↦ (0 : K)) x.1 * (fun _ ↦ (0 : K)) x.2.1)),
    Base.foldl_add_eq (fun (x : Nat × K) ↦ x.2 * (fun _ ↦ (0 : K)) x.1)]
  simp

theorem ofBits_mod2_sq (n : Nat) : K.ofBits (n % 2) * K.ofBits (n % 2) = K.ofBits (n % 2) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide

/-- A given bit's word squares to itself. -/
theorem givenBit_sq {g : Given} (hg : givenIsBit g = true) (P S : Array UInt8) (a : Array K) :
    g.word P S a * g.word P S a = g.word P S a := by
  cases g with
  | streamBit k => exact ofBits_mod2_sq _
  | publicBit k => exact ofBits_mod2_sq _
  | limb o l => simp [givenIsBit] at hg
  | bit v e => exact ofBits_mod2_sq _

/-! ## The checks, read -/

/-- A passing `slotsOk` passes `slotOk` at every position. -/
theorem slotsOk_spec {rows invRow : Array Nat} {ends : Std.HashMap Nat Nat} {given : Std.HashMap Nat Given}
    (h : slotsOk p rows invRow ends given = true) {i : Nat} (hi : i < 2 ^ p.layout.logN) :
    slotOk p rows invRow ends given i = true :=
  (allFrom_iff _ _ _).mp h i (Nat.zero_le _) hi

/-- A passing `wordsOk` gives no `κ` and every value's word check. -/
theorem wordsOk_spec {given : Std.HashMap Nat Given} (h : wordsOk p given = true) :
    p.state.kappa = #[] ∧ p.layout.kappa = [] ∧ ∀ v < p.state.producer.size, wordOk p given v = true := by
  unfold wordsOk at h
  simp only [Bool.and_eq_true, Array.isEmpty_iff, List.isEmpty_iff, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- With no `κ`, the `κ` map reads `0`. -/
theorem kappaMap_empty {s : St} (h : s.kappa = #[]) (q : Nat) : (kappaMap s).getD q 0 = 0 := by
  unfold kappaMap; rw [h]; simp

theorem kappaAt_empty {L : Layout.Circuit} (h : L.kappa = []) (i : Nat) : kappaAt L i = 0 := by
  unfold kappaAt; rw [h]; rfl

/-- **A port pushes outside**: a port's slot check holds only where `σ` sends it outside. -/
theorem slotOk_port {rows invRow : Array Nat} {ends : Std.HashMap Nat Nat} {given : Std.HashMap Nat Given} {i : Nat}
    (h : slotOk p rows invRow ends given i = true) {limbs : List Nat} (hf : formulaAt p.layout i = .port limbs) :
    2 ^ p.layout.logN ≤ p.layout.sigma.getD i 0 := by
  unfold slotOk at h
  dsimp only at h
  by_contra hlt
  rw [ite_eq_left (Nat.lt_of_not_le hlt), hf] at h
  cases h

/-! ## Satisfied -/

/-- **A produced value's word is its slot's push** on the honest witness. -/
theorem produces_push (hr : rowsOk p (rowsP p) (invRowP p) = true) (hw : wordsOk p (givenMap p) = true)
    {i : Nat} (hi : i < 2 ^ p.layout.logN) {Pl : Layout.Poly} (hf : formulaAt p.layout i = .expr Pl) {v : Nat}
    (h : producesOk p (rowsP p) (invRowP p) (endsP p) (givenMap p) i Pl v = true) :
    (p.words P S).getD v 0 = push p.layout (hwOf p P S) i := by
  obtain ⟨hlw, -, -, -, -⟩ := rowsOk_spec hr
  obtain ⟨hk, hLk, hwv⟩ := wordsOk_spec hw
  set s := p.state
  set W := 2 ^ s.logWidth
  unfold producesOk at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hvn, hvV⟩, hqn⟩, hqR⟩, hfq⟩, hfP⟩, hg⟩ := h
  have hwidth : width p.layout = W := by unfold width; rw [hlw]
  unfold push
  rw [hf]
  dsimp only
  rw [kappaAt_empty hLk, add_zero, words_getD p P S hvV]
  cases hgv : (givenMap p).get? v with
  | some g =>
    rw [hgv] at hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    obtain ⟨⟨⟨hb, hP⟩, h255⟩, hpull⟩ := hg
    rw [stepWord_some hgv, hP, Flow.sqPoly_eval _ h255]
    unfold rowCells
    rw [Nat.div_add_mod'] at hpull
    rw [hwidth, Nat.div_add_mod', hwOf_some hr hi hpull hvn, words_getD p P S hvV, stepWord_some hgv]
    exact (givenBit_sq hb _ _ _).symm
  | none =>
    rw [hgv] at hg
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hg
    have hwo := hwv v hvV
    unfold wordOk at hwo
    rw [hgv] at hwo
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, hfP, List.all_eq_true] at hwo
    obtain ⟨-, hreads⟩ := hwo
    rw [stepWord_expr hgv hfP, kappaMap_empty hk, add_zero]
    apply poly_eval_congr
    intro r hrP
    obtain ⟨hrW, hun, hul⟩ := hreads r hrP
    obtain ⟨-, hpl, hlt⟩ := pull_row hr hqR hrW
    rw [words_prefix p P S hvV.le hul]
    unfold rowCells
    rw [hwidth, ← hfq]
    refine (hwOf_some hr hlt ?_ hun).symm
    rw [hpl]
    unfold pullC
    rw [ite_eq_right (by simpa using hun)]

/-- **The honest witness satisfies the compiled circuit.** -/
theorem satisfied (hr : rowsOk p (rowsP p) (invRowP p) = true) (hw : wordsOk p (givenMap p) = true)
    (hs : slotsOk p (rowsP p) (invRowP p) (endsP p) (givenMap p) = true) :
    Satisfied p.layout (hwOf p P S) := by
  obtain ⟨hlw, -, -, -, -⟩ := rowsOk_spec hr
  intro i hi hnp ht
  have h := slotsOk_spec hs hi
  unfold slotOk at h
  dsimp only at h
  rw [ite_eq_left (show p.layout.sigma.getD i 0 < 2 ^ p.layout.logN from ht)] at h
  have ht' : p.layout.sigma.getD i 0 < 2 ^ p.layout.logN := ht
  change hwOf p P S (p.layout.sigma.getD i 0) = push p.layout (hwOf p P S) i
  cases hf : formulaAt p.layout i with
  | forward =>
    rw [hf] at h
    simp only [beq_iff_eq] at h
    unfold push
    rw [hf]
    dsimp only
    rw [hwOf_eq hr ht', hwOf_eq hr hi]
    unfold pullP
    rw [h]
  | port l => exact absurd ⟨l, hf⟩ hnp
  | expr Pl =>
    rw [hf] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | ⟨ht', hd⟩
    · have hv : pullP p (p.layout.sigma.getD i 0) ≠ noneV := by
        unfold producesOk at h; simp only [Bool.and_eq_true, bne_iff_ne] at h; exact h.1.1.1.1.1.1
      rw [hwOf_some hr ht' rfl hv]
      exact produces_push hr hw hi hf h
    · rw [ht']
      unfold deadOk at hd
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hd
      obtain ⟨⟨hc, hpi⟩, hreads⟩ := hd
      obtain ⟨-, hLk, -⟩ := wordsOk_spec hw
      rw [hwOf_none hr hi hpi]
      unfold push
      rw [hf]
      dsimp only
      rw [kappaAt_empty hLk, add_zero, poly_eval_zero, hc]
      intro r hrP
      obtain ⟨hrW, hpr⟩ := hreads r hrP
      unfold rowCells width
      rw [hlw]
      refine hwOf_none hr ?_ hpr
      have := Nat.div_add_mod i (2 ^ p.state.logWidth)
      have hW := Nat.two_pow_pos p.state.logWidth
      have hmod := Nat.mod_lt i hW
      obtain ⟨-, hle, -⟩ := rowsOk_spec hr
      have hN : 2 ^ (p.layout.logN - p.state.logWidth) * 2 ^ p.state.logWidth = 2 ^ p.layout.logN :=
        two_pow_sub_mul hle
      have hiw : i / 2 ^ p.state.logWidth < 2 ^ (p.layout.logN - p.state.logWidth) := by
        rw [Nat.div_lt_iff_lt_mul hW, hN]; exact hi
      calc i / 2 ^ p.state.logWidth * 2 ^ p.state.logWidth + r
          < (i / 2 ^ p.state.logWidth + 1) * 2 ^ p.state.logWidth := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ 2 ^ (p.layout.logN - p.state.logWidth) * 2 ^ p.state.logWidth := Nat.mul_le_mul_right _ hiw
        _ = 2 ^ p.layout.logN := hN

/-- **A position no push reaches holds zero.** -/
theorem unreached_zero (hr : rowsOk p (rowsP p) (invRowP p) = true)
    (hreach : reachOk p (invRowP p) (endsP p) (sinvOf p.layout) = true) {k : Nat} (hk : k < 2 ^ p.layout.logN)
    (hno : ∀ i < 2 ^ p.layout.logN, p.layout.sigma.getD i 0 ≠ k) : hwOf p P S k = 0 := by
  have h := (allFrom_iff _ _ _).mp hreach k (Nat.zero_le _) hk
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hl, he⟩
  · exact hwOf_none hr hk h
  · exact absurd he (hno _ hl)

end Sat

end Pi2.Complete

end

/-- info: 'Pi2.Complete.satisfied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.satisfied

/-- info: 'Pi2.Complete.unreached_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.unreached_zero
