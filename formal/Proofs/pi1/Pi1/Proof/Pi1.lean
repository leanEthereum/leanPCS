module

public import Pi1.Proof.Pi1Tail
public import Pi1.Proof.Pi1Gate
public import Pi1.Proof.Pi1Coordinates
public import Pi1.Proof.Copy
public import Pi1.Proof.Gate
public import Pi1.Proof.Sound
public import Pi1.Proof.Pi1Setup
public import Pi1.Proof.Tail
public import Pi1.Proof.PagesLayout

/-!
# π1 is sound

A tail with a false start is bounded by `tailSound`. Without a witness, `WitnessSound` breaks the copy constraints, a
relation of the gate table, a lane or a call, so few first five challenges make the χ claim true and the identities zero
at every `t` (`pr_good_copy`, `pr_good_gate`, `pr_good_call`). Otherwise some identity is a nonzero polynomial in `t`
and few `t, η` make the bus claim true (`pr_start_le`). **`pi1Sound_of_witness`** adds the five bounds.
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Finset Pi1.Rounds
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open scoped ENNReal

/-! ## Polynomials in `t` -/

open Polynomial

theorem PolyLt.congr {n : ℕ} {g g' : E → E} (h : PolyLt n g) (hg : ∀ z, g z = g' z) : PolyLt n g' :=
  let ⟨f, hf, he⟩ := h; ⟨f, hf, fun z ↦ (he z).trans (hg z)⟩

open Classical in
/-- A polynomial of degree below `n` with the values `g`, if there is one. -/
noncomputable def polyOf (n : ℕ) (g : E → E) : E[X] := if h : PolyLt n g then h.choose else 0

theorem polyOf_spec {n : ℕ} {g : E → E} (h : PolyLt n g) :
    (polyOf n g).natDegree < n ∧ ∀ z, (polyOf n g).eval z = g z := by
  simp only [polyOf, h, ↓reduceDIte]
  exact h.choose_spec

theorem not_dvd_of_eval {D M : E[X]} {z : E} (hD : D.eval z = 0) (hM : M.eval z ≠ 0) : ¬ D ∣ M :=
  fun ⟨q, hq⟩ ↦ hM (by rw [hq, Polynomial.eval_mul, hD, zero_mul])

theorem getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact .inr rfl
  | some a => exact .inl (List.mem_of_getElem? h)

section Relations

variable {S S' : ℕ → ℕ → E}

theorem columnP_congr {c : Column} (h : S c.stack = S' c.stack) : columnP S c = columnP S' c := by
  simp only [columnP, h]

theorem valuesP_congr {c : Column} (h : S c.stack = S' c.stack) : valuesP S c = valuesP S' c := by
  simp only [valuesP, h]

theorem limbsP_congr {limbs : Limbs} (h : ∀ c ∈ limbs, S c.stack = S' c.stack) : limbsP S limbs = limbsP S' limbs := by
  unfold limbsP
  congr 1
  exact List.map_congr_left fun cj hcj ↦ by rw [columnP_congr (h _ (List.fst_mem_of_mem_zipIdx hcj))]

/-- The relations of the gate table read no column of `C2`. -/
theorem relationP_congr {L : Layout} (hshape : SetupShape L) (h : ∀ g, g ≠ c2 → S g = S' g) (k : ℕ) :
    relationP S L k = relationP S' L k := by
  have hc (c : Column) (hc : c ∈ L.operands.flatten ++ L.masks ++ L.lanes ++ L.raw ∨ c = default) :
      S c.stack = S' c.stack := by
    rcases hc with hc | rfl
    · exact h _ (hshape.notInC2 c hc)
    · exact h 0 (by decide)
  have hop (x : ℕ) (c : Column) (hm : c ∈ L.operands.getD x []) :
      c ∈ L.operands.flatten ++ L.masks ++ L.lanes ++ L.raw := by
    rcases getD_mem_or L.operands x [] with hx | hx
    · simp only [List.mem_append, List.mem_flatten]; exact .inl (.inl (.inl ⟨_, hx, hm⟩))
    · rw [hx] at hm; exact absurd hm List.not_mem_nil
  have hgetD {l : List Column} (hl : ∀ c ∈ l, c ∈ L.operands.flatten ++ L.masks ++ L.lanes ++ L.raw) (i : ℕ) :
      S (l.getD i default).stack = S' (l.getD i default).stack :=
    hc _ ((getD_mem_or l i default).imp (hl _) id)
  unfold relationP
  dsimp only
  split_ifs
  · simp only [limbsP_congr fun c hm ↦ hc c (.inl (hop _ c hm))]
  · rw [columnP_congr (hgetD (fun c hm ↦ by simp only [List.mem_append, hm, true_or, or_true]) _),
      columnP_congr (hgetD (hop _) _)]
  · rw [columnP_congr (hgetD (fun c hm ↦ by simp only [List.mem_append, hm, true_or, or_true]) _),
      valuesP_congr (hgetD (fun c hm ↦ by simp only [List.mem_append, hm, or_true]) _)]

end Relations

/-! ## The checks before the tail -/

section Gate

variable {L : Layout} (S : ℕ → ℕ → E)

theorem eval_digitP_tag {v i : ℕ} (hv : v ≤ 36) (hi : i < 2 ^ v) : (Pi1.Ids.digitP v).eval (ofK (tag i)) = 0 := by
  rw [← digitAt_eq_eval]
  exact (digitAt_eq_zero_iff hv _).mpr ⟨i, hi, rfl⟩

/-- **A failed relation is not divisible by its domain.** -/
theorem exists_not_dvd (hshape : SetupShape L) (hG : L.gateVars ≤ 36) (hh : L.packs.log + 4 ≤ 36)
    (hlanes : L.lanes.length = 50) (hfail : ¬ GateHolds L S ∨ ¬ LanesHold L S) :
    ∃ k < 59, ¬ divisorP L k ∣ relationP S L k := by
  rcases hfail with hfail | hfail
  · simp only [GateHolds, not_forall] at hfail
    obtain ⟨i, hi, hrow⟩ := hfail
    have hD (k : ℕ) (hk : k < 9) : (divisorP L k).eval (ofK (tag i)) = 0 := by
      simp only [divisorP, hk, ↓reduceIte]
      exact eval_digitP_tag hG hi
    by_cases hgate : limbsAt S (L.operands.getD 0 []) (ofK (tag i)) * limbsAt S (L.operands.getD 1 []) (ofK (tag i)) +
        limbsAt S (L.operands.getD 2 []) (ofK (tag i)) + limbsAt S (L.operands.getD 3 []) (ofK (tag i)) = 0
    · obtain ⟨x, hx, j, hj, hne⟩ : ∃ x < 4, ∃ j ∈ [1, 2], polyAt S (L.masks.getD x default) (ofK (tag i)) *
          polyAt S ((L.operands.getD x []).getD j default) (ofK (tag i)) ≠ 0 := by
        simpa only [hgate, true_and, not_forall, exists_prop] using hrow
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      have hk : 1 + 2 * x + (j - 1) < 9 := by omega
      refine ⟨1 + 2 * x + (j - 1), by omega, not_dvd_of_eval (hD _ hk) ?_⟩
      have hx' : (1 + 2 * x + (j - 1) - 1) / 2 = x ∧ 1 + (1 + 2 * x + (j - 1) - 1) % 2 = j := by omega
      simp only [relationP, show 1 + 2 * x + (j - 1) ≠ 0 by omega, hk, ↓reduceIte, hx', Polynomial.eval_mul,
        eval_columnP]
      exact hne
    · refine ⟨0, by norm_num, not_dvd_of_eval (hD 0 (by norm_num)) ?_⟩
      simp only [relationP, ↓reduceIte, eval_add, Polynomial.eval_mul, eval_limbsP]
      exact hgate
  · simp only [LanesHold, not_forall] at hfail
    obtain ⟨l, hl, i, hi, hne⟩ := hfail
    have hraw := hshape.raw l (hlanes ▸ hl)
    refine ⟨9 + l, by omega, not_dvd_of_eval (z := ofK (tag i)) ?_ ?_⟩
    · simp only [divisorP, show ¬ 9 + l < 9 by omega, ↓reduceIte]
      exact eval_digitP_tag hh hi
    · simp only [relationP, show 9 + l ≠ 0 by omega, show ¬ 9 + l < 9 by omega, ↓reduceIte, Nat.add_sub_cancel_left,
        eval_add, eval_columnP, eval_valuesP]
      rw [valuesAt_tag S (by rw [hraw]; exact hh) (by rw [hraw]; exact hi), Ne, CharTwo.add_eq_zero]
      exact hne

end Gate

section Front

variable (s : Setup) (ports : List E) (W1 : ℕ → K) (C2 : List E → ℕ → K)

/-- The trace of `C1` that the tail reads, `W1` cut at the height of `C1`. -/
def traceOf : Trace := fun y ↦ if y < 2 ^ s.layout.stacks.getD 0 0 then W1 y else 0

/-- The words of the stacks with zero words in `C2`. -/
def baseWords (g : ℕ) : ℕ → K := if g = c1 then W1 else if g = c2 then fun _ ↦ 0 else fun y ↦ s.fixed.getD y 0

/-- The stacks of `baseWords` as values of `E`. -/
def baseStacks (g y : ℕ) : E := ofK (baseWords s W1 g y)

theorem stacksAt_eq (x : List E) :
    stacksAt s W1 C2 x = fun g ↦ if g = c2 then fun y ↦ ofK (C2 x y) else baseStacks s W1 g := by
  funext g y
  by_cases h1 : g = c1
  · subst h1; rfl
  · by_cases h2 : g = c2
    · subst h2; rfl
    · simp only [stacksAt, wordsAt, baseStacks, baseWords, h1, h2, ↓reduceIte]

/-- The identities at the draws `dr` are zero. -/
def IdentitiesZero (S : ℕ → ℕ → E) (dr : Draws E) : Prop :=
  gateIdentity S s.layout dr = 0 ∧ (∀ X ∈ s.layout.blocks, blockIdentity S dr X = 0) ∧
    shuffleIdentity S s.layout dr = 0 ∧ globalIdentity S s.layout dr ports = 0

/-- The first five challenges `x` make the χ claim true and the identities zero at every `t`. -/
def Good (x : List E) : Prop :=
  transition s.layout.packs (traceOf s W1) (x.getD 3 0) (x.getD 4 0) = 0 ∧
    ∀ t, IdentitiesZero s ports (stacksAt s W1 C2 x) ⟨x.getD 0 0, x.getD 1 0, x.getD 2 0, t, 0⟩

theorem getD_drop (l : List E) (n i : ℕ) : (l.drop n).getD i 0 = l.getD (n + i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

open Classical in
/-- **The copy argument.** If the copy constraints or the shuffle fail, few `(α, ζ)` make the identities of the
copy argument zero. -/
theorem pr_good_copy (σ : ℕ → ℕ) (hcl : CopyLayout s.layout (baseStacks s W1) σ)
    (hcopy : ¬ CopyHolds s.layout (baseStacks s W1) ports σ) :
    Pr{let x ← Pi1.Rounds.draws E 5}[Good s ports W1 C2 x] ≤
      ((3 + 2 * ((positions s.layout).card + 2 ^ (s.layout.records.vars + 1)) - 1 : ℕ) : ℝ≥0∞) /
        (Fintype.card E : ℝ≥0∞) := by
  let Q (α ζ : E) : Prop := ∃ words : ℕ → E,
    let S' (g : ℕ) := if g = c2 then words else baseStacks s W1 g
    let draws (t : E) : Draws E := ⟨α, ζ, 0, t, 0⟩
    (∀ t, ∀ block ∈ s.layout.blocks, blockIdentity S' (draws t) block = 0) ∧
      (∀ t, shuffleIdentity S' s.layout (draws t) = 0) ∧ globalIdentity S' s.layout (draws 0) ports = 0
  calc Pr{let x ← Pi1.Rounds.draws E (2 + 3)}[Good s ports W1 C2 x]
      ≤ Pr{let x ← Pi1.Rounds.draws E (2 + 3)}[(fun y ↦ Q (y.getD 0 0) (y.getD 1 0)) (x.take 2)] :=
        pr_mono _ _ _ fun x _ hx ↦ ?_
    _ ≤ Pr{let y ← Pi1.Rounds.draws E 2}[Q (y.getD 0 0) (y.getD 1 0)] :=
        pr_take_le 2 3 fun y ↦ Q (y.getD 0 0) (y.getD 1 0)
    _ ≤ _ := pr_pair_le Q _ (copySound s.layout (baseStacks s W1) ports σ hcl hcopy)
  obtain ⟨-, hz⟩ := hx
  refine ⟨fun y ↦ ofK (C2 x y), ?_⟩
  simp only [getD_take, Nat.reduceLT, ← stacksAt_eq]
  exact ⟨fun t X hX ↦ (hz t).2.1 X hX, fun t ↦ (hz t).2.2.1, (hz 0).2.2.2⟩

/-- `γ` lets `w_G Q_W` cancel the batch of the gate table's relations on the words of `C1` and `F`. -/
def GateBad (γ : E) : Prop :=
  Pi1.Ids.digitP s.layout.gateVars ∣ ∑ k ∈ range 59, C γ ^ k *
    (Pi1.Ids.digitP s.layout.gateVars /ₘ divisorP s.layout k) * relationP (baseStacks s W1) s.layout k

open Classical in
/-- **The gate table and the lanes.** If a relation fails on its domain, few `γ` let `w_G Q_W` cancel `I_0`. -/
theorem pr_good_gate (hfits : SetupFits s) (hshape : SetupShape s.layout) (hG : s.layout.gateVars ≤ 36)
    (hh : s.layout.packs.log + 4 ≤ 36) (hhG : s.layout.packs.log + 4 ≤ s.layout.gateVars)
    (hfail : ¬ GateHolds s.layout (baseStacks s W1) ∨ ¬ LanesHold s.layout (baseStacks s W1)) :
    Pr{let x ← Pi1.Rounds.draws E 5}[Good s ports W1 C2 x] ≤ (58 : ℕ) / (Fintype.card E : ℝ≥0∞) := by
  have hraw := hshape.raw_vars hfits.shape.2.2.1
  calc Pr{let x ← Pi1.Rounds.draws E (2 + (1 + 2))}[Good s ports W1 C2 x]
      ≤ Pr{let x ← Pi1.Rounds.draws E (2 + (1 + 2))}[GateBad s W1 (((x.drop 2).take 1).headD 0)] :=
        pr_mono _ _ _ fun x _ hx ↦ ?_
    _ ≤ Pr{let y ← Pi1.Rounds.draws E (1 + 2)}[GateBad s W1 ((y.take 1).headD 0)] :=
        pr_drop_le 2 (1 + 2) fun y ↦ GateBad s W1 ((y.take 1).headD 0)
    _ ≤ Pr{let z ← Pi1.Rounds.draws E 1}[GateBad s W1 (z.headD 0)] :=
        pr_take_le 1 2 fun z ↦ GateBad s W1 (z.headD 0)
    _ ≤ _ := pr_one_le (GateBad s W1) 58 (gateSound E _ (divisorP s.layout) _ 59 (digitP_monic _)
        (fun k _ ↦ divisorP_monic_dvd s.layout hhG k) (exists_not_dvd _ hshape hG hh hfits.shape.2.1 hfail))
  have hhead : ((x.drop 2).take 1).headD 0 = x.getD 2 0 := by
    simp only [List.headD_eq_head?_getD, List.head?_take, List.head?_drop, List.getD_eq_getElem?_getD]
    rfl
  simp only [hhead]
  set S := stacksAt s W1 C2 x
  have hdeg := natDegree_gateP_lt S s.layout hfits.fits hshape.masks hshape.operands hfits.shape.2.1
    hfits.shape.2.2.1 hraw hfits.lanes (x.getD 2 0)
  have hcard : 2 ^ (max s.layout.gateVars (s.layout.records.vars + 1) + 2) ≤ Fintype.card E := by
    rw [E.card]
    exact Nat.pow_le_pow_right (by norm_num) (by have := hfits.gates; have := hfits.records; omega)
  have h0 : gateP S s.layout (x.getD 2 0) = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id (fun t ↦ by
      rw [id, eval_gateP S s.layout hshape.masks hshape.operands hfits.shape.2.1 hfits.shape.2.2.1 hhG _ _ _ t 0]
      exact (hx.2 t).1) (hdeg.trans_le hcard)
  have hM (k : ℕ) : relationP S s.layout k = relationP (baseStacks s W1) s.layout k :=
    relationP_congr hshape (fun g hg ↦ by simp only [S, stacksAt_eq, hg, ↓reduceIte]) k
  refine ⟨-limbsP S s.layout.quotient, ?_⟩
  rw [gateP] at h0
  simp only [hM, C_pow] at h0
  rw [mul_neg, eq_neg_iff_add_eq_zero]
  exact h0

open Classical in
/-- **The transition.** A wrong call leaves few `(u, v)` with a zero weighted sum. -/
theorem pr_good_call (hv : s.layout.packs.overflow → 3 ≤ s.layout.packs.log) (hwrong : ∃ c < s.layout.packs.tableCalls,
      output s.layout.packs (traceOf s W1) c ≠ keccakF1600 (input s.layout.packs (traceOf s W1) c)) :
    Pr{let x ← Pi1.Rounds.draws E 5}[Good s ports W1 C2 x] ≤
      ((s.layout.packs.count - 1 + 39999 : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
  let Q (u v : E) : Prop := transition s.layout.packs (traceOf s W1) u v = 0
  calc Pr{let x ← Pi1.Rounds.draws E (3 + 2)}[Good s ports W1 C2 x]
      ≤ Pr{let x ← Pi1.Rounds.draws E (3 + 2)}[(fun y ↦ Q (y.getD 0 0) (y.getD 1 0)) (x.drop 3)] :=
        pr_mono _ _ _ fun x _ hx ↦ by simpa only [Q, getD_drop] using hx.1
    _ ≤ Pr{let y ← Pi1.Rounds.draws E 2}[Q (y.getD 0 0) (y.getD 1 0)] :=
        pr_drop_le 3 2 fun y ↦ Q (y.getD 0 0) (y.getD 1 0)
    _ ≤ _ := pr_pair_le Q _ (transitionSound s.layout.packs hv (traceOf s W1) hwrong)

/-- The calls read `C1` below its height. -/
theorem rawLane_traceOf (hfits : SetupFits s) (hshape : SetupShape s.layout) {l c : ℕ} (hl : l < 50)
    (hc : c < s.layout.packs.calls) :
    rawLane s.layout.packs (traceOf s W1) l c = rawLane s.layout.packs W1 l c := by
  have hmem : s.layout.raw.getD l default ∈ allColumns s.layout := by
    rw [List.getD_eq_getElem _ _ (hfits.shape.2.2.1 ▸ hl)]
    simp only [allColumns, List.append_assoc, List.cons_append, List.mem_append, List.getElem_mem, List.mem_cons,
      true_or, or_true]
  have hfit := (hfits.inStacks.2 _ hmem).2
  have hcalls : s.layout.packs.calls = 2 ^ (s.layout.packs.log + 4) := by
    rw [Keccak.Packs.calls, Keccak.pack, pow_add]; ring
  rw [hshape.raw l hl] at hfit
  have hlt : s.layout.packs.bWords + l * s.layout.packs.calls + c < 2 ^ s.layout.stacks.getD 0 0 := by
    simp only [c1] at hfit
    omega
  simp only [rawLane, traceOf, hlt, ↓reduceIte]

theorem input_traceOf (hfits : SetupFits s) (hshape : SetupShape s.layout) {c : ℕ} (hc : c < s.layout.packs.calls) :
    input s.layout.packs (traceOf s W1) c = input s.layout.packs W1 c :=
  congrArg Vector.ofFn (funext fun l ↦ by rw [rawLane_traceOf s W1 hfits hshape (by have := l.isLt; omega) hc])

theorem output_traceOf (hfits : SetupFits s) (hshape : SetupShape s.layout) {c : ℕ} (hc : c < s.layout.packs.calls) :
    output s.layout.packs (traceOf s W1) c = output s.layout.packs W1 c :=
  congrArg Vector.ofFn (funext fun l ↦ by rw [rawLane_traceOf s W1 hfits hshape (by have := l.isLt; omega) hc])

/-- **No witness.** The words of `C1` with zero words in `C2` break the copy constraints, the gate table, the lanes
or a call. -/
theorem witness_fails (hw : WitnessSound) {c : Spec.VerifierCircuit.Circuit} {bytecode : List UInt64}
    {shape root : Spec.Bytes} (hwf : WellFormed c) (hnew : Setup.new c bytecode shape root = some s)
    (hports : ports.length = s.layout.ports.length) (hnone : ¬ ∃ w, c.Satisfied w (portWords ports)) {σ : ℕ → ℕ}
    (hcl : CopyLayout s.layout (baseStacks s W1) σ) :
    ¬ CopyHolds s.layout (baseStacks s W1) ports σ ∨ ¬ GateHolds s.layout (baseStacks s W1) ∨
      ¬ LanesHold s.layout (baseStacks s W1) ∨
      ∃ call < s.layout.packs.tableCalls, output s.layout.packs W1 call ≠
        keccakF1600 (input s.layout.packs W1 call) := by
  by_contra hcon
  simp only [not_or, not_not, not_exists, not_and] at hcon
  obtain ⟨h1, h2, h3, h4⟩ := hcon
  refine hnone (hw c bytecode shape root s hwf hnew (baseWords s W1) ports σ hports (fun x hx ↦ ?_) hcl h1 h2 h3 h4)
  show s.fixed.getD x 0 = s.fixed[x]!
  rw [Array.getElem!_eq_getD]
  rfl

/-- Each identity is a polynomial in `t` of degree below `2^(h_max + 2)`. -/
theorem polyLt_idFun (hfits : SetupFits s) (hshape : SetupShape s.layout)
    (hhG : s.layout.packs.log + 4 ≤ s.layout.gateVars) (S : ℕ → ℕ → E) (α ζ γ : E) {i : ℕ}
    (hi : i < s.layout.blocks.length + 3) :
    PolyLt (2 ^ (max s.layout.gateVars (s.layout.records.vars + 1) + 2)) (idFun S s.layout ports α ζ γ i) := by
  have hraw := hshape.raw_vars hfits.shape.2.2.1
  rcases (show i = 0 ∨ (i ≠ 0 ∧ i ≤ s.layout.blocks.length) ∨ i = s.layout.blocks.length + 1 ∨
      i = s.layout.blocks.length + 1 + 1 by omega) with rfl | ⟨h1, h2⟩ | rfl | rfl
  · exact ⟨gateP S s.layout γ, natDegree_gateP_lt S s.layout hfits.fits hshape.masks hshape.operands hfits.shape.2.1
      hfits.shape.2.2.1 hraw hfits.lanes γ, fun t ↦ eval_gateP S s.layout hshape.masks hshape.operands
        hfits.shape.2.1 hfits.shape.2.2.1 hhG α ζ γ t 0⟩
  · have hlt : i - 1 < s.layout.blocks.length := by omega
    refine (polyLt_blockIdentity S hfits.fits (List.getElem_mem hlt) α ζ γ 0).congr fun t ↦ ?_
    simp only [idFun, h1, h2, ↓reduceIte, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
  · refine (polyLt_shuffleIdentity S hfits.fits α ζ γ 0).congr fun t ↦ ?_
    simp only [idFun, Nat.add_one_ne_zero, ↓reduceIte, show ¬ s.layout.blocks.length + 1 ≤ s.layout.blocks.length
      by omega]
  · refine (PolyLt.const (by positivity) (globalIdentity S s.layout ⟨α, ζ, γ, 0, 0⟩ ports)).congr fun t ↦ ?_
    simp only [idFun, Nat.add_one_ne_zero, ↓reduceIte, show ¬ s.layout.blocks.length + 1 + 1 ≤ s.layout.blocks.length
      by omega, show s.layout.blocks.length + 1 + 1 ≠ s.layout.blocks.length + 1 by omega]
    rfl

theorem getD_append_five {x y : List E} (hx : x.length = 5) {i : ℕ} :
    (x ++ y).getD i 0 = if i < 5 then x.getD i 0 else y.getD (i - 5) 0 := by
  split_ifs with h
  · exact List.getD_append _ _ _ _ (hx ▸ h)
  · rw [List.getD_append_right _ _ _ _ (by omega), hx]

/-- The tail's start after five good challenges and `t, η`. -/
theorem startTrue_append (hfits : SetupFits s) {x y : List E} (hx : x.length = 5)
    (h : StartTrue s ports W1 C2 (x ++ y)) :
    transition s.layout.packs (traceOf s W1) (x.getD 3 0) (x.getD 4 0) = 0 ∧
      ∑ i ∈ range (s.layout.blocks.length + 3), y.getD 1 0 ^ i *
        idFun (stacksAt s W1 C2 x) s.layout ports (x.getD 0 0) (x.getD 1 0) (x.getD 2 0) i (y.getD 0 0) = 0 := by
  obtain ⟨h1, h2, -⟩ := h
  rw [tailAt, List.take_left' hx] at h1 h2
  rw [tailOf_busSum s ports hfits] at h2
  change transition s.layout.packs (traceOf s W1) ((x ++ y).getD 3 0) ((x ++ y).getD 4 0) = 0 at h1
  simp only [getD_append_five hx, Nat.reduceLT, ↓reduceIte, Nat.reduceSub] at h1 h2
  exact ⟨h1, h2⟩

open Classical in
/-- **The identities at `t`.** If the first five challenges are not good, few `(t, η)` make the bus claim true. -/
theorem pr_start_le (hfits : SetupFits s) (hshape : SetupShape s.layout)
    (hhG : s.layout.packs.log + 4 ≤ s.layout.gateVars) (x : List E) (hx : x.length = 5)
    (hgood : ¬ Good s ports W1 C2 x) :
    Pr{let y ← Pi1.Rounds.draws E 2}[StartTrue s ports W1 C2 (x ++ y)] ≤
      ((2 ^ (max s.layout.gateVars (s.layout.records.vars + 1) + 2) + (s.layout.blocks.length + 3) - 1 : ℕ) :
        ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
  obtain ⟨I, hI⟩ : ∃ I : ℕ → E[X], ∀ i < s.layout.blocks.length + 3,
      (I i).natDegree < 2 ^ (max s.layout.gateVars (s.layout.records.vars + 1) + 2) ∧ ∀ z, (I i).eval z =
        idFun (stacksAt s W1 C2 x) s.layout ports (x.getD 0 0) (x.getD 1 0) (x.getD 2 0) i z :=
    ⟨_, fun i hi ↦ polyOf_spec (polyLt_idFun s ports hfits hshape hhG _ _ _ _ hi)⟩
  by_cases htr : transition s.layout.packs (traceOf s W1) (x.getD 3 0) (x.getD 4 0) = 0
  · obtain ⟨t0, ht0⟩ : ∃ t0, ¬ IdentitiesZero s ports (stacksAt s W1 C2 x)
        ⟨x.getD 0 0, x.getD 1 0, x.getD 2 0, t0, 0⟩ := by
      simpa only [Good, htr, true_and, not_forall] using hgood
    obtain ⟨i, hi, hne⟩ : ∃ i < s.layout.blocks.length + 3,
        idFun (stacksAt s W1 C2 x) s.layout ports (x.getD 0 0) (x.getD 1 0) (x.getD 2 0) i t0 ≠ 0 := by
      by_contra hall
      push Not at hall
      refine ht0 ⟨hall 0 (by omega), fun X hX ↦ ?_, ?_, ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hX
        simpa only [idFun, Nat.add_one_ne_zero, ↓reduceIte, show j + 1 ≤ s.layout.blocks.length by omega,
          Nat.add_sub_cancel, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some] using
          hall (j + 1) (by omega)
      · simpa only [idFun, Nat.add_one_ne_zero, ↓reduceIte,
          show ¬ s.layout.blocks.length + 1 ≤ s.layout.blocks.length by omega] using
          hall (s.layout.blocks.length + 1) (by omega)
      · simpa only [idFun, Nat.add_one_ne_zero, ↓reduceIte,
          show ¬ s.layout.blocks.length + 1 + 1 ≤ s.layout.blocks.length by omega,
          show s.layout.blocks.length + 1 + 1 ≠ s.layout.blocks.length + 1 by omega] using
          hall (s.layout.blocks.length + 1 + 1) (by omega)
    have hcount := identitiesSound E I _ _ (fun i hi ↦ (hI i hi).1.le)
      ⟨i, hi, fun h0 ↦ hne (by rw [← (hI i hi).2 t0, h0, eval_zero])⟩
    refine (pr_mono 2 _ _ fun y _ h ↦ ?_).trans (pr_pair_le (fun t η ↦
      ∑ i ∈ range (s.layout.blocks.length + 3), η ^ i * (I i).eval t = 0) _ hcount)
    rw [sum_congr rfl fun i hi ↦ by rw [(hI i (mem_range.mp hi)).2]]
    exact (startTrue_append s ports W1 C2 hfits hx h).2
  · refine (pr_mono 2 _ (fun y ↦ (fun _ _ ↦ False) (y.getD 0 0) (y.getD 1 0)) fun y _ h ↦
      htr (startTrue_append s ports W1 C2 hfits hx h).1).trans ((pr_pair_le (fun _ _ ↦ False) 0
        (by simp only [filter_false, card_empty, zero_mul, le_refl])).trans ?_)
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.zero_le _)) _

end Front

/-! ## π1 is sound -/

/-- **π1 is sound** if the cells' witness is. -/
theorem pi1Sound_of_witness (hw : WitnessSound) : Pi1Sound := by
  intro c bytecode shape root s hwf hnew hfits ports W1 C2 prover hports hnone
  have hshape := setupShape hnew
  have hp := packs_log_of_new hnew
  obtain ⟨σ, hσ⟩ := hfits.copy
  have hcl : CopyLayout s.layout (baseStacks s W1) σ := hσ _ fun _ ↦ rfl
  have h36 (X : Block) (hX : X ∈ s.layout.blocks) : X.vars ≤ 36 := by
    have h := hcl.disjoint.2 _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun block ↦ (block.offset, block.offset + 2 ^ block.vars)) hX))
    have h2 : 2 ^ X.vars ≤ 2 ^ 36 := by dsimp only at h; omega
    exact (Nat.pow_le_pow_iff_right (show 1 < 2 by norm_num)).mp h2
  obtain ⟨XG, hXG, hvG⟩ := hshape.gateBlock
  obtain ⟨Xh, hXh, hvh⟩ := hshape.laneBlock
  have hG : s.layout.gateVars ≤ 36 := hvG ▸ h36 XG hXG
  have hh : s.layout.packs.log + 4 ≤ 36 := hvh ▸ h36 Xh hXh
  have hhG : s.layout.packs.log + 4 ≤ s.layout.gateVars := by
    have h1 : 2 ^ (s.layout.packs.log + 4) ≤ (s.layout.packs.log + 2) * 2 ^ (s.layout.packs.log + 3) := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    exact ((Nat.pow_lt_pow_iff_right (by norm_num)).mp (h1.trans_lt hfits.lanes)).le
  have hgood : Pr{let x ← Pi1.Rounds.draws E 5}[Good s ports W1 C2 x] ≤
      ((3 + 2 * ((positions s.layout).card + 2 ^ (s.layout.records.vars + 1)) - 1 + 58 +
        (s.layout.packs.count - 1 + 39999) : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
    rcases witness_fails s ports W1 hw hwf hnew hports hnone hcl with h | h | h | ⟨call, hcall, hne⟩
    · exact (pr_good_copy s ports W1 C2 σ hcl h).trans (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)
    · exact (pr_good_gate s ports W1 C2 hfits hshape hG hh hhG (.inl h)).trans
        (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)
    · exact (pr_good_gate s ports W1 C2 hfits hshape hG hh hhG (.inr h)).trans
        (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)
    · have hcall' := hcall.trans_le (tableCalls_le_calls _ hp)
      refine (pr_good_call s ports W1 C2 hp ⟨call, hcall, ?_⟩).trans
        (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)
      rwa [output_traceOf s W1 hfits hshape hcall', input_traceOf s W1 hfits hshape hcall']
  have hstart := pr_split_le 5 2 (fun x y ↦ StartTrue s ports W1 C2 (x ++ y)) (Good s ports W1 C2) _
    fun x hx hg ↦ pr_start_le s ports W1 C2 hfits hshape hhG x hx hg
  simp only [List.take_append_drop] at hstart
  have htail (x : List E) (_ : x.length = 7) (hS : ¬ StartTrue s ports W1 C2 x) :
      Pr{let y ← Pi1.Rounds.draws E (tailChallenges s)}[
          (tailAt s ports W1 C2 x).accepts (fun l ↦ prover (x ++ l)) y] ≤
        ((3 * folds.length + 4 + 3 * s.layout.packs.rowVars + 3 * s.layout.packs.tables.length + 2 * s.layout.slots :
          ℕ) : ℝ≥0∞) /
          (Fintype.card E : ℝ≥0∞) :=
    tailSound _ _ (tailOf_valid s ports hfits hp _ x) (by
      by_contra h
      simp only [not_or, not_not] at h
      exact hS h)
  calc Pr{let draws ← Pi1.Rounds.draws E (7 + tailChallenges s)}[pi1Accepts s ports W1 C2 prover draws]
      ≤ Pr{let draws ← Pi1.Rounds.draws E (7 + tailChallenges s)}[
          (tailAt s ports W1 C2 (draws.take 7)).accepts (fun l ↦ prover (draws.take 7 ++ l)) (draws.drop 7)] :=
        pr_mono _ _ _ fun l _ h ↦ (pi1Accepts_iff s ports W1 C2 prover l).mp h
    _ ≤ Pr{let x ← Pi1.Rounds.draws E 7}[StartTrue s ports W1 C2 x] + _ :=
        pr_split_le 7 (tailChallenges s) (fun x y ↦ (tailAt s ports W1 C2 x).accepts (fun l ↦ prover (x ++ l)) y)
          (StartTrue s ports W1 C2) _ htail
    _ ≤ _ := add_le_add (hstart.trans (add_le_add hgood le_rfl)) le_rfl
    _ = pi1Error s / (Fintype.card E : ℝ≥0∞) := by
        rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same, ← Nat.cast_add, ← Nat.cast_add]
        rfl

end Pi1.Proof

end
