-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `RestGrind`'s tools): good new edges of the lazily sampled permutation (a fresh answer's or a fresh
-- input's capacity carried by no older edge), the shape of `λ`'s input, and the potential of `mid`'s calls.
import ZK5End.SimCoinsDrift
import PlainZkTable.CoinsAltLazyE0

/-!
# Good edges and the potential of `λ`'s shape

A new edge of the lazily sampled permutation is a fresh answer (`π x`, the answer uniform outside the answers) or a
fresh input (`π⁻¹ y`, the input uniform outside the inputs). **`GoodE e O`** (over the older edges `O`): its input
and answer are no older edge's, and either **`YGood`** (the answer's capacity, lanes `17 … 24`, is not zero, is
carried by no older input nor its own, and the seed input of its digest is no older input nor its own) or
**`XGood`** (the input's capacity is not zero and is no older answer's). **`InvG B E`**: every edge of `E` above
the base `B` is good over the edges after it.

**`Shape root x`**: `x` is a duplex input with the root's two halves waiting (`λ`'s input, whatever the sponge's
capacity). **`phiRel B φ E`**: the sum of `φ` over the edges of `E` above `B`, `φ e = h e.2` if `e.1` has the shape.

* **`step_pot`**: one call raises `phiRel + [¬ InvG]` by at most `E[h] + εstep |E|` in expectation (a fresh answer
  within `|E| / 2^1600` of uniform, `close_query`; a fresh input has the shape with probability `2 · 2^-1024`;
  `InvG` broken with probability `2 (δY |E| + |E| / 2^1600)`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open PcsQuotient PcsQuotient5 V5zCore PcsQuotient.EndToEnd
open V5zCore.PlainZkTable.CoinsAlt (capZ CapEq prEvent_capZ prEvent_capEq17 prEvent_digestOf
  prEvent_uniformAvoiding_le_two prEvent_exists_mem_gen)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### Good edges -/

/-- The seed input of a state's digest (`pcsSpongeWith`'s second call, the digest as the IV). -/
def seedOf (y : KeccakState) : KeccakState := seedInput (PcsQuotient.EndToEnd.digestOf y) zeroDigest

/-- **A good fresh answer** over the older edges `O`. -/
def YGood (x y : KeccakState) (O : Edges) : Prop :=
  ¬ capZ y ∧ ¬ CapEq 17 y x ∧ seedOf y ≠ x ∧ ∀ o ∈ O, ¬ CapEq 17 y o.1 ∧ seedOf y ≠ o.1

/-- **A good fresh input** over the older edges `O`. -/
def XGood (x : KeccakState) (O : Edges) : Prop := ¬ capZ x ∧ ∀ o ∈ O, ¬ CapEq 17 x o.2

/-- **A good new edge** over the older edges `O`. -/
def GoodE (e : KeccakState × KeccakState) (O : Edges) : Prop :=
  (∀ o ∈ O, o.1 ≠ e.1) ∧ (∀ o ∈ O, o.2 ≠ e.2) ∧ (YGood e.1 e.2 O ∨ XGood e.1 O)

/-- Every edge of `N` good over the edges after it, above `B`. -/
def InvL : Edges → Edges → Prop
  | [], _ => True
  | e :: N, B => GoodE e (N ++ B) ∧ InvL N B

/-- **The edges `E` are good edges above `B`.** -/
def InvG (B E : Edges) : Prop := ∃ N, E = N ++ B ∧ InvL N B

theorem invG_base (B : Edges) : InvG B B := ⟨[], rfl, trivial⟩

theorem invG_cons {B E : Edges} (h : InvG B E) {e : KeccakState × KeccakState} (he : GoodE e E) :
    InvG B (e :: E) := by
  obtain ⟨N, rfl, hN⟩ := h
  exact ⟨e :: N, rfl, he, hN⟩

/-! ### Uniform states -/

/-- `2^-256`: a uniform state's digest at a given digest. -/
def pdig : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 256)⁻¹

theorem prEvent_digestOf_256 (d : Digest) :
    Pr{let y ← uState}[PcsQuotient.EndToEnd.digestOf y = d] ≤ pdig := by
  classical
  have h := V5zCore.PlainZkTable.CoinsAlt.prEvent_uState_fixed (fun j ↦ j < 4)
    (fun j ↦ if hj : j.val < 4 then d[j.val] else 0)
  refine le_trans (prEvent_mono _ _ (fun y : KeccakState ↦ ∀ j : Fin 25, j.val < 4 →
    y[j] = if hj : j.val < 4 then d[j.val] else 0) fun y hy j hj ↦ ?_) (le_of_eq ?_)
  · obtain ⟨jv, hjv⟩ := j
    simp only at hj
    rw [dif_pos hj, ← hy]
    interval_cases jv <;> simp [PcsQuotient.EndToEnd.digestOf, Zk5FS.OpeningAlt.lane_eq']
  · rw [h]
    have hc : (Finset.univ.filter fun j : Fin 25 ↦ ¬ j.val < 4).card = 21 := by decide
    rw [hc, nInv_eq, ← pow_mul, show (1600 : ℕ) = 64 * 21 + 256 by norm_num, pow_add,
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    rfl

theorem prEvent_seedOf (s : KeccakState) : Pr{let y ← uState}[seedOf y = s] ≤ pdig := by
  classical
  by_cases h : ∃ d, seedInput d zeroDigest = s
  · obtain ⟨d, rfl⟩ := h
    exact le_trans (prEvent_mono _ _ _ fun y hy ↦ Zk5FS.seedInput_inj hy) (prEvent_digestOf_256 d)
  · rw [(prEvent_eq_zero_iff uState (fun y ↦ seedOf y = s)).2 fun y _ hy ↦ h ⟨_, hy⟩]
    exact zero_le

/-- The bound of a bad fresh answer: `(n + 2) (2^-512 + 2^-256)`. -/
def δY (n : ℕ) : ℝ≥0∞ := ((n : ℝ≥0∞) + 2) * (((2 : ℝ≥0∞) ^ 512)⁻¹ + pdig)

/-- **A uniform answer is good** but with probability `δY |O|`. -/
theorem prEvent_not_YGood (x : KeccakState) (O : Edges) :
    Pr{let y ← uState}[¬ YGood x y O] ≤ δY O.length := by
  classical
  have hev : ∀ y, ¬ YGood x y O → ((capZ y ∨ CapEq 17 y x) ∨ seedOf y = x) ∨
      ∃ o ∈ O, CapEq 17 y o.1 ∨ seedOf y = o.1 := fun y hy ↦ by
    unfold YGood at hy
    by_contra hc
    push Not at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    exact hy ⟨h1, h2, h3, fun o ho ↦ h4 o ho⟩
  have hO := prEvent_exists_mem_gen uState (fun y (o : KeccakState × KeccakState) ↦ CapEq 17 y o.1 ∨ seedOf y = o.1)
    (((2 : ℝ≥0∞) ^ 512)⁻¹ + pdig)
    (fun o ↦ (prEvent_or_le _ _ _).trans (add_le_add (prEvent_capEq17 _).le (prEvent_seedOf _))) O
  refine (prEvent_mono _ _ _ hev).trans ((prEvent_or_le _ _ _).trans ?_)
  refine (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans
    (add_le_add prEvent_capZ.le (prEvent_capEq17 _).le)) (prEvent_seedOf _))) hO).trans ?_
  unfold δY
  have h1 : ((2 : ℝ≥0∞) ^ 512)⁻¹ + ((2 : ℝ≥0∞) ^ 512)⁻¹ + pdig ≤
      (((2 : ℝ≥0∞) ^ 512)⁻¹ + pdig) + (((2 : ℝ≥0∞) ^ 512)⁻¹ + pdig) := by
    rw [add_assoc]
    exact add_le_add le_self_add le_rfl
  calc ((2 : ℝ≥0∞) ^ 512)⁻¹ + ((2 : ℝ≥0∞) ^ 512)⁻¹ + pdig + O.length * (((2 : ℝ≥0∞) ^ 512)⁻¹ + pdig)
      ≤ (((2 : ℝ≥0∞) ^ 512)⁻¹ + pdig) + (((2 : ℝ≥0∞) ^ 512)⁻¹ + pdig) +
          O.length * (((2 : ℝ≥0∞) ^ 512)⁻¹ + pdig) := add_le_add h1 le_rfl
    _ = _ := by ring

/-- **A uniform input is good** but with probability `(|O| + 1) 2^-512`. -/
theorem prEvent_not_XGood (O : Edges) :
    Pr{let x ← uState}[¬ XGood x O] ≤ ((O.length : ℝ≥0∞) + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
  classical
  have hev : ∀ x, ¬ XGood x O → capZ x ∨ ∃ o ∈ O, CapEq 17 x o.2 := fun x hx ↦ by
    unfold XGood at hx
    by_contra hc
    push Not at hc
    exact hx ⟨hc.1, fun o ho ↦ hc.2 o ho⟩
  have hO := prEvent_exists_mem_gen uState (fun x (o : KeccakState × KeccakState) ↦ CapEq 17 x o.2)
    (((2 : ℝ≥0∞) ^ 512)⁻¹) (fun o ↦ (prEvent_capEq17 _).le) O
  refine (prEvent_mono _ _ _ hev).trans ((prEvent_or_le _ _ _).trans ((add_le_add prEvent_capZ.le hO).trans ?_))
  rw [add_mul, one_mul, add_comm]

theorem prEvent_mem_map (l : List KeccakState) : Pr{let y ← uState}[y ∈ l] ≤ l.length * nInv :=
  (prEvent_exists_mem_gen uState (fun y (o : KeccakState) ↦ y = o) nInv (fun o ↦ (prEvent_uState o).le) l).trans
    (le_of_eq rfl) |>.trans' (prEvent_mono _ _ _ fun y hy ↦ ⟨y, hy, rfl⟩)

/-! ### The shape of `λ`'s input -/

/-- The two halves of a root, waiting in the sponge (`lamPre`'s absorbs). -/
def rootPend (root : Digest) : List (E × ℕ) :=
  [((digestScalars root).1, dsObserve), ((digestScalars root).2, dsObserve)]

/-- **`λ`'s input shape**: a duplex input with the root's halves waiting. -/
def Shape (root : Digest) (x : KeccakState) : Prop := ∃ y, x = duplexInput ⟨y, rootPend root⟩

theorem prEvent_shape (root : Digest) : Pr{let x ← uState}[Shape root x] ≤ ((2 : ℝ≥0∞) ^ 1024)⁻¹ := by
  classical
  have h := V5zCore.PlainZkTable.CoinsAlt.prEvent_uState_fixed (fun j ↦ j < 16)
    (fun j ↦ (pendingLanes (rootPend root)).getD j.val 0)
  refine le_trans (prEvent_mono _ _ (fun x : KeccakState ↦ ∀ j : Fin 25, j.val < 16 →
    x[j] = (pendingLanes (rootPend root)).getD j.val 0) fun x hx j hj ↦ ?_) (le_of_eq ?_)
  · obtain ⟨y, rfl⟩ := hx
    simp [duplexInput, hj]
  · rw [h]
    have hc : (Finset.univ.filter fun j : Fin 25 ↦ ¬ j.val < 16).card = 9 := by decide
    rw [hc, nInv_eq, ← pow_mul, show (1600 : ℕ) = 64 * 9 + 1024 by norm_num, pow_add,
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-! ### Fresh answers -/

/-- **A fresh answer is within `|E| / 2^1600` of uniform** on `[0, 1]`-valued functions (`close_query`). -/
theorem expect_uA_le (E : Edges) (x : KeccakState) (hx : forwardLookup E x = none) (G : KeccakState → ℝ≥0∞)
    (hG : ∀ y, G y ≤ 1) :
    expect (uniformAvoiding (E.map Prod.snd)) G ≤ expect uState G + E.length * nInv := by
  have h := close_query (A := Unit) x (E, ()) (fun p ↦ G p.1) fun p ↦ hG p.1
  have e1 : ∑' a, Pr{let y ← (edgePerm (A := Unit) x).run (E, ())}[y = a] * G a.1 =
      expect (uniformAvoiding (E.map Prod.snd)) G := by
    rw [← expect_def, edgePerm_run, lazy_run_none hx, Functor.map_map, expect_map]
    rfl
  have e2 : ∑' a, Pr{let y ← (idealPerm (A := Unit) x).run (E, ())}[y = a] * G a.1 = expect uState G := by
    rw [← expect_def, show (idealPerm (A := Unit) x).run (E, ()) =
      (fun y ↦ (y, ((x, y) :: E, ()))) <$> uState from rfl, expect_map]
    rfl
  have e3 : εq ((E, ()) : Edges × Unit) x = E.length * nInv := by
    show (if (forwardLookup E x).isSome then (1 : ℝ≥0∞) else 0) + (E.length : ℝ≥0∞) *
      (Fintype.card KeccakState : ℝ≥0∞)⁻¹ = E.length * nInv
    rw [hx]
    simp only [Option.isSome_none, Bool.false_eq_true, if_false, zero_add]
    rfl
  rw [e1, e2, e3] at h
  exact h

/-! ### The potential -/

/-- **The potential**: `φ` summed over the edges of `E` above `B` (`E`'s first `|E| − |B|` edges). -/
def phiRel (B : Edges) (φ : KeccakState × KeccakState → ℝ≥0∞) (E : Edges) : ℝ≥0∞ :=
  ((E.take (E.length - B.length)).map φ).sum

theorem phiRel_cons (B : Edges) (φ : KeccakState × KeccakState → ℝ≥0∞) (e : KeccakState × KeccakState)
    (E : Edges) : phiRel B φ (e :: E) = (if B.length ≤ E.length then φ e else 0) + phiRel B φ E := by
  unfold phiRel
  split_ifs with h
  · rw [List.length_cons, show E.length + 1 - B.length = (E.length - B.length) + 1 by omega, List.take_succ_cons,
      List.map_cons, List.sum_cons]
  · rw [List.length_cons, show E.length + 1 - B.length = 0 by omega, show E.length - B.length = 0 by omega]
    simp

/-- `λ`'s shape's potential at an edge: `h` of its answer if its input has `λ`'s shape. -/
def phiShape (root : Digest) (h : KeccakState → ℝ≥0∞) (e : KeccakState × KeccakState) : ℝ≥0∞ := by
  classical
  exact if Shape root e.1 then h e.2 else 0

/-- **The potential and the broken invariant**, above `B`. -/
def potF (B : Edges) (root : Digest) (h : KeccakState → ℝ≥0∞) (E : Edges) : ℝ≥0∞ := by
  classical
  exact phiRel B (phiShape root h) E + if InvG B E then 0 else 1

/-- The error of one call at `n` edges. -/
def εstep (n : ℕ) : ℝ≥0∞ := n * nInv + 2 * ((2 : ℝ≥0∞) ^ 1024)⁻¹ + 2 * (δY n + n * nInv)

theorem phiShape_le (root : Digest) (h : KeccakState → ℝ≥0∞) (e : KeccakState × KeccakState) :
    phiShape root h e ≤ h e.2 := by
  unfold phiShape
  split_ifs <;> simp

theorem phiShape_le_shape (root : Digest) (h : KeccakState → ℝ≥0∞) (hh : ∀ y, h y ≤ 1)
    (e : KeccakState × KeccakState) : phiShape root h e ≤ by classical exact if Shape root e.1 then 1 else 0 := by
  unfold phiShape
  split_ifs <;> simp [hh]

theorem le_δY (n : ℕ) : ((n : ℝ≥0∞) + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ δY n := by
  unfold δY
  exact mul_le_mul' (add_le_add le_rfl (by norm_num)) le_self_add

theorem ite_le_one (P : Prop) [Decidable P] : (if P then (0 : ℝ≥0∞) else 1) ≤ 1 := by
  split_ifs <;> simp

/-- **A new edge's step of the potential**: the new edge's `φ` and the invariant's break. -/
theorem step_new (B : Edges) (root : Digest) (h : KeccakState → ℝ≥0∞) (E : Edges)
    (X : ProbComp (KeccakState × KeccakState)) (c : ℝ≥0∞)
    (hX : expect X (phiShape root h) + Pr{let e ← X}[¬ GoodE e E] ≤ c) :
    expect ((fun e ↦ ((), e :: E)) <$> X) (fun p ↦ potF B root h p.2) ≤ potF B root h E + c := by
  classical
  rw [expect_map]
  unfold potF
  calc expect X (fun e ↦ phiRel B (phiShape root h) (e :: E) + if InvG B (e :: E) then 0 else 1)
      ≤ expect X (fun e ↦ (phiShape root h e + phiRel B (phiShape root h) E) +
          ((if InvG B E then 0 else 1) + if GoodE e E then 0 else 1)) := by
        refine expect_mono _ _ _ fun e _ ↦ ?_
        rw [phiRel_cons]
        gcongr
        · split_ifs <;> simp
        · by_cases h1 : InvG B E
          · by_cases h2 : GoodE e E
            · rw [if_pos (invG_cons h1 h2)]; exact zero_le
            · rw [if_pos h1, if_neg h2, zero_add]
              exact ite_le_one _
          · rw [if_neg h1]
            exact (ite_le_one _).trans le_self_add
    _ = (phiRel B (phiShape root h) E + if InvG B E then 0 else 1) +
          (expect X (phiShape root h) + expect X fun e ↦ if GoodE e E then 0 else 1) := by
        rw [expect_add, expect_add, expect_add, expect_const, expect_const]
        ring
    _ ≤ _ := by
        refine add_le_add le_rfl (le_trans (le_of_eq ?_) hX)
        congr 1
        have := expect_ind X (fun e ↦ ¬ GoodE e E)
        rw [← this]
        congr 1
        funext e
        split_ifs <;> simp_all

/-- **One call's step of the potential**: at most `E[h] + εstep |E|`, a call costing `1`. -/
theorem step_pot (B : Edges) (root : Digest) (h : KeccakState → ℝ≥0∞) (hh : ∀ y, h y ≤ 1)
    (t : RandomPermutationOracles.Domain) (E : Edges) (hE : 2 * E.length ≤ Fintype.card KeccakState) :
    expect ((lazyRandomPermutationOracles t).run E) (fun p ↦ potF B root h p.2) ≤
      potF B root h E + permutationCallCost t * (expect uState h + εstep E.length) := by
  classical
  rcases t with n | (x | y)
  · rw [PcsQuotient.EndToEnd.lazy_coin n E, expect_map]
    simp only [Function.comp_def]
    exact le_trans (le_of_eq (expect_const _ _)) le_self_add
  · simp only [permutationCallCost, Nat.cast_one, one_mul]
    show expect ((lazyRandomPermutation (.forward x)).run E) _ ≤ _
    cases hx : forwardLookup E x with
    | some y =>
      simp only [lazyRandomPermutation, StateT.run, StateT.mk, hx, expect_pure]
      exact le_self_add
    | none =>
      simp only [lazyRandomPermutation, StateT.run, StateT.mk, hx]
      have hm : (fun y ↦ (y, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.snd) =
          (fun e : KeccakState × KeccakState ↦ (e.2, e :: E)) <$> ((fun y ↦ (x, y)) <$>
            uniformAvoiding (E.map Prod.snd)) := by
        rw [Functor.map_map]
      rw [hm, expect_map]
      have hstep := step_new B root h E ((fun y ↦ (x, y)) <$> uniformAvoiding (E.map Prod.snd))
        (expect uState h + εstep E.length) ?_
      · rw [expect_map] at hstep
        exact hstep
      rw [expect_map, prEvent_map]
      have h1 : expect (uniformAvoiding (E.map Prod.snd)) (phiShape root h ∘ fun y ↦ (x, y)) ≤
          expect uState h + E.length * nInv :=
        (expect_uA_le E x hx _ fun y ↦ (phiShape_le root h (x, y)).trans (hh y)).trans
          (add_le_add (expect_mono _ _ _ fun y _ ↦ phiShape_le root h (x, y)) le_rfl)
      have h2 : Pr{let y ← uniformAvoiding (E.map Prod.snd)}[¬ GoodE (x, y) E] ≤
          2 * (δY E.length + E.length * nInv) := by
        refine (prEvent_uniformAvoiding_le_two _ (by simpa using hE) _).trans (mul_le_mul_right ?_ 2)
        have hx' := PcsQuotient.EndToEnd.Eager.forwardLookup_none hx
        refine (prEvent_mono _ _ (fun y ↦ ¬ YGood x y E ∨ y ∈ E.map Prod.snd) fun y hy ↦ ?_).trans
          ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_not_YGood x E)
            ((prEvent_mem_map _).trans (by simp))))
        by_contra hc
        push Not at hc
        refine hy ⟨fun o ho ↦ hx' o ho, fun o ho he ↦ hc.2 ?_, Or.inl hc.1⟩
        exact List.mem_map.2 ⟨o, ho, he⟩
      calc _ ≤ (expect uState h + E.length * nInv) + 2 * (δY E.length + E.length * nInv) := add_le_add h1 h2
        _ ≤ _ := by
          unfold εstep
          calc expect uState h + ↑E.length * nInv + 2 * (δY E.length + ↑E.length * nInv)
              ≤ expect uState h + (↑E.length * nInv + 2 * ((2 : ℝ≥0∞) ^ 1024)⁻¹ +
                  2 * (δY E.length + ↑E.length * nInv)) := by
                rw [add_assoc]
                gcongr
                exact le_self_add
            _ = _ := rfl
  · simp only [permutationCallCost, Nat.cast_one, one_mul]
    show expect ((lazyRandomPermutation (.inverse y)).run E) _ ≤ _
    cases hy : inverseLookup E y with
    | some x =>
      simp only [lazyRandomPermutation, StateT.run, StateT.mk, hy, expect_pure]
      exact le_self_add
    | none =>
      simp only [lazyRandomPermutation, StateT.run, StateT.mk, hy]
      have hm : (fun x ↦ (x, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.fst) =
          (fun e : KeccakState × KeccakState ↦ (e.1, e :: E)) <$> ((fun x ↦ (x, y)) <$>
            uniformAvoiding (E.map Prod.fst)) := by
        rw [Functor.map_map]
      rw [hm, expect_map]
      have hstep := step_new B root h E ((fun x ↦ (x, y)) <$> uniformAvoiding (E.map Prod.fst))
        (expect uState h + εstep E.length) ?_
      · rw [expect_map] at hstep
        exact hstep
      rw [expect_map, prEvent_map]
      have hl : 2 * (E.map Prod.fst).length ≤ Fintype.card KeccakState := by simpa using hE
      have h1 : expect (uniformAvoiding (E.map Prod.fst)) (phiShape root h ∘ fun x ↦ (x, y)) ≤
          2 * ((2 : ℝ≥0∞) ^ 1024)⁻¹ := by
        have := expect_ind (uniformAvoiding (E.map Prod.fst)) (fun x ↦ Shape root x)
        refine (expect_mono _ _ _ fun x _ ↦ phiShape_le_shape root h hh (x, y)).trans
          (le_of_eq_of_le (by convert this) ?_)
        exact (prEvent_uniformAvoiding_le_two _ hl _).trans (mul_le_mul_right (prEvent_shape root) 2)
      have h2 : Pr{let x ← uniformAvoiding (E.map Prod.fst)}[¬ GoodE (x, y) E] ≤
          2 * (δY E.length + E.length * nInv) := by
        refine (prEvent_uniformAvoiding_le_two _ hl _).trans (mul_le_mul_right ?_ 2)
        have hy' := PcsQuotient.EndToEnd.Eager.inverseLookup_none hy
        refine (prEvent_mono _ _ (fun x ↦ ¬ XGood x E ∨ x ∈ E.map Prod.fst) fun x hx ↦ ?_).trans
          ((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_not_XGood E).trans (le_δY _))
            ((prEvent_mem_map _).trans (by simp))))
        by_contra hc
        push Not at hc
        refine hx ⟨fun o ho he ↦ hc.2 (List.mem_map.2 ⟨o, ho, he⟩), fun o ho ↦ hy' o ho, Or.inr hc.1⟩
      calc _ ≤ 2 * ((2 : ℝ≥0∞) ^ 1024)⁻¹ + 2 * (δY E.length + E.length * nInv) := add_le_add h1 h2
        _ ≤ _ := by
          unfold εstep
          calc 2 * ((2 : ℝ≥0∞) ^ 1024)⁻¹ + 2 * (δY E.length + ↑E.length * nInv)
              ≤ ↑E.length * nInv + 2 * ((2 : ℝ≥0∞) ^ 1024)⁻¹ + 2 * (δY E.length + ↑E.length * nInv) := by
                gcongr
                exact le_add_self
            _ ≤ _ := le_add_self

end

end V5z.StepWT
