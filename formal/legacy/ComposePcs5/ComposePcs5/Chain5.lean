-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/ComposePcs/ComposePcs/Chain2.lean` of this repository (the bad events with each root's
-- candidates pinned by its out-of-domain answer, the rounds' errors, the trace) to v5c's chain
-- (`ComposePcs5.Defs`) and rounds (`formal/Kc5`): one challenge after `W`, one after `T`, two after the values.
import ComposePcs5.Defs

/-!
# v5c's two-root chain: the bad events, the rounds, the trace

The chain's inputs (`Defs.lean`): the label (`134` bytes), the input after `W`'s commitment and the one after `T`'s
(`128` bytes each, told apart by the chain: the state before the first is the label's answer, the state before the
second a `128`-byte input's), the values' (`192`), then one `32`-byte state.

* **The bad events**, the candidates pinned (`listBad5P`): a collision (`Coll4`), or a round turned from lost to won:
  the first (`α`, the answer after `W`, for the pinned candidate of `W`'s root), the second (`s`, after `T`, for the
  pinned pair), the third (`t, r`, the answer after the values and the state it leads to, not asked
  before, for the pinned pair).
* **The rounds' counts** (`RoundsSound5`, from `Kc5.card_state₂_le`, `card_state₄_le`, `card_state₆_le`:
  `roundsSound5_of`); **`prob_listBad5P`**: a fresh query is bad with probability at most
  `(7 |H| + 6) / 2^256 + Kc5.roundError P E`.
* **`trace_core5P`**: a log holding the chain's five inputs, with pinned candidates of the two roots satisfying
  `Kc5.Accepts5` at the chain's challenges while the witness fails the relation, has a bad fresh input.
-/

set_option linter.unusedSectionVars false

open OracleSpec OracleComp NNReal
open scoped ENNReal

namespace ComposePcs5

open Compose ComposePcs QuotientRpm

variable {K E : Type} [Field K] [DecidableEq K] [CharP K 2] [Field E] [Algebra K E] [DecidableEq E] [CharP E 2]
  [Fintype E] [SampleableType E]

variable {P : V5zCore.Kc5.Params K} (W : Wire5 P E)

namespace Wire5

/-- The low 192 bits of a state, as limbs, have `256^8` states each. -/
theorem chal_fiber (x : E) :
    (Finset.univ.filter fun st : Bytes32 => W.chal st = x).card =
      (Finset.univ : Finset (Vector UInt8 8)).card := by
  have h : (Finset.univ.filter fun st : Bytes32 => W.chal st = x) =
      Finset.univ.filter fun st : Bytes32 => stateLimbs st = W.limbs x :=
    Finset.filter_congr fun st _ => by simp only [Wire5.chal, Equiv.symm_apply_eq]
  rw [h]
  exact stateLimbs_fiber (W.limbs x)

/-- **The low 192 bits of a uniform state are uniform.** -/
theorem prEvent_chal (p : E → Prop) :
    Pr{let st ← $ᵗ Bytes32}[p (W.chal st)] = Pr{let x ← $ᵗ E}[p x] := by
  classical
  exact prEvent_uniform_balanced W.chal _ W.chal_fiber p

/-- The two challenges of two uniform states are uniform. -/
theorem prEvent_chal₂ (p : E × E → Prop) :
    Pr{let s ← $ᵗ (Bytes32 × Bytes32)}[p (W.chal s.1, W.chal s.2)] = Pr{let c ← $ᵗ (E × E)}[p c] := by
  classical
  have h2 := card_fiber_prod W.chal W.chal _ _ W.chal_fiber W.chal_fiber
  exact prEvent_uniform_balanced (fun s : Bytes32 × Bytes32 => (W.chal s.1, W.chal s.2)) _ h2 p

end Wire5

/-! ## Two cells along a path -/

section TwoCells

variable {D Rg : Type} [DecidableEq D] [Fintype D] [SampleableType Rg] [SampleableType (D → Rg)]

/-- **Two cells along a path.** The answers at `t` and at the cell `f` names from it, which is not `t`, are two
uniform draws (`prEvent_three_cells` for a path of two). -/
theorem prEvent_two_cells (t : D) (f : Rg → D) (Q : Rg → Rg → Prop) :
    Pr{let g ← $ᵗ (D → Rg)}[f (g t) ≠ t ∧ Q (g t) (g (f (g t)))] ≤
    Pr{let a ← $ᵗ Rg; let b ← $ᵗ Rg}[Q a b] := by
  rw [prEvent_uniformTable_update (R := fun _ => Rg) t]
  refine prEvent_bind_mono' _ _ _ fun a => ?_
  refine (prEvent_mono _ _ (fun g => f a ≠ t ∧ Q a (g (f a))) fun g h => ?_).trans ?_
  · simp only [Function.update_self] at h
    obtain ⟨h1, h2⟩ := h
    rw [Function.update_of_ne h1] at h2
    exact ⟨h1, h2⟩
  classical
  by_cases ha : f a = t
  · rw [prEvent_eq_zero_of_forall_not _ _ fun g h => h.1 ha]
    simp
  exact (prEvent_mono _ _ (fun g => Q a (g (f a))) fun g h => h.2).trans (prEvent_cell (f a) (Q a))

/-- Two draws, as one draw of a pair. -/
theorem prEvent_two_draws (Q : Rg → Rg → Prop) :
    Pr{let a ← $ᵗ Rg; let b ← $ᵗ Rg}[Q a b] = Pr{let s ← $ᵗ (Rg × Rg)}[Q s.1 s.2] := by
  simp only [SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind,
    map_eq_bind_pure_comp, Function.comp_def]

end TwoCells

/-! ## The bad events -/

/-- `x` is the input after `W`'s commitment `cW`, for the label's data `pre`. -/
def ParseFirst5 (H : Hist) (x : List UInt8) (T : Table) (pre : Pre E) (cW : Com E) : Prop :=
  ∃ st₀, Has H T (labelOf5 W pre) st₀ ∧ x = afterC5 W st₀ cW ∧ Set.InjOn T ↑H

/-- `x` is the input after `T`'s commitment: the chain before it was asked, without collision, and gave `α`. -/
def ParseSecond5 (H : Hist) (x : List UInt8) (T : Table) (pre : Pre E) (cW cT : Com E) (α : E) : Prop :=
  ∃ st₀ st₁, Has H T (labelOf5 W pre) st₀ ∧ Has H T (afterC5 W st₀ cW) st₁ ∧ x = afterC5 W st₁ cT ∧
    α = W.chal st₁ ∧ Set.InjOn T ↑H

/-- `x` is the input after the five values: the chain before it was asked, without collision, and gave `α`, `s`. -/
def ParseThird5 (H : Hist) (x : List UInt8) (T : Table) (pre : Pre E) (cW cT : Com E) (α s : E)
    (v : (Fin 3 → E) × E × E) : Prop :=
  ∃ st₀ st₁ st₂, Has H T (labelOf5 W pre) st₀ ∧ Has H T (afterC5 W st₀ cW) st₁ ∧
    Has H T (afterC5 W st₁ cT) st₂ ∧ x = W.afterValues st₂ v ∧ α = W.chal st₁ ∧ s = W.chal st₂ ∧
    Set.InjOn T ↑H

/-- **The two roots' pins**: the inputs `zin` they read (never a chain input whose answer a round reads: no `32`,
`128` or `192` bytes), `W`'s and `T`'s, F1's first message read off `W`'s object, its second off `T`'s. -/
structure Pins5 (P : V5zCore.Kc5.Params K) (E : Type) [Field E] [DecidableEq E] [CharP E 2] [Fintype E]
    [SampleableType E] (NW NT : Type) where
  zin : List UInt8 → Prop
  zin_len : ∀ x, zin x → x.length ≠ 32 ∧ x.length ≠ 128 ∧ x.length ≠ 192
  pW : Pin zin E NW
  pT : Pin zin E NT
  rdW : NW → Kc5.Msg₁ P
  rdT : NT → Kc5.Msg₂ P E

variable {NW NT : Type} (Kp : Pins5 P E NW NT)

/-- **The pinned pair**: a pinned candidate of each root, each root's only one. -/
def Pins5.Tup (H : Hist) (T : Table) (cW cT : Com E) (u : NW × NT) : Prop :=
  (Kp.pW.Mem H T cW.1 cW.2 u.1 ∧ Kp.pW.One H T cW.1 cW.2) ∧
    (Kp.pT.Mem H T cT.1 cT.2 u.2 ∧ Kp.pT.One H T cT.1 cT.2)

theorem Pins5.tup_unique {H : Hist} {T : Table} {cW cT : Com E} {u u' : NW × NT}
    (h : Kp.Tup H T cW cT u) (h' : Kp.Tup H T cW cT u') : u = u' := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := h
  obtain ⟨⟨a1', -⟩, ⟨b1', -⟩⟩ := h'
  exact Prod.ext (a2 _ _ a1 a1') (b2 _ _ b1 b1')

theorem Pins5.tup_congr {H : Hist} {T T' : Table} {cW cT : Com E} {u : NW × NT}
    (hH : ∀ d ∈ H, T d = T' d) (hz : ∀ x, Kp.zin x → T x = T' x) :
    Kp.Tup H T cW cT u ↔ Kp.Tup H T' cW cT u := by
  unfold Pins5.Tup
  rw [Kp.pW.mem_congr hH hz, Kp.pW.one_congr hH hz, Kp.pT.mem_congr hH hz, Kp.pT.one_congr hH hz]

/-- The first round, for **the** pinned candidate of `W`'s root: `α`, the answer at `x`, turns the first state
from lost to won. -/
def FirstBad5P (H : Hist) (x : List UInt8) (T : Table) : Prop :=
  ∃ pre cW, ParseFirst5 W H x T pre cW ∧ ∃ n, (Kp.pW.Mem H T cW.1 cW.2 n ∧ Kp.pW.One H T cW.1 cW.2) ∧
    ¬ Kc5.State₁ (W.decode pre.2.2) (Kp.rdW n) ∧
      Kc5.State₂ W.Y3 W.I (W.decode pre.2.2) (Kp.rdW n) (W.chal (T x))

/-- The second round, for the pinned pair: `s`, the answer at `x`. -/
def SecondBad5P (H : Hist) (x : List UInt8) (T : Table) : Prop :=
  ∃ pre cW cT α, ParseSecond5 W H x T pre cW cT α ∧ ∃ u, Kp.Tup H T cW cT u ∧
    ¬ Kc5.State₃ W.Y3 W.I (W.decode pre.2.2) (Kp.rdW u.1) α (Kp.rdT u.2) ∧
      Kc5.State₄ W.Y3 W.I (W.decode pre.2.2) (Kp.rdW u.1) α (Kp.rdT u.2) (W.chal (T x))

/-- The pair `(t, r)` the input after the values leads to, its state not asked before, makes the third round's
state go from lost to won for the pinned pair. -/
def FreshThird5P (H : Hist) (x : List UInt8) (T : Table) (pre : Pre E) (cW cT : Com E) (α s : E)
    (v : (Fin 3 → E) × E × E) : Prop :=
  (T x).toList ∉ H ∧
    ∃ u, Kp.Tup H T cW cT u ∧
      ¬ Kc5.State₄ W.Y3 W.I (W.decode pre.2.2) (Kp.rdW u.1) α (Kp.rdT u.2) s ∧
      Kc5.State₆ W.Y3 W.I (W.decode pre.2.2) (Kp.rdW u.1) α (Kp.rdT u.2) s v
        (W.chal (T x), W.chal (T (T x).toList))

/-- The third round, for the pinned pair. -/
def ThirdBad5P (H : Hist) (x : List UInt8) (T : Table) : Prop :=
  ∃ pre cW cT α s v, ParseThird5 W H x T pre cW cT α s v ∧ FreshThird5P W Kp H x T pre cW cT α s v

/-- **A bad fresh query**, the candidates pinned: a collision (`Coll4`), or a round turned from lost to won. -/
def listBad5P (H : Hist) (x : List UInt8) (T : Table) : Prop :=
  Coll4 H x T ∨ FirstBad5P W Kp H x T ∨ SecondBad5P W Kp H x T ∨ ThirdBad5P W Kp H x T

/-! ## The parse is unique, and reads only the history -/

section Parse

variable {W}

theorem parseFirst5_congr {H : Hist} {T T' : Table} (h : ∀ d ∈ H, T d = T' d) (x pre cW) :
    ParseFirst5 W H x T pre cW ↔ ParseFirst5 W H x T' pre cW := by
  simp only [ParseFirst5, has_congr h, injOn_congr h]

theorem parseSecond5_congr {H : Hist} {T T' : Table} (h : ∀ d ∈ H, T d = T' d) (x pre cW cT α) :
    ParseSecond5 W H x T pre cW cT α ↔ ParseSecond5 W H x T' pre cW cT α := by
  simp only [ParseSecond5, has_congr h, injOn_congr h]

theorem parseThird5_congr {H : Hist} {T T' : Table} (h : ∀ d ∈ H, T d = T' d) (x pre cW cT α s v) :
    ParseThird5 W H x T pre cW cT α s v ↔ ParseThird5 W H x T' pre cW cT α s v := by
  simp only [ParseThird5, has_congr h, injOn_congr h]

theorem parseFirst5_unique {H : Hist} {x : List UInt8} {T : Table} {pre pre' cW cW'}
    (h : ParseFirst5 W H x T pre cW) (h' : ParseFirst5 W H x T pre' cW') : pre = pre' ∧ cW = cW' := by
  obtain ⟨st₀, h0, hx, hi⟩ := h
  obtain ⟨st₀', h0', hx', -⟩ := h'
  obtain ⟨rfl, rfl⟩ := afterC5_injective W (hx.symm.trans hx')
  exact ⟨labelOf5_injective W (has_inj hi h0 h0'), rfl⟩

theorem parseSecond5_unique {H : Hist} {x : List UInt8} {T : Table} {pre pre' cW cW' cT cT' α α'}
    (h : ParseSecond5 W H x T pre cW cT α) (h' : ParseSecond5 W H x T pre' cW' cT' α') :
    pre = pre' ∧ cW = cW' ∧ cT = cT' ∧ α = α' := by
  obtain ⟨st₀, st₁, h0, h1, hx, hα, hi⟩ := h
  obtain ⟨st₀', st₁', h0', h1', hx', hα', -⟩ := h'
  obtain ⟨rfl, rfl⟩ := afterC5_injective W (hx.symm.trans hx')
  obtain ⟨rfl, rfl⟩ := afterC5_injective W (has_inj hi h1 h1')
  exact ⟨labelOf5_injective W (has_inj hi h0 h0'), rfl, rfl, hα.trans hα'.symm⟩

theorem parseThird5_unique {H : Hist} {x : List UInt8} {T : Table}
    {pre pre' cW cW' cT cT' α α' s s' v v'}
    (h : ParseThird5 W H x T pre cW cT α s v) (h' : ParseThird5 W H x T pre' cW' cT' α' s' v') :
    pre = pre' ∧ cW = cW' ∧ cT = cT' ∧ α = α' ∧ s = s' ∧ v = v' := by
  obtain ⟨st₀, st₁, st₂, h0, h1, h2, hx, hα, hs, hi⟩ := h
  obtain ⟨st₀', st₁', st₂', h0', h1', h2', hx', hα', hs', -⟩ := h'
  obtain ⟨rfl, rfl⟩ := W.afterValues_injective (hx.symm.trans hx')
  obtain ⟨rfl, rfl⟩ := afterC5_injective W (has_inj hi h2 h2')
  obtain ⟨rfl, rfl⟩ := afterC5_injective W (has_inj hi h1 h1')
  exact ⟨labelOf5_injective W (has_inj hi h0 h0'), rfl, rfl, hα.trans hα'.symm, hs.trans hs'.symm, rfl⟩

/-- The first and the second inputs have one length (`128`), but the chain tells them apart: the state before the
first is the label's answer (`134` bytes), the state before the second a `128`-byte input's, and the history is
injective. -/
theorem parseFirst5_parseSecond5 {H : Hist} {x : List UInt8} {T : Table} {pre pre' cW cW' cT α}
    (h : ParseFirst5 W H x T pre cW) (h' : ParseSecond5 W H x T pre' cW' cT α) : False := by
  obtain ⟨st₀, h0, hx, hi⟩ := h
  obtain ⟨_, st₁, _, h1, hx', _, _⟩ := h'
  obtain ⟨rfl, -⟩ := afterC5_injective W (hx.symm.trans hx')
  have := congrArg List.length (has_inj hi h0 h1)
  simp at this

theorem parseFirst5_parseThird5 {H : Hist} {x : List UInt8} {T : Table} {pre pre' cW cW' cT α s v}
    (h : ParseFirst5 W H x T pre cW) (h' : ParseThird5 W H x T pre' cW' cT α s v) : False := by
  obtain ⟨_, _, hx, _⟩ := h
  obtain ⟨_, _, _, _, _, _, hx', _⟩ := h'
  have := congrArg List.length (hx.symm.trans hx')
  simp at this

theorem parseSecond5_parseThird5 {H : Hist} {x : List UInt8} {T : Table}
    {pre pre' cW cW' cT cT' α α' s v}
    (h : ParseSecond5 W H x T pre cW cT α) (h' : ParseThird5 W H x T pre' cW' cT' α' s v) : False := by
  obtain ⟨_, _, _, _, hx, _⟩ := h
  obtain ⟨_, _, _, _, _, _, hx', _⟩ := h'
  have := congrArg List.length (hx.symm.trans hx')
  simp at this

end Parse

/-! ## The rounds' errors -/

attribute [local instance] Classical.propDecidable

/-- **The rounds' counts** (`formal/Kc5`'s `card_state₂_le`, `card_state₄_le`, `card_state₆_le`): each challenge
turns a lost state into a won one for at most `E1` values of `α`, `E1` values of `s`, `E1 · |E|` pairs
`(t, r)`. -/
structure RoundsSound5 : Prop where
  first : ∀ (stmt : V5zCore.Kc5.Params.Stmt K) (g : Kc5.Msg₁ P), ¬ Kc5.State₁ stmt g →
    (Finset.univ.filter fun α : E => Kc5.State₂ W.Y3 W.I stmt g α).card ≤ Kc5.E1 P * Fintype.card E ^ 0
  second : ∀ (stmt : V5zCore.Kc5.Params.Stmt K) (g : Kc5.Msg₁ P) (α : E) (R : Kc5.Msg₂ P E),
    ¬ Kc5.State₃ W.Y3 W.I stmt g α R →
      (Finset.univ.filter fun s : E => Kc5.State₄ W.Y3 W.I stmt g α R s).card ≤ Kc5.E1 P * Fintype.card E ^ 0
  third : ∀ (stmt : V5zCore.Kc5.Params.Stmt K) (g : Kc5.Msg₁ P) (α : E) (R : Kc5.Msg₂ P E) (s : E)
    (v : (Fin 3 → E) × E × E), ¬ Kc5.State₄ W.Y3 W.I stmt g α R s →
      (Finset.univ.filter fun c : E × E => Kc5.State₆ W.Y3 W.I stmt g α R s v c).card ≤
        Kc5.E1 P * Fintype.card E ^ 1

/-- **F1's rounds give the counts** (`Kc5/Rounds.lean`), given the pole condition (P5z) and `Y³ ∉ K`. -/
theorem roundsSound5_of (hP : P.P5z) (hY : W.Y3 ∉ Set.range (algebraMap K E)) : RoundsSound5 W where
  first stmt g h := by
    rw [pow_zero, mul_one]
    convert Kc5.card_state₂_le W.Y3 hP hY W.I stmt g h using 2
  second stmt g α R h := by
    rw [pow_zero, mul_one]
    exact le_trans (by convert Kc5.card_state₄_le W.Y3 W.I stmt g α R h using 2) (Kc5.D2_le_E1 P)
  third stmt g α R s v h := by
    refine le_trans (by convert Kc5.card_state₆_le W.Y3 W.I stmt g α R s h v using 2) ?_
    have : 2 ≤ Kc5.E1 P := by unfold Kc5.E1; omega
    rw [pow_one]
    exact Nat.mul_le_mul_right _ this

theorem roundError_eq_coe : Kc5.roundError P E =
    ((((Kc5.E1 P : ℕ) : ℝ≥0) / (Fintype.card E : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  have hq : (Fintype.card E : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.coe_div hq]
  rfl

variable {W} (hR : RoundsSound5 W)
include hR

/-- The first round's error, for the challenge read off a uniform state. -/
theorem prob_first_chain5 (stmt : V5zCore.Kc5.Params.Stmt K) (g : Kc5.Msg₁ P) :
    Pr{let st ← $ᵗ Bytes32}[¬ Kc5.State₁ stmt g ∧ Kc5.State₂ W.Y3 W.I stmt g (W.chal st)] ≤
      Kc5.roundError P E := by
  rw [W.prEvent_chal (fun α => ¬ Kc5.State₁ stmt g ∧ Kc5.State₂ W.Y3 W.I stmt g α),
    SampleableType.prEvent_uniformSample]
  have hcard : (Fintype.card E : ENNReal) = ((Fintype.card E ^ (0 + 1) : ℕ) : ENNReal) := by simp
  rw [hcard, roundError_eq_coe]
  refine QuotientSecurity.card_div_le Fintype.card_pos ?_
  by_cases hs : Kc5.State₁ stmt g
  · simp [hs]
  · refine le_trans (Finset.card_le_card fun α hα => ?_) (hR.first stmt g hs)
    rw [Finset.mem_filter] at hα ⊢
    exact ⟨Finset.mem_univ _, hα.2.2⟩

/-- The second round's error, for the challenge read off a uniform state. -/
theorem prob_second_chain5 (stmt : V5zCore.Kc5.Params.Stmt K) (g : Kc5.Msg₁ P) (α : E) (R : Kc5.Msg₂ P E) :
    Pr{let st ← $ᵗ Bytes32}[¬ Kc5.State₃ W.Y3 W.I stmt g α R ∧ Kc5.State₄ W.Y3 W.I stmt g α R (W.chal st)] ≤
      Kc5.roundError P E := by
  rw [W.prEvent_chal (fun s => ¬ Kc5.State₃ W.Y3 W.I stmt g α R ∧ Kc5.State₄ W.Y3 W.I stmt g α R s),
    SampleableType.prEvent_uniformSample]
  have hcard : (Fintype.card E : ENNReal) = ((Fintype.card E ^ (0 + 1) : ℕ) : ENNReal) := by simp
  rw [hcard, roundError_eq_coe]
  refine QuotientSecurity.card_div_le Fintype.card_pos ?_
  by_cases hs : Kc5.State₃ W.Y3 W.I stmt g α R
  · simp [hs]
  · refine le_trans (Finset.card_le_card fun s hs' => ?_) (hR.second stmt g α R hs)
    rw [Finset.mem_filter] at hs' ⊢
    exact ⟨Finset.mem_univ _, hs'.2.2⟩

/-- The third round's error, for the two challenges read off two uniform states. -/
theorem prob_third_chain5 (stmt : V5zCore.Kc5.Params.Stmt K) (g : Kc5.Msg₁ P) (α : E) (R : Kc5.Msg₂ P E) (s : E)
    (v : (Fin 3 → E) × E × E) :
    Pr{let st ← $ᵗ (Bytes32 × Bytes32)}[¬ Kc5.State₄ W.Y3 W.I stmt g α R s ∧
      Kc5.State₆ W.Y3 W.I stmt g α R s v (W.chal st.1, W.chal st.2)] ≤
      Kc5.roundError P E := by
  rw [W.prEvent_chal₂ (fun c => ¬ Kc5.State₄ W.Y3 W.I stmt g α R s ∧ Kc5.State₆ W.Y3 W.I stmt g α R s v c),
    SampleableType.prEvent_uniformSample]
  have hcard : (Fintype.card (E × E) : ENNReal) = ((Fintype.card E ^ (1 + 1) : ℕ) : ENNReal) := by
    rw [Fintype.card_prod]; push_cast; ring
  rw [hcard, roundError_eq_coe]
  refine QuotientSecurity.card_div_le Fintype.card_pos ?_
  by_cases hs : Kc5.State₄ W.Y3 W.I stmt g α R s
  · simp [hs]
  · refine le_trans (Finset.card_le_card fun c hc => ?_) (hR.third stmt g α R s v hs)
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨Finset.mem_univ _, hc.2.2⟩

omit hR in
/-- **An accepted transcript of a false statement makes one round bad.** -/
theorem bad_of_accepts5 (stmt : V5zCore.Kc5.Params.Stmt K) (g : Kc5.Msg₁ P) (R : Kc5.Msg₂ P E) (α s : E)
    (v : (Fin 3 → E) × E × E) (c : E × E)
    (hacc : Kc5.Accepts5 W.Y3 W.I stmt g.1 R.1 α s v.1 v.2.1 v.2.2 c.1 c.2)
    (hsat : ¬ P.Sat stmt (Kc5.cells P g.1)) :
    (¬ Kc5.State₁ stmt g ∧ Kc5.State₂ W.Y3 W.I stmt g α) ∨
      (¬ Kc5.State₃ W.Y3 W.I stmt g α R ∧ Kc5.State₄ W.Y3 W.I stmt g α R s) ∨
      (¬ Kc5.State₄ W.Y3 W.I stmt g α R s ∧ Kc5.State₆ W.Y3 W.I stmt g α R s v c) := by
  have h1 : ¬ Kc5.State₁ stmt g := hsat
  by_cases h2 : Kc5.State₂ W.Y3 W.I stmt g α
  · exact Or.inl ⟨h1, h2⟩
  · have h3 : ¬ Kc5.State₃ W.Y3 W.I stmt g α R := by
      rintro (h | h)
      · exact h2 (Or.inl h)
      · exact h2 (Or.inr ⟨_, h⟩)
    by_cases h4 : Kc5.State₄ W.Y3 W.I stmt g α R s
    · exact Or.inr (Or.inl ⟨h3, h4⟩)
    · exact Or.inr (Or.inr ⟨h4, Or.inr hacc⟩)

end ComposePcs5
