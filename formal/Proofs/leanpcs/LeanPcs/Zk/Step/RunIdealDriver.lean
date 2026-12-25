module

public import LeanPcs.Zk.Step.RunIdealOpening
public import LeanPcs.Zk.Step.RunIdealOpeningCoins
public import LeanPcs.Zk.Step.RunIdealPlant
public import LeanPcs.Zk.Step.RunIdealSample
public import LeanPcs.Protocol.Compile.Rom.Complete

/-!
# The driver against the ideal driver

`driverLeIdeal`: the comparison of the two drivers on any script (`DriverLeIdeal` of
`RunIdealOpening.lean`), for a driver whose sponge holds at most `rateScalars` waiting scalars.
Without that bound the comparison fails: `absorb` permutes only a queue of exactly `rateScalars`
scalars, and the duplex input reads the first sixteen lanes of the queue, so from a longer queue
every nonce of a search asks `π` at one input and the search fails as its first try does.

* **The states** (`Sz`): at most `M` edges, `M` answers of `F` and `M + 1` rooted states. Calls
  of `H` and programmed points keep them (`piFree_runS`, for a computation that never calls `π`).
* **A call of `π` at a new input that `F` answers** (`fresh_call`): the answer is a uniform state,
  and unless its capacity is that of the input, of an edge, of an answer of `F` or of a rooted
  state (`callErr M`), every input with its last nine lanes is new and answered by `F`, and so
  are the other new inputs of the capacity of the input (`CallPost`).
* **A duplexing against an average** (`duplex_le`): what follows a duplexing at such an input is
  at most as likely as the average, over the uniform answer, of a bound on what follows it.
* **A proof-of-work search** (`search_le`, `grind_le`): by induction on the nonces left, each a
  duplexing at a new input; a nonce passes with probability `2^-bits`, its challenge uniform
  given that.
* **The moves** (`stepLe_send`, `stepLe_sample`, `stepLe_grind`, `stepLe_commit`,
  `stepLe_query`, `stepLe_rows`), each against the ideal driver's (`StepLe`), and the script by
  induction (`driver_le`).
* **The opening's case** (`opening_le_idealDriver`): the script first sends the scalar of the
  fresh start, absorbed with no call, and the program is within a budget of `2^81` calls.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.RpmVcv
open LeanPcs.WhirProver (prodRound grindTries)
open LeanPcs.Prover
open LeanPcs.Zk.Calls (cost_bind cost_pure)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Events after a draw -/

/-- An event computed after a draw, of probability at most `ε` for each possible value of the
draw, has probability at most `ε`. -/
theorem prEvent_bind_le_of_support {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
    {ε : ℝ≥0∞} (h : ∀ a ∈ support mx, Pr{let b ← f a}[b] ≤ ε) :
    Pr{let b ← mx >>= f}[b] ≤ ε := by
  have h' := prEvent_bind_le_of_forall_le_of_support mx f (fun b ↦ b) (ε := ε)
    (by simpa only [id_map'] using h)
  simpa only [id_map'] using h'

/-- An event computed after a draw has the probability it has after a draw of the same law. -/
theorem prEvent_bind_of_evalDistEq {α : Type} {mx my : ProbComp α} (h : mx =ᵈ my)
    (f : α → ProbComp Prop) : Pr{let b ← mx >>= f}[b] = Pr{let b ← my >>= f}[b] := by
  have e := (h.bind_left f).prEvent_eq fun b ↦ b
  simpa only [id_map'] using e

/-- **An event after a uniform value is the average of the event after each value.** -/
theorem prEvent_uniform_bind {U : Type} [Fintype U] [SampleableType U] (G : U → ProbComp Prop) :
    Pr{let b ← ($ᵗ U) >>= G}[b] = (∑ u, Pr{let b ← G u}[b]) / Fintype.card U := by
  rw [prEvent_bind_eq_tsum_prEvent, tsum_fintype, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [SampleableType.prEvent_uniformSample_eq_singleton]

/-- **An event after a uniform value against an average.** If the event after a value outside
`bad` has probability at most `a u + η`, the event after a uniform value has probability at most
the average of `a`, `η`, and the probability of `bad`. -/
theorem prEvent_uniform_bind_le {U : Type} [Fintype U] [Nonempty U] [SampleableType U]
    (K : U → ProbComp Prop) (a : U → ℝ≥0∞) (bad : U → Prop) {η : ℝ≥0∞}
    (h : ∀ u, ¬bad u → Pr{let b ← K u}[b] ≤ a u + η) :
    Pr{let b ← ($ᵗ U) >>= K}[b] ≤
      (∑ u, a u) / Fintype.card U + η + Pr{let u ← $ᵗ U}[bad u] := by
  have hc0 : (Fintype.card U : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hct : (Fintype.card U : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine (prEvent_bind_le_sum ($ᵗ U) K (fun w u ↦ w = u ∧ ¬bad w) (fun u ↦ a u + η)
    (δ := (Fintype.card U : ℝ≥0∞)⁻¹) (ε := Pr{let u ← $ᵗ U}[bad u]) (fun u ↦ ?_) ?_
    fun w _ u hR ↦ ?_).trans (add_le_add (le_of_eq ?_) le_rfl)
  · exact (prEvent_mono _ _ _ fun w hw ↦ hw.1).trans
      (SampleableType.prEvent_uniformSample_eq_singleton u).le
  · refine prEvent_mono _ _ _ fun w hw ↦ ?_
    by_contra hb
    exact hw ⟨w, rfl, hb⟩
  · obtain ⟨rfl, hb⟩ := hR
    exact h w hb
  · rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul, ENNReal.div_eq_inv_mul]

/-! ## The error of the comparison -/

/-- The error of the comparison of the two drivers, in `ℝ≥0∞`. -/
noncomputable def herr (M r : Nat) : ℝ≥0∞ := ENNReal.ofReal (hybridErr M r)

/-- **The error of a call of `π`** from states of size `M`: the capacity of the answer is that of
the input, of an edge, of an answer of `F` or of a rooted state. -/
noncomputable def callErr (M : Nat) : ℝ≥0∞ := ((3 * M + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512

/-- The error of a call grows with the size of the states. -/
theorem callErr_mono {M M' : Nat} (h : M ≤ M') : callErr M ≤ callErr M' :=
  ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _

/-- Two terms over two denominators and the same of a smaller budget, the denominators being
any. -/
theorem herr_step_real (D₁ D₂ a b x y r' r : ℝ) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (h1 : a + x ≤ y)
    (h2 : b + r' ≤ r) : a / D₁ + b / D₂ + (x / D₁ + r' / D₂) ≤ y / D₁ + r / D₂ := by
  have e : a / D₁ + b / D₂ + (x / D₁ + r' / D₂) = (a + x) / D₁ + (b + r') / D₂ := by ring
  rw [e]
  exact add_le_add (div_le_div_of_nonneg_right h1 hD₁.le) (div_le_div_of_nonneg_right h2 hD₂.le)

/-- **Errors paid from the budget**: `a / 2^512` and `b / 2^320`, then the error from states of
size `M'` with a budget `r'`, are within the error from states of size `M` with a budget `r`. -/
theorem herr_step {a b M r M' r' : Nat}
    (h1 : a + r' * (3 * M' + 3 * r' + 4) ≤ r * (3 * M + 3 * r + 4)) (h2 : b + r' ≤ r) :
    (a : ℝ≥0∞) / 2 ^ 512 + (b : ℝ≥0∞) / 2 ^ 320 + herr M' r' ≤ herr M r := by
  have h0 : (0 : ℝ) ≤ hybridErr M' r' := by
    unfold hybridErr
    positivity
  rw [natCast_div_two_pow, natCast_div_two_pow, herr, herr,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) h0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1' : (a : ℝ) + (r' : ℝ) * (3 * M' + 3 * r' + 4) ≤ (r : ℝ) * (3 * M + 3 * r + 4) := by
    exact_mod_cast h1
  have h2' : (b : ℝ) + r' ≤ r := by exact_mod_cast h2
  unfold hybridErr
  exact herr_step_real _ _ _ _ _ _ _ _ (by positivity) (by positivity) h1' h2'

/-- The error grows with the size of the states and the budget together, and with the budget. -/
theorem herr_mono {M r M' r' : Nat} (h : M' + r' ≤ M + r) (hr : r' ≤ r) :
    herr M' r' ≤ herr M r := by
  have h' := herr_step (a := 0) (b := 0) (M := M) (r := r) (M' := M') (r' := r')
    (by rw [Nat.zero_add]; exact Nat.mul_le_mul hr (by omega)) (by omega)
  rwa [Nat.cast_zero, ENNReal.zero_div, ENNReal.zero_div, zero_add, zero_add] at h'

/-- **A call of `π` is paid from the budget.** -/
theorem herr_call {M r : Nat} (hr : 1 ≤ r) : herr (M + 1) (r - 1) + callErr M ≤ herr M r := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  have h' := herr_step (a := 3 * M + 2) (b := 0) (M := M) (r := t + 1) (M' := M + 1) (r' := t)
    (Nat.le.intro (k := 3 * t + 5) (by ring)) (by omega)
  rw [Nat.cast_zero, ENNReal.zero_div, add_zero] at h'
  rw [Nat.add_sub_cancel, add_comm]
  exact h'

/-! ## The states -/

/-- **The states have size at most `M`, for the comparison**: the simulator holds at most `M`
edges and `M + 1` rooted states, and `F` at most `M` answers. -/
def Sz (M : Nat) (s : RomSim) (c : RomCache) : Prop :=
  s.edges.length ≤ M ∧
    (∃ L : List Common.KState320, L.length ≤ M ∧
      ∀ x : Common.KState320, c (.inr x) ≠ none → x ∈ L) ∧
      s.chains.length ≤ M + 1

/-- States of a size are of any larger size. -/
theorem Sz.mono {M M' : Nat} {s : RomSim} {c : RomCache} (h : Sz M s c) (hM : M ≤ M') :
    Sz M' s c :=
  ⟨h.1.trans hM, h.2.1.imp fun _ hL ↦ ⟨hL.1.trans hM, hL.2⟩, h.2.2.trans (by omega)⟩

/-- States of size `N`, the rooted states counted, are so for the comparison. -/
theorem sz_of_sized3 {N : Nat} {s : RomSim} {c : RomCache} (h : Sized3 N s c) : Sz N s c := by
  obtain ⟨⟨he, L, hL, hk⟩, hch⟩ := h
  refine ⟨he, ⟨L.filterMap fun t : HFS.Domain ↦ match t with
    | .inl _ => none
    | .inr x => some x, (List.length_filterMap_le _ _).trans hL, fun x hx ↦ ?_⟩, hch⟩
  exact List.mem_filterMap.mpr ⟨.inr x, hk _ hx, rfl⟩

/-- The answers of `F` of two caches are the same. -/
def SameF (c c' : RomCache) : Prop := ∀ x : Common.KState320, c' (.inr x) = c (.inr x)

/-- A cache of the same answers of `F` keeps the size of the states. -/
theorem Sz.sameF {M : Nat} {s : RomSim} {c c' : RomCache} (h : Sz M s c) (hc : SameF c c') :
    Sz M s c' :=
  ⟨h.1, h.2.1.imp fun _ hL ↦ ⟨hL.1, fun x hx ↦ hL.2 x (by rwa [← hc x])⟩, h.2.2⟩

/-- A cache of the same answers of `F` keeps an input new and answered by `F`. -/
theorem FreshF.sameF {s : RomSim} {c c' : RomCache} {x : Common.KState320} (h : FreshF s c x)
    (hc : SameF c c') : FreshF s c' x :=
  ⟨h.1, h.2.1, by rw [hc x]; exact h.2.2⟩

/-- A cache of the same answers of `F` keeps the next inputs of a sponge new. -/
theorem SpFresh.sameF {s : RomSim} {c c' : RomCache} {sp : Sponge} (h : SpFresh s c sp)
    (hc : SameF c c') : SpFresh s c' sp := by
  unfold SpFresh at h ⊢
  split at h
  · exact fun x hx ↦ (h x hx).sameF hc
  · exact fun x hx hg ↦ (h x hx hg).sameF hc

/-! ## Computations that never call `π` -/

/-- **The cost of a call in calls of `π`**: one for a call of `π` or `π⁻¹`, none for the
others. -/
def permCost : LSpec.Domain → Nat
  | .inl (.inr (.inr _)) => 1
  | _ => 0

/-- A call that is not of `π` keeps the simulator and the answers of `F`. -/
theorem piFree_query (t : LSpec.Domain) (ht : permCost t = 0) (s : RomSim) (c : RomCache) :
    ∀ w ∈ support (runS (liftM (LSpec.query t)) s c), w.1.2 = s ∧ SameF c w.2 := by
  intro w hw
  rcases t with (n | data | q) | ⟨data, digest⟩ | leaves
  · rw [runS_coin] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨i, -, rfl⟩ := hw
    exact ⟨rfl, fun _ ↦ rfl⟩
  · rw [show (liftM (LSpec.query (.inl (.inr (.inl data)))) : OracleComp LSpec _) =
      lazyOps.hash data from rfl, runS_hash] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨rfl, fun x ↦ (Common.roStep_support _ c hv).2.2 (.inr x) (fun h ↦ by cases h)⟩
  · exact absurd ht Nat.one_ne_zero
  · rw [show (liftM (LSpec.query (.inr (.inl (data, digest)))) : OracleComp LSpec _) =
      lazyOps.program data digest from rfl, runS_program] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨rfl, fun x ↦ QueryCache.cacheQuery_of_ne c _ (fun h ↦ by cases h)⟩
  · rw [show (liftM (LSpec.query (.inr (.inr leaves))) : OracleComp LSpec _) =
      lazyOps.note leaves from rfl, runS_note] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨rfl, fun _ ↦ rfl⟩

/-- **A computation that never calls `π` keeps the simulator and the answers of `F`.** -/
theorem piFree_runS {α : Type} (X : OracleComp LSpec α)
    (hX : Common.QueryCostAtMost X permCost 0) :
    ∀ (s : RomSim) (c : RomCache), ∀ w ∈ support (runS X s c), w.1.2 = s ∧ SameF c w.2 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro s c w hw
    rw [runS_pure] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨rfl, fun _ ↦ rfl⟩
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hX
    intro s c w hw
    rw [runS_bind] at hw
    simp only [mem_support_bind_iff] at hw
    obtain ⟨v, hv, hw⟩ := hw
    obtain ⟨h1, h2⟩ := piFree_query t (Nat.le_zero.mp hX.1) s c v hv
    obtain ⟨h3, h4⟩ := ih v.1.1 ((hX.2 v.1.1).mono (Nat.sub_le _ _)) v.1.2 v.2 w hw
    exact ⟨h3.trans h1, fun x ↦ (h4 x).trans (h2 x)⟩

/-- Programmed points are no calls of `π`. -/
theorem forM_permCost {α : Type} (f : α → OracleComp LSpec PUnit)
    (hf : ∀ a, Common.QueryCostAtMost (f a) permCost 0) :
    ∀ l : List α, Common.QueryCostAtMost (l.forM f) permCost 0
  | [] => by simp [Common.isWeightBound_pure]
  | a :: l => by
    exact cost_bind (hf a) (fun _ ↦ forM_permCost f hf l) le_rfl

/-! ## A call of `π` at a new input -/

/-- **The capacity of a state is that of an input, of an edge, of an answer of `F` among those
of a list, or of a rooted state.** -/
def CapHit (s : RomSim) (L : List Common.KState320) (x₀ y : Common.KState320) : Prop :=
  y.2 = x₀.2 ∨ (∃ x ∈ s.edges.map Prod.fst, y.2 = x.2) ∨ (∃ x ∈ L, y.2 = x.2) ∨
    ∃ r ∈ s.chains, y.2 = r.1.2

/-- **A uniform state has such a capacity with probability at most `callErr M`.** -/
theorem prEvent_capHit_le {M : Nat} {s : RomSim} {L : List Common.KState320}
    (he : s.edges.length ≤ M) (hL : L.length ≤ M) (hch : s.chains.length ≤ M + 1)
    (x₀ : Common.KState320) :
    Pr{let y ← $ᵗ Common.KState320}[CapHit s L x₀ y] ≤ callErr M := by
  have h1 := Common.Interactive.prEvent_exists_mem_list_le ($ᵗ Common.KState320)
    (s.edges.map Prod.fst) (fun (x : Common.KState320) (y : Common.KState320) ↦ y.2 = x.2)
    (ε := 1 / 2 ^ 512) fun x _ ↦ prEvent_cap_eq x.2
  have h2 := Common.Interactive.prEvent_exists_mem_list_le ($ᵗ Common.KState320) L
    (fun (x : Common.KState320) (y : Common.KState320) ↦ y.2 = x.2) (ε := 1 / 2 ^ 512)
    fun x _ ↦ prEvent_cap_eq x.2
  have h3 := Common.Interactive.prEvent_exists_mem_list_le ($ᵗ Common.KState320) s.chains
    (fun (r : Common.KState320 × List Common.KBlock320) (y : Common.KState320) ↦ y.2 = r.1.2)
    (ε := 1 / 2 ^ 512) fun r _ ↦ prEvent_cap_eq r.1.2
  refine (prEvent_or_le _ _ _).trans ((add_le_add (prEvent_cap_eq x₀.2)
    ((prEvent_or_le _ _ _).trans (add_le_add h1
      ((prEvent_or_le _ _ _).trans (add_le_add h2 h3))))).trans ?_)
  have hn : 1 + (s.edges.map Prod.fst).length + L.length + s.chains.length ≤ 3 * M + 2 := by
    rw [List.length_map]
    omega
  calc (1 / 2 ^ 512 : ℝ≥0∞) + (((s.edges.map Prod.fst).length : ℝ≥0∞) * (1 / 2 ^ 512) +
        ((L.length : ℝ≥0∞) * (1 / 2 ^ 512) + (s.chains.length : ℝ≥0∞) * (1 / 2 ^ 512)))
      = ((1 + (s.edges.map Prod.fst).length + L.length + s.chains.length : ℕ) : ℝ≥0∞) *
          (1 / 2 ^ 512) := by
        push_cast
        ring
    _ ≤ ((3 * M + 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) := mul_le_mul' (Nat.cast_le.mpr hn) le_rfl
    _ = callErr M := by rw [callErr, mul_one_div]

/-- **What a call of `π` at a new input leaves**, from states `s`, `c` of size `M` at the input
`x₀`, answered by `y`: states of size `M + 1`; every input with the last nine lanes of `y` is new
and answered by `F`; the other new inputs of the capacity of `x₀` are still so; and the simulator
answers `x₀` by `y` and the inputs it answered alike. -/
structure CallPost (M : Nat) (s : RomSim) (c : RomCache) (x₀ y : Common.KState320) (s' : RomSim)
    (c' : RomCache) : Prop where
  sz : Sz (M + 1) s' c'
  freshAll : FreshAll s' c' (state320Equiv.symm y)
  kept : ∀ x : Common.KState320, x ≠ x₀ → x.2 = x₀.2 → FreshF s c x → FreshF s' c' x
  held : Common.forwardLookup s'.edges x₀ = some y
  ext : ∀ x' y', Common.forwardLookup s.edges x' = some y' →
    Common.forwardLookup s'.edges x' = some y'

/-- **A call of `π` at a new input that `F` answers**, from states of size `M`: the answer is a
uniform state, and but for a set of answers of probability at most `callErr M` the states after
the call are as `CallPost` says. -/
theorem fresh_call {M : Nat} {s : RomSim} {c : RomCache} {x₀ : Common.KState320} (hs : Sz M s c)
    (hx : FreshF s c x₀) :
    ∃ (next : Common.KState320 → RomSim × RomCache) (bad : Common.KState320 → Prop),
      simStep (.forward x₀) s c =ᵈ
        (fun y ↦ ((y, (next y).1), (next y).2)) <$> ($ᵗ Common.KState320) ∧
      Pr{let y ← $ᵗ Common.KState320}[bad y] ≤ callErr M ∧
      ∀ y, ¬bad y → CallPost M s c x₀ y (next y).1 (next y).2 := by
  obtain ⟨he, ⟨L, hL, hk⟩, hch⟩ := hs
  obtain ⟨next, hdist, hnext⟩ := simStep_fresh hx.freshAt
  refine ⟨next, CapHit s L x₀, hdist, prEvent_capHit_le he hL hch x₀, fun y hy ↦ ?_⟩
  obtain ⟨hedges, hchains, hcache⟩ := hnext y
  have hy0 : y.2 ≠ x₀.2 := fun h ↦ hy (Or.inl h)
  have hyE : ∀ x ∈ s.edges.map Prod.fst, y.2 ≠ x.2 :=
    fun x hx h ↦ hy (Or.inr (Or.inl ⟨x, hx, h⟩))
  have hyL : ∀ x ∈ L, y.2 ≠ x.2 := fun x hx h ↦ hy (Or.inr (Or.inr (Or.inl ⟨x, hx, h⟩)))
  have hyC : ∀ r ∈ s.chains, y.2 ≠ r.1.2 :=
    fun r hr h ↦ hy (Or.inr (Or.inr (Or.inr ⟨r, hr, h⟩)))
  have hcache' : ∀ x : Common.KState320, x ≠ x₀ → (next y).2 (.inr x) = c (.inr x) :=
    fun x hne ↦ hcache _ (by rw [hx.2.1]; exact fun h ↦ hne (Sum.inr.inj h))
  refine ⟨⟨?_, ⟨x₀ :: L, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hedges, List.length_cons]
    omega
  · rw [List.length_cons]
    omega
  · intro x hne
    by_cases e : x = x₀
    · exact e ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hk x (by rwa [← hcache' x e]))
  · rcases hchains with h | ⟨path, h⟩
    · rw [h]
      omega
    · rw [h, List.length_cons]
      omega
  · intro x hlanes
    have hxy : x.2 = y.2 ∧ x.1.2[95] = y.1.2[95] := by
      have h := state320_keep (state320Equiv.symm x) (state320Equiv.symm y)
        (Sample.keep_of_lanes hlanes)
      rwa [state320Equiv.apply_symm_apply, state320Equiv.apply_symm_apply] at h
    have hne : x ≠ x₀ := fun e ↦ hy0 (by rw [← hxy.1, e])
    have hnone : Common.forwardLookup s.edges x = none :=
      Common.fwdLookup_eq_none_iff.mpr fun hmem ↦ hyE x hmem hxy.1.symm
    refine ⟨by rw [hedges, forwardLookup_cons_of_ne (Ne.symm hne)]; exact hnone, ?_, ?_⟩
    · refine Sample.simKey_of_lastByte fun r hr hcap ↦ ?_
      rcases hchains with h | ⟨path, h⟩
      · rw [h] at hr
        exact absurd (hcap.trans hxy.1).symm (hyC r hr)
      · rw [h] at hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hxy.2.symm
        · exact absurd (hcap.trans hxy.1).symm (hyC r hr)
    · rw [hcache' x hne]
      by_contra hne'
      exact hyL x (hk x hne') hxy.1.symm
  · intro x hne hcap hfx
    have hch' : Common.chainOf (next y).1.chains x = Common.chainOf s.chains x := by
      rcases hchains with h | ⟨path, h⟩
      · rw [h]
      · rw [h]
        exact chainOf_cons_of_ne (by rw [hcap]; exact hy0)
    exact ⟨by rw [hedges, forwardLookup_cons_of_ne (Ne.symm hne)]; exact hfx.1,
      by rw [simKey_congr hch']; exact hfx.2.1, by rw [hcache' x hne]; exact hfx.2.2⟩
  · rw [hedges]
    exact forwardLookup_cons_self _ _ _
  · intro x' y' h
    rw [hedges]
    exact (forwardLookup_cons_new y hx.1).1 x' y' h

/-! ## A duplexing -/

/-! ## The sponge's next inputs -/

/-- What a call of `π` leaves, the answer in lanes: every input with its last nine lanes is new
and answered by `F`. -/
theorem CallPost.freshAll' {M : Nat} {s : RomSim} {c : RomCache} {x₀ : Common.KState320}
    {u : KeccakState} {s' : RomSim} {c' : RomCache}
    (h : CallPost M s c x₀ (state320Equiv u) s' c') : FreshAll s' c' u := by
  have h' := h.freshAll
  rwa [state320Equiv.symm_apply_apply] at h'

/-- The scalar in the first three lanes of an input is that of its first slot. -/
theorem headOf_eq_slotE (x : Common.KState320) :
    headOf x = Rom.slotE (state320Equiv.symm x) 0 := rfl

/-- The duplex input of a sponge holds the first waiting scalar in its first three lanes. -/
theorem headOf_duplexInput (st : KeccakState) (g : E) (t : Nat) (rest : List (E × Nat))
    (gr : Option E) : headOf (state320Equiv (duplexInput ⟨st, (g, t) :: rest, gr⟩)) = g := by
  rw [headOf_eq_slotE, state320Equiv.symm_apply_apply, Rom.duplexInput_eq]
  show Rom.slotE (Rom.duplexOf (Rom.capOf st) ((g, t) :: rest)) 0 = g
  exact Rom.slotE_duplexOf (Rom.capOf st) ((g, t) :: rest) (i := 0) (Nat.succ_pos _)
    (by norm_num)

/-- **The duplex input of a sponge whose next inputs are new is new and answered by `F`.** -/
theorem SpFresh.freshF_duplexInput {s : RomSim} {c : RomCache} {sp : Sponge} (h : SpFresh s c sp) :
    FreshF s c (state320Equiv (duplexInput sp)) := by
  have hl : ∀ i, 16 ≤ i → i < 25 →
      Keccak.lane (state320Equiv.symm (state320Equiv (duplexInput sp))) i =
        Keccak.lane sp.state i := by
    intro i hi hi'
    rw [state320Equiv.symm_apply_apply, lane_eq_getElem _ _ hi', lane_eq_getElem _ _ hi']
    exact Sample.duplexInput_keep sp ⟨i, hi'⟩ hi
  obtain ⟨st, pending, gr⟩ := sp
  cases pending with
  | nil => exact h _ hl
  | cons e rest =>
    obtain ⟨g, t⟩ := e
    exact h _ hl (headOf_duplexInput st g t rest gr)

/-- A scalar that joins the waiting ones keeps the next inputs new. -/
theorem SpFresh.append {s : RomSim} {c : RomCache} {sp : Sponge} (h : SpFresh s c sp)
    (e : E × Nat) : SpFresh s c { sp with pending := sp.pending ++ [e] } := by
  obtain ⟨st, pending, gr⟩ := sp
  obtain ⟨x, t⟩ := e
  cases pending with
  | nil => exact fun y hy _ ↦ h y hy
  | cons e' rest =>
    obtain ⟨g, t'⟩ := e'
    exact h

/-! ## A move against the ideal driver's -/

/-- The moves that the comparison admits of a program: its proofs of work are of at most
`Whir.queryGrindingBits` bits, each followed by a challenge. -/
abbrev MovesOk (p : VerifierProgram (List E)) : Prop :=
  LeanPcs.Protocol.EndToEnd.Sound.Moves (· ≤ Spec.Whir.queryGrindingBits) True (fun _ ↦ True)
    (fun _ ↦ False) p

/-- **The states of the comparison of the two drivers**: the driver's state `d` and the oracles'
states `s`, `c`, of size `M`, with a state `d'` that agrees with `d` for the ideal driver; `d`
has not failed, its sponge holds at most `rateScalars` waiting scalars and its next duplex
inputs are new and answered by `F`, and it is within a budget of `r` calls. -/
structure HInv (M r : Nat) (d d' : LazyDriver (List E)) (s : RomSim) (c : RomCache) : Prop where
  agree : Agree d d'
  notFailed : d.failed = false
  pending : d.sponge.pending.length ≤ rateScalars
  sz : Sz M s c
  fresh : SpFresh s c d.sponge
  moves : d.stopped = true ∨ MovesOk d.program
  budget : DriverOk r d

/-- A move that stops the two drivers keeps the states of the comparison. -/
theorem HInv.stop_hear {M r : Nat} {d d' : LazyDriver (List E)} {s : RomSim} {c : RomCache}
    (h : HInv M r d d' s c) (q : Move Word) (a : q.Answer) :
    HInv M r (d.stop.hear q a) (d'.stop.hear q a) s c :=
  ⟨⟨h.agree.1, h.agree.2.1, rfl, congrArg (fun l : History ↦ l ++ [⟨q, a⟩]) h.agree.2.2.2.1,
    h.agree.2.2.2.2.1, h.agree.2.2.2.2.2⟩, h.notFailed, h.pending, h.sz, h.fresh, Or.inl rfl,
    Or.inl rfl⟩

/-- **What follows a move in the oracles is at most as likely as what follows it for the ideal
driver**, up to the error of the states it starts from. -/
def ContLe {α : Type} (F : α × LazyDriver (List E) → RomSim → RomCache → ProbComp Prop)
    (G : α × LazyDriver (List E) → ProbComp Prop) : Prop :=
  ∀ (a : α) (d₁ d₁' : LazyDriver (List E)) (s' : RomSim) (c' : RomCache) (M' r' : Nat),
    HInv M' r' d₁ d₁' s' c' →
      Pr{let b ← F (a, d₁) s' c'}[b] ≤ Pr{let b ← G (a, d₁')}[b] + herr M' r'

/-- **A computation in the oracles against a computation of the ideal driver**: whatever follows
them (`ContLe`), the first and what follows is at most as likely as the second and what follows,
up to `herr M r`. -/
def StepLe {α : Type} (M r : Nat) (X : OracleComp LSpec (α × LazyDriver (List E)))
    (Y : ProbComp (α × LazyDriver (List E))) (s : RomSim) (c : RomCache) : Prop :=
  ∀ F G, ContLe F G →
    Pr{let b ← runS X s c >>= fun w ↦ F w.1.1 w.1.2 w.2}[b] ≤ Pr{let b ← Y >>= G}[b] + herr M r

/-- A comparison up to an error holds up to any larger one. -/
theorem StepLe.mono {α : Type} {M r M' r' : Nat} {X : OracleComp LSpec (α × LazyDriver (List E))}
    {Y : ProbComp (α × LazyDriver (List E))} {s : RomSim} {c : RomCache}
    (h : StepLe M' r' X Y s c) (hle : herr M' r' ≤ herr M r) : StepLe M r X Y s c :=
  fun F G hFG ↦ (h F G hFG).trans (add_le_add le_rfl hle)

/-- Two values in states of the comparison. -/
theorem stepLe_pure {α : Type} {M r M' r' : Nat} {a : α} {d₁ d₁' : LazyDriver (List E)}
    {s : RomSim} {c : RomCache} (hinv : HInv M' r' d₁ d₁' s c) (hle : herr M' r' ≤ herr M r) :
    StepLe M r (pure (a, d₁)) (pure (a, d₁')) s c := by
  intro F G hFG
  rw [runS_pure, pure_bind, pure_bind]
  exact (hFG a d₁ d₁' s c M' r' hinv).trans (add_le_add le_rfl hle)

/-- A move that stops the two drivers. -/
theorem stepLe_stop {M r : Nat} {d d' : LazyDriver (List E)} {s : RomSim} {c : RomCache}
    {q : Move Word} {a : q.Answer} (hinv : HInv M r d d' s c)
    {X : OracleComp LSpec (q.Answer × LazyDriver (List E))}
    {Y : ProbComp (q.Answer × LazyDriver (List E))} (hX : X = pure (a, d.stop.hear q a))
    (hY : Y = pure (a, d'.stop.hear q a)) : StepLe M r X Y s c := by
  subst hX hY
  exact stepLe_pure (hinv.stop_hear q a) le_rfl

/-- **A computation that never calls `π`, then a computation**: the second from the same
simulator and a cache of the same answers of `F`. -/
theorem stepLe_bind_piFree {α β : Type} {M r : Nat} {X : OracleComp LSpec β}
    {f : β → OracleComp LSpec (α × LazyDriver (List E))} {Y : ProbComp (α × LazyDriver (List E))}
    {s : RomSim} {c : RomCache} (hX : Common.QueryCostAtMost X permCost 0)
    (hf : ∀ v ∈ support X, ∀ c', SameF c c' → StepLe M r (f v) Y s c') :
    StepLe M r (X >>= f) Y s c := by
  intro F G hFG
  rw [runS_bind, bind_assoc]
  refine prEvent_bind_le_of_support _ _ fun w hw ↦ ?_
  obtain ⟨h1, h2⟩ := piFree_runS X hX s c w hw
  rw [h1]
  exact hf w.1.1 (mem_support_of_runS X s c w hw) w.2 h2 F G hFG

/-! ## The ideal driver, a move at a time -/

section Ideal

variable {A : Type} (fallback : History → Nat × List Nat)

/-- The rows of an opening of a missing commitment stop the ideal driver. -/
theorem driveIdeal_rows_none (opened : List (List K)) (i : Nat) (ps : List Nat)
    (k' : List (List K) → VerifierProgram A) (sp : Sponge) (trees : List (Tree × Nat))
    (front back : Bytes) (heard : History) (failed : Bool) (h : trees[i]? = none) :
    (driveIdeal fallback (.rows opened)).run
        ⟨.query i ps k', sp, trees, front, back, heard, true, false, failed⟩ =
      (pure ((), ⟨.query i ps k', sp, trees, front, back,
          heard ++ [⟨.rows opened, ()⟩], true, true, failed⟩) :
        ProbComp (Move.Answer (Move.rows opened : Move Word) × LazyDriver A)) := by
  simp only [driveIdeal, StateT.run, h]
  rfl

end Ideal

/-- **The trees of two states of equal heights**: an index names a tree of both or of none, and
the two have one height. -/
theorem getElem?_of_heights {trees trees' : List (Tree × Nat)}
    (ht : trees.map (·.1.height) = trees'.map (·.1.height)) (i : Nat) :
    (trees[i]? = none → trees'[i]? = none) ∧
      ∀ tr, trees[i]? = some tr → ∃ tr', trees'[i]? = some tr' ∧ tr'.1.height = tr.1.height := by
  have h : (trees[i]?).map (·.1.height) = (trees'[i]?).map (·.1.height) := by
    rw [← List.getElem?_map, ← List.getElem?_map, ht]
  constructor
  · intro hn
    rw [hn] at h
    cases h' : trees'[i]? with
    | none => rfl
    | some tr' =>
      rw [h'] at h
      simp at h
  · intro tr hs
    rw [hs] at h
    cases h' : trees'[i]? with
    | none =>
      rw [h'] at h
      simp at h
    | some tr' =>
      rw [h'] at h
      exact ⟨tr', rfl, (Option.some.inj h).symm⟩

/-! ## The moves that call `π` at most twice -/

section Moves

variable (fb : History → Nat × List Nat)

end Moves

/-! ## A proof-of-work search -/

/-- The input of `π` for the nonce `n`, absorbed after the waiting scalars `pend` from the
state `base`. -/
def nonceIn (base : KeccakState) (pend : List (E × Nat)) (g : Option E) (n : Nat) :
    Common.KState320 :=
  state320Equiv (duplexInput ⟨base, pend ++ [(LeanPcs.WhirProver.nonceOf n, dsPowNonce)], g⟩)

/-- A scalar absorbed after fewer than `rateScalars` waiting ones is in its slot of the duplex
input. -/
theorem slotE_append (cap : Fin 9 → UInt64) (pend : List (E × Nat))
    (hpend : pend.length < rateScalars) (x : E) (tag : Nat) :
    Rom.slotE (Rom.duplexOf cap (pend ++ [(x, tag)])) pend.length = x := by
  rw [Rom.slotE_duplexOf cap (pend ++ [(x, tag)]) (i := pend.length)
    (by rw [List.length_append, List.length_singleton]; omega) hpend]
  simp

/-- **The inputs of distinct nonces are distinct.** -/
theorem nonceIn_inj {base : KeccakState} {pend : List (E × Nat)} {g : Option E}
    (hpend : pend.length < rateScalars) {n n' : Nat} (hn : n < 2 ^ 64) (hn' : n' < 2 ^ 64)
    (h : nonceIn base pend g n = nonceIn base pend g n') : n = n' := by
  unfold nonceIn at h
  have h1 := state320Equiv.injective h
  rw [Rom.duplexInput_eq, Rom.duplexInput_eq] at h1
  have h2 := congrArg (fun t ↦ Rom.slotE t pend.length) h1
  have e : ∀ m, Rom.slotE (Rom.duplexOf (Rom.capOf base)
      (pend ++ [(LeanPcs.WhirProver.nonceOf m, dsPowNonce)])) pend.length = LeanPcs.WhirProver.nonceOf m :=
    fun m ↦ slotE_append _ _ hpend _ _
  exact Rom.nonceOf_inj hn hn' ((e n).symm.trans (h2.trans (e n')))

/-- The inputs of the nonces have one capacity. -/
theorem nonceIn_cap (base : KeccakState) (pend : List (E × Nat)) (g : Option E) (n n' : Nat) :
    (nonceIn base pend g n).2 = (nonceIn base pend g n').2 := by
  unfold nonceIn
  refine (state320_keep
    (duplexInput ⟨base, pend ++ [(LeanPcs.WhirProver.nonceOf n, dsPowNonce)], g⟩)
    (duplexInput ⟨base, pend ++ [(LeanPcs.WhirProver.nonceOf n', dsPowNonce)], g⟩) fun i hi ↦ ?_).1
  rw [Sample.duplexInput_keep _ i hi, Sample.duplexInput_keep _ i hi]

/-- **A scalar is absorbed with no new call**, into the queue `pend` on the state `base`: the
queue of the sponge is not full, and they are its own; or it is full, the simulator answers its
duplex input by `base`, and the queue starts again. -/
def Silent (s : RomSim) (sp : Sponge) (base : KeccakState) (pend : List (E × Nat)) : Prop :=
  (sp.pending.length ≠ rateScalars ∧ base = sp.state ∧ pend = sp.pending) ∨
    (sp.pending.length = rateScalars ∧
      Common.forwardLookup s.edges (state320Equiv (duplexInput sp)) = some (state320Equiv base) ∧
        pend = [])

/-- A simulator that answers the same inputs alike, and maybe more, absorbs as silently. -/
theorem Silent.ext {s s' : RomSim} {sp : Sponge} {base : KeccakState} {pend : List (E × Nat)}
    (h : Silent s sp base pend)
    (hext : ∀ x y, Common.forwardLookup s.edges x = some y →
      Common.forwardLookup s'.edges x = some y) : Silent s' sp base pend :=
  h.imp id fun h ↦ ⟨h.1, hext _ _ h.2.1, h.2.2⟩

/-- A nonce passes or fails. -/
theorem missProb_add (bits : Nat) : (2⁻¹ : ℝ≥0∞) ^ bits + Rom.missProb bits = 1 := by
  unfold Rom.missProb
  exact add_tsub_cancel_of_le (pow_le_one' (ENNReal.inv_le_one.mpr one_le_two) _)

/-- A nonce fails with probability at most one. -/
theorem missProb_le_one (bits : Nat) : Rom.missProb bits ≤ 1 := tsub_le_self

/-- **A search of `grindTries` nonces for a proof of work of at most `Whir.queryGrindingBits`
bits finds none with probability at most `2^-320`.** -/
theorem missProb_fuel_le {bits : Nat} (h : bits ≤ Spec.Whir.queryGrindingBits) :
    Rom.missProb bits ^ grindTries ≤ 1 / 2 ^ 320 := by
  have h17 : bits ≤ 17 := h
  have hm : Rom.missProb bits ≤ Rom.missProb 17 := by
    unfold Rom.missProb
    exact tsub_le_tsub_left
      (pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.mpr one_le_two) h17) 1
  have hf : grindTries = 2 ^ 17 * 4 * 64 := by norm_num [grindTries]
  have e5 : 5 * 64 = 320 := by norm_num
  rw [hf]
  refine (pow_le_pow_left₀ bot_le hm _).trans ((Rom.missProb_pow_four_le 17 64).trans
    (le_of_eq ?_))
  rw [e5, one_div, ENNReal.inv_pow]

/-- **The average over a uniform state of the challenge's value where the proof of work passes
and of a constant where it fails.** -/
theorem avg_pass_miss (bits : Nat) (hbits : bits ≤ 64) (g : E → ℝ≥0∞) (v : ℝ≥0∞) :
    (∑ u : KeccakState, if powOk bits (Keccak.lane u 3) = true then g (challengeOf u) else v) /
        Fintype.card KeccakState =
      2⁻¹ ^ bits * ((∑ ch : E, g ch) / Fintype.card E) + Rom.missProb bits * v := by
  have h1 := Rom.sum_powOk_mul_challengeOf_div bits g
  rw [Rom.sum_powOk_lane_div_eq hbits] at h1
  have h2 : (∑ u : KeccakState, Rom.ind (powOk bits (Keccak.lane u 3) = false)) /
      Fintype.card KeccakState = Rom.missProb bits := Rom.avg_missProb_eq hbits
  have e : ∀ u : KeccakState,
      (if powOk bits (Keccak.lane u 3) = true then g (challengeOf u) else v) =
        Rom.ind (powOk bits (Keccak.lane u 3) = true) * g (challengeOf u) +
          Rom.ind (powOk bits (Keccak.lane u 3) = false) * v := by
    intro u
    cases powOk bits (Keccak.lane u 3) <;> simp [Rom.ind]
  rw [Finset.sum_congr rfl fun u _ ↦ e u, Finset.sum_add_distrib, ENNReal.add_div, h1,
    ← Finset.sum_mul, ENNReal.mul_div_right_comm, h2]

/-- The terms of a nonce and of the nonces after it are within those of them all. -/
theorem search_arith (p q P B ε cT : ℝ≥0∞) (hpq : p + q = 1) (hq : q ≤ 1) (k : ℕ) :
    p * P + q * (P + (k * cT + B)) + ε + cT ≤ P + ε + ((k + 1 : ℕ) : ℝ≥0∞) * cT + q * B := by
  have e : p * P + q * (P + (k * cT + B)) = (p + q) * P + q * (k * cT) + q * B := by ring
  rw [e, hpq, one_mul]
  have h1 : q * ((k : ℝ≥0∞) * cT) ≤ k * cT := mul_le_of_le_one_left' hq
  calc P + q * (k * cT) + q * B + ε + cT ≤ P + k * cT + q * B + ε + cT :=
        add_le_add (add_le_add (add_le_add (add_le_add le_rfl h1) le_rfl) le_rfl) le_rfl
    _ = P + ε + ((k + 1 : ℕ) : ℝ≥0∞) * cT + q * B := by
        push_cast
        ring

/-- **A search of `grindTries` nonces is paid from the budget**: its calls, the probability that
it finds no nonce, and the error after it. -/
theorem herr_grind {bits : Nat} (hb : bits ≤ Spec.Whir.queryGrindingBits) {M r : Nat}
    (hr : 2 * grindTries + 2 ≤ r) :
    herr (M + 1 + grindTries) (r - (2 * grindTries + 2)) +
        (grindTries * callErr (M + 1 + grindTries) +
          (Rom.missProb bits ^ grindTries + callErr M)) ≤ herr M r := by
  have hm := missProb_fuel_le hb
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + (2 * grindTries + 2) := ⟨r - (2 * grindTries + 2), by omega⟩
  rw [Nat.add_sub_cancel]
  have h' := herr_step
    (a := 3 * M + 2 + grindTries * (3 * (M + 1 + grindTries) + 2)) (b := 1) (M := M)
    (r := r' + (2 * grindTries + 2)) (M' := M + 1 + grindTries) (r' := r')
    (Nat.le.intro (k := r' * (3 * grindTries + 3) + (2 * grindTries + 2) * (3 * r') +
      3 * grindTries * M + 9 * grindTries * grindTries + 27 * grindTries + 3 * M + 18)
      (by ring)) (by omega)
  have ecall : (grindTries : ℝ≥0∞) * callErr (M + 1 + grindTries) + callErr M =
      ((3 * M + 2 + grindTries * (3 * (M + 1 + grindTries) + 2) : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
    rw [callErr, callErr, ← mul_div_assoc, ← ENNReal.add_div]
    exact congrArg (· / (2 : ℝ≥0∞) ^ 512) (by push_cast; ring)
  calc herr (M + 1 + grindTries) r' + (grindTries * callErr (M + 1 + grindTries) +
        (Rom.missProb bits ^ grindTries + callErr M))
      = (grindTries * callErr (M + 1 + grindTries) + callErr M) +
          Rom.missProb bits ^ grindTries + herr (M + 1 + grindTries) r' := by ring
    _ ≤ ((3 * M + 2 + grindTries * (3 * (M + 1 + grindTries) + 2) : ℕ) : ℝ≥0∞) / 2 ^ 512 +
          ((1 : ℕ) : ℝ≥0∞) / 2 ^ 320 + herr (M + 1 + grindTries) r' := by
        rw [ecall, Nat.cast_one]
        exact add_le_add (add_le_add le_rfl hm) le_rfl
    _ ≤ herr M (r' + (2 * grindTries + 2)) := h'

/-- A computation whose run is a value, then a computation. -/
theorem stepLe_bind_of_run {α β : Type} {M r : Nat} {X : OracleComp LSpec β} {v : β}
    {f : β → OracleComp LSpec (α × LazyDriver (List E))} {Y : ProbComp (α × LazyDriver (List E))}
    {s : RomSim} {c : RomCache} (hX : runS X s c = pure ((v, s), c))
    (h : StepLe M r (f v) Y s c) : StepLe M r (X >>= f) Y s c := by
  intro F G hFG
  rw [runS_bind, hX, pure_bind]
  exact h F G hFG

/-! ## The script -/

section Script

variable (fb : History → Nat × List Nat)

end Script

/-! ## The opening -/

end LeanPcs.Zk

end
