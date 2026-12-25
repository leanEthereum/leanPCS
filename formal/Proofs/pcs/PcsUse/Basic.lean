module

public import Security.Frame
public import LeanPcs.Common.Probability
public import LeanPcs.Sound.Main
public import LeanPcs.Common.RandomPermutation
public import LeanPcs.Common.QueryCost
public import LeanPcs.Natural
public import Spec.Pi1.Transcript

/-!
# Recorded computations, probabilities and the verifier's calls

The tools the rest of `PcsUse` and the protocol proofs share, in the statement's model (`Security.Rpm.Comp`):

* `recorded` (`Security.Frame.recorded`) composes: recording from a log `l` is recording from the
  empty log with `l` in front (`run_interp_recordQuery`), a sequence's record is the two records
  (`recorded_bind`), recording a record records the same queries (`recorded_recorded`), and the
  record's value is the computation's (`fst_recorded`);
* `Security.Rpm.Pr` of a game's event is VCVio's, so it is monotone, subadditive and invariant under maps
  (`Pr_run_mono`, `Pr_run_or_le`, `Pr_run_exists_lt_le`, `Pr_run_map`);
* leanPCS's verifier on bytes over the model's `π` makes at most `verifierCallBound` calls
  (`verifyBytesWith_cost`).
-/

@[expose] public section

open Security

open OracleComp OracleSpec
open scoped ENNReal

namespace PcsUse

open LeanPcs Spec.Keccak Spec.Field Spec.LeanIsa LeanPcs.Protocol
open Security.Frame (recorded)

/-! ## Recorded computations -/

/-- A recorded query: asked, then appended with its answer. -/
theorem run_recordQuery (q : Rpm.Query) (l : Rpm.Log) :
    (Rpm.recordQuery q).run l = (fun a ↦ (a, l ++ [⟨q, a⟩])) <$> Rpm.Free.ask q := rfl

/-- **Recording from a log is recording from the empty log, the log in front.** -/
theorem run_interp_recordQuery {α : Type} :
    ∀ (c : Rpm.Comp α) (l : Rpm.Log),
      (c.interp Rpm.recordQuery).run l =
        (fun p ↦ (p.1, l ++ p.2)) <$> (c.interp Rpm.recordQuery).run []
  | .pure a, l => by
    simp only [Rpm.Free.interp_pure, StateT.run_pure, map_pure, List.append_nil]
  | .query q k, l => by
    have hinterp : (Rpm.Free.query q k).interp Rpm.recordQuery =
        Rpm.recordQuery q >>= fun r ↦ (k r).interp Rpm.recordQuery := rfl
    rw [hinterp, StateT.run_bind, StateT.run_bind, run_recordQuery, run_recordQuery, bind_map_left,
      bind_map_left, map_bind]
    refine bind_congr fun r ↦ ?_
    dsimp only
    have e₁ := run_interp_recordQuery (k r) (l ++ [⟨q, r⟩])
    have e₂ := run_interp_recordQuery (k r) ([] ++ [⟨q, r⟩])
    rw [e₁, e₂, Functor.map_map]
    simp only [List.nil_append, List.append_assoc]

/-- **The record of a sequence** is the record of the first computation, then that of the second,
their logs one after the other. -/
theorem recorded_bind {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) :
    recorded (c >>= f) =
      recorded c >>= fun p : α × Rpm.Log ↦
        (fun p' : β × Rpm.Log ↦ (p'.1, p.2 ++ p'.2)) <$> recorded (f p.1) := by
  simp only [recorded, Rpm.Free.bind_def, Rpm.Free.interp_bind, StateT.run_bind]
  exact bind_congr fun p : α × Rpm.Log ↦ run_interp_recordQuery (f p.1) p.2

/-- The record of a value. -/
theorem recorded_pure {α : Type} (a : α) : recorded (pure a : Rpm.Comp α) = pure (a, []) := rfl

/-- The record of a mapped computation. -/
theorem recorded_map {α β : Type} (f : α → β) (c : Rpm.Comp α) :
    recorded (f <$> c) = (fun p ↦ (f p.1, p.2)) <$> recorded c := by
  rw [map_eq_bind_pure_comp, recorded_bind, map_eq_bind_pure_comp]
  refine bind_congr fun p ↦ ?_
  simp only [Function.comp_apply, recorded_pure, map_pure, List.append_nil]

/-- A query's record. -/
theorem recorded_ask (q : Rpm.Query) :
    recorded (Rpm.Free.ask q) = (fun a ↦ (a, [⟨q, a⟩])) <$> Rpm.Free.ask q := by
  show ((Rpm.Free.query q Rpm.Free.pure).interp Rpm.recordQuery).run [] = _
  rw [show (Rpm.Free.query q Rpm.Free.pure).interp Rpm.recordQuery =
    Rpm.recordQuery q >>= fun r ↦ (Rpm.Free.pure r : Rpm.Comp _).interp Rpm.recordQuery from rfl,
    StateT.run_bind, run_recordQuery, bind_map_left]
  simp only [Rpm.Free.interp_pure, StateT.run_pure, List.nil_append]
  rw [map_eq_bind_pure_comp]
  rfl

/-- A query, then a continuation: recorded. -/
theorem recorded_ask_bind {α : Type} (q : Rpm.Query) (k : q.Answer → Rpm.Comp α) :
    recorded (Rpm.Free.ask q >>= k) =
      Rpm.Free.ask q >>= fun a ↦ (fun p ↦ (p.1, [⟨q, a⟩] ++ p.2)) <$> recorded (k a) := by
  rw [recorded_bind, recorded_ask, bind_map_left]

/-- **The record's value is the computation's.** -/
theorem fst_recorded {α : Type} : ∀ c : Rpm.Comp α, Prod.fst <$> recorded c = c
  | .pure _ => rfl
  | .query q k => by
    have h : Rpm.Free.query q k = Rpm.Free.ask q >>= k := rfl
    rw [h, recorded_ask_bind, map_bind]
    refine bind_congr fun a ↦ ?_
    rw [Functor.map_map]
    exact fst_recorded (k a)

/-- **Recording a record records the same queries.** -/
theorem recorded_recorded {α : Type} :
    ∀ c : Rpm.Comp α, recorded (recorded c) = (fun p ↦ (p, p.2)) <$> recorded c
  | .pure _ => rfl
  | .query q k => by
    have h : Rpm.Free.query q k = Rpm.Free.ask q >>= k := rfl
    rw [h, recorded_ask_bind, recorded_ask_bind, map_bind]
    refine bind_congr fun a ↦ ?_
    rw [recorded_map, recorded_recorded (k a), Functor.map_map, Functor.map_map, Functor.map_map]

/-! ## Probabilities of a game -/

section Pr

variable {α β : Type}

/-- A probability is nonnegative. -/
theorem Pr_run_nonneg (game : Rpm.Comp α) (p : α → Prop) : 0 ≤ Rpm.Pr (Rpm.run game) p :=
  Rpm.Pr_nonneg _ _

/-- Two probabilities of `Rat` compare as their VCVio readings. -/
theorem Pr_run_le_Pr_run_iff (game : Rpm.Comp α) (game' : Rpm.Comp β) (p : α → Prop)
    (q : β → Prop) :
    Rpm.Pr (Rpm.run game) p ≤ Rpm.Pr (Rpm.run game') q ↔
      Pr{let a ← Common.runWithRandomPermutation (Rpm.toOracleComp game)}[p a] ≤
        Pr{let b ← Common.runWithRandomPermutation (Rpm.toOracleComp game')}[q b] := by
  rw [← Rpm.Pr_run, ← Rpm.Pr_run, ENNReal.ofReal_le_ofReal_iff
    (Rat.cast_nonneg.mpr (Pr_run_nonneg _ _)), Rat.cast_le]

/-- **Monotone in the event.** -/
theorem Pr_run_mono (game : Rpm.Comp α) {p q : α → Prop} (h : ∀ a, p a → q a) :
    Rpm.Pr (Rpm.run game) p ≤ Rpm.Pr (Rpm.run game) q :=
  Rpm.Pr_mono _ h

/-- **A map of a game**: the event read through the map. -/
theorem Pr_run_map (f : α → β) (game : Rpm.Comp α) (p : β → Prop) :
    Rpm.Pr (Rpm.run (f <$> game)) p = Rpm.Pr (Rpm.run game) (fun a ↦ p (f a)) := by
  have h : Pr{let b ← Common.runWithRandomPermutation (Rpm.toOracleComp (f <$> game))}[p b] =
      Pr{let a ← Common.runWithRandomPermutation (Rpm.toOracleComp game)}[p (f a)] := by
    rw [Rpm.toOracleComp_map, Common.runWithRandomPermutation_map, prEvent_map]
  exact le_antisymm ((Pr_run_le_Pr_run_iff _ _ _ _).2 h.le) ((Pr_run_le_Pr_run_iff _ _ _ _).2 h.ge)

/-- **The union bound for two events.** -/
theorem Pr_run_or_le (game : Rpm.Comp α) (p q : α → Prop) :
    Rpm.Pr (Rpm.run game) (fun a ↦ p a ∨ q a) ≤
      Rpm.Pr (Rpm.run game) p + Rpm.Pr (Rpm.run game) q := by
  rw [Rpm.Pr_run_le_iff _ _ (add_nonneg (Pr_run_nonneg _ _) (Pr_run_nonneg _ _)),
    Rat.cast_add, ENNReal.ofReal_add (Rat.cast_nonneg.mpr (Pr_run_nonneg _ _))
      (Rat.cast_nonneg.mpr (Pr_run_nonneg _ _)), Rpm.Pr_run, Rpm.Pr_run]
  exact prEvent_or_le _ _ _

/-- The impossible event. -/
theorem Pr_run_false (game : Rpm.Comp α) : Rpm.Pr (Rpm.run game) (fun _ ↦ False) = 0 := by
  refine le_antisymm ((Rpm.Pr_run_le_iff _ _ le_rfl).2 ?_) (Pr_run_nonneg _ _)
  simp

/-- **The union bound over `i < k`.** -/
theorem Pr_run_exists_lt_le (game : Rpm.Comp α) (k : ℕ) (p : ℕ → α → Prop) :
    Rpm.Pr (Rpm.run game) (fun a ↦ ∃ i < k, p i a) ≤
      ∑ i ∈ Finset.range k, Rpm.Pr (Rpm.run game) (p i) := by
  induction k with
  | zero =>
    calc _ ≤ Rpm.Pr (Rpm.run game) (fun _ ↦ False) :=
          Pr_run_mono game fun _ ⟨i, hi, _⟩ ↦ absurd hi (Nat.not_lt_zero i)
      _ = 0 := Pr_run_false game
      _ = _ := by simp
  | succ k ih =>
    calc _ ≤ Rpm.Pr (Rpm.run game) (fun a ↦ (∃ i < k, p i a) ∨ p k a) :=
          Pr_run_mono game fun a ⟨i, hi, h⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
            (fun h' ↦ Or.inl ⟨i, h', h⟩) fun h' ↦ Or.inr (h' ▸ h)
      _ ≤ _ := Pr_run_or_le game _ _
      _ ≤ _ := by
        rw [Finset.sum_range_succ]
        exact add_le_add ih le_rfl

end Pr

/-- A leanPCS leaf's bytes: its words, little-endian (`Spec.LeanPcs.hashLeafWith` hashes them). -/
def leafBytes (word : Spec.Prover.Word) (x : ℕ) : Spec.Bytes := (word x).flatMap K.toBytes

/-! ## The calls of leanPCS's verifier -/

/-- A call of `π` costs one. -/
theorem queryPermutation_cost (x : KeccakState) :
    Common.QueryCostAtMost (Common.queryPermutation x) Common.permutationCallCost 1 :=
  Common.isWeightBound_query Common.permutationCallCost (.inr (.forward x))

/-- SHAKE256's absorbing of `n + 1` blocks makes `n + 1` calls. -/
theorem shakeAbsorbWith_cost : ∀ (n : ℕ) (s : KeccakState) (d : List UInt8),
    Common.QueryCostAtMost (Spec.LeanPcs.shakeAbsorbWith Common.queryPermutation n s d)
      Common.permutationCallCost (n + 1)
  | 0, _, _ => queryPermutation_cost _
  | n + 1, _, _ => LeanPcs.Sound.Calls.cost_bind (a := 1) (b := n + 1) (queryPermutation_cost _)
      (fun _ ↦ shakeAbsorbWith_cost n _ _) (by omega)

/-- Keccak-256's absorbing of `n + 1` blocks makes `n + 1` calls. -/
theorem absorbWith_cost : ∀ (n : ℕ) (s : KeccakState) (d : List UInt8),
    Common.QueryCostAtMost (absorbWith Common.queryPermutation n s d)
      Common.permutationCallCost (n + 1)
  | 0, _, _ => queryPermutation_cost _
  | n + 1, _, _ => LeanPcs.Sound.Calls.cost_bind (a := 1) (b := n + 1) (queryPermutation_cost _)
      (fun _ ↦ absorbWith_cost n _ _) (by omega)

/-- **The hashes' costs**: SHAKE256-320 and Keccak-256 over `π` make one call a block. -/
theorem hashCost :
    LeanPcs.Sound.Calls.HashCost Common.permutationCallCost
      (Spec.LeanPcs.shake256_320With Common.queryPermutation) Common.queryPermutation :=
  ⟨fun d ↦ LeanPcs.Sound.Calls.cost_bind (b := 0) (shakeAbsorbWith_cost _ _ d)
      (fun _ ↦ LeanPcs.Sound.Calls.cost_pure _ 0) le_rfl,
    queryPermutation_cost⟩

/-- Keccak-256 over `π` makes one call a block. -/
theorem keccak256With_cost (d : List UInt8) :
    Common.QueryCostAtMost (keccak256With Common.queryPermutation d)
      Common.permutationCallCost (LeanPcs.Sound.Calls.blocks d.length) :=
  LeanPcs.Sound.Calls.cost_bind (b := 0) (absorbWith_cost _ _ d) (fun _ ↦ LeanPcs.Sound.Calls.cost_pure _ 0)
    le_rfl

/-- **leanPCS's verifier on bytes makes at most `verifierCallBound` calls**, over the model's
`π`. -/
theorem verifyBytesWith_cost (logInvRate : ℕ) (bytes proof : List UInt8) :
    (Spec.LeanPcs.verifyBytesWith Rpm.queryPermutation logInvRate bytes proof).QueryCostAtMost
      Rpm.permutationCallCost LeanPcs.verifierCallBound := by
  unfold Spec.LeanPcs.verifyBytesWith
  split
  · exact trivial
  · rw [Rpm.queryCostAtMost_permutationCallCost_iff, LeanPcs.verifierReadsInVcv,
      LeanPcs.verifyWith_eq_withHash, LeanPcs.verifyWithHash]
    exact LeanPcs.Sound.Calls.cost_bind
      (LeanPcs.Sound.Calls.verifyFoldsWithHash_cost hashCost keccak256With_cost _ _ _ _)
      (fun _ ↦ LeanPcs.Sound.Calls.cost_pure _ 0) le_rfl

/-- A frame whose PIOP contract answers nothing is refused. -/
theorem frameAccepts_none (pso : List Spec.Bytes → Rpm.Comp Spec.Bytes) (data : Spec.Bytes)
    (openings : List (Spec.Bytes × Spec.Bytes)) :
    Security.Frame.frameAccepts (fun _ ↦ pure none) pso data openings = pure false := by
  unfold Security.Frame.frameAccepts
  split
  · rfl
  · rfl

/-- A monad morphism `φ` commutes with Keccak-256 on bytes: computed over `π` and mapped by `φ`, it is Keccak-256
over `φ ∘ π`. -/
theorem keccak256With_natural {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
    (π : Spec.Keccak.KeccakState → m Spec.Keccak.KeccakState) (d : Spec.Bytes) :
    φ (Spec.keccak256With π d) = Spec.keccak256With (fun x ↦ φ (π x)) d := by
  simp only [Spec.keccak256With, LeanPcs.Common.OverPermutation.map_natural φ hpure hbind,
    LeanPcs.Common.keccak256With_natural φ hpure hbind]

/-- A state's rate has 136 bytes. -/
theorem length_rateBytes (s : Spec.Keccak.KeccakState) : (Spec.rateBytes s).length = 136 := by
  unfold Spec.rateBytes
  rw [List.length_flatMap]
  simp only [LeanPcs.Protocol.KeccakHash.wordBytes_length, List.map_const', List.length_range, List.sum_replicate,
    smul_eq_mul]

/-- The chain's state at Keccak-f[1600] has `Spec.Pi1.stateBytes` bytes. -/
theorem length_chainState (d : Spec.Bytes) :
    (Id.run (Spec.Pi1.chainStateWith Spec.keccakPerm d)).length = Spec.Pi1.stateBytes := by
  show (List.take _ (Spec.rateBytes _)).length = _
  rw [List.length_take, length_rateBytes]
  rfl

/-- A monad morphism `φ` commutes with the chain's hash (`Spec.Pi1.chainRateWith`, SHAKE256's rate). -/
theorem chainRateWith_natural {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
    (π : Spec.Keccak.KeccakState → m Spec.Keccak.KeccakState) (d : Spec.Bytes) :
    φ (Spec.Pi1.chainRateWith π d) = Spec.Pi1.chainRateWith (fun x ↦ φ (π x)) d := by
  simp only [Spec.Pi1.chainRateWith, Spec.LeanPcs.shakeStateWith, LeanPcs.Common.OverPermutation.map_natural φ hpure hbind,
    LeanPcs.Natural.shakeAbsorbWith_natural φ hbind]

/-- A monad morphism `φ` commutes with the chain's state (`Spec.Pi1.chainStateWith`). -/
theorem chainStateWith_natural {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
    (π : Spec.Keccak.KeccakState → m Spec.Keccak.KeccakState) (d : Spec.Bytes) :
    φ (Spec.Pi1.chainStateWith π d) = Spec.Pi1.chainStateWith (fun x ↦ φ (π x)) d := by
  simp only [Spec.Pi1.chainStateWith, LeanPcs.Common.OverPermutation.map_natural φ hpure hbind,
    chainRateWith_natural φ hpure hbind]

end PcsUse

end
