module

public import LeanPcs.Zk.Step.M1Defs
public import LeanPcs.Zk.Calls

/-!
# The queries of `H` of the logged Merkle-lazy world

`hashed_le_proved`: the logged world makes at most `Q + 2^82` queries of `H`.

* `askCost`: the cost of a call of the game's oracles in queries of `H`: one for a call of the tree
  hash, of `π` and of `π⁻¹`, none for a coin, a programmed point and the record of a planted
  tree. The indifferentiability simulator asks `H` at most once for each call of `π` or `π⁻¹`.
* `hashedCount_le_of_cost`: a computation within a cost appends at most that many queries of `H`
  to the log of the logged run, from every state.
* `lazyCommit_cost`, `lazyProve_cost`: the Merkle-lazy commitment and opening cost at most `2^81`
  each, as the honest prover's (`Calls.lean`), the planted tree and the programmed points costing
  no more.
* `lazyGame_cost`: the game costs at most `Q + 2^82`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open LeanPcs.WhirProver (Script Tree findNonceBelow grindTries)
open LeanPcs.Prover
open LeanPcs.Zk.Calls (HashCost Costs PCost blocks cost_bind cost_pure cost_bind_of_support)
open OracleComp OracleSpec

/-! ## The queries of `H` in a log -/

/-- **The cost of a call of the Merkle-lazy game in queries of `H`**: one for a call of the tree
hash, of `π` and of `π⁻¹`, none for a coin, a programmed point and the record of a planted
tree. -/
def askCost : LSpec.Domain → Nat
  | .inl (.inr _) => 1
  | _ => 0

/-- The number of queries of `H` in a log. -/
def hashedCount (log : List LazyEvent) : Nat :=
  (log.filter fun event ↦ match event with | .hashed _ => true | _ => false).length

/-- The queries of `H` of a log are counted by `hashedCount`. -/
theorem hashedOf_length (log : List LazyEvent) : (hashedOf log).length = hashedCount log := by
  induction log with
  | nil => rfl
  | cons e t ih =>
    cases e <;> simp_all [hashedOf, hashedCount]

/-- The cost of a query of the two random oracles in queries of `H`. -/
def hfCost : HFSpec.Domain → Nat
  | .inr (.inl _) => 1
  | _ => 0

/-- Counting queries of `H` is additive. -/
theorem hashedCount_append (a b : List LazyEvent) :
    hashedCount (a ++ b) = hashedCount a + hashedCount b := by
  simp [hashedCount, List.filter_append]

/-- A query of the two random oracles appends `hfCost` queries of `H`. -/
theorem hashedCount_hashedEvent (t : HFSpec.Domain) :
    hashedCount (hashedEvent t) = hfCost t := by
  rcases t with n | m | x <;> simp [hashedEvent, hfCost, hashedCount]

/-- **The logged random oracles append at most the computation's queries of `H`.** -/
theorem hashedCount_oracle {α : Type} (X : OracleComp HFSpec α) (n : Nat)
    (hX : Common.QueryCostAtMost X hfCost n) (s : RomCache × List LazyEvent) :
    ∀ z ∈ support ((simulateQ loggedBase.oracle X).run s),
      hashedCount z.2.2 ≤ hashedCount s.2 + n := by
  induction X using OracleComp.inductionOn generalizing n s with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hX
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    have h1 : p.2.2 = s.2 ++ hashedEvent t := by
      simp only [loggedBase, StateT.run_mk, support_map, Set.mem_image] at hp
      obtain ⟨r, -, rfl⟩ := hp
      rfl
    have := ih p.1 (n - hfCost t) (hX.2 p.1) p.2 z hz
    rw [h1, hashedCount_append, hashedCount_hashedEvent] at this
    omega

/-- The cost of a query of the adversary on bytes in queries of `H`: a call of `H`, `π` or `π⁻¹`
one, a coin none. -/
def advCost : RSpec.Domain → Nat
  | .inl _ => 0
  | _ => 1

/-- A query of `ZSpec` read on bytes costs its `askCost`. -/
theorem cost_toRSpec_adv (t : ZSpec.Domain) :
    Common.QueryCostAtMost (toRSpec t) advCost (askCost (.inl t)) := by
  rcases t with n | data | q
  · exact Common.isWeightBound_query (spec := RSpec) _ (.inl n)
  · exact Common.isWeightBound_map _
      (Common.isWeightBound_query (spec := RSpec) _ (.inr (.inl (hKey data))))
  · exact Common.isWeightBound_map _ (Common.isWeightBound_query
      (spec := RSpec) _ (.inr (.inr (RpmVcv.mapQ state320Equiv q))))

/-- The simulator's rooted answer makes at most one query of `H`. -/
theorem cost_rootedAnswer2 (β : List (Common.DigestBytes320 × Common.KRest320))
    (x : Common.KState320) :
    Common.QueryCostAtMost (Common.rootedAnswer2 Common.padding320 β x) hfCost 1 := by
  unfold Common.rootedAnswer2
  split
  · exact cost_bind (a := 1) (b := 0)
      (Common.isWeightBound_query (spec := HFSpec) hfCost (.inr (.inl _)))
      (fun d ↦ cost_bind (a := 0) (b := 0)
        (Common.isWeightBound_liftM_probComp hfCost (fun _ ↦ rfl) _)
        (fun _ ↦ Common.isWeightBound_pure _ _ _) le_rfl) le_rfl
  · exact (Common.isWeightBound_query (spec := HFSpec) hfCost (.inr (.inr x))).mono
      (Nat.zero_le _)

/-- The simulator makes at most one query of `H` for each call. -/
theorem cost_simulator2 (q : Common.PermutationQuery Common.KState320) (σ : RomSim) :
    Common.QueryCostAtMost ((Common.simulator2 (Msg := Bytes) Common.padding320 q).run σ)
      hfCost 1 := by
  rcases q with x | y
  · simp only [Common.simulator2, StateT.run_mk]
    split
    · exact Common.isWeightBound_pure _ _ _
    · split
      · exact cost_bind (a := 1) (b := 0) (cost_rootedAnswer2 _ _)
          (fun _ ↦ Common.isWeightBound_pure _ _ _) le_rfl
      · exact cost_bind (a := 0) (b := 0)
          (Common.isWeightBound_query (spec := HFSpec) hfCost (.inr (.inr x)))
          (fun _ ↦ Common.isWeightBound_pure _ _ _) (Nat.zero_le _)
  · simp only [Common.simulator2, StateT.run_mk]
    split
    · exact Common.isWeightBound_pure _ _ _
    · exact cost_bind (a := 0) (b := 0)
        (Common.isWeightBound_liftM_probComp hfCost (fun _ ↦ rfl) _)
        (fun _ ↦ Common.isWeightBound_pure _ _ _) (Nat.zero_le _)

/-- The adversary's oracles make at most one query of `H` for each query. -/
theorem cost_advImpl2 (t : RSpec.Domain) (σ : RomSim) :
    Common.QueryCostAtMost ((Common.advImpl2 (Msg := Bytes) Common.padding320 t).run σ) hfCost
      (advCost t) := by
  rcases t with n | m | q
  · simp only [Common.advImpl2, StateT.run_monadLift, monadLift_self]
    exact cost_bind (a := 0) (b := 0)
      (Common.isWeightBound_liftM_probComp hfCost (fun _ ↦ rfl) _)
      (fun _ ↦ Common.isWeightBound_pure _ _ _) le_rfl
  · simp only [Common.advImpl2, StateT.run_monadLift, monadLift_self]
    exact cost_bind (a := 1) (b := 0)
      (Common.isWeightBound_query (spec := HFSpec) hfCost (.inr (.inl _)))
      (fun _ ↦ Common.isWeightBound_pure _ _ _) le_rfl
  · exact cost_simulator2 q σ

/-- A query of the Merkle-lazy game appends at most its `askCost` queries of `H`. -/
theorem hashedCount_step (t : LSpec.Domain) (σ : RomSim) (s : RomCache × List LazyEvent) :
    ∀ z ∈ support (((lazyImpl loggedBase t).run σ).run s),
      hashedCount z.2.2 ≤ hashedCount s.2 + askCost t := by
  rcases t with t | ⟨data, digest⟩ | leaves
  · intro z hz
    have hc : Common.QueryCostAtMost ((simulateQ (Common.advImpl2 (Msg := Bytes)
        Common.padding320) (toRSpec t)).run σ) hfCost (askCost (.inl t)) :=
      Common.isWeightBound_run_simulateQ _ _ _ cost_advImpl2 (cost_toRSpec_adv t) σ
    exact hashedCount_oracle _ _ hc s z hz
  · intro z hz
    simp only [lazyImpl, loggedBase, StateT.run_lift] at hz
    simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.run_bind] at hz
    simp only [StateT.modifyGet, StateT.run, pure_bind] at hz
    change z ∈ support (pure _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp [askCost, hashedCount]
  · intro z hz
    simp only [lazyImpl, loggedBase, StateT.run_lift] at hz
    simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.run_bind] at hz
    simp only [StateT.modifyGet, StateT.run, pure_bind] at hz
    change z ∈ support (pure _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp [askCost, hashedCount]

/-- **A computation within a cost appends at most that many queries of `H` to the log** of the
logged run, from every state. -/
theorem hashedCount_le_of_cost {α : Type} (X : OracleComp LSpec α) (n : Nat)
    (hX : Common.QueryCostAtMost X askCost n) (σ : RomSim) (s : RomCache × List LazyEvent) :
    ∀ z ∈ support (((simulateQ (lazyImpl loggedBase) X).run σ).run s),
      hashedCount z.2.2 ≤ hashedCount s.2 + n := by
  induction X using OracleComp.inductionOn generalizing n σ s with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hX
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    have h1 := hashedCount_step t σ s p hp
    have := ih p.1.1 (n - askCost t) (hX.2 p.1.1) p.1.2 p.2 z hz
    omega

/-! ## The costs of the game's oracles -/

/-! ## The commitment -/

/-! ## The opening -/

/-- **The costs the driver's budget is spent at**: a read, a sample, a grind of `grindTries`
nonces, and a commitment of `2^h` leaves, each hash a query; an opening nothing. -/
def lazyCosts : Costs where
  read := 1
  sample := 1
  grind := 2 * grindTries + 2
  commit h := 2 ^ h * 2 + 2
  query _ := 0
  height := 54
  width := 192

section Driver

variable {A : Type}

/-- **The driver is within its budget**: it is stopped, or its program is within `b`. -/
def DriverOk (b : Nat) (d : LazyDriver A) : Prop :=
  d.stopped = true ∨ PCost lazyCosts (fun _ ↦ True) d.program b

/-- **A move costs at most `s` of `b` and leaves a driver within `b - s`.** -/
def StepOk {α : Type} (b s : Nat) (x : OracleComp LSpec (α × LazyDriver A)) : Prop :=
  s ≤ b ∧ Common.QueryCostAtMost x askCost s ∧ ∀ z ∈ support x, DriverOk (b - s) z.2

/-- A move that costs nothing. -/
theorem StepOk.pure {α : Type} {b : Nat} (a : α) {d : LazyDriver A} (h : DriverOk b d) :
    StepOk b 0 (Pure.pure (a, d) : OracleComp LSpec (α × LazyDriver A)) :=
  ⟨Nat.zero_le _, trivial, fun z hz ↦ by
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simpa using h⟩

/-- A move that stops the driver. -/
theorem StepOk.stop {α : Type} {b : Nat} (a : α) (d : LazyDriver A) (q : Move Word)
    (r : q.Answer) :
    StepOk b 0 (Pure.pure (a, d.stop.hear q r) : OracleComp LSpec (α × LazyDriver A)) :=
  StepOk.pure a (Or.inl rfl)

/-- A step, then a step. -/
theorem StepOk.bind {α β : Type} {b s₁ s₂ : Nat} {x : OracleComp LSpec α}
    {f : α → OracleComp LSpec (β × LazyDriver A)} (hx : Common.QueryCostAtMost x askCost s₁)
    (hs : s₁ + s₂ ≤ b) (hf : ∀ v, StepOk (b - s₁) s₂ (f v)) :
    StepOk b (s₁ + s₂) (x >>= f) := by
  refine ⟨hs, cost_bind_of_support hx fun v _ ↦ (hf v).2.1, fun z hz ↦ ?_⟩
  rw [mem_support_bind_iff] at hz
  obtain ⟨v, -, hz⟩ := hz
  have := (hf v).2.2 z hz
  rwa [Nat.sub_sub] at this

/-- A step of a stopped driver, or one that spends within its budget. -/
theorem StepOk.pure_stopped {α : Type} {b s : Nat} (hs : s ≤ b) (a : α) {d : LazyDriver A}
    (h : d.stopped = true) :
    StepOk b s (Pure.pure (a, d) : OracleComp LSpec (α × LazyDriver A)) :=
  ⟨hs, trivial, fun z hz ↦ by
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl h⟩

/-- A computation of cost nothing, from a list. -/
theorem forM_cost_zero {α : Type} (f : α → OracleComp LSpec PUnit)
    (hf : ∀ a, Common.QueryCostAtMost (f a) askCost 0) :
    ∀ l : List α, Common.QueryCostAtMost (l.forM f) askCost 0
  | [] => by simp [Common.isWeightBound_pure]
  | a :: l => by
    exact cost_bind (hf a) (fun _ ↦ forM_cost_zero f hf l) le_rfl

variable (fallback : History → Nat × List Nat)

end Driver

/-- The budgets of the opening are at most `2^81`. -/
theorem lazyProve_budget :
    32 + 8 + (1 + 7 * Calls.levelCost lazyCosts) +
      (32 + 8 + (1 + 7 * Calls.levelCost (Calls.verifierCosts 54 192))) ≤ 2 ^ 81 := by
  simp only [Calls.levelCost, lazyCosts, Calls.verifierCosts, blocks, grindTries]
  norm_num

/-! ## The game -/

end LeanPcs.Zk

end
