-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `FlagStep`): the commitment of one table as a game of level 0's leaves (`formal/MerkleHide`'s
-- `Setup`, `DataOracle`), replayed call by call as `PlainZkTable.adaptOracle` does (`AdaptGame.lean`,
-- `AdaptRep.lean`: `rstep`, `driveA`, `run_driveA`), in leanerVM `mumbai`'s random-permutation model (6175f1a0, MIT
-- OR Apache-2.0).
import ZK5End.AdaptOneCut
import ZK5End.MerkleTagged
import ZK5End.PhaseGoodDefs
import PlainZkTable.PrefixHist

/-!
# The commitment as a game of level 0's leaves (`FlagStep`'s game)

`FlagStep` compares the bad claim's probability with the table committed by WHIR and by the Merkle hybrid
(`simCommit`), the claim chosen after the commitment and nothing opened. As a game of level 0's leaves (WP-H):

* **the core** (`coreH`, over Keccak-256 calls; `coreM`, over the model's `π`): after the leaf digests, the levels
  above them and the out-of-domain point; **it does not read the table**. The commitment is `pubOf t a`: the root
  and the table's answer at the point.
* **the data oracle** (`commitOracle`): replays the core call by call (`pstep`: the next call's input, or the core's
  output), and answers the commitment `pubOf t a` at the end; it starts only once (from the idle state) and then
  answers nothing more, so it **reveals one value of the table** (the answer at `z`) and no leaf.
* **the game** (`commitG`): start the oracle on the leaf digests, drive it to the commitment (`qpc n` calls), run the
  environment's `mid` on it; output the commitment and `mid`'s output (`flagOut` reads the bad claim off it and the
  mask).
* **`run_commitG`**: the game run from the idle state is the core against the lazily sampled permutation, then `mid`.
* **The history sets** (`commitHist`): the classes of the masks with the same answer (`κC`); on each, the first
  block of every leaf takes each value on at most `|E| / |K|^17 = 2^-896` of the masks (`card_fiber_block`: the
  answer is one element of `E`, the block `17` words of `K` moved freely by the masks).
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Prover (Tree levelsWithHash leafDigestsWithHash stackWordFast)
open PcsQuotient E2ECompleteness.Pcs V5zCore
open V5zCore.PlainZkTable (ADS ADQ ADA APh ASpec rstep driveA adataQ as₀ lazyFwd implP implR advance head
  qpc nLeaves rowOf histOfClasses histOfClasses_univ)
open MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

set_option autoImplicit false

namespace V5z.FlagStep

noncomputable section

/-! ## A counting lemma: the block is free on the fibres of an affine answer -/

section Count

variable {M V B₀ : Type} [AddCommGroup M] [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
  [AddCommGroup B₀] [Fintype B₀] [DecidableEq B₀]

/-- **The block is free on the fibres of the answer**: if translations keep the answer's fibres (`hA`) and move the
block by a surjective map (`hB`, `hs`), then on each fibre of the answer at most `|V| / |B₀|` of the masks give any
block value. -/
theorem card_fiber_block (A : M → V) (hA : ∀ ω ω' δ, A ω = A ω' → A (ω + δ) = A (ω' + δ)) (B : M → B₀)
    (B' : M → B₀) (hB : ∀ ω δ, B (ω + δ) = B ω + B' δ) (hs : ∀ γ, ∃ δ, B' δ = γ) (a : V) (β : B₀) :
    (Finset.univ.filter fun ω ↦ A ω = a ∧ B ω = β).card * Fintype.card B₀ ≤
      (Finset.univ.filter fun ω ↦ A ω = a).card * Fintype.card V := by
  classical
  set S := Finset.univ.filter fun ω ↦ A ω = a ∧ B ω = β
  by_cases hS : S.card = 0
  · rw [hS, zero_mul]
    exact Nat.zero_le _
  obtain ⟨ω₀, hω₀⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hS)
  have hω₀a : A ω₀ = a := (Finset.mem_filter.1 hω₀).2.1
  choose s hs' using hs
  -- `|S| · |B₀| ≤ |M|`: `(ω, γ) ↦ ω + s γ` is injective on `S × B₀`
  have h1 : S.card * Fintype.card B₀ ≤ Fintype.card M := by
    rw [← Finset.card_univ (α := B₀), ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun x ↦ x.1 + s x.2) (fun _ _ ↦ Finset.mem_univ _) ?_
    rintro ⟨ω, γ⟩ hx ⟨ω', γ'⟩ hx' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, S, Finset.mem_filter] at hx hx'
    simp only at he
    have hγ : γ = γ' := by
      have := congrArg B he
      rw [hB, hB, hs', hs', hx.1.2.2, hx'.1.2.2] at this
      exact add_left_cancel this
    subst hγ
    simp only [Prod.mk.injEq, and_true]
    exact add_right_cancel he
  -- `|M| ≤ |V| · |A⁻¹ a|`: every fibre of `A` injects into `A⁻¹ a` by a translation
  have h2 : Fintype.card M ≤ (Finset.univ.filter fun ω ↦ A ω = a).card * Fintype.card V := by
    rw [← Finset.card_univ (α := M), Finset.card_eq_sum_card_fiberwise (f := A) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), mul_comm, ← Finset.card_univ (α := V), ← smul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    by_cases he : ∃ ωe, A ωe = e
    · obtain ⟨ωe, hωe⟩ := he
      refine Finset.card_le_card_of_injOn (fun ω ↦ ω + (ω₀ - ωe)) (fun ω hω ↦ ?_) ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter, Set.mem_ofPred_eq] at hω ⊢
        rw [hA ω ωe (ω₀ - ωe) (hω.trans hωe.symm), add_sub_cancel, hω₀a]
      · intro ω _ ω' _ h
        exact add_right_cancel h
    · have : (Finset.univ.filter fun ω ↦ A ω = e) = ∅ := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun h ↦ he ⟨ω, h⟩
      rw [this, Finset.card_empty]
      exact Nat.zero_le _
  exact h1.trans h2

end Count

variable (L : V5zCore.Layout)

/-! ## The commitment's core -/

/-- The core's output: the levels above level 0's leaves, and the out-of-domain point. -/
abbrev Lv : Type := List (Array Digest) × List E

/-- **The commitment's core** after level 0's leaf digests `arr`, Keccak-256 a call: the levels, the out-of-domain
point from the root. It does not read the table. -/
def coreH (arr : Array Digest) : OracleComp KeccakCalls Lv := do
  let levels ← levelsWithHash callKeccak256 (L.n - laneFold + logInvRate) arr
  let z ← oodPointWithH callKeccak256 L.n (rootOf L.n levels)
  pure (levels, z)

/-- **The commitment's core over the model's `π`**: `levelsM`, `oodPointWith` (`simPreOC`'s steps). -/
def coreM (arr : Array Digest) : OracleComp RandomPermutationOracles Lv := do
  let levels ← LeanVM.Prover.levelsM queryPermutation (height L.n) arr
  let z ← oodPointWith queryPermutation L.n (rootOf L.n levels)
  pure (levels, z)

/-- The core over `π` alone, on the leaf digests `dg`. -/
def coreP (dg : Fin (nLeaves L) → Digest) : OracleComp (KeccakState →ₒ KeccakState) Lv :=
  simulateQ implP (coreH L (Array.ofFn dg))

/-- **The commitment** of the table `t` from the core's output: the root, the table's answer at the point. -/
def pubOf (t : Table L.n) (a : Lv) : Commitment := ⟨rootOf L.n a.1, tableEval t.toArray a.2⟩

theorem coreM_eq (arr : Array Digest) : simulateQ implR (coreH L arr) = coreM L arr := by
  have e : LeanVM.Protocol.Compile.Rom.implH implR = keccak256With queryPermutation := rfl
  simp only [coreH, coreM, simulateQ_bind, LeanVM.Protocol.Compile.simulateQ_levelsM, simulateQ_oodPointWithH,
    simulateQ_pure, e, LeanVM.Prover.levelsM_eq_withHash]
  rfl

theorem qc_coreH (arr : Array Digest) : Cost.QC (coreH L arr) (qpc L.n) := by
  unfold coreH qpc
  exact (Cost.qc_levels _ arr).bind_le (fun _ ↦ (Cost.qc_oodPointWithH _ _).bind_le (fun _ ↦ Cost.qc_pure _ 0)
    le_rfl) (by omega)

/-- **The core makes at most `qpc n` calls of `π`.** -/
theorem queryCost_coreP (dg : Fin (nLeaves L) → Digest) :
    QueryCostAtMost (coreP L dg) (fun _ ↦ 1) (qpc L.n) :=
  Common.isWeightBound_simulateQ implP LeanVM.Rpm.hashBlocks (fun _ ↦ 1) V5zCore.PlainZkTable.queryCost_implP
    (qc_coreH L _)

/-! ## The data oracle -/

/-- The oracle's state: the leaf digests, the phase (idle; the core's answers so far; its output). -/
abbrev CS : Type := ADS (nLeaves L) (Lv) PUnit PEmpty

/-- The oracle's queries: start on leaf digests, the answer to the last call. -/
abbrev CQ : Type := ADQ (nLeaves L) PUnit

/-- The oracle's answers: the next call's input, or the commitment. -/
abbrev CA : Type := ADA Commitment PEmpty

/-- **The oracle's step before the table is read**: the next call's input and state (`.inl`), or the core's output
and the final state (`.inr`). The oracle starts only from the idle state; any other query is answered `default`,
the state kept. -/
def pstep : CS L → CQ L → (KeccakState × CS L) ⊕ (Lv × CS L)
  | (_, .idle), .inl dg =>
    match head (coreP L dg) with
    | .inl x => .inl (x, (dg, .commit []))
    | .inr a => .inr (a, (dg, .asked a))
  | (dg, .commit h), .inr (.inl y) =>
    match head (advance (coreP L dg) (h ++ [y])) with
    | .inl x => .inl (x, (dg, .commit (h ++ [y])))
    | .inr a => .inr (a, (dg, .asked a))
  | s, _ => .inl (default, s)

/-- **The oracle's step on the table `t`**: `pstep`, the core's output answered as the commitment `pubOf t a`. -/
def cstep (t : Table L.n) (s : CS L) (d : CQ L) : CA × CS L :=
  match pstep L s d with
  | .inl (x, s') => (.inl x, s')
  | .inr (a, s') => (.inr (.inl (pubOf L t a)), s')

theorem cstep_start (t : Table L.n) (s₀ : Fin (nLeaves L) → Digest) (dg : Fin (nLeaves L) → Digest) :
    cstep L t (s₀, .idle) (.inl dg) =
      rstep (coreP L dg) (fun a ↦ (Sum.inl (pubOf L t a) : Commitment ⊕ PEmpty)) ((dg, .commit []) : CS L)
        fun a ↦ ((dg, .asked a) : CS L) := by
  rcases hh : head (coreP L dg) with x | a <;> simp [cstep, pstep, rstep, hh]

theorem cstep_commit (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (h : List KeccakState) (y : KeccakState) :
    cstep L t (dg, .commit h) (.inr (.inl y)) =
      rstep (advance (coreP L dg) (h ++ [y])) (fun a ↦ (Sum.inl (pubOf L t a) : Commitment ⊕ PEmpty))
        ((dg, .commit (h ++ [y])) : CS L) fun a ↦ ((dg, .asked a) : CS L) := by
  rcases hh : head (advance (coreP L dg) (h ++ [y])) with x | a <;> simp [cstep, pstep, rstep, hh]

/-- The core's output a state has answered, if any. -/
def askedOf (s : CS L) : Option Lv :=
  match s.2 with
  | .asked a => some a
  | _ => none

/-- **What a step does to the answered output**: a call keeps the state or comes from a state with no output; the
core's output is answered only from a state with none. -/
theorem pstep_spec (s : CS L) (d : CQ L) :
    (∀ x s', pstep L s d = .inl (x, s') → s' = s ∨ askedOf L s = none) ∧
      ∀ a s', pstep L s d = .inr (a, s') → askedOf L s' = some a ∧ askedOf L s = none := by
  unfold pstep
  split
  · rename_i dg₀ dg
    split <;> simp_all [askedOf]
  · rename_i dg h y
    split <;> simp_all [askedOf]
  · simp

/-- **The data oracle of the commitment**: `cstep` on the masked table of data `D`; it reveals no leaf. -/
def commitOracle (D : Fin L.dataDim → K) :
    DataOracle (Fin L.maskDim → K) (CS L) (CQ L) CA (nLeaves L) where
  step ω := cstep L (L.table D ω)
  revealed _ := ∅

/-- **The commitment's level-0 setup** at data `D`: Keccak-256 of `512`-byte leaves, the rows of the masked table,
the commitment's data oracle. -/
def setupC (D : Fin L.dataDim → K) :
    Setup KeccakState (Fin L.maskDim → K) (CS L) (CQ L) CA (List K) Digest (nLeaves L) 3 :=
  ⟨keccakChain, rowOf L D, commitOracle L D⟩

/-! ## The game -/

/-- The game's output: the commitment and `mid`'s output, `none` if the oracle ran out of calls. -/
abbrev Out (σ : Type) : Type := Option (Commitment × (Bool ⊕ (σ × Commitment × Claim)))

/-- **The commitment game**: start the oracle on the leaf digests, drive it to the commitment (`qpc n` calls),
`mid` on it; the commitment and `mid`'s output. -/
def commitG {σ : Type} (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (dg : Fin (nLeaves L) → Digest) : OracleComp (ASpec (nLeaves L) PUnit Commitment PEmpty) (Out σ) := do
  let a ← adataQ (N := nLeaves L) (I := PUnit) (P := Commitment) (Out := PEmpty) (.inl dg)
  let r ← driveA (N := nLeaves L) (I := PUnit) (qpc L.n) a
  match r with
  | some (.inl com) => do
    let e ← liftComp (mid com) (ASpec (nLeaves L) PUnit Commitment PEmpty)
    pure (some (com, e))
  | _ => pure none

/-- **The bad claim read off the game's output** at the mask `ω`: `BadOne` of the table, the commitment and the
claim (`AdaptOneCut.flagOf`); `false` for a verdict or no commitment. -/
def flagOut (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K) (ω : Fin L.maskDim → K) : Out σ → Bool
  | some (com, .inr (_, c, claim)) => V5z.StepWT.BadOne L good (L.table D ω).toArray com c claim
  | _ => false

/-- **After the leaf digests, in the model**: the core, `mid` on the commitment, the bad claim. -/
def postF (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (ω : Fin L.maskDim → K) (arr : Array Digest) : OracleComp RandomPermutationOracles Bool := do
  let a ← coreM L arr
  let e ← mid (pubOf L (L.table D ω) a)
  pure (flagOut L good D ω (some (pubOf L (L.table D ω) a, e)))

/-- **A data query in the game's run**: the oracle's step at the state, then the rest. -/
theorem run_adataQ_bind {β : Type} (Dc : DataOracle (Fin L.maskDim → K) (CS L) (CQ L) CA (nLeaves L))
    (ω : Fin L.maskDim → K) (q : CQ L) (k : CA → OracleComp (ASpec (nLeaves L) PUnit Commitment PEmpty) β)
    (E' : PermutationEdges KeccakState) (s : CS L) :
    (simulateQ (worldImpl Dc ω fun _ ↦ [])
        (adataQ (N := nLeaves L) (I := PUnit) (P := Commitment) (Out := PEmpty) q >>= k)).run (E', s) =
      (simulateQ (worldImpl Dc ω fun _ ↦ []) (k (Dc.step ω s q).1)).run (E', (Dc.step ω s q).2) := by
  simp only [adataQ, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  exact pure_bind _ _

/-- **The game's run** from the idle state, the bad claim read off: the core against the lazily sampled
permutation, then `mid` (`postF`). -/
theorem run_commitG (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (ω : Fin L.maskDim → K) (dg : Fin (nLeaves L) → Digest) (E' : PermutationEdges KeccakState) :
    flagOut L good D ω <$>
        (simulateQ (worldImpl (commitOracle L D) ω fun _ ↦ []) (commitG L mid dg)).run' (E', as₀) =
      (simulateQ lazyRandomPermutationOracles (postF L good D mid ω (Array.ofFn dg))).run' E' := by
  set Dc := commitOracle L D
  have h1 := V5zCore.PlainZkTable.run_driveA Dc ω (coreP L dg)
    (fun a ↦ (Sum.inl (pubOf L (L.table D ω) a) : Commitment ⊕ PEmpty))
    (fun h ↦ ((dg, APh.commit h) : CS L)) (fun a ↦ ((dg, APh.asked a) : CS L))
    (fun h y ↦ cstep_commit L (L.table D ω) dg h y) (coreP L dg) (qpc L.n) (queryCost_coreP L dg) [] E' rfl
  have hs : Dc.step ω as₀ (.inl dg) = rstep (coreP L dg)
      (fun a ↦ (Sum.inl (pubOf L (L.table D ω) a) : Commitment ⊕ PEmpty)) ((dg, .commit []) : CS L)
      (fun a ↦ ((dg, .asked a) : CS L)) := cstep_start L _ _ dg
  unfold commitG
  rw [StateT.run'_eq, run_adataQ_bind]
  rw [hs, simulateQ_bind, StateT.run_bind, h1, bind_map_left, map_bind, map_bind]
  unfold postF
  rw [← coreM_eq, StateT.run'_eq, simulateQ_bind, StateT.run_bind, V5zCore.PlainZkTable.simulateQ_implR,
    map_bind]
  refine bind_congr fun p ↦ ?_
  simp only
  rw [simulateQ_bind, StateT.run_bind]
  erw [run_liftComp_worldImpl]
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_map_left, map_bind,
    pure_bind, map_pure]

/-- **The game's calls**: at most `Q₁ + qpc n` when `mid` makes at most `Q₁`. -/
theorem queryCost_commitG {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) {Q₁ : ℕ}
    (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q₁) (dg : Fin (nLeaves L) → Digest) :
    QueryCostAtMost (commitG L mid dg) (permCost (S := KeccakState) (DQ := CQ L) (DA := CA)) (Q₁ + qpc L.n) := by
  unfold commitG
  simp only [adataQ]
  rw [isWeightBound_query_bind_iff]
  refine ⟨Nat.zero_le _, fun a ↦ ?_⟩
  refine ((V5zCore.PlainZkTable.queryCost_driveA (qpc L.n) a).bind (b := Q₁) fun r ↦ ?_).mono
    (by simp [permCost]; omega)
  rcases r with _ | com | o
  · trivial
  · refine ((V5zCore.PlainZkTable.queryCost_liftComp (mid com) (hmid com)).bind (b := 0) fun e ↦ ?_).mono
      (by omega)
    trivial
  · trivial

/-! ## The history sets -/

variable (D : Fin L.dataDim → K)

/-- **The class of a mask** at a state: the commitment the state has answered (none before the core's output). -/
def κC (s : CS L) (ω : Fin L.maskDim → K) : Option Commitment := (askedOf L s).map (pubOf L (L.table D ω))

/-- The table's answer at the state's out-of-domain point (`0` before the core's output). -/
def ansC (s : CS L) (ω : Fin L.maskDim → K) : E :=
  match askedOf L s with
  | some a => tableEval (L.table D ω).toArray a.2
  | none => 0

theorem κC_eq_iff (s : CS L) (ω ω' : Fin L.maskDim → K) : κC L D s ω = κC L D s ω' ↔ ansC L D s ω = ansC L D s ω' := by
  unfold κC ansC
  rcases askedOf L s with _ | a
  · simp
  · simp [pubOf]

theorem ansC_add (s : CS L) (ω ω' δ : Fin L.maskDim → K) (h : ansC L D s ω = ansC L D s ω') :
    ansC L D s (ω + δ) = ansC L D s (ω' + δ) := by
  unfold ansC at h ⊢
  rcases hs : askedOf L s with _ | a <;> simp only [hs] at h ⊢
  · rw [V5zCore.PlainZkTable.table_add_mask, V5zCore.PlainZkTable.table_add_mask, V5z.Solve.tableEval_add, V5z.Solve.tableEval_add, h]

/-- **The prefix congruence** of the commitment's oracle: the class after a step gives the class before it and the
step. -/
theorem κC_cong (ω ω' : Fin L.maskDim → K) (s : CS L) (d : CQ L)
    (h : κC L D (cstep L (L.table D ω) s d).2 ω' = κC L D (cstep L (L.table D ω) s d).2 ω) :
    κC L D s ω' = κC L D s ω ∧ cstep L (L.table D ω') s d = cstep L (L.table D ω) s d := by
  obtain ⟨h₁, h₂⟩ := pstep_spec L s d
  unfold cstep at h ⊢
  rcases hp : pstep L s d with ⟨x, s'⟩ | ⟨a, s'⟩
  · rw [hp] at h
    refine ⟨?_, rfl⟩
    rcases h₁ x s' hp with rfl | hn
    · exact h
    · simp [κC, hn]
  · rw [hp] at h
    obtain ⟨ha', ha⟩ := h₂ a s' hp
    simp only [κC, ha', Option.map_some, Option.some.injEq] at h
    refine ⟨by simp [κC, ha], ?_⟩
    simp only [h]

/-- **The history sets of the commitment** (uniform mask, unpredictability `p`), given the first block's bound
on every class (`hun`). -/
def commitHist [SampleableType (Fin L.maskDim → K)] (p : ℝ≥0∞)
    (hun : ∀ s : CS L, ∀ i : Fin (nLeaves L), ∀ ω₀ (x : KeccakState),
      ∑ ω with κC L D s ω = κC L D s ω₀ ∧ keccakChain.start (rowOf L D ω i) = x,
          Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] ≤
        p * ∑ ω with κC L D s ω = κC L D s ω₀, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω]) :
    letI : DecidableEq (CS L) := Classical.decEq _
    letI : DecidableEq CA := Classical.decEq _
    HistFamily (setupC L D) (fun ω ↦ Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω]) p :=
  letI : DecidableEq (CS L) := Classical.decEq _
  letI : DecidableEq CA := Classical.decEq _
  letI : DecidableEq (Option Commitment) := Classical.decEq _
  histOfClasses (setupC L D) (κC L D) (fun _ ↦ True) _ p (fun _ _ _ _ ↦ trivial)
    (fun ω ω' s d h ↦ κC_cong L D ω ω' s d h) (fun _ _ _ _ _ i hi ↦ absurd hi (Finset.notMem_empty i))
    (fun _ _ _ ↦ subset_refl _) (fun s _ i _ ω₀ x ↦ by convert hun s i ω₀ x <;> rfl)

theorem commitHist_univ [SampleableType (Fin L.maskDim → K)] (p : ℝ≥0∞) (hun) :
    letI : DecidableEq (CS L) := Classical.decEq _
    letI : DecidableEq CA := Classical.decEq _
    (commitHist L D p hun).Hist Finset.univ as₀ := by
  letI : DecidableEq (CS L) := Classical.decEq _
  letI : DecidableEq CA := Classical.decEq _
  letI : DecidableEq (Option Commitment) := Classical.decEq _
  exact histOfClasses_univ _ _ _ _ _ _ _ _ _ _ _ trivial rfl

end

end V5z.FlagStep
