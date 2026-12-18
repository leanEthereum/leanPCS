-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s last hybrid C2 ≈ C3): `ProverSwap` (`ZK5End.AdaptCutLeaf`) from the prover's first-block
-- hits. The comparison is WP-H's step by step (`LeafProgOpen.close_run_open` with no leaf opened), the chain answers'
-- law that of `sampleYs` (`ZK5End.AdaptCutYs`), the prover's calls counted as `StepWTCost` counts them
-- (`E2ECompleteness`'s `cost_proveClaimWithH`, leanerVM `mumbai` 6175f1a0, MIT OR Apache-2.0).
import ZK5End.AdaptCutLeaf
import ZK5End.ProverSwapCost
import ZK5End.StepWTCost
import PlainZkTable.Numbers

/-!
# `ProverSwap` from the prover's first-block hits

`allRun` (every leaf's chain programmed, then mumbai's prover, then `post`) and `midRun` (the prover, then every
leaf programmed, then `post`) end in the same state: every leaf programmed behind the prover's own edges. They differ
only in the prover's run: against `pImpl (allChains ++ V)` or against `pImpl V` (`allP_eq`, `midP_eq`, through
`run_progOracle_pImpl`: the simulator's oracle is `LeafProg.pImpl` on the programmed edges). So by
`LeafProgOpen.close_run_open` with no leaf opened, both ways, they are within the prover's expected `openCost`
(`allP_le`, `midP_le`). The prover makes no inverse call (`fwd_prover`) and at most `qpo n` calls
(`queryCost_prover`), so that cost splits (`ProverSwapCost.openCost_le`) into

* **the first-block hits** (`startCost`: a call at a leaf's first input `start (row i)`, the zero state with the
  leaf's first `17` words), a function of the mask alone: **`StartFree L good δ`**, the hypothesis, says that its
  expected count along the prover's run, averaged over the masks of the fibre, is at most `δ`;
* **the chain answers' cost** (`yCost`), which the prover never reads: averaged over the chain answers with the
  given digests (`tsum_ysW`: `ysDist` is uniform on the arrays of `N` rows of four states, `prEvent_ysL`), at most
  `βY = N (3 · 2^-1600) + N (3 · 2^-1600 + 2^-1344)` a call (`sum_yCost_le`).

**`proverSwap_of`**: `StartFree L good δ → ProverSwap L good post (δ + qpo L.n · βY)`, `N = 2^(height L.n)`;
**`proverSwap_W`**, **`proverSwap_T`**: at `wLayout` (`N = 2^21`, `qpo 26`) and `tLayout` (`N = 2^23`, `qpo 28`).

`StartFree` is what is left: the prover's calls hit a level-0 leaf's first state only by a first-block guess, its
calls depending on the table only through its messages (WP-H's history sets for this opening).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (coinsOf cwDist c64 prEvent_cwDist prEvent_mapM_const CloseF)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.ProverSwap

open MerkleHide MerkleHide.KeccakLeaf V5z.LeafProg V5z.StepWT

noncomputable section

/-! ### The chain answers' law -/

/-- A coin state's law. -/
def csDist : ProbComp KeccakState := simulateQ coinsOf coinState

theorem csDist_eq : csDist = (fun w : List UInt64 ↦ (Vector.ofFn fun i : Fin 25 ↦ w.getD i.val 0 : KeccakState)) <$>
    (List.range 25).mapM fun _ ↦ cwDist := by
  simp only [csDist, coinState, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure, map_eq_bind_pure_comp]
  rfl

/-- **A coin state is uniform.** -/
theorem prEvent_csDist (v : KeccakState) : Pr{let x ← csDist}[x = v] = c64 ^ 25 := by
  classical
  rw [csDist_eq, prEvent_map, V5z.MaskUniform.prEvent_mapM_card _ c64 prEvent_cwDist]
  convert mul_one (c64 ^ 25)
  rw [Nat.cast_eq_one, Finset.card_eq_one]
  refine ⟨fun i ↦ v[i], ?_⟩
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have hg : ∀ i : Fin 25, (List.ofFn f).getD i.val 0 = f i := fun i ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt]
    rfl
  simp only [hg]
  constructor
  · intro h
    funext i
    rw [← h]
    simp
  · intro h
    subst h
    ext i hi
    simp

/-- A leaf's four chain answers. -/
def rowDist : ProbComp (List KeccakState) := (List.range 4).mapM fun _ ↦ csDist

theorem prEvent_rowDist (r : List KeccakState) :
    Pr{let x ← rowDist}[x = r] = if r.length = 4 then (c64 ^ 25) ^ 4 else 0 := by
  split_ifs with h
  · rw [rowDist, prEvent_mapM_const csDist (List.range 4) r (by simp [h])]
    simp [prEvent_csDist, h]
    ring
  · refine (prEvent_eq_zero_iff _ _).2 fun x hx hxr ↦ h ?_
    have := V5z.MaskUniform.length_of_mem_support_mapM csDist (List.range 4) x hx
    rw [← hxr]
    simpa using this

/-- `N` leaves' chain answers, as lists. -/
def ysL (N : ℕ) : ProbComp (List (List KeccakState)) := (List.range N).mapM fun _ ↦ rowDist

theorem prod_map_ite {α : Type} (P : α → Prop) [DecidablePred P] (a : ℝ≥0∞) : ∀ l : List α,
    (l.map fun r ↦ if P r then a else 0).prod = if ∀ r ∈ l, P r then a ^ l.length else 0
  | [] => by simp
  | r :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_ite P a l]
    by_cases hr : P r <;> by_cases hl : ∀ r ∈ l, P r <;> simp [hr, hl, pow_succ, mul_comm]

/-- The uniform mass of `N` leaves' chain answers. -/
def cY (N : ℕ) : ℝ≥0∞ := ((c64 ^ 25) ^ 4) ^ N

theorem prEvent_ysL (N : ℕ) (l : List (List KeccakState)) :
    Pr{let x ← ysL N}[x = l] = if l.length = N ∧ ∀ r ∈ l, r.length = 4 then cY N else 0 := by
  classical
  by_cases hN : l.length = N
  · rw [ysL, prEvent_mapM_const rowDist (List.range N) l (by simp [hN])]
    simp only [prEvent_rowDist]
    rw [prod_map_ite (fun r : List KeccakState ↦ r.length = 4), hN]
    simp [hN, cY]
  · rw [if_neg (fun h ↦ hN h.1)]
    refine (prEvent_eq_zero_iff _ _).2 fun x hx hxl ↦ hN ?_
    have := V5z.MaskUniform.length_of_mem_support_mapM rowDist (List.range N) x hx
    rw [← hxl]
    simpa using this

/-- Lists of lists as arrays of arrays (`sampleYs`'s last step). -/
def toArr (l : List (List KeccakState)) : Array (Array KeccakState) := (l.map List.toArray).toArray

theorem ysDist_eq (N : ℕ) : ysDist N = toArr <$> ysL N := by
  simp only [ysDist, sampleYs, ysL, rowDist, csDist, toArr, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure,
    map_eq_bind_pure_comp]
  rfl

/-! ### The chain answers as WP-H's `Ys` -/

/-- `N` leaves' chain answers, four a leaf. -/
abbrev Y4 (N : ℕ) : Type := Ys N 3 KeccakState

/-- **The chain answers of an array**, as `programLeaves` reads them (`ysAt`). -/
def yOf (N : ℕ) (ys : Array (Array KeccakState)) : Y4 N := fun i k ↦ ysAt ys i.val k

/-- The chain answers of a list. -/
def yOfL (N : ℕ) (l : List (List KeccakState)) : Y4 N := fun i k ↦ (l.getD i.val []).getD k.val default

/-- The list of the chain answers. -/
def ofYsL {N : ℕ} (y : Y4 N) : List (List KeccakState) := List.ofFn fun i ↦ List.ofFn (y i)

/-- The digests as a function. -/
def dgOf (N : ℕ) (d : Array Digest) : Fin N → Digest := fun i ↦ d.getD i.val default

/-- The constant weight of the chain answers with digests `d`. -/
def wY (N : ℕ) (d : Array Digest) : ℝ≥0∞ := if d.size = N then cY N else 0

theorem yOf_toArr (N : ℕ) (l : List (List KeccakState)) : yOf N (toArr l) = yOfL N l := by
  funext i k
  simp only [yOf, ysAt, toArr, yOfL, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
    List.getElem?_toArray, List.getElem?_map]
  rcases l[i.val]? with _ | r <;> simp

theorem yOfL_ofYsL {N : ℕ} (y : Y4 N) : yOfL N (ofYsL y) = y := by
  funext i k
  simp only [yOfL, ofYsL]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some, List.getElem?_ofFn, dif_pos k.isLt, Option.getD_some]

theorem ofYsL_injective (N : ℕ) : Function.Injective (ofYsL (N := N)) := fun y y' h ↦ by
  rw [← yOfL_ofYsL y, h, yOfL_ofYsL]

theorem ofYsL_yOfL (N : ℕ) (l : List (List KeccakState)) (h : l.length = N ∧ ∀ r ∈ l, r.length = 4) :
    ofYsL (yOfL N l) = l := by
  apply List.ext_getElem (by simp [ofYsL, h.1])
  intro i h1 h2
  have hr : l[i].length = 4 := h.2 _ (List.getElem_mem h2)
  simp only [ofYsL, List.getElem_ofFn]
  apply List.ext_getElem (by simp [hr])
  intro k h3 h4
  rw [List.getElem_ofFn]
  simp only [yOfL]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem h2, Option.getD_some, List.getElem?_eq_getElem h4, Option.getD_some]

theorem shaped_ofYsL {N : ℕ} (y : Y4 N) : (ofYsL y).length = N ∧ ∀ r ∈ ofYsL y, r.length = 4 := by
  refine ⟨by simp [ofYsL], fun r hr ↦ ?_⟩
  simp only [ofYsL, List.mem_ofFn] at hr
  obtain ⟨i, rfl⟩ := hr
  simp

theorem ofFn_toArray_eq_iff {α : Type} [Inhabited α] {N : ℕ} (g : Fin N → α) (d : Array α) :
    (List.ofFn g).toArray = d ↔ d.size = N ∧ g = fun i ↦ d.getD i.val default := by
  constructor
  · rintro rfl
    refine ⟨by simp, funext fun i ↦ ?_⟩
    simp [Array.getD_eq_getD_getElem?]
  · rintro ⟨hs, rfl⟩
    apply Array.ext (by simp [hs])
    intro i h1 h2
    simp [Array.getD_eq_getD_getElem?, h2]

theorem digests_iff {N : ℕ} (y : Y4 N) (d : Array Digest) :
    StepWT.digestsOf (toArr (ofYsL y)) = d ↔ d.size = N ∧ keccakChain.digests y = dgOf N d := by
  have e : StepWT.digestsOf (toArr (ofYsL y)) = (List.ofFn fun i ↦ keccakChain.out (y i (Fin.last 3))).toArray := by
    simp only [StepWT.digestsOf, toArr, ofYsL, List.map_ofFn, List.map_toArray]
    congr 1
    all_goals
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
      simp [Array.getD_eq_getD_getElem?]
  rw [e, ofFn_toArray_eq_iff]
  rfl

/-- **The chain answers with digests `d`, averaged**: `ysW` is a constant weight `wY N d` on WP-H's `ysSet` (the
answers with the digests `d`, none revealed), read through `yOf`. -/
theorem tsum_ysW (N : ℕ) (d : Array Digest) (G : Y4 N → ℝ≥0∞) :
    ∑' ys, ysW N d ys * G (yOf N ys) =
      ∑ y ∈ ysSet keccakChain (dgOf N d) ∅ (fun _ _ ↦ default), wY N d * G y := by
  classical
  have e1 : ∀ ys, ysW N d ys * G (yOf N ys) =
      Pr{let x ← ysDist N}[x = ys] * (if StepWT.digestsOf ys = d then G (yOf N ys) else 0) := by
    intro ys
    unfold ysW ysP
    split_ifs <;> simp
  simp_rw [e1]
  rw [ysDist_eq, PcsQuotient.EndToEnd.tsum_map]
  simp_rw [prEvent_ysL, yOf_toArr]
  have hsupp : Function.support (fun l : List (List KeccakState) ↦
      (if l.length = N ∧ ∀ r ∈ l, r.length = 4 then cY N else 0) *
        (if StepWT.digestsOf (toArr l) = d then G (yOfL N l) else 0)) ⊆ Set.range (ofYsL (N := N)) := by
    intro l hl
    by_cases h : l.length = N ∧ ∀ r ∈ l, r.length = 4
    · exact ⟨yOfL N l, ofYsL_yOfL N l h⟩
    · exact absurd (by simp [h]) hl
  rw [← (ofYsL_injective N).tsum_eq hsupp, tsum_fintype]
  have hsh : ∀ y : Y4 N, ((ofYsL y).length = N ∧ ∀ r ∈ ofYsL y, r.length = 4) ↔ True :=
    fun y ↦ iff_true_intro (shaped_ofYsL y)
  simp only [hsh, ite_true, yOfL_ofYsL, digests_iff]
  rw [ysSet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [ysSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, IsEmpty.forall_iff,
    implies_true, and_true, wY]
  by_cases hs : d.size = N <;> by_cases hg : keccakChain.digests y = dgOf N d <;> simp [hs, hg]

/-! ### The simulator's oracle as `pImpl` -/

/-- **The simulator's oracle is `pImpl` on its programmed edges.** -/
theorem run_progOracle_pImpl {α : Type} (X : OracleComp RandomPermutationOracles α) (E : Edges)
    (V : PermutationEdges KeccakState) :
    (simulateQ progOracle X).run (E, V) = (fun p ↦ (p.1, (p.2, V))) <$> (simulateQ (pImpl V) X).run E := by
  induction X using OracleComp.inductionOn generalizing E with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    have ht : (progOracle t).run (E, V) = (fun p ↦ (p.1, (p.2, V))) <$> (pImpl V t).run E := by
      rcases t with n | q
      · show (fun u ↦ (u, (E, V))) <$> _ = (fun p ↦ (p.1, (p.2, V))) <$> ((fun u ↦ (u, E)) <$> _)
        rw [Functor.map_map]
      · rfl
    rw [ht, bind_map_left]
    exact bind_congr fun p ↦ ih p.1 p.2

/-! ### The two runs -/

variable (L : V5zCore.Layout)

/-- **The leaves of a table** (its word's rows). -/
def rowOf (t : Array K) : Fin (2 ^ height L.n) → List K := fun i ↦ stackWordFast L.n logInvRate t i.val

/-- **The prover on a table** with the committed levels, as a model computation. -/
def proverOf (levels : List (Array Digest)) (c : Commitment) (claim : Claim) (t : Array K) :
    OracleComp RandomPermutationOracles (Option Compile.Proof) :=
  proveClaimWith queryPermutation nonceFuel ⟨height L.n, stackWordFast L.n logInvRate t, levels.toArray⟩ t c claim

theorem prover_sim (levels : List (Array Digest)) (c : Commitment) (claim : Claim) (t : Array K) :
    proveClaimWith simPerm nonceFuel ⟨height L.n, stackWordFast L.n logInvRate t, levels.toArray⟩ t c claim =
      simulateQ progOracle (proverOf L levels c claim t) :=
  (proveClaimWith_hom (simHom progOracle) queryPermutation _ _ _ _ _).symm

/-- **`programLeaves` is `allChains`.** -/
theorem programLeaves_run (N : ℕ) (word : Compile.Word) (ys : Array (Array KeccakState)) (s : SimState) :
    (programLeaves N word ys).run s =
      pure ((), (s.1, allChains keccakChain (fun i : Fin N ↦ word i.val) (yOf N ys) ++ s.2)) := by
  rw [programLeaves, StateT.run_modify]
  congr 3
  simp only [allChains, yOf]
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  rfl

variable {σ : Type}

/-- The programmed edges of every leaf. -/
def allE (w : SimPre) (t : Array K) : PermutationEdges KeccakState :=
  allChains keccakChain (rowOf L t) (yOf (2 ^ height L.n) w.ys)

/-- **`allRun`'s probability**: the prover against every leaf programmed, then `post`. -/
theorem allP_eq (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (w : SimPre) (st : σ)
    (c : Commitment) (claim : Claim) (E : Edges) (V : PermutationEdges KeccakState) (t : Array K) :
    allP L post w st c claim (E, V) t =
      Pr{let b ← (simulateQ (pImpl (allE L w t ++ V)) (proverOf L w.levels c claim t)).run E >>=
        fun p ↦ Prod.fst <$> (liftSim (post st p.1)).run (p.2, allE L w t ++ V)}[b = true] := by
  unfold allP allRun
  rw [StateT.run'_eq, StateT.run_bind, programLeaves_run, pure_bind, StateT.run_bind, prover_sim,
    run_progOracle_pImpl, bind_map_left, map_bind]
  rfl

/-- **`midRun`'s probability**: the prover against none programmed, then `post` with every leaf programmed. -/
theorem midP_eq (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (w : SimPre) (st : σ)
    (c : Commitment) (claim : Claim) (E : Edges) (V : PermutationEdges KeccakState) (t : Array K) :
    midP L post w st c claim (E, V) t =
      Pr{let b ← (simulateQ (pImpl V) (proverOf L w.levels c claim t)).run E >>=
        fun p ↦ Prod.fst <$> (liftSim (post st p.1)).run (p.2, allE L w t ++ V)}[b = true] := by
  unfold midP midRun
  rw [StateT.run'_eq, StateT.run_bind, prover_sim, run_progOracle_pImpl, bind_map_left, map_bind]
  refine congrArg (fun X : ProbComp Bool ↦ Pr{let b ← X}[b = true]) (bind_congr fun p ↦ ?_)
  rw [StateT.run_bind, programLeaves_run, pure_bind]
  rfl

/-- The prover's expected `openCost` with no leaf opened. -/
def proverCost (w : SimPre) (c : Commitment) (claim : Claim) (E : Edges) (V : PermutationEdges KeccakState)
    (t : Array K) : ℝ≥0∞ :=
  expCost (pImpl V) (openCost keccakChain (rowOf L t) (yOf (2 ^ height L.n) w.ys) ∅ V)
    (proverOf L w.levels c claim t) E

theorem close_prover (w : SimPre) (c : Commitment) (claim : Claim) (E : Edges) (V : PermutationEdges KeccakState)
    (t : Array K) :
    CloseF ((simulateQ (pImpl (allE L w t ++ V)) (proverOf L w.levels c claim t)).run E)
      ((simulateQ (pImpl V) (proverOf L w.levels c claim t)).run E) (proverCost L w c claim E V t) := by
  have h := close_run_open keccakChain (rowOf L t) (yOf (2 ^ height L.n) w.ys) ∅ V (proverOf L w.levels c claim t) E
  rw [openChains_empty, List.nil_append] at h
  exact h

/-- **The two runs are within the prover's expected cost**, `allRun` against `midRun`. -/
theorem allP_le (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (w : SimPre) (st : σ)
    (c : Commitment) (claim : Claim) (E : Edges) (V : PermutationEdges KeccakState) (t : Array K) :
    allP L post w st c claim (E, V) t ≤ midP L post w st c claim (E, V) t + proverCost L w c claim E V t := by
  rw [allP_eq, midP_eq]
  exact ((close_prover L w c claim E V t).bind_right _).prEvent_le (· = true)

/-- **The other way.** -/
theorem midP_le (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (w : SimPre) (st : σ)
    (c : Commitment) (claim : Claim) (E : Edges) (V : PermutationEdges KeccakState) (t : Array K) :
    midP L post w st c claim (E, V) t ≤ allP L post w st c claim (E, V) t + proverCost L w c claim E V t := by
  rw [allP_eq, midP_eq]
  exact ((MerkleHide.CloseF.symm (close_prover L w c claim E V t)).bind_right _).prEvent_le (· = true)

/-! ### The prover's calls -/

theorem qca_absorbWith_inv (n : ℕ) : ∀ (s : KeccakState) (d : List UInt8),
    QueryCostAtMost (absorbWith queryPermutation n s d) (invCost (S := KeccakState)) 0 := by
  induction n with
  | zero =>
    intro s d
    simp only [absorbWith]
    unfold absorbBlockWith queryPermutation
    exact isWeightBound_query (invCost (S := KeccakState)) _
  | succ n ih =>
    intro s d
    simp only [absorbWith]
    refine (QueryCostAtMost.bind (b := 0)
      (?_ : QueryCostAtMost (absorbBlockWith queryPermutation s (List.take rate d)) (invCost (S := KeccakState)) 0)
      fun s' ↦ ih s' (List.drop rate d)).mono le_rfl
    unfold absorbBlockWith queryPermutation
    exact isWeightBound_query (invCost (S := KeccakState)) _

open LeanVM.Protocol.Compile.Rom (implH implF) in
open V5zCore.PlainZkTable (implR) in
/-- **The prover makes no inverse call.** -/
theorem fwd_prover (tree : Tree) (t : Array K) (c : Commitment) (cl : Claim) :
    QueryCostAtMost (proveClaimWith queryPermutation nonceFuel tree t c cl) (invCost (S := KeccakState)) 0 := by
  rw [E2ECompleteness.Pcs.proveClaimWith_eqH, show keccak256With queryPermutation = implH implR from rfl,
    show queryPermutation = implF implR from rfl, ← E2ECompleteness.Pcs.simulateQ_proveClaimWithH]
  refine isWeightBound_simulateQ implR (fun _ ↦ 0) (invCost (S := KeccakState)) (fun t ↦ ?_) (qca_zero _)
  rcases t with x | s
  · simp only [implR, KeccakHash.keccak256With]
    exact ((qca_absorbWith_inv _ _ _).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _).mono le_rfl
  · exact isWeightBound_query (invCost (S := KeccakState)) _

open LeanVM.Protocol.Compile.Rom (implH implF) in
open V5zCore.PlainZkTable (implR qpo blk) in
/-- **An opening of a claim of at most `n` coordinates makes at most `qpo n` calls of `π`** (any `n`). -/
theorem queryCost_prover (n : ℕ) (tree : Tree) (t : Array K) (c : Commitment) (cl : Claim)
    (hv : cl.point.length ≤ n) :
    QueryCostAtMost (proveClaimWith queryPermutation nonceFuel tree t c cl) permutationCallCost (qpo n) := by
  rw [E2ECompleteness.Pcs.proveClaimWith_eqH, show keccak256With queryPermutation = implH implR from rfl,
    show queryPermutation = implF implR from rfl, ← E2ECompleteness.Pcs.simulateQ_proveClaimWithH]
  exact isWeightBound_simulateQ implR LeanVM.Rpm.hashBlocks permutationCallCost queryCost_implR
    (E2ECompleteness.Pcs.Cost.cost_proveClaimWithH nonceFuel tree t c cl n (blk n) hv (by unfold blk; omega))

theorem pCost_eq : pCost (S := KeccakState) = permutationCallCost := by
  funext t
  rcases t with _ | _ <;> rfl

/-! ### `ProverSwap` -/

/-- **The prover's first-block hits are rare**: for any data `D'`, commitment rest `q` (levels, root, `z` with
`Surj`), answer `o`, good claim of at most `L.n` coordinates, the permutation's own edges `E₀` and programmed edges
`V`, the expected number of the prover's calls at a leaf's first input `start (row i)` (`startCost`) along its run
against `pImpl V` from `E₀` (no leaf of this table programmed), averaged over the masks of the fibre `fib L D' z o`,
is at most `δ`. -/
def StartFree (good : List E → Prop) (δ : ℝ≥0∞) : Prop :=
  ∀ (D' : Fin L.dataDim → K) (q : List (Array Digest) × Digest × List E) (o : E) (claim : Claim) (E₀ : Edges)
    (V : PermutationEdges KeccakState), Surj L q.2.2 → good claim.point → claim.point.length ≤ L.n →
    ∑ m ∈ fib L D' q.2.2 o, μm L m *
        expCost (pImpl V) (startCost keccakChain (rowOf L (L.table D' m).toArray))
          (proverOf L q.1 ⟨q.2.1, o⟩ claim (L.table D' m).toArray) E₀ ≤
      δ * ∑ m ∈ fib L D' q.2.2 o, μm L m

/-- **The chain answers' share a call** at Keccak-f[1600] with `N` leaves:
`N (3 · 2^-1600) + N (3 · 2^-1600 + 2^-1344)`. -/
def betaK (N : ℕ) : ℝ≥0∞ := betaY KeccakState N 3 (2 ^ 1344)

theorem betaK_eq (N : ℕ) :
    betaK N = N * (3 * (2 ^ 1600 : ℝ≥0∞)⁻¹) + N * (3 * (2 ^ 1600 : ℝ≥0∞)⁻¹ + (2 ^ 1344 : ℝ≥0∞)⁻¹) := by
  unfold betaK betaY
  rw [card_keccakState]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- **The prover's expected cost, averaged over the chain answers**: at most `Wys · (its first-block hits) +
qpo n · βK · Wys`, `Wys` the chain answers' mass. -/
theorem tsum_proverCost_le (d : Array Digest) (q : List (Array Digest) × Digest × List E) (c : Commitment)
    (claim : Claim) (hl : claim.point.length ≤ L.n) (E₀ : Edges) (V : PermutationEdges KeccakState) (t : Array K) :
    ∑' ys, ysW (2 ^ height L.n) d ys * proverCost L (mkPre ys q) c claim E₀ V t ≤
      (∑' ys, ysW (2 ^ height L.n) d ys) *
          expCost (pImpl V) (startCost keccakChain (rowOf L t)) (proverOf L q.1 c claim t) E₀ +
        V5zCore.PlainZkTable.qpo L.n * (betaK (2 ^ height L.n) * ∑' ys, ysW (2 ^ height L.n) d ys) := by
  classical
  set N := 2 ^ height L.n
  set P := proverOf L q.1 c claim t
  have hfwd : QueryCostAtMost P (invCost (S := KeccakState)) 0 := fwd_prover _ _ _ _
  have hQ : QueryCostAtMost P (pCost (S := KeccakState)) (V5zCore.PlainZkTable.qpo L.n) := by
    rw [pCost_eq]
    exact queryCost_prover L.n _ _ _ _ hl
  -- each run: the first-block hits plus the chain answers' cost
  have h1 : ∀ ys, proverCost L (mkPre ys q) c claim E₀ V t ≤
      expCost (pImpl V) (startCost keccakChain (rowOf L t)) P E₀ +
        expCost (pImpl V) (yCost keccakChain (rowOf L t) (yOf N ys) V) P E₀ := by
    intro ys
    rw [← expCost_add]
    exact expCost_mono_fwd _ _ _ (fun t' E' ht ↦ openCost_le _ _ _ _ t' E' ht) P hfwd E₀
  -- the chain answers' cost averaged
  have h2 : ∑' ys, ysW N d ys * expCost (pImpl V) (yCost keccakChain (rowOf L t) (yOf N ys) V) P E₀ ≤
      V5zCore.PlainZkTable.qpo L.n * (betaK N * ∑' ys, ysW N d ys) := by
    rw [tsum_expCost]
    refine expCost_le_fwd _ _ pCost _ (fun t' E' ht ↦ ?_) P hfwd _ hQ E₀
    have hW : ∑' ys, ysW N d ys = ∑ y ∈ ysSet keccakChain (dgOf N d) ∅ (fun _ _ ↦ default), wY N d := by
      have := tsum_ysW N d fun _ ↦ 1
      simpa using this
    rw [tsum_ysW N d fun y ↦ yCost keccakChain (rowOf L t) y V t' E', hW, ← mul_assoc]
    exact sum_yCost_le keccakChain next_injective (2 ^ 1344) (by positivity) card_out_fibre (rowOf L t)
      (dgOf N d) _ (wY N d) V t' E'
  calc ∑' ys, ysW N d ys * proverCost L (mkPre ys q) c claim E₀ V t
      ≤ ∑' ys, ysW N d ys * (expCost (pImpl V) (startCost keccakChain (rowOf L t)) P E₀ +
          expCost (pImpl V) (yCost keccakChain (rowOf L t) (yOf N ys) V) P E₀) :=
        ENNReal.tsum_le_tsum fun ys ↦ by gcongr; exact h1 ys
    _ = (∑' ys, ysW N d ys) * expCost (pImpl V) (startCost keccakChain (rowOf L t)) P E₀ +
          ∑' ys, ysW N d ys * expCost (pImpl V) (yCost keccakChain (rowOf L t) (yOf N ys) V) P E₀ := by
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    _ ≤ _ := by gcongr

/-- **`ProverSwap` from the prover's first-block hits**: within `δ + qpo n · βK N`, `N = 2^(height n)`. -/
theorem proverSwap_of (good : List E → Prop)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (δ : ℝ≥0∞)
    (h : StartFree L good δ) :
    ProverSwap L good post (δ + V5zCore.PlainZkTable.qpo L.n * betaK (2 ^ height L.n)) := by
  intro D' d q o st claim s hs hg hl
  obtain ⟨E₀, V⟩ := s
  set N := 2 ^ height L.n
  set c : Commitment := ⟨q.2.1, o⟩
  set W := ∑' ys, ysW N d ys
  set M := ∑ m ∈ fib L D' q.2.2 o, μm L m
  let tb : (Fin L.maskDim → K) → Array K := fun m ↦ (L.table D' m).toArray
  let A : (Fin L.maskDim → K) → ℝ≥0∞ := fun m ↦
    expCost (pImpl V) (startCost keccakChain (rowOf L (tb m))) (proverOf L q.1 c claim (tb m)) E₀
  -- the costs, averaged
  have hcost : ∑' ys, ysW N d ys * ∑ m ∈ fib L D' q.2.2 o, μm L m *
      proverCost L (mkPre ys q) c claim E₀ V (tb m) ≤
      (δ + V5zCore.PlainZkTable.qpo L.n * betaK N) * massFib L D' d q o := by
    calc ∑' ys, ysW N d ys * ∑ m ∈ fib L D' q.2.2 o, μm L m * proverCost L (mkPre ys q) c claim E₀ V (tb m)
        = ∑ m ∈ fib L D' q.2.2 o, μm L m * ∑' ys, ysW N d ys * proverCost L (mkPre ys q) c claim E₀ V (tb m) := by
          simp_rw [Finset.mul_sum, ← ENNReal.tsum_mul_left]
          rw [← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
          refine tsum_congr fun ys ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          ring
      _ ≤ ∑ m ∈ fib L D' q.2.2 o, μm L m *
            (W * A m + V5zCore.PlainZkTable.qpo L.n * (betaK N * W)) :=
          Finset.sum_le_sum fun m _ ↦ by
            gcongr
            exact tsum_proverCost_le L d q c claim hl E₀ V (tb m)
      _ = W * ∑ m ∈ fib L D' q.2.2 o, μm L m * A m + V5zCore.PlainZkTable.qpo L.n * betaK N * (W * M) := by
          rw [Finset.sum_congr rfl fun m _ ↦ mul_add (μm L m) _ _, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
          · rw [← Finset.sum_mul]
            show M * _ = _
            ring
      _ ≤ W * (δ * M) + V5zCore.PlainZkTable.qpo L.n * betaK N * (W * M) := by
          gcongr
          exact h D' q o claim E₀ V hs hg hl
      _ = (δ + V5zCore.PlainZkTable.qpo L.n * betaK N) * massFib L D' d q o := by
          show _ = _ * (W * M)
          ring
  have hsplit : ∀ (f g : SimPre → Array K → ℝ≥0∞),
      (∀ ys m, f (mkPre ys q) (tb m) ≤ g (mkPre ys q) (tb m) + proverCost L (mkPre ys q) c claim E₀ V (tb m)) →
      avgFib L D' d q o f ≤ avgFib L D' d q o g + (δ + V5zCore.PlainZkTable.qpo L.n * betaK N) *
        massFib L D' d q o := by
    intro f g hfg
    unfold avgFib
    calc ∑' ys, ysW N d ys * ∑ m ∈ fib L D' q.2.2 o, μm L m * f (mkPre ys q) (tb m)
        ≤ ∑' ys, ysW N d ys * ∑ m ∈ fib L D' q.2.2 o, μm L m *
            (g (mkPre ys q) (tb m) + proverCost L (mkPre ys q) c claim E₀ V (tb m)) :=
          ENNReal.tsum_le_tsum fun ys ↦ by
            gcongr with m
            exact hfg ys m
      _ = ∑' ys, ysW N d ys * ∑ m ∈ fib L D' q.2.2 o, μm L m * g (mkPre ys q) (tb m) +
            ∑' ys, ysW N d ys * ∑ m ∈ fib L D' q.2.2 o, μm L m *
              proverCost L (mkPre ys q) c claim E₀ V (tb m) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
          rw [ENNReal.tsum_add]
      _ ≤ _ := by gcongr
  exact ⟨hsplit _ _ fun ys m ↦ allP_le L post (mkPre ys q) st c claim E₀ V (tb m),
    hsplit _ _ fun ys m ↦ midP_le L post (mkPre ys q) st c claim E₀ V (tb m)⟩

/-- **`ProverSwap` is monotone** in its bound. -/
theorem proverSwap_mono {good : List E → Prop}
    {post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool} {ε ε' : ℝ≥0∞}
    (h : ProverSwap L good post ε) (hε : ε ≤ ε') : ProverSwap L good post ε' := by
  intro D' d q o st claim s hs hg hl
  obtain ⟨h₁, h₂⟩ := h D' d q o st claim s hs hg hl
  exact ⟨h₁.trans (by gcongr), h₂.trans (by gcongr)⟩

/-- **`LeafSwap` from the first-block hits and `PostSwap`** (`leafSwap_of`). -/
theorem leafSwap_of_startFree (good : List E → Prop) (rev : RevF L)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) {δ ε₂ : ℝ≥0∞}
    (h₁ : StartFree L good δ) (h₂ : PostSwap L good rev post ε₂) :
    LeafSwap L good rev post (δ + V5zCore.PlainZkTable.qpo L.n * betaK (2 ^ height L.n) + ε₂) :=
  leafSwap_of L good rev post (proverSwap_of L good post δ h₁) h₂

/-! ### The deployed layouts -/

open V5zCore.PlainZkTable (two_pow_mul_inv two_pow_inv_le) in
/-- **The chain answers' share a call in numbers**: at most `2^-1319` at `N ≤ 2^23` leaves. -/
theorem betaK_le {N : ℕ} (hN : N ≤ 2 ^ 23) : betaK N ≤ (2 ^ 1319)⁻¹ := by
  have hN' : (N : ℝ≥0∞) ≤ 2 ^ 23 := by exact_mod_cast hN
  have h3 : (3 : ℝ≥0∞) * (2 ^ 1600)⁻¹ ≤ (2 ^ 1344)⁻¹ :=
    calc (3 : ℝ≥0∞) * (2 ^ 1600)⁻¹ ≤ 2 ^ 2 * (2 ^ 1600)⁻¹ := by gcongr; norm_num
      _ = (2 ^ 1598)⁻¹ := two_pow_mul_inv (a := 2) (b := 1600) (by norm_num)
      _ ≤ (2 ^ 1344)⁻¹ := two_pow_inv_le (a := 1344) (b := 1598) (by norm_num)
  rw [betaK_eq]
  calc (N : ℝ≥0∞) * (3 * (2 ^ 1600)⁻¹) + N * (3 * (2 ^ 1600)⁻¹ + (2 ^ 1344)⁻¹)
      ≤ 2 ^ 23 * (2 ^ 1344)⁻¹ + 2 ^ 23 * ((2 ^ 1344)⁻¹ + (2 ^ 1344)⁻¹) := by gcongr
    _ = 3 * 2 ^ 23 * (2 ^ 1344)⁻¹ := by ring
    _ ≤ 2 ^ 2 * 2 ^ 23 * (2 ^ 1344)⁻¹ := by gcongr; norm_num
    _ = 2 ^ 25 * (2 ^ 1344)⁻¹ := by ring
    _ = (2 ^ 1319)⁻¹ := two_pow_mul_inv (a := 25) (b := 1344) (by norm_num)

open V5zCore.PlainZkTable (two_pow_mul_inv qpo qpo_mono qpc_add_qpo_le qp_28_lt) in
/-- **The prover's share in numbers**: `qpo n · βK (2^h) ≤ 2^-1273` at `n ≤ 28`, `h ≤ 23` (`qpo n ≤ qp 28 < 2^46`). -/
theorem qpo_betaK_le {n h : ℕ} (hn : n ≤ 28) (hh : h ≤ 23) : (qpo n : ℝ≥0∞) * betaK (2 ^ h) ≤ (2 ^ 1273)⁻¹ := by
  have hq : (qpo n : ℝ≥0∞) ≤ 2 ^ 46 := by
    have : qpo n ≤ 2 ^ 46 :=
      ((qpo_mono hn).trans ((Nat.le_add_left _ _).trans (qpc_add_qpo_le le_rfl))).trans qp_28_lt.le
    exact_mod_cast this
  calc (qpo n : ℝ≥0∞) * betaK (2 ^ h) ≤ 2 ^ 46 * (2 ^ 1319)⁻¹ := by
        gcongr
        exact betaK_le (Nat.pow_le_pow_right (by norm_num) hh)
    _ = (2 ^ 1273)⁻¹ := two_pow_mul_inv (a := 46) (b := 1319) (by norm_num)

theorem height_W : height wLayout.n = 21 := by
  unfold height
  rw [V5zCore.wLayout_n]
  rfl

theorem height_T : height tLayout.n = 23 := by
  unfold height
  rw [V5zCore.tLayout_n]
  rfl

/-- **`ProverSwap` at `W`**: within `δ + qpo 26 · 2^21 (6 · 2^-1600 + 2^-1344)`. -/
theorem proverSwap_W (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (δ : ℝ≥0∞)
    (h : StartFree wLayout goodW δ) :
    ProverSwap wLayout goodW post (δ + V5zCore.PlainZkTable.qpo 26 * betaK (2 ^ 21)) := by
  have := proverSwap_of wLayout goodW post δ h
  rwa [height_W, V5zCore.wLayout_n] at this

/-- **`ProverSwap` at `T`**: within `δ + qpo 28 · 2^23 (6 · 2^-1600 + 2^-1344)`. -/
theorem proverSwap_T (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (δ : ℝ≥0∞)
    (h : StartFree tLayout goodT δ) :
    ProverSwap tLayout goodT post (δ + V5zCore.PlainZkTable.qpo 28 * betaK (2 ^ 23)) := by
  have := proverSwap_of tLayout goodT post δ h
  rwa [height_T, V5zCore.tLayout_n] at this

/-- **`ProverSwap` at `W` in numbers**: within `δ + 2^-1273`. -/
theorem proverSwap_W' (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (δ : ℝ≥0∞)
    (h : StartFree wLayout goodW δ) : ProverSwap wLayout goodW post (δ + (2 ^ 1273)⁻¹) :=
  proverSwap_mono wLayout (proverSwap_W post δ h) (by gcongr; exact qpo_betaK_le (by norm_num) (by norm_num))

/-- **`ProverSwap` at `T` in numbers**: within `δ + 2^-1273`. -/
theorem proverSwap_T' (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (δ : ℝ≥0∞)
    (h : StartFree tLayout goodT δ) : ProverSwap tLayout goodT post (δ + (2 ^ 1273)⁻¹) :=
  proverSwap_mono tLayout (proverSwap_T post δ h) (by gcongr; exact qpo_betaK_le (by norm_num) (by norm_num))

end

end V5z.ProverSwap

/-- info: 'V5z.ProverSwap.proverSwap_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.ProverSwap.proverSwap_of

/-- info: 'V5z.ProverSwap.proverSwap_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.ProverSwap.proverSwap_W

/-- info: 'V5z.ProverSwap.proverSwap_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.ProverSwap.proverSwap_T

/-- info: 'V5z.ProverSwap.proverSwap_W'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.ProverSwap.proverSwap_W'

/-- info: 'V5z.ProverSwap.proverSwap_T'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.ProverSwap.proverSwap_T'

/-- info: 'V5z.ProverSwap.leafSwap_of_startFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.ProverSwap.leafSwap_of_startFree
