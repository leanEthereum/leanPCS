-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I/WP-P: `represents` and `queries` of the adaptive table game). The model is
-- leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `Statement/RandomPermutation.lean`); the honest commitment and
-- opening with Keccak-256 a call and their block counts are `E2ECompleteness.Pcs`' (`PcsWithHash.lean`,
-- `PcsCost.lean`).
import PlainZkTable.AdaptRep

/-!
# `represents` and `queries` of the adaptive table game

**`adaptOpenExp_represents`**: for `6 ≤ n ≤ 64`, any opening form `op` whose claim points have at most `len i`
coordinates, every `rev`, data `D`, environment `mid`, `post` and start edges `E₀`,

  `adaptOpenExp L op D mid post E₀ =ᵈ realExp (Γ.setup D p) (Γ.G p A) E₀ Γ.d₀ ($ᵗ _)`,

`Γ = (adaptTGame L op rev (qpc n) (qpo ∘ len) mid post).toGame` (`p`, `A` dummies), for any uniform sampler of the
mask. As `openExp_represents`: the mask first (`run'_sampleMask_bind`), the commitment and opening with Keccak-256 a
call (`adaptOpenExp_eq`), the leaves (`leafDigests_fwd`, `leaves_bind`), the rest by the two-phase replay
(`run_adaptG`, `model_eq_adaptRef`).

**`adaptGame_queries`**: the game makes at most `Qm + Qq + (qpc n + qpo V)` calls of `π`, `π⁻¹`, `mid` making
`Qm`, `post` `Qq`, every `len i ≤ V`; at `V = n ≤ 28`, `qpc n + qpo n ≤ qp n` (`qpc_add_qpo_le`), the fixed-point
game's count: `qp 26, qp 28 < 2^46`.

**The opening forms** (`I`, `op`, `len`):

* `claimOp`: the environment's commitment and claim, opened as given (`ZK5End.StepWT`'s real world,
  `simOpen (.real tree table) c claim`); `len` the claim's length (represents only: no uniform bound);
* `bclaimOp`: the same with the claim's point of at most `n` coordinates (`BClaim`), `len = n`;
* `pointOp`: a data point `p`, the claim `(com, point p, the table's value there)` (`openExp`'s, at a point chosen
  after the commitment), `len = n`.

The deployed layouts: `adaptRepresents_W`, `adaptRepresents_T` (any form), `adaptQueries_W`, `adaptQueries_T`
(`bclaimOp`, `pointOp`: at most `Qm + Qq + qp n`).
-/

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Prover (Tree levelsWithHash leafDigestsWithHash stackWordFast)
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open PcsQuotient E2ECompleteness.Pcs
open LeanVM.Protocol.Compile.Rom (implH implF)
open scoped ENNReal

noncomputable section

/-! ## The prover's calls in each phase -/

/-- **The commitment's calls after the leaf digests**: level 0's nodes and the out-of-domain point. -/
def qpc (n : ℕ) : ℕ := 2 ^ (n - laneFold + logInvRate) + n

/-- The blocks of the opening's IV for a claim of `v` coordinates (`82 + 24 v < 136 · blk v`). -/
def blk (v : ℕ) : ℕ := (82 + 24 * v) / 136 + 1

/-- **The opening's calls** for a claim of at most `v` coordinates: its IV, seed, the root's two absorptions, its
out-of-domain point, the WHIR runner (`cost_proveClaimWithH`). -/
def qpo (v : ℕ) : ℕ :=
  blk v + 1 + 2 + v + Cost.whirQ * Cost.blockFactor LeanVM.Protocol.Verifier.costHeight nonceFuel

theorem qpo_mono {v w : ℕ} (h : v ≤ w) : qpo v ≤ qpo w := by
  unfold qpo blk
  omega

/-- **The two phases are the one-shot prover's count** at `n ≤ 28` coordinates. -/
theorem qpc_add_qpo_le {n : ℕ} (hn : n ≤ 28) : qpc n + qpo n ≤ qp n := by
  unfold qpc qpo qp blk
  omega

variable (L : Layout)

theorem qc_commitH (t : Table L.n) (arr : Array Digest) : Cost.QC (commitH L t arr) (qpc L.n) := by
  unfold commitH qpc
  exact (Cost.qc_levels _ arr).bind_le (fun _ ↦ (Cost.qc_oodPointWithH _ _).bind_le (fun _ ↦ Cost.qc_pure _ 0)
    le_rfl) (by omega)

/-- **The commitment phase makes at most `qpc n` calls of `π`.** -/
theorem queryCost_commitP (t : Table L.n) (dg : Fin (nLeaves L) → Digest) :
    QueryCostAtMost (commitP L t dg) (fun _ ↦ 1) (qpc L.n) :=
  Common.isWeightBound_simulateQ implP LeanVM.Rpm.hashBlocks (fun _ ↦ 1) queryCost_implP (qc_commitH L t _)

/-- **The opening phase makes at most `qpo v` calls of `π`**, its claim's point of at most `v` coordinates. -/
theorem queryCost_openP {I : Type} (op : Table L.n → Commitment → I → Commitment × Claim) (t : Table L.n)
    (a : Tree × Commitment) (i : I) {v : ℕ} (hv : (op t a.2 i).2.point.length ≤ v) :
    QueryCostAtMost (openP L op t a i) (fun _ ↦ 1) (qpo v) :=
  Common.isWeightBound_simulateQ implP LeanVM.Rpm.hashBlocks (fun _ ↦ 1) queryCost_implP
    (Cost.cost_proveClaimWithH nonceFuel a.1 t.toArray _ _ v (blk v) hv (by unfold blk; omega))

/-! ## The real experiment, Keccak-256 a call -/

section Exp

variable {I σ : Type} (op : Table L.n → Commitment → I → Commitment × Claim)
  (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × I)))
  (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)

/-- **The adaptive experiment after the leaf digests** `arr`: the commitment, `mid`, the opening, `post`. -/
def adaptPost (t : Table L.n) (arr : Array Digest) : OracleComp RandomPermutationOracles Bool :=
  simulateQ implR (commitH L t arr) >>= fun a ↦ mid a.2 >>= fun e ↦ match e with
    | .inl b => pure b
    | .inr (st, i) => simulateQ implR (openH L t a.1 (op t a.2 i).1 (op t a.2 i).2) >>= post st

/-- **The adaptive experiment after the mask**: level 0's leaf digests, then `adaptPost`. -/
def adaptBodyR (D : Fin L.dataDim → K) (r : Fin L.maskDim → K) : OracleComp RandomPermutationOracles Bool :=
  leafDigestsWithHash (keccak256With queryPermutation) (L.n - laneFold + logInvRate)
      (stackWordFast L.n logInvRate (L.table D r).toArray) >>= adaptPost L op mid post (L.table D r)

theorem adaptOpenExp_eq (D : Fin L.dataDim → K) (E₀ : PermutationEdges KeccakState) :
    adaptOpenExp L op D mid post E₀ =
      (simulateQ lazyRandomPermutationOracles (L.sampleMask >>= adaptBodyR L op mid post D)).run' E₀ := by
  unfold adaptOpenExp adaptBodyR adaptPost
  congr 2
  refine bind_congr fun r ↦ ?_
  simp only [commitmentWith_eqH, proveClaimWith_eqH, commitmentWithH, commitWithH,
    LeanVM.Prover.buildTreeWithHash, commitH, openH, simulateQ_bind, LeanVM.Protocol.Compile.simulateQ_levelsM,
    simulateQ_oodPointWithH, simulateQ_proveClaimWithH, simulateQ_pure, bind_assoc, pure_bind]
  rfl

/-- **The mask leaves the permutation alone**, from any edges. -/
theorem run'_sampleMask_bind {α : Type} (f : (Fin L.maskDim → K) → OracleComp RandomPermutationOracles α)
    (E₀ : PermutationEdges KeccakState) :
    (simulateQ lazyRandomPermutationOracles (L.sampleMask >>= f)).run' E₀ =
      sampP L.maskDim >>= fun r ↦ (simulateQ lazyRandomPermutationOracles (f r)).run' E₀ := by
  unfold Layout.sampleMask sampP
  simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind, run_mapM_coinWord,
    bind_map_left, map_bind]

/-- **After the leaf digests, the model's run is the reference run** of the two phases. -/
theorem model_eq_adaptRef (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (E : PermutationEdges KeccakState) :
    (simulateQ lazyRandomPermutationOracles (adaptPost L op mid post t (Array.ofFn dg))).run' E =
      adaptRef (commitP L t dg) Prod.snd (fun a i ↦ openP L op t a i) mid post E := by
  unfold adaptRef adaptPost commitP openP
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, simulateQ_implR, map_bind]
  refine bind_congr fun p ↦ ?_
  rw [simulateQ_bind, StateT.run_bind, map_bind]
  refine bind_congr fun q ↦ ?_
  obtain ⟨e, E₂⟩ := q
  rcases e with b | ⟨st, i⟩
  · simp
  · simp only
    rw [simulateQ_bind, StateT.run_bind, simulateQ_implR, map_bind]
    refine bind_congr fun u ↦ ?_
    rw [StateT.run'_eq]

end Exp

/-! ## `represents` -/

section Rep

variable {I σ : Type} (op : Table L.n → Commitment → I → Commitment × Claim) (len : I → ℕ)
  (rev : I → Option Compile.Proof → Finset (Fin (nLeaves L)))
  (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × I)))
  (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)

/-- **The adaptive game of the opening form `op`**: `adaptTGame` driven `qpc n` calls to the commitment and
`qpo (len i)` to the opening of the input `i`. -/
abbrev adaptGame : Game L :=
  (adaptTGame L op rev (qpc L.n) (fun i ↦ qpo (len i)) mid post).toGame

/-- **One mask**: the adaptive experiment's run is the real game's, from any edges. -/
theorem run_adaptBodyR (hn6 : 6 ≤ L.n) (hn : L.n ≤ 64) (hlen : ∀ t com i, (op t com i).2.point.length ≤ len i)
    (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) (E₀ : PermutationEdges KeccakState)
    (r : Fin L.maskDim → K) :
    (simulateQ lazyRandomPermutationOracles (adaptBodyR L op mid post D r)).run' E₀ =
      realRun ((adaptGame L op len rev mid post).setup D p) ((adaptGame L op len rev mid post).G p A) E₀
        (adaptGame L op len rev mid post).d₀ r := by
  set Γ := adaptGame L op len rev mid post
  have hht : 2 ^ (L.n - laneFold + logInvRate) = nLeaves L := by
    unfold nLeaves
    congr 1
    simp only [laneFold, logInvRate]
    omega
  have hrow := stackWordFast_rowOf L (by omega) D r
  have hlen' : ∀ i, (rowOf L D r i).length = 64 := length_rowOf L D r
  unfold realRun
  rw [show (Γ.setup D p).chain = keccakChain from rfl, show (Γ.setup D p).row r = rowOf L D r from rfl,
    leaves_bind]
  unfold adaptBodyR
  rw [← run'_liftComp (Γ.setup D p).data r _ E₀ Γ.d₀, liftComp_bind, liftComp_leafDigests,
    leafDigests_fwd _ hht _ _ (fun i ↦ hrow i) hlen', bind_map_left]
  rw [mapM_bind_congr_len _ (K' := fun ds ↦ liftComp (adaptPost L op mid post (L.table D r)
      (Array.ofFn fun j : Fin (nLeaves L) ↦ ds.getD j.val default)) _) _ fun ds hds ↦ by
    rw [← List.toArray_ofFn, ofFn_getD ds _ (by simpa using hds)]]
  refine run'_bind_congr _ _ (fun ds s ↦ ?_) _
  obtain ⟨E, d⟩ := s
  rw [run'_liftComp, model_eq_adaptRef]
  exact (run_adaptG (Ω := Fin L.maskDim → K) (fun r' ↦ commitP L (L.table D r')) Prod.snd
    (fun r' _ a i ↦ openP L op (L.table D r') a i) rev r (qpc L.n) (fun i ↦ qpo (len i)) mid post
    (fun dg ↦ queryCost_commitP L _ dg) (fun _ a i ↦ queryCost_openP L op _ a i (hlen _ _ _))
    (fun j ↦ ds.getD j.val default) E d).symm

/-- **`represents`, adaptively**: the adaptive opening experiment from the edges `E₀` is the real game of
`adaptGame`, the mask uniform. -/
theorem adaptOpenExp_represents (hn6 : 6 ≤ L.n) (hn : L.n ≤ 64) (hlen : ∀ t com i, (op t com i).2.point.length ≤ len i)
    [SampleableType (Fin L.maskDim → K)] (D : Fin L.dataDim → K) (p : Fin L.dv → E)
    (A : Layout.OpeningDistinguisher) (E₀ : PermutationEdges KeccakState) :
    adaptOpenExp L op D mid post E₀ =ᵈ
      realExp ((adaptGame L op len rev mid post).setup D p) ((adaptGame L op len rev mid post).G p A) E₀
        (adaptGame L op len rev mid post).d₀ ($ᵗ _) := by
  rw [adaptOpenExp_eq, run'_sampleMask_bind]
  simp only [run_adaptBodyR L op len rev mid post hn6 hn hlen D p A E₀]
  exact EvalDistEq.bind (sampP_uniform L.maskDim) fun r ↦ EvalDistEq.refl _

/-- `represents`, as probabilities. -/
theorem adaptOpenExp_represents_pr (hn6 : 6 ≤ L.n) (hn : L.n ≤ 64) (hlen : ∀ t com i, (op t com i).2.point.length ≤ len i)
    [SampleableType (Fin L.maskDim → K)] (D : Fin L.dataDim → K) (p : Fin L.dv → E)
    (A : Layout.OpeningDistinguisher) (E₀ : PermutationEdges KeccakState) :
    Pr{let b ← adaptOpenExp L op D mid post E₀}[b = true] =
      Pr{let b ← (realExp ((adaptGame L op len rev mid post).setup D p) ((adaptGame L op len rev mid post).G p A)
        E₀ (adaptGame L op len rev mid post).d₀ ($ᵗ _))}[b = true] :=
  (adaptOpenExp_represents L op len rev mid post hn6 hn hlen D p A E₀).prEvent_eq _

/-! ## `queries` -/

/-- **`queries`, adaptively**: at most `Qm + Qq + (qpc n + qpo V)` calls of `π`, `π⁻¹`, every `len i ≤ V`. -/
theorem adaptGame_queries {V Qm Qq : ℕ} (hV : ∀ i, len i ≤ V)
    (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Qm)
    (hpost : ∀ st o, QueryCostAtMost (post st o) permutationCallCost Qq) (p : Fin L.dv → E)
    (A : Layout.OpeningDistinguisher) (dg : Fin (nLeaves L) → Digest) :
    QueryCostAtMost ((adaptGame L op len rev mid post).G p A dg)
      (permCost (S := KeccakState) (DQ := (adaptGame L op len rev mid post).DQ)
        (DA := (adaptGame L op len rev mid post).DA)) (Qm + Qq + (qpc L.n + qpo V)) :=
  (queryCost_adaptG (qpc L.n) (fun i ↦ qpo (len i)) (fun i ↦ qpo_mono (hV i)) mid post hmid hpost dg).mono
    (by omega)

/-- **`queries` at `V = n ≤ 28`**: at most `Qm + Qq + qp n`, the fixed-point game's count. -/
theorem adaptGame_queries_qp (hn : L.n ≤ 28) {Qm Qq : ℕ} (hV : ∀ i, len i ≤ L.n)
    (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Qm)
    (hpost : ∀ st o, QueryCostAtMost (post st o) permutationCallCost Qq) (p : Fin L.dv → E)
    (A : Layout.OpeningDistinguisher) (dg : Fin (nLeaves L) → Digest) :
    QueryCostAtMost ((adaptGame L op len rev mid post).G p A dg)
      (permCost (S := KeccakState) (DQ := (adaptGame L op len rev mid post).DQ)
        (DA := (adaptGame L op len rev mid post).DA)) (Qm + Qq + qp L.n) :=
  (adaptGame_queries L op len rev mid post hV hmid hpost p A dg).mono (by have := qpc_add_qpo_le hn; omega)

end Rep

/-! ## The opening forms -/

/-- **The environment's commitment and claim, opened as given** (`ZK5End.StepWT`'s real world). -/
def claimOp : Table L.n → Commitment → Commitment × Claim → Commitment × Claim := fun _ _ i ↦ i

/-- A commitment and a claim whose point has at most `n` coordinates. -/
abbrev BClaim : Type := Commitment × {cl : Claim // cl.point.length ≤ L.n}

/-- **A bounded claim, opened as given.** -/
def bclaimOp : Table L.n → Commitment → BClaim L → Commitment × Claim := fun _ _ i ↦ (i.1, i.2.val)

/-- **A data point chosen after the commitment**, the claim's value the table's (`openExp`'s claim). -/
def pointOp : Table L.n → Commitment → (Fin L.dv → E) → Commitment × Claim := fun t com p ↦
  (com, ⟨List.ofFn (L.point p), tableEval t.toArray (List.ofFn (L.point p))⟩)

theorem claimOp_len (t : Table L.n) (com : Commitment) (i : Commitment × Claim) :
    (claimOp L t com i).2.point.length ≤ i.2.point.length := le_rfl

theorem bclaimOp_len (t : Table L.n) (com : Commitment) (i : BClaim L) :
    (bclaimOp L t com i).2.point.length ≤ L.n := i.2.property

theorem pointOp_len (t : Table L.n) (com : Commitment) (p : Fin L.dv → E) :
    (pointOp L t com p).2.point.length ≤ L.n := by
  simp [pointOp]

/-! ## The deployed layouts -/

section Deployed

variable {I σ : Type} (rev : I → Option Compile.Proof → Finset (Fin (nLeaves wLayout)))
  (revT : I → Option Compile.Proof → Finset (Fin (nLeaves tLayout)))
  (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × I)))
  (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)

/-- **`represents` for `W`, adaptively** (`2^26` words), any opening form. -/
theorem adaptRepresents_W (op : Table wLayout.n → Commitment → I → Commitment × Claim) (len : I → ℕ)
    (hlen : ∀ t com i, (op t com i).2.point.length ≤ len i) [SampleableType (Fin wLayout.maskDim → K)]
    (D : Fin wLayout.dataDim → K) (p : Fin wLayout.dv → E) (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) :
    adaptOpenExp wLayout op D mid post E₀ =ᵈ
      realExp ((adaptGame wLayout op len rev mid post).setup D p) ((adaptGame wLayout op len rev mid post).G p A)
        E₀ (adaptGame wLayout op len rev mid post).d₀ ($ᵗ _) :=
  adaptOpenExp_represents wLayout op len rev mid post (by rw [wLayout_n]; norm_num) (by rw [wLayout_n]; norm_num)
    hlen D p A E₀

/-- **`represents` for `T`, adaptively** (`2^28` words), any opening form. -/
theorem adaptRepresents_T (op : Table tLayout.n → Commitment → I → Commitment × Claim) (len : I → ℕ)
    (hlen : ∀ t com i, (op t com i).2.point.length ≤ len i) [SampleableType (Fin tLayout.maskDim → K)]
    (D : Fin tLayout.dataDim → K) (p : Fin tLayout.dv → E) (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) :
    adaptOpenExp tLayout op D mid post E₀ =ᵈ
      realExp ((adaptGame tLayout op len revT mid post).setup D p)
        ((adaptGame tLayout op len revT mid post).G p A) E₀ (adaptGame tLayout op len revT mid post).d₀ ($ᵗ _) :=
  adaptOpenExp_represents tLayout op len revT mid post (by rw [tLayout_n]; norm_num) (by rw [tLayout_n]; norm_num)
    hlen D p A E₀

/-- **`queries` for `W`, adaptively**: an opening form with claims of at most `26` coordinates (`bclaimOp`,
`pointOp`), at most `Qm + Qq + qp 26` calls (`qp 26 < 2^46`). -/
theorem adaptQueries_W (op : Table wLayout.n → Commitment → I → Commitment × Claim) {Qm Qq : ℕ}
    (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Qm)
    (hpost : ∀ st o, QueryCostAtMost (post st o) permutationCallCost Qq) (p : Fin wLayout.dv → E)
    (A : Layout.OpeningDistinguisher) (dg : Fin (nLeaves wLayout) → Digest) :
    QueryCostAtMost ((adaptGame wLayout op (fun _ ↦ wLayout.n) rev mid post).G p A dg)
      (permCost (S := KeccakState) (DQ := (adaptGame wLayout op (fun _ ↦ wLayout.n) rev mid post).DQ)
        (DA := (adaptGame wLayout op (fun _ ↦ wLayout.n) rev mid post).DA)) (Qm + Qq + qp wLayout.n) :=
  adaptGame_queries_qp wLayout op _ rev mid post (by rw [wLayout_n]; norm_num) (fun _ ↦ le_rfl) hmid hpost p A dg

/-- **`queries` for `T`, adaptively**: an opening form with claims of at most `28` coordinates (`bclaimOp`,
`pointOp`), at most `Qm + Qq + qp 28` calls (`qp 28 < 2^46`). -/
theorem adaptQueries_T (op : Table tLayout.n → Commitment → I → Commitment × Claim) {Qm Qq : ℕ}
    (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Qm)
    (hpost : ∀ st o, QueryCostAtMost (post st o) permutationCallCost Qq) (p : Fin tLayout.dv → E)
    (A : Layout.OpeningDistinguisher) (dg : Fin (nLeaves tLayout) → Digest) :
    QueryCostAtMost ((adaptGame tLayout op (fun _ ↦ tLayout.n) revT mid post).G p A dg)
      (permCost (S := KeccakState) (DQ := (adaptGame tLayout op (fun _ ↦ tLayout.n) revT mid post).DQ)
        (DA := (adaptGame tLayout op (fun _ ↦ tLayout.n) revT mid post).DA)) (Qm + Qq + qp tLayout.n) :=
  adaptGame_queries_qp tLayout op _ revT mid post (by rw [tLayout_n]) (fun _ ↦ le_rfl) hmid hpost p A dg

end Deployed

/-! ## Axioms -/

/-- info: 'V5zCore.PlainZkTable.adaptOpenExp_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adaptOpenExp_represents

/-- info: 'V5zCore.PlainZkTable.adaptGame_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adaptGame_queries

/-- info: 'V5zCore.PlainZkTable.adaptRepresents_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adaptRepresents_W

/-- info: 'V5zCore.PlainZkTable.adaptRepresents_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adaptRepresents_T

/-- info: 'V5zCore.PlainZkTable.adaptQueries_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adaptQueries_W

/-- info: 'V5zCore.PlainZkTable.adaptQueries_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adaptQueries_T

end

end V5zCore.PlainZkTable
