-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: `Game.Sound.represents`, `Game.Sound.queries`). The honest commitment
-- and opening are the Statement's (`commitmentWith`, `proveClaimWith`) written with Keccak-256 a call
-- (`E2ECompleteness.Pcs`: `commitmentWithH`, `proveClaimWithH`, their `…_eqH` and `simulateQ_…` lemmas, and their
-- block counts `PcsCost.lean`); the runners with a hash and their simulation lemmas are leanerVM `mumbai`'s
-- (6175f1a0, MIT OR Apache-2.0: `levelsWithHash`, `leafDigestsWithHash`, `simulateQ_levelsM`, `simulateQ_arrayMapM`,
-- `Common.simulateQ_keccak256With`, `Common.isWeightBound_simulateQ`).
import PlainZkTable.RepresentReplay
import PlainZkTable.PrefixDefs
import E2ECompleteness.PcsCost
import WhirView.Tree
import Common.PiOnly

/-!
# The opening experiment as WP-H's real game (`represents`, `queries`)

`openExp D p A` (`V5zCore.Hiding`) draws the mask in the random-permutation model, commits to the table
(`commitmentWith`), opens it at `p` (`proveClaimWith`) and runs the distinguisher. Written as WP-H's game
(`realExp`), level 0's leaves hashed first (`leaves keccakChain (rowOf L D ω)`), the rest a game `G` that reaches the
table only through a data oracle:

* **the data oracle** (`replayOracle`, a table game `repTGame`: its step reads the table): the honest prover after
  the leaf digests (`postH`: level 0's nodes, the out-of-domain point, the commitment, the opening), its calls of
  Keccak-256 and Keccak-f[1600] expanded into calls of `π` (`implP`), replayed call by call
  (`RepresentReplay.lean`);
* **the game**: drive it at most `Qp` rounds, then the distinguisher on its output.

**`represents`** (`openExp_represents`): at `6 ≤ n ≤ 28` and `Qp = qp n`, `Pr[openExp D p A] = Pr[realExp …]`, the
mask uniform (`sampP_uniform`: `sampleMask`'s `maskDim` words are uniform, and leave the permutation alone).

**`queries`** (`repTGame_queries`): the game makes at most `Q + Qp` calls of `π`, `π⁻¹`: every call of the honest
prover after the leaf digests, and the distinguisher's.

**The prover's calls** (`queryCost_post`): after the leaf digests the honest prover makes at most
`qp n = 2^(n − 5) + n + 6 + 1 + 2 + n + whirQ · blockFactor 26 2^25` calls of `π` (level 0's nodes, the
out-of-domain point, the opening's IV, sponge and WHIR run: `PcsCost.lean`'s block counts); at the deployed sizes
`qp 26 < 2^46`, `qp 28 < 2^46` (`qp_26_lt`, `qp_28_lt`). With level 0's leaves (`4 · 2^(n − 5)` calls) the whole
commitment and opening make fewer than `2^46` calls at both sizes (`qp_26_leaves_lt`, `qp_28_leaves_lt`).

`rev` (the leaves an output reveals, at each claim point) is a parameter: `represents` and `queries` hold for every
`rev`.
-/

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Prover (Tree levelsWithHash leafDigestsWithHash stackWordFast)
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open PcsQuotient E2ECompleteness.Pcs
open LeanVM.Protocol.Compile.Rom (implH implF)
open scoped ENNReal

noncomputable section

/-! ## Generic facts -/

section Generic

theorem ofFn_getD {α : Type} (l : List α) (n : ℕ) (hl : l.length = n) (d : α) :
    List.ofFn (fun j : Fin n ↦ l.getD j.val d) = l := by
  subst hl
  refine List.ext_getElem (by simp) fun j h₁ h₂ ↦ ?_
  simp [List.getD_eq_getElem?_getD]

theorem range_eq_map_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val :=
  List.ext_getElem (by simp) fun j h₁ h₂ ↦ by simp

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- A continuation after `mapM` is used only on lists of the right length. -/
theorem mapM_bind_congr_len {α γ β : Type} (h : α → m γ) {K K' : List γ → m β} :
    ∀ l : List α, (∀ ds : List γ, ds.length = l.length → K ds = K' ds) → l.mapM h >>= K = l.mapM h >>= K'
  | [], hK => by simpa using hK [] rfl
  | i :: l, hK => by
    simp only [List.mapM_cons, bind_assoc, pure_bind]
    exact bind_congr fun d ↦ mapM_bind_congr_len h l fun ds hds ↦ hK _ (by simp [hds])

/-- **A fold of updates is a `mapM`**, the function read off the list. -/
theorem foldlM_update_bind {N : ℕ} {Dg β : Type} (h : Fin N → m Dg) (K : (Fin N → Dg) → m β) :
    ∀ (l : List (Fin N)), l.Nodup → ∀ acc : Fin N → Dg,
      l.foldlM (fun acc i ↦ h i >>= fun d ↦ pure (Function.update acc i d)) acc >>= K =
        l.mapM h >>= fun ds ↦ K (fun j ↦ if j ∈ l then ds.getD (l.idxOf j) (acc j) else acc j)
  | [], _, acc => by simp
  | i :: l, hnd, acc => by
    rw [List.nodup_cons] at hnd
    simp only [List.foldlM_cons, List.mapM_cons, bind_assoc, pure_bind]
    refine bind_congr fun d ↦ ?_
    rw [foldlM_update_bind h K l hnd.2]
    refine bind_congr fun ds ↦ ?_
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp [hnd.1, List.idxOf_cons_self]
    · simp [hj, List.idxOf_cons_ne _ (Ne.symm hj)]

/-- Two continuations whose runs agree from every state give the same run. -/
theorem run'_bind_congr {ι σ α β : Type} {spec : OracleSpec ι} (impl : QueryImpl spec (StateT σ ProbComp))
    (M : OracleComp spec α) {K K' : α → OracleComp spec β}
    (h : ∀ a s, (simulateQ impl (K a)).run' s = (simulateQ impl (K' a)).run' s) (s : σ) :
    (simulateQ impl (M >>= K)).run' s = (simulateQ impl (M >>= K')).run' s := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine bind_congr fun p ↦ ?_
  have := h p.1 p.2
  simpa only [StateT.run'_eq] using this

end Generic

/-! ## The honest prover after level 0's leaf digests -/

/-- The output of a commitment and its opening. -/
abbrev OpenOut : Type := Commitment × Option Compile.Proof

/-- Keccak-256 and Keccak-f[1600] as calls of one function `π`, Keccak-256 the sponge over it. -/
def implP : QueryImpl KeccakCalls (OracleComp (KeccakState →ₒ KeccakState))
  | .inl x => keccak256With (fun s ↦ liftM ((KeccakState →ₒ KeccakState).query s)) x
  | .inr s => liftM ((KeccakState →ₒ KeccakState).query s)

/-- Keccak-256 and Keccak-f[1600] in the random-permutation model (`queryPermutation`). -/
def implR : QueryImpl KeccakCalls (OracleComp RandomPermutationOracles)
  | .inl x => keccak256With queryPermutation x
  | .inr s => queryPermutation s

variable (L : Layout)

/-- **The honest commitment and opening of the table `t` after level 0's leaf digests** `arr`, with Keccak-256 and
Keccak-f[1600] calls: the levels above the leaves (`levelsWithHash`), the out-of-domain point, the commitment, the
opening at the claim point `p` (`proveClaimWithH`, `nonceFuel` nonces). -/
def postH (p : Fin L.dv → E) (t : Table L.n) (arr : Array Digest) : OracleComp KeccakCalls OpenOut := do
  let levels ← levelsWithHash callKeccak256 (L.n - laneFold + logInvRate) arr
  let tree : Tree := ⟨L.n - laneFold + logInvRate, stackWordFast L.n logInvRate t.toArray, levels.toArray⟩
  let z ← oodPointWithH callKeccak256 L.n tree.root
  let com : Commitment := ⟨tree.root, tableEval t.toArray z⟩
  let point := List.ofFn (L.point p)
  let o ← proveClaimWithH callKeccak256 callKeccakF1600 nonceFuel tree t.toArray com
    ⟨point, tableEval t.toArray point⟩
  pure (com, o)

/-- **The data oracle's computation**: `postH` on the leaf digests `dg`, over `π`. -/
def post (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) :
    OracleComp (KeccakState →ₒ KeccakState) OpenOut :=
  simulateQ implP (postH L p t (Array.ofFn dg))

/-- **The table game of one opening**: the replay oracle of the honest prover after the leaf digests (`post`, on
the table), the leaves an output reveals `rev`, driven at most `Qp` rounds, then the distinguisher. -/
def repTGame (rev : (Fin L.dv → E) → OpenOut → Finset (Fin (nLeaves L))) (Qp : ℕ) : TGame L where
  DS := RDS (nLeaves L) OpenOut
  DQ := RDQ (nLeaves L)
  DA := RDA OpenOut
  decDS := Classical.decEq _
  decDA := Classical.decEq _
  step p := (replayOracle (post L p) (rev p)).step
  revealed p := (replayOracle (post L p) (rev p)).revealed
  d₀ := rs₀
  G _ A dg := replayGame Qp (fun o ↦ A o.1 o.2) dg

theorem repTGame_data (rev : (Fin L.dv → E) → OpenOut → Finset (Fin (nLeaves L))) (Qp : ℕ)
    (D : Fin L.dataDim → K) (p : Fin L.dv → E) :
    (repTGame L rev Qp).toGame.data D p = replayOracle (fun r ↦ post L p (L.table D r)) (rev p) := rfl

theorem repTGame_revealed₀ (rev : (Fin L.dv → E) → OpenOut → Finset (Fin (nLeaves L))) (Qp : ℕ)
    (D : Fin L.dataDim → K) (p : Fin L.dv → E) :
    ((repTGame L rev Qp).toGame.data D p).revealed (repTGame L rev Qp).toGame.d₀ = ∅ := rfl

/-! ## The prover's calls of `π` -/

/-- **The honest prover's calls after the leaf digests** at `n` variables: level 0's nodes, the out-of-domain point,
the opening (its IV of at most `6` blocks, its seed, the root's two absorptions, its out-of-domain point, the WHIR
runner: `cost_proveClaimWithH`). -/
def qp (n : ℕ) : ℕ :=
  2 ^ (n - laneFold + logInvRate) + n +
    (6 + 1 + 2 + n + Cost.whirQ * Cost.blockFactor LeanVM.Protocol.Verifier.costHeight nonceFuel)

theorem qc_postH (hn : L.n ≤ 28) (p : Fin L.dv → E) (t : Table L.n) (arr : Array Digest) :
    Cost.QC (postH L p t arr) (qp L.n) := by
  unfold postH qp
  refine (Cost.qc_levels _ arr).bind_le (fun _ ↦ (Cost.qc_oodPointWithH _ _).bind_le (fun _ ↦
    (Cost.cost_proveClaimWithH _ _ _ _ _ L.n 6 (by simp) (by omega)).bind_le (fun _ ↦ Cost.qc_pure _ 0)
      le_rfl) le_rfl) (by omega)

/-- Absorbing `n + 1` blocks is `n + 1` calls. -/
theorem queryCost_absorbWith : ∀ (n : ℕ) (s : KeccakState) (d : List UInt8),
    QueryCostAtMost (absorbWith (fun s ↦ (liftM ((KeccakState →ₒ KeccakState).query s) :
      OracleComp (KeccakState →ₒ KeccakState) KeccakState)) n s d) (fun _ ↦ 1) (n + 1)
  | 0, s, d => isWeightBound_query (fun _ ↦ 1) _
  | n + 1, s, d => by
    simp only [absorbWith, absorbBlockWith]
    refine ((isWeightBound_query (spec := KeccakState →ₒ KeccakState) (fun _ ↦ 1) _).bind (b := n + 1)
      fun s' ↦ queryCost_absorbWith n s' _).mono ?_
    show 1 + (n + 1) ≤ n + 1 + 1
    omega

/-- Each call of Keccak-256 or Keccak-f[1600] is at most its blocks' calls of `π`. -/
theorem queryCost_implP (t : KeccakCalls.Domain) :
    QueryCostAtMost (implP t) (fun _ ↦ 1) (LeanVM.Rpm.hashBlocks t) := by
  rcases t with x | s
  · simp only [implP, KeccakHash.keccak256With, LeanVM.Rpm.hashBlocks]
    exact ((queryCost_absorbWith _ _ _).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _).mono (by simp [rate])
  · exact isWeightBound_query (fun _ ↦ 1) _

/-- **The data oracle's computation makes at most `qp n` calls of `π`.** -/
theorem queryCost_post (hn : L.n ≤ 28) (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) :
    QueryCostAtMost (post L p t dg) (fun _ ↦ 1) (qp L.n) :=
  Common.isWeightBound_simulateQ implP LeanVM.Rpm.hashBlocks (fun _ ↦ 1) queryCost_implP (qc_postH L hn p t _)

/-- **`queries`**: the game makes at most `Q + Qp` calls of `π`, `π⁻¹` when the distinguisher makes at most `Q`. -/
theorem repTGame_queries (rev : (Fin L.dv → E) → OpenOut → Finset (Fin (nLeaves L))) (Qp : ℕ)
    (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) (Q : ℕ)
    (hA : ∀ com o, QueryCostAtMost (A com o) permutationCallCost Q) (dg : Fin (nLeaves L) → Digest) :
    QueryCostAtMost ((repTGame L rev Qp).toGame.G p A dg)
      (permCost (S := KeccakState) (DQ := (repTGame L rev Qp).toGame.DQ) (DA := (repTGame L rev Qp).toGame.DA))
      (Q + Qp) :=
  queryCost_replayGame (N := nLeaves L) Qp (fun o : OpenOut ↦ A o.1 o.2) (fun o ↦ hA o.1 o.2) dg

/-! ### The deployed sizes -/

theorem qp_26_lt : qp 26 < 2 ^ 46 := by
  simp only [qp, Cost.whirQ, Cost.blockFactor, LeanVM.Protocol.Verifier.costHeight,
    LeanVM.Protocol.Verifier.whirBound, nonceFuel, laneFold, logInvRate]
  norm_num

theorem qp_28_lt : qp 28 < 2 ^ 46 := by
  simp only [qp, Cost.whirQ, Cost.blockFactor, LeanVM.Protocol.Verifier.costHeight,
    LeanVM.Protocol.Verifier.whirBound, nonceFuel, laneFold, logInvRate]
  norm_num

/-- With level 0's leaves (four calls each), the whole commitment and opening of `W`. -/
theorem qp_26_leaves_lt : qp 26 + 4 * 2 ^ (26 - 5) < 2 ^ 46 := by
  simp only [qp, Cost.whirQ, Cost.blockFactor, LeanVM.Protocol.Verifier.costHeight,
    LeanVM.Protocol.Verifier.whirBound, nonceFuel, laneFold, logInvRate]
  norm_num

/-- With level 0's leaves (four calls each), the whole commitment and opening of `T`. -/
theorem qp_28_leaves_lt : qp 28 + 4 * 2 ^ (28 - 5) < 2 ^ 46 := by
  simp only [qp, Cost.whirQ, Cost.blockFactor, LeanVM.Protocol.Verifier.costHeight,
    LeanVM.Protocol.Verifier.whirBound, nonceFuel, laneFold, logInvRate]
  norm_num

end

end V5zCore.PlainZkTable
