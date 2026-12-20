-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I; `docs/ZK_PLAIN_WHIR.md` §3, §4, §9.2). Assembles WP-H's Merkle hybrid
-- (`formal/MerkleHide`) on `V5zCore`'s opening experiment (`openExp`, run in leanerVM `mumbai`'s random-permutation
-- model, 6175f1a0, MIT OR Apache-2.0).
import MerkleHide
import V5zCore

/-!
# One opening as a game of level 0's leaves, and the chain of hybrids

`V5zCore.Layout.OpeningZK` compares `openExp D` and `openExp D'` (one real plain WHIR opening of the data `D` or
`D'` in a masked layout, then a distinguisher of at most `Q` calls of `π`, `π⁻¹`). The proof is the chain of
`ZK_PLAIN_WHIR.md` §3, "(V5)":

  `openExp D  =  realExp_D  ≈  hybExp_D  ≈  hybExp_D'  ≈  realExp_D'  =  openExp D'`

* `openExp D = realExp_D`: the opening written as WP-H's game (`MerkleHide.realExp`): level 0's leaves hashed by
  `π` (`MerkleHide.leaves` of `keccakChain`, the rows `rowOf L D r`), then a game `G` of the leaf digests that reaches
  the mask only through a **data oracle** (`Game.represents`).
* `realExp_D ≈ hybExp_D`: WP-H's `real_close_hyb` (leaf digests fresh, the opened leaves' chains answered on reveal),
  within the leaves' collisions (`leafErr`, averaged over the mask) and `(Q + Qp) · β`, `β` the hybrid's cost a call
  (`hybBeta`, at the unpredictability `pU` of an unopened leaf's first block given the data oracle's history:
  `Game.hist`), `Qp` the game's own permutation calls (the prover's: `Game.queries`).
* `hybExp_D ≈ hybExp_D'`: in the hybrid the leaf digests are independent of the table, so the data oracle's answers
  are all that depends on the mask; Lemma 2's coupling (`formal/Coupling`) at the coins the run reads makes them
  equally distributed off the bad coins (`Game.coupled`, within `εc`).

**`openingZK_of_game`** closes the chain: `L.OpeningZK (fun Q ↦ 2 (εleaf + (Q + Qp) β) + εc Q)`.

What `Game.Sound` asks is what WP-I's chain rests on beyond WP-H: the honest opening as a game (`represents`), the
history sets (`hist`), the prover's call count (`queries`) and the hybrids' coupling (`coupled`); see
`formal/PlainZkTable/README.md` for which are proved and which remain.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open PcsQuotient
open PcsQuotient.EndToEnd (CloseF)
open scoped ENNReal

set_option linter.style.haveILetI false

noncomputable section

variable (L : Layout)

/-- The level-0 leaves of a committed table of `n` variables at rate `1/2`: `2^(n − 5)`. -/
abbrev nLeaves : ℕ := 2 ^ (L.n - 5)

/-- **Row `i` of level 0** of the table of data `D` and mask `r`: leaf `i`'s `64` words (`V5zCore.leaf`, the stack
word's entry, reverse lane order), as the list `leafDigestsM` hashes. -/
def rowOf (D : Fin L.dataDim → K) (r : Fin L.maskDim → K) : Fin (nLeaves L) → List K :=
  fun i ↦ List.ofFn (leaf (L.table D r) i.val)

theorem length_rowOf (D : Fin L.dataDim → K) (r : Fin L.maskDim → K) (i : Fin (nLeaves L)) :
    (rowOf L D r i).length = 64 := by
  simp [rowOf]

/-- **One opening as a game of level 0's leaves**: data oracles on the mask (one for each data and claim point:
the prover's moves that read the table), their start state, and the game after the leaf digests (the rest of the
commitment, the opening, the distinguisher), the same for every data. -/
structure Game where
  DS : Type
  DQ : Type
  DA : Type
  decDS : DecidableEq DS
  decDA : DecidableEq DA
  data : (Fin L.dataDim → K) → (Fin L.dv → E) → DataOracle (Fin L.maskDim → K) DS DQ DA (nLeaves L)
  d₀ : DS
  G : (Fin L.dv → E) → Layout.OpeningDistinguisher → (Fin (nLeaves L) → Digest) →
    OracleComp (GSpec KeccakState DQ DA) Bool

variable {L}

/-- The game's level-0 setup at data `D` and claim point `p`: Keccak-256 of `512`-byte leaves, the rows of the
masked table, the data oracle. -/
def Game.setup (Γ : Game L) (D : Fin L.dataDim → K) (p : Fin L.dv → E) :
    Setup KeccakState (Fin L.maskDim → K) Γ.DS Γ.DQ Γ.DA (List K) Digest (nLeaves L) 3 :=
  ⟨keccakChain, rowOf L D, Γ.data D p⟩

/-- **WP-H's history sets** for the game at data `D` and point `p`: a `HistFamily` at unpredictability `pU` with
the start state in one of its sets (the whole mask space). -/
def Game.HistAt (Γ : Game L) (samp : ProbComp (Fin L.maskDim → K)) (pU : ℝ≥0∞) (D : Fin L.dataDim → K)
    (p : Fin L.dv → E) : Prop :=
  letI := Γ.decDS
  letI := Γ.decDA
  ∃ HF : HistFamily (Γ.setup D p) (fun ω ↦ Pr{let w ← samp}[w = ω]) pU, HF.Hist Finset.univ Γ.d₀

/-- **What the chain of hybrids needs of a game**, at the mask distribution `samp`, `Qp` permutation calls of the
game's own, the first blocks' unpredictability `pU`, and the hybrids' distance `εc`:

* `represents`: the opening experiment is the real game (`MerkleHide.realExp`, from no edge);
* `hist`, `revealed₀`: WP-H's history sets (`HistFamily`) at unpredictability `pU`, the start state in one, and no
  leaf revealed at the start;
* `queries`: the game makes at most `Q + Qp` calls of `π`, `π⁻¹` when the distinguisher makes `Q`;
* `coupled`: for data with equal claims, the hybrids are within `εc Q`, both ways. -/
structure Game.Sound (Γ : Game L) (N2 : (Fin L.dv → E) → Prop) (samp : ProbComp (Fin L.maskDim → K)) (Qp : ℕ)
    (pU : ℝ≥0∞) (εc : ℕ → ℝ≥0∞) : Prop where
  represents : ∀ D p A, Pr{let b ← L.openExp D p A}[b = true] =
    Pr{let b ← realExp (Γ.setup D p) (Γ.G p A) [] Γ.d₀ samp}[b = true]
  hist : ∀ D p, N2 p → Γ.HistAt samp pU D p
  revealed₀ : ∀ D p, (Γ.data D p).revealed Γ.d₀ = ∅
  queries : ∀ p (A : Layout.OpeningDistinguisher) (Q : ℕ),
    (∀ com o, QueryCostAtMost (A com o) permutationCallCost Q) →
      ∀ dg, QueryCostAtMost (Γ.G p A dg) (permCost (S := KeccakState) (DQ := Γ.DQ) (DA := Γ.DA)) (Q + Qp)
  coupled : ∀ D D' p, N2 p → L.dataValue D p = L.dataValue D' p → ∀ (A : Layout.OpeningDistinguisher) (Q : ℕ),
    (∀ com o, QueryCostAtMost (A com o) permutationCallCost Q) →
      CloseF (hybExp (Γ.setup D p) (Γ.G p A) [] Γ.d₀ samp) (hybExp (Γ.setup D' p) (Γ.G p A) [] Γ.d₀ samp) (εc Q)

/-- **The Merkle part of the bound**: the leaves' collisions and `(Q + Qp) · β`, `β` WP-H's cost a call at
Keccak-f[1600]'s state, `2^(n − 5)` leaves of four calls, the digest's fibres of `2^1344` states. -/
def merkleTerm (L : Layout) (εleaf pU : ℝ≥0∞) (Qp Q : ℕ) : ℝ≥0∞ :=
  εleaf + ((Q + Qp : ℕ) : ℝ≥0∞) * hybBeta KeccakState (nLeaves L) 3 pU (2 ^ 1344)

variable [Fintype Digest]

/-- One side of the chain: the real game is within the Merkle term of the hybrid, both ways. -/
theorem real_close_hyb_game {Γ : Game L} {N2 : (Fin L.dv → E) → Prop} {samp : ProbComp (Fin L.maskDim → K)}
    {Qp : ℕ} {pU : ℝ≥0∞} {εc : ℕ → ℝ≥0∞} (hΓ : Γ.Sound N2 samp Qp pU εc) {εleaf : ℝ≥0∞}
    (hleaf : ∀ D, ∑' ω, Pr{let w ← samp}[w = ω] * leafErr keccakChain (rowOf L D ω) [] ≤ εleaf)
    (D : Fin L.dataDim → K) (p : Fin L.dv → E) (hN : N2 p) (A : Layout.OpeningDistinguisher) (Q : ℕ)
    (hA : ∀ com o, QueryCostAtMost (A com o) permutationCallCost Q) :
    CloseF (realExp (Γ.setup D p) (Γ.G p A) [] Γ.d₀ samp) (hybExp (Γ.setup D p) (Γ.G p A) [] Γ.d₀ samp)
        (merkleTerm L εleaf pU Qp Q) ∧
      CloseF (hybExp (Γ.setup D p) (Γ.G p A) [] Γ.d₀ samp) (realExp (Γ.setup D p) (Γ.G p A) [] Γ.d₀ samp)
        (merkleTerm L εleaf pU Qp Q) := by
  letI := Γ.decDS
  letI := Γ.decDA
  obtain ⟨HF, hH0⟩ := hΓ.hist D p hN
  have hQ := hΓ.queries p A Q hA
  have h₁ := real_close_hyb (Γ.setup D p) [] Γ.d₀ samp HF hH0 (hΓ.revealed₀ D p) next_injective (2 ^ 1344)
    (by positivity) card_out_fibre (Γ.G p A) (Q + Qp) hQ
  have h₂ := real_close_hyb_symm (Γ.setup D p) [] Γ.d₀ samp HF hH0 (hΓ.revealed₀ D p) next_injective (2 ^ 1344)
    (by positivity) card_out_fibre (Γ.G p A) (Q + Qp) hQ
  have hle : (∑' ω, Pr{let w ← samp}[w = ω] * leafErr (Γ.setup D p).chain ((Γ.setup D p).row ω) []) +
      ((Q + Qp : ℕ) : ℝ≥0∞) * hybBeta KeccakState (nLeaves L) 3 pU (2 ^ 1344) ≤ merkleTerm L εleaf pU Qp Q := by
    unfold merkleTerm
    gcongr
    exact hleaf D
  exact ⟨h₁.mono hle, h₂.mono hle⟩

/-- **Theorems 1 and 5 from a sound game** (`ZK_PLAIN_WHIR.md` §3, §9.2): one plain WHIR opening of data with
equal claims, the distinguisher of at most `Q` calls of `π`, `π⁻¹` given the commitment and the opening, within
`2 (εleaf + (Q + Qp) β) + εc Q`. -/
theorem openingZK_of_game {Γ : Game L} {N2 : (Fin L.dv → E) → Prop} {samp : ProbComp (Fin L.maskDim → K)}
    {Qp : ℕ} {pU : ℝ≥0∞} {εc : ℕ → ℝ≥0∞} (hΓ : Γ.Sound N2 samp Qp pU εc) {εleaf : ℝ≥0∞}
    (hleaf : ∀ D, ∑' ω, Pr{let w ← samp}[w = ω] * leafErr keccakChain (rowOf L D ω) [] ≤ εleaf) :
    L.OpeningZK N2 fun Q ↦ 2 * merkleTerm L εleaf pU Qp Q + εc Q := by
  intro D D' p hN hp A Q hA
  have side : ∀ D₁ D₂ : Fin L.dataDim → K, L.dataValue D₁ p = L.dataValue D₂ p →
      Pr{let b ← L.openExp D₁ p A}[b = true] ≤
        Pr{let b ← L.openExp D₂ p A}[b = true] + (2 * merkleTerm L εleaf pU Qp Q + εc Q) := by
    intro D₁ D₂ h₁₂
    have c₁ := (real_close_hyb_game hΓ hleaf D₁ p hN A Q hA).1
    have c₂ := hΓ.coupled D₁ D₂ p hN h₁₂ A Q hA
    have c₃ := (real_close_hyb_game hΓ hleaf D₂ p hN A Q hA).2
    have c := (c₁.trans c₂).trans c₃
    have := c.prEvent_le (· = true)
    rw [hΓ.represents D₁ p A, hΓ.represents D₂ p A]
    refine this.trans (le_of_eq ?_)
    ring
  exact ⟨side D D' hp, side D' D hp.symm⟩

end

end V5zCore.PlainZkTable
