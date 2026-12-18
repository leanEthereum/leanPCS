-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: `hflag`, an output with a proof shows the opened leaves).
import PlainZkTable.FlagProver
import WhirView.PrefixReach

/-!
# An output with a proof shows the leaves at the query positions (`ProverFacts.reveal`)

On the feed of `F`'s answers (which is the run's answers `ys` when the run ends there with an output), every table's
run has `t₀`'s path; with a proof, the run opened the table first at `openQ` of that path, `q0 n` positions
(`runFrom_reach0`), and its openings begin with the table's there. Two tables with the same output have the same
openings, hence the same leaves at the coins' query positions (`pf_reveal`). With `pf_full` and `pf_qfree`:
**`proverFacts`**, the honest prover's facts at every admissible size, and at the deployed ones (`proverFacts_W`,
`proverFacts_T`).
-/

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open WhirView PcsQuotient
open LeanVM.Prover
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

noncomputable section

variable (L : Layout)

/-- The run's first part. -/
abbrev qA (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) : Array (Array Digest) × List E × FS :=
  pre0 L (Array.ofFn dg) (W, [])

/-- The commitment of a table on the feed. -/
abbrev comT (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) : Commitment :=
  comA L t (qA L dg W).1 (qA L dg W).2.1

/-- The second part. -/
abbrev uA (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) :
    List E × Sponge × FS :=
  pre1 (qA L dg W).2.2 (comT L t dg W) (claimA L p t)

/-- The opening's program and script. -/
abbrev progA (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) :
    Prog Unit :=
  verifyStackedOpening (claimA L p t).point.length logInvRate
    (pcsStackClaims (uA L p t dg W).1 (comT L t dg W) (claimA L p t))

abbrev scrA (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) :
    Option (Script Unit) :=
  some (pcsOpeningScript (claimA L p t).point.length t.toArray (uA L p t dg W).1 (comT L t dg W) (claimA L p t))

/-- The opening's run on the feed. -/
abbrev rfA (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) :=
  (runFrom fpop nonceFuel (progA L p t dg W) (scrA L p t dg W) (uA L p t dg W).2.1 [treeA L t (qA L dg W).1]).run
    (uA L p t dg W).2.2

theorem runA_proof (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) :
    (runA L p t dg W).1.1.2 = (rfA L p t dg W).1.map fun v ↦
      ⟨(digestScalars (comT L t dg W).root).1 :: (digestScalars (comT L t dg W).root).2 :: v.1, v.2⟩ := by
  unfold runA
  rw [postA_run']
  dsimp only
  rw [runFromTH_run_feed]

theorem runA_trace (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) :
    (runA L p t dg W).1.2.2.2 = traceF nonceFuel (progA L p t dg W) (scrA L p t dg W) (uA L p t dg W).2.1
      [treeA L t (qA L dg W).1] (uA L p t dg W).2.2 := by
  unfold runA
  rw [postA_run']
  dsimp only
  rw [runFromTH_run_feed]

/-- **An output with a proof opened the table first** at the path's `openQ`, `q0 n` positions. -/
theorem runA_openings (hadm : Whir.Admissible L.n logInvRate) (p : Fin L.dv → E) (t : Table L.n)
    (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) (pr : Compile.Proof)
    (hpr : (runA L p t dg W).1.1.2 = some pr) :
    (openQ (runA L p t dg W).1.2.2.2).length = q0 L.n ∧
      ∃ rest, pr.openings = (openQ (runA L p t dg W).1.2.2.2).map (treeA L t (qA L dg W).1).opening ++ rest := by
  rw [runA_proof] at hpr
  obtain ⟨⟨str, ops⟩, h1, h2⟩ := option_map_some hpr
  have hn : (claimA L p t).point.length = L.n := List.length_ofFn
  have h64 : L.n ≤ 64 := by have := hadm.2.1; simp only [Whir.maxLogStack] at this; omega
  have hR : Reach0 (q0 L.n) (progA L p t dg W) := by
    unfold progA
    rw [hn]
    exact reach0_verifyStackedOpening L.n _ hadm h64
  obtain ⟨hl, rest, hops⟩ := runFrom_reach0 nonceFuel (q0 L.n) _ _ _ _ _ (treeA L t (qA L dg W).1) hR rfl str ops h1
  rw [runA_trace]
  refine ⟨hl, rest, ?_⟩
  rw [← h2]
  exact hops

end

end V5zCore.PlainZkTable
