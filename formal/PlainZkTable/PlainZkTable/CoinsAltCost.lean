-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsCore`).
import PlainZkTable.CoinsAltMid
import PlainZkTable.CoinsAltTail
import PlainZkTable.CoinsAltSupp

/-!
# The cost of `coinsC`

`coinsC`'s tracked queries cost, along its ideal run (`badB_coinsC`):
* **level 0's top call** (`TopFresh0`) and **level 1's top call** (`TopFresh1`): their inputs are the hashes of their
  two children's digests; that they were not asked before is the Merkle trees' domain separation (left as the two
  hypotheses: their expected local costs);
* **the middle** (`badB_midC`): the out-of-domain point and the claim's first block are fresh in level 0's root, the
  sponge's calls in the previous answer;
* **the tail** (`badB_tailC`): level 1's out-of-domain samples (the first fresh in level 1's root), the proof of
  work, the query squeezes.
-/

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open FProg CProg
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- **Level 0's top call is fresh up to `ε0`**: its expected local cost after the leaves and the lower levels (run
for real from no edge). -/
def TopFresh0 (L : Layout) (ε0 : ℝ≥0∞) : Prop :=
  ∀ t : Table L.n,
    ∑' p, Pr{let x ← (Coins.leafDigs (m := StateT (Edges × Unit) ProbComp) edgePerm L.n t).run ([], ())}[x = p] *
      ∑' q, Pr{let x ← (Coins.lowM edgePerm (L.n - 6) p.1).run p.2}[x = q] * εq q.2 (topIn q.1.2) ≤ ε0

/-- The ideal run of the middle after level 0's top answer. -/
def midIdeal (L : Layout) (p : Fin L.dv → E) (t : Table L.n)
    (q : (List (Array Digest) × Array Digest) × (Edges × Unit)) (yT : KeccakState) :
    ProbComp (MidOut × (Edges × Unit)) :=
  (interpI (midC (A := Unit) L.n t.toArray (List.ofFn (L.point p)) q.1 yT).erase).run
    ((topIn q.1.2, yT) :: q.2.1, q.2.2)

/-- **Level 1's top call is fresh up to `ε1`**: its expected local cost along the ideal run up to it. -/
def TopFresh1 (L : Layout) (ε1 : ℝ≥0∞) : Prop :=
  ∀ (p : Fin L.dv → E) (t : Table L.n),
    ∑' p₁, Pr{let x ← (Coins.leafDigs (m := StateT (Edges × Unit) ProbComp) edgePerm L.n t).run ([], ())}[x = p₁] *
      ∑' q, Pr{let x ← (Coins.lowM edgePerm (L.n - 6) p₁.1).run p₁.2}[x = q] *
        ∑' yT, Pr{let z ← uState}[z = yT] *
          ∑' o, Pr{let x ← midIdeal L p t q yT}[x = o] * εq o.2 (topIn o.1.2.2.2.2) ≤ ε1

theorem badB_map {A α β : Type} (P : CProg A α) (f : α → β) (s : Edges × A) :
    badB (P.map f).erase s = badB P.erase s := by
  rw [erase_map, Zk5FS.OpeningAlt.badB_bind]
  simp [badB]

end

end V5zCore.PlainZkTable.CoinsAlt
