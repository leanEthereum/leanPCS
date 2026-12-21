/-
Part of this repository. MIT OR Apache-2.0; see AGENTS.md.

Two-point out-of-domain separation for the EIP draft's commitment `root || ood_0 || ood_1`
(`eip-draft_leanPCS.md`, "PCS claims"), as a standalone mathematical module.

For candidate lists that are fixed before any of their coordinates is revealed and never change
afterwards (at most `L` distinct multilinear polynomials in at most `N` variables over a finite
field of `q` elements), and coordinates answered uniformly and independently, one per key
`(namespace, k, j)`, an adaptive adversary exposing at most `Q` fresh coordinates leaves some
namespace's list with two members that agree at both points with probability at most
`min(1, Q·C(L,2)·N/q^2)` (T1, `semantic_T1_ambiguity`); one namespace from its birth, at most
`C(|S|,2)·n^2/q^2` (T2, `semantic_T2_birth`); the namespace a verifier then completes, at most
`min(1, C(L,2)·(N·Q + N^2)/q^2)` (T3, `semantic_T3`).

The correspondence with the protocol (the Keccak-256 derivation of the points as independent
uniform answers, the list's size and its being fixed by the root, extraction) is not proved here:
README.md lists what a caller supplies. New here; Mathlib only.
-/
import TwoPointOod.Core
import TwoPointOod.Semantic
import TwoPointOod.Tables
import TwoPointOod.Examples
