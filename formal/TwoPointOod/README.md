<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# TwoPointOod: the probability core of the two out-of-domain answers

The EIP draft's commitment is `root ‖ ood_0 ‖ ood_1`. Here `ood_k = f(z^(k))` and `z^(k)_j` is read off
`keccak256("leanPCS-ood" ‖ version ‖ n ‖ root ‖ k ‖ j)` (EIP draft, "PCS claims", and "Why a 128-bit field, with two
out-of-domain answers"). The library proves a separation bound for a finite adaptive experiment with frozen
candidate envelopes and conditionally uniform fresh coordinates.

It is a standalone mathematical module. Its only dependency is Mathlib, and it uses no `native_decide`. It is
sorry-free. The proof modules use `#guard_msgs` to check the axiom dependencies of selected results. The full audit
checks all local constants against `propext`, `Classical.choice` and `Quot.sound`.

It does not model Keccak-256, the extraction of a root's list, WHIR, or the field `E`; the field is any finite field
`F` with `q = |F|`. "What a caller supplies" below lists what connects it to the protocol.

`WhirBridge`'s `ood_binding`, `ood_binding_rom` and `ood_binding_coords` bound the one-point event over the
prototype's GF(2^192). This library bounds the corresponding two-point event in the abstract experiment over any
finite field.

## The experiment (`Semantic.lean`)

A **namespace** is a label `r : R` with an arity `n = arity r`, where `1 ≤ n ≤ N`. In the protocol, a label is
`(version, n, root)`.

- **Registering a namespace** (`SZero.register`) fixes its envelope `S`. `S` is a finite set of at most `L` distinct
  functions `F^n → F`, each affine in every coordinate (`CoordinateAffine`), which covers multilinear polynomials.
  Registration needs the label to be unregistered, and the envelope is frozen from then on (`SZero.no_reset`).
- **Fresh exposure** (`SRun.fresh`): the adversary picks an uncached coordinate `(r, k, j)` of a registered namespace.
  Here `k : Bool` is the point and `j < n`. The answer is uniform on `F` and is cached for good, and it is shared by
  every pair of the envelope.
- **Other steps:** cache hits and unrelated work cost nothing (`SZero.stay`). Side randomness is a finite mixture
  (`SRun.split`), and `SRun.pad` adds unused query budget.

A derivation `SRun arity term cost s Q a c` is a finite adaptive strategy with at most `Q` fresh exposures. Its leaf
payoffs are given by `term`, `a` is the expected payoff and `c` is the expected cost. Its constructors cover the
following:

- interleaving across namespaces;
- abandoning a namespace and returning to it;
- choosing envelopes as a function of everything revealed so far about other namespaces;
- selecting the attacked root at the end.

A namespace is **ambiguous** (`SFrame.Ambiguous`) when both points are fully answered and two distinct members of
its envelope agree at both. It is **doubly zero** (`SFrame.DoublyZero`) when, for some two distinct members, the
difference vanishes on every completion of both partial points. Ambiguity implies doubly zero, and at completion
the two are the same event (`SFrame.doublyZero_iff_ambiguous_of_complete`).

## The theorems

Here `q = |F|`, `C(L,2) = L.choose 2`, and every bound is capped at 1.

| Theorem | Bound | Event |
|---|---|---|
| **`semantic_T1`** | `Q · C(L,2) · N / q^2` | some namespace becomes doubly zero (any payoff below its indicator), with all fresh exposures in the run counted in `Q` |
| `semantic_T1_ambiguity` | `Q · C(L,2) · N / q^2` | some namespace is completed and ambiguous |
| **`semantic_T2_birth`** | `C(\|S\|,2) · (n/q)^2` | one namespace, from its birth, ever becomes doubly zero, under any finite continuation (bound independent of its query budget) |
| **`semantic_T3`** | `C(L,2) · (N · Q + N^2) / q^2` | a root selected after at most `Q` fresh exposures is doubly zero after a finite continuation (for example, verifier completion) |

The proof is a potential argument over a flag machine (`Core.lean`):

- **Kill lemma.** A coordinate-affine difference that does not vanish has at most one killing value per fresh
  coordinate (`semantic_kill_card`).
- **Potentials.** The fractional potential `Φ` has expected drift at most `n/q^2` per pair and fresh answer.
  The product potential `Ψ` is a supermartingale (`phi_drift_left`, `psi_drift_left`).
- **Charge.** Each fresh exposure is charged `C(|S|,2) · n / q^2`.
- **Transfer.** Every polynomial run is a flag-machine run with the same value and cost (`SRun.transfer`).

On a common finite weighted space, `coupling_union` uses `real ⇒ shadow ∨ failure` and supplied bounds `b` and
`ε` on shadow and failure to bound the real event by `b + ε`. A protocol application must construct the coupling
and prove the failure bound.

`Tables.lean` registers hypercube tables. Their multilinear extension is coordinate-affine (`mle_affine`), interpolates
the table (`mle_boolPt`) and is injective (`mle_injective`). Tables with entries in a subfield of `F` are tables over
`F`.

`Examples.lean` makes four checks:

- **The statements are not vacuous.** CE1 (adaptive selection with abandonment) is a run with value `7/64` at `q = 4`.
  This exceeds the `6/64` predicted by multiplying the fixed-list per-root estimate by `Q/(2n)`, and is within
  T1's `3/16`.
- **T3's reserve is attained at `N=1,L=2`.** CE4 is a verifier completion with no adversary query, of value
  `1/q^2` (`CE4_T3_tight`). From the one-coordinate namespace's birth, the same completion attains T2's bound
  (`T2_attained`).
- **Nonanticipation and distinct keys are premises the bounds need.** An envelope chosen after its own coordinate
  (CE2) has value `1/q`, and so do two points reading one coordinate (CE3). For `q ≥ 2`, the T3 bound at
  `N=1,L=2` and zero adversary queries excludes that value (`CE2_not_a_run`, `CE3_not_a_run`).
- **Revisiting is a run.** Abandoning a namespace, working elsewhere, hitting the cache and returning is a run
  (`revisit_run`).

## What a caller supplies

The bounds hold for any experiment that can be presented as an `SRun`. To apply them to the draft's version 1,
which the EIP does not specify yet, an application must establish the following correspondence to the model.

1. **Oracle keys.** Prove that `(version, n, root, k, j)` maps injectively to distinct inputs to the chosen oracle
   model. Show that, conditional on prior history, each fresh answer encodes a uniform element of `F`. The draft
   uses the last 16 bytes of a digest to encode an element of `E`.
2. **Nonanticipation.** Fix the shadow list before returning the root's first coordinate answer, including roots
   whose commitment data are unavailable at first touch. Prove that any relevant real event implies shadow
   ambiguity or a failure event, and bound that failure probability. The prototype's one-point `extract_stable`
   is an example of a result used in such an argument.
3. **Lists.** A root's list has at most `L` distinct members, each a multilinear polynomial in `n ≤ N` variables. For
   CompPoly's evaluation this is `evalMle` vs `mle`, or directly `CoordinateAffine`.
4. **Adversary.** A computation with at most `Q` fresh coordinate queries, as an `SRun`. For VCVio's `OracleComp`, this
   is a translation lemma that is not proved here.

## Not covered

- Keccak-256 or Keccak-f[1600], and random-oracle, QROM or indifferentiability results.
- The extractor and a value for `ε`.
- Version 1's semantics or verifier, which the EIP draft does not specify yet.
- WHIR's soundness.
- A binding theorem for the PCS end to end.

## Building

The library builds in place, in the `formal/EndToEnd` workspace, with Lean `v4.34.1`:

```sh
cd formal/EndToEnd
lake build TwoPointOod
```

The workspace needs the pinned leanerVM checkout (`6175f1a0`) at `formal/leanervm`, with the dependency graph of
`formal/EndToEnd/lake-manifest.json` at its pinned revisions, Mathlib `d13f23b7` among them. A full leanerVM
compilation is not needed. The library imports only Mathlib; with Mathlib's compiled modules in place, for example
from `lake exe cache get` with the Mathlib modules the library imports, the build compiles the five `TwoPointOod`
modules and no leanerVM module.

The library was also built in a standalone Mathlib-only Lake package with the same pins, and checked with Lean
`v4.36.0`.
