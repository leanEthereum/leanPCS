-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import Soundness5.SigmaAgree

/-!
# `membership-sigma-agree`: `PcsQuotient5.PaddedSigmaAgree`, evaluated

Computes both padded wirings of the deployed circuit (`2^24` entries each), prints their sizes and the first index
where they differ, and exits `0` when they are equal.
-/

open PcsQuotient PcsQuotient5

def main : IO UInt32 := do
  let a := paddedSigma (membership5 22)
  let b := Kc5Circuit.paddedSigma (membership5 22)
  IO.println s!"sizes {a.size} {b.size}"
  let diff := (List.range (max a.size b.size)).find? fun i ↦ a.getD i 0 != b.getD i 0
  IO.println s!"first difference: {diff}"
  let ok := a == b
  IO.println s!"PaddedSigmaAgree: {ok}"
  return if ok then 0 else 1
