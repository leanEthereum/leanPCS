-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Link.Glue
public import Pi1.Ids.Proved
public import Pi1.Ids.Final.Batch
public import Pi1.Sound.Statement
public import PcsUse.Multi
public import LeanPcs.OpenPruned
public import LeanPcs.Sound.PcsExtractor

/-!
# π1's claims, extracted, as the words of its rounds

An accepted run's three claims (`Spec.Pi1.claims` of the chain program's result) name `C1`'s and `C2`'s commitments by
the roots and answers its rounds read, and the setup's commitment itself. Extracted (`PcsUse.ClaimExtracted`), each
holds of the words leanPCS's extractor reads under the commitment its round's chunk names (`words_of_claim`), the
setup's of the setup's words (`setup_of_claim`).

**`OutFacts`** (the code link's, `outFacts`): the chain program's result opens `C1`, `C2` and the setup, in
that order, at points of their stacks' variables, on the roots and answers rounds `0` and `c2Round` read.
-/

@[expose] public section

open Security

namespace Pi1.Sound.Inst

open Spec Spec.Pi1 Spec.Field Pi1.Rounds Pi1.Sound.Code Pi1.Sound.Link Security.Pi1

/-- `C2`'s commitment's shape. -/
def c2Shape (shape : Shape) : Spec.LeanPcs.Shape := ⟨c2Vars shape, Spec.Frame.logInvRate⟩

/-- **The commitments' shapes by round**: `C1`'s at round `0`, `C2`'s at `c2Round`. -/
def shapesOf (shape : Shape) (k : ℕ) : Option Spec.LeanPcs.Shape :=
  if k = 0 then some (c1Shape shape) else if k = c2Round shape then some (c2Shape shape) else none

/-- **What the chain program's result opens** (`out_commitments`, `out_points`, `out_roots`). -/
def OutFacts (shape : Shape) : Prop :=
  ∀ pw (done : Done) (tl : List E), DoneFits (rounds shape) done → tl.length = 3 →
    ∃ p1 v1 p2 v2 p3 v3, ((prog shape pw).out done tl).openings =
        [(.c1, p1, v1), (.c2, p2, v2), (.setup, p3, v3)] ∧
      p1.length = (c1Shape shape).n ∧ p2.length = c2Vars shape ∧ p3.length = (setupShape shape).n ∧
      (roundAt done 0).1.1 = some ((prog shape pw).out done tl).roots.1 ∧
      (roundAt done 0).1.2.getLast? = some ((prog shape pw).out done tl).oods.1 ∧
      (roundAt done (c2Round shape)).1.1 = some ((prog shape pw).out done tl).roots.2 ∧
      (roundAt done (c2Round shape)).1.2.getLast? = some ((prog shape pw).out done tl).oods.2

/-- **A round's claim, extracted**, holds of the words under the commitment its chunk names. -/
theorem words_of_claim {L : Layout} {j : ℕ} {s : RoundSpec} (hr : s.root = true)
    (h1 : s.nv - L.ints j - L.pre j = 1) {chunk : Bytes} (hb : chunk.length = L.roundBytes j s)
    (hfit : L.ints j + L.pre j ≤ s.nv) {roots : E × E} {ood : E}
    (hroot : (parseRound L j s chunk).1 = some roots) (hood : (parseRound L j s chunk).2.getLast? = some ood)
    {log : Rpm.Log} {pt : List E} {v : E} (hv : (⟨pt.length, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid)
    (hext : PcsUse.ClaimExtracted LeanPcs.pcsExtractor log (claimOf (rootBytes roots.1 roots.2) ood pt v)) :
    ∃ W, LeanPcs.pcsExtractor ⟨pt.length, Spec.Frame.logInvRate⟩ (chunkCommitment L j chunk) log = some W ∧
      (⟨⟨pt.toArray, rfl⟩, v⟩ : Spec.LeanPcs.PcsClaim pt.length).Holds W := by
  obtain ⟨hd, tl, h1', h2, h3⟩ := parseRound_commitment L j s hr h1 chunk hb hfit
  rw [hroot] at h1'
  cases h1'
  rw [hood] at h3
  cases h3
  obtain ⟨W, hW, hH⟩ := claimExtracted_claimOf hv hext
  rw [h2] at hW
  exact ⟨W, hW, hH⟩

/-- Words read twice under one commitment at equal shapes are equal. -/
theorem words_eq {sh sh' : Spec.LeanPcs.Shape} (h : sh = sh') {c : Spec.LeanPcs.Commitment} {log : Rpm.Log}
    {W : Vector K (2 ^ sh.n)} {W' : Vector K (2 ^ sh'.n)} (hW : LeanPcs.pcsExtractor sh c log = some W)
    (hW' : LeanPcs.pcsExtractor sh' c log = some W') : (⟨sh.n, W⟩ : Chain.Words) = ⟨sh'.n, W'⟩ := by
  subst h
  rw [hW] at hW'
  cases hW'
  rfl

/-- **The setup's claim, extracted**, holds of the setup's words when they are what the extractor reads. -/
theorem setup_of_claim {log : Rpm.Log} {shape : Shape} {program : Spec.KeccakVm.Program} {setup :
    Spec.LeanPcs.Commitment}
    (hs : LeanPcs.pcsExtractor (setupShape shape) setup log = some (setupWords program shape)) {pt : List E} {v : E}
    (hpt : pt.length = (setupShape shape).n) (hv : (setupShape shape).Valid)
    (hext : PcsUse.ClaimExtracted LeanPcs.pcsExtractor log
      (claimOf (Spec.LeanPcs.digestBytes setup.root) setup.oodValue pt v)) :
    Pi1.Ids.HoldsW ⟨(setupShape shape).n, setupWords program shape⟩ pt v := by
  have hsh : (⟨pt.length, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape) = setupShape shape := by
    rw [hpt]; rfl
  have hv' : (⟨pt.length, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid := by rw [hsh]; exact hv
  obtain ⟨W, hW, hH⟩ := claimExtracted_claimOf hv' hext
  rw [LeanPcs.digestOfBytes_digestBytes] at hW
  rw [← words_eq hsh hW hs]
  exact (Pi1.Ids.holdsW_iff _ _ _).mpr ⟨rfl, hH⟩

end Pi1.Sound.Inst

end
