module

public import LeanPcs.Sound.VerifierRun

/-!
# What the random-oracle engine asks of leanPCS's verifier

The random-oracle engine (`romSound_logGen_lintegral`, `LeanPcs.Protocol.Compile.Rom.SoundG`) is
used at the program of every shape (`pcsAnyProgram`), its certificate (`pcsAnyCert`) and the
seedings `pcsSeeds` (`LeanPcs.Sound.Seedings`), for the event that the verifier accepts while
the final log fails (`Fail pcsRefs`) or is not good for the opening:

* `GoodLog x ℓ`: the statement's shape is valid and the static condition holds at the word under
  the root (`Static`): what `extract_of_static` asks beside the absence of the event.
* `rootOkGen_pcs`: the root histories of the statements are roots of the program.
* `acceptsGen_pcs`: an accepted opening is an accepting run of the program from the statement's
  root history.
* `doomedGen_pcs`: if moreover the log is not good, the root history is doomed and the extracted
  history fails the static condition of every shape (`pcsAnyG`).
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanPcs

open Spec.LeanPcs LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol
open LeanPcs.Protocol.Rpm LeanPcs.Protocol.EndToEnd LeanVM.Protocol.EndToEnd
open LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Prover LeanPcs.Protocol.Compile.Rom LeanPcs.Sound
  LeanPcs.Protocol.Rom LeanVM.Protocol.Rom

/-! ## The event -/

/-- **The final log is good for a statement**: the shape is valid, and
some candidate of the word under the root satisfies the claim (`Static`). -/
def GoodLog (x : PcsStatement) (ℓ : LeanPcs.Protocol.Compile.Rom.Log 5) : Prop :=
  Shape.Valid ⟨x.n⟩ ∧
    Static ⟨x.n⟩
      (LeanPcs.Protocol.Compile.Rom.extract (kit.hashAt ℓ) x.commitment.root (rootHeight ⟨x.n⟩) (2 ^ laneBits))
      x.claim.point.toList x.claim.value

/-- **The opening a statement and a proof make**, with no commit transcript:
what the verifier reads of an `ExtractionInput`. -/
def PcsStatement.input (z : PcsStatement × Proof) : ExtractionInput :=
  ⟨⟨z.1.n⟩, z.1.commitment, [], z.1.claim, z.2⟩

/-- The statement and the proof of an opening. -/
def ExtractionInput.statement (a : ExtractionInput) : PcsStatement × Proof :=
  (⟨a.shape.n, a.commitment, a.claim⟩, a.proof)

/-! ## The root histories -/

section Roots

variable (x : PcsStatement) (H : Bytes → Option Digest320)

theorem length_pcsRootOf (W₀ : Word) : (pcsRootOf x W₀).length = rootLen x.n :=
  length_rootHistory ⟨x.n⟩ _ _ _ (Vector.length_toList ..)

/-- The statement's roots at a valid shape: the commitment's root. -/
theorem pre_pcsSeeds (hv : Shape.Valid ⟨x.n⟩) :
    pcsSeeds.pre x =
      [(x.commitment.root, rootHeight ⟨x.n⟩, 2 ^ laneBits)] := by
  show (if Shape.Valid ⟨x.n⟩ then _ else _) = _
  exact ite_eq_left hv

/-- **The root history of a statement at a valid shape**, under the answers `H`: the scalar of
`n`, then the root history of its claims on the word extracted for the commitment's root. -/
theorem rootH_pcsSeeds (hv : Shape.Valid ⟨x.n⟩) :
    pcsSeeds.rootH x H = Ev.read (nScalar x.n) ::
      pcsRootOf x (extract H x.commitment.root (rootHeight ⟨x.n⟩) (2 ^ laneBits)) := by
  rw [SeedsGen.rootH, pre_pcsSeeds x hv]
  rfl

/-- The root history of a statement at a shape that is not valid: the scalar of `n`, and no
root. -/
theorem rootH_pcsSeeds_of_not_valid (hv : ¬ Shape.Valid ⟨x.n⟩) :
    pcsSeeds.rootH x H = [Ev.read (nScalar x.n)] ∧ pcsSeeds.pre x = [] := by
  have hp : pcsSeeds.pre x = [] := by
    show (if Shape.Valid ⟨x.n⟩ then _ else _) = _
    exact ite_eq_right hv
  rw [SeedsGen.rootH, hp]
  exact ⟨rfl, rfl⟩

/-- **Past the root history of a statement at a valid shape, the program is the opening** of the
statement's claim on the levels of the shape. -/
theorem after_rootH_pcsSeeds (hv : Shape.Valid ⟨x.n⟩) :
    pcsAnyProgram.after (pcsSeeds.rootH x H) =
      some ((verifyWhirG ((Spec.LeanPcs.ladder x.n).getD []) x.n x.claim.point.toList x.claim.value).bind
        fun _ ↦ VerifierProgram.ret true) := by
  rw [rootH_pcsSeeds x H hv]
  show (pcsProgramI (shapeOf (nScalar x.n))).after _ = _
  rw [shapeOf_nScalar (n_lt_of_valid hv)]
  exact (rooted_rootHistory (shape := ⟨x.n⟩) _ (wellShaped_extract _ _ _ _) _ _
    (Vector.length_toList ..)).2.2.2

/-- **The root histories of the statements are roots of the program**, their commitment the word
extracted for the commitment's root. -/
theorem rootOkGen_pcs : RootOkGen pcsAnyProgram pcsSeeds := by
  intro x H
  by_cases hv : Shape.Valid ⟨x.n⟩
  · have ha := after_rootH_pcsSeeds x H hv
    have hR := rooted_rootHistory (shape := ⟨x.n⟩) _
      (wellShaped_extract H x.commitment.root (rootHeight ⟨x.n⟩) (2 ^ laneBits))
      x.claim.point.toList x.claim.value (Vector.length_toList ..)
    rw [rootH_pcsSeeds x H hv] at ha ⊢
    rw [pre_pcsSeeds x hv]
    refine ⟨⟨?_, ?_, ?_, by rw [ha]; rfl⟩, ⟨?_⟩⟩
    · refine reachable_read_cons ?_
      rw [shapeOf_nScalar (n_lt_of_valid hv)]
      exact hR.1
    · rw [pcsRootOf, rootHistory_eq_concat]
      exact Rom.boundary_append_read (Ev.read (nScalar x.n) :: _) _
    · rw [pcsRootOf, rootHistory_eq_concat]
      exact Rom.grindBits_append_read (Ev.read (nScalar x.n) :: _) _
    · exact commits_rootHistory ..
  · obtain ⟨hroot, hpre⟩ := rootH_pcsSeeds_of_not_valid x H hv
    rw [hroot, hpre]
    exact ⟨⟨reachable_read_cons .nil, trivial, rfl, by rw [after_read_pcsAnyProgram]; rfl⟩, ⟨rfl⟩⟩

end Roots

/-! ## What the engine asks of the verifier -/

section Verifier

variable {ℓ : LeanPcs.Protocol.Compile.Rom.Log 5} {x : PcsStatement} {π : Proof}

/-- **An accepted opening is an accepting run of the program** from the statement's root
history. -/
theorem acceptsGen_pcs
    (h : verifyWithHash (m := Option) (kit.hashAt ℓ) (lookF ℓ) ⟨x.n⟩ x.commitment x.claim π =
      some true) :
    AcceptsGen Completion.stock pcsSeeds pcsAnyProgram (kit.hashAt ℓ) (lookF ℓ)
      (x, π) := by
  obtain ⟨first, rest, seed, folds, s, hl, hseed, hrun⟩ := accepts_of_verifyWithHash h
  have hv : Shape.Valid ⟨x.n⟩ := valid_of_ladder hl
  obtain ⟨hist, hx⟩ := xrunC_of_verifyWhir hrun (pcsSeeds.rootH x (kit.hashAt ℓ))
  refine ⟨seed, s, pcsSeeds.rootH x (kit.hashAt ℓ) ++ hist,
    (pcsSeed_run _ _ x).trans hseed, ?_⟩
  have hlev : (Spec.LeanPcs.ladder x.n).getD [] = first :: rest := by
    rw [show Spec.LeanPcs.ladder x.n = some (first :: rest) from hl]
    rfl
  rw [Rom.nodeAt, after_rootH_pcsSeeds x _ hv, Option.getD_some, pre_pcsSeeds x hv, hlev]
  exact hx

/-- **An accepted opening under a log that is not good is doomed, and its run fails the static
condition**: the statement's root history is a doomed boundary prefix of the extracted history,
which fails `pcsAnyG`. -/
theorem doomedGen_pcs
    (h : verifyWithHash (m := Option) (kit.hashAt ℓ) (lookF ℓ) ⟨x.n⟩ x.commitment x.claim π =
      some true)
    (hg : ¬ GoodLog x ℓ) :
    DoomedGen pcsAnyCert Completion.stock pcsSeeds (kit.hashAt ℓ) (lookF ℓ) (x, π) ∧
      ¬ pcsAnyG (extractedGen Completion.stock pcsSeeds pcsAnyProgram
        (kit.hashAt ℓ) (lookF ℓ) (x, π)) := by
  obtain ⟨first, rest, -, -, -, hl, -, -⟩ := accepts_of_verifyWithHash h
  have hv : Shape.Valid ⟨x.n⟩ := valid_of_ladder hl
  obtain ⟨seed, s, -, hx⟩ := (acceptsGen_pcs h).xrunC_eq
  have hpre := xrunC_prefix _ _ _ _ _ _ _ hx
  have hroot := rootH_pcsSeeds x (kit.hashAt ℓ) hv
  have hW := wellShaped_extract (kit.hashAt ℓ) x.commitment.root (rootHeight ⟨x.n⟩)
    (2 ^ laneBits)
  refine ⟨⟨_, hpre, le_rfl, (rootOkGen_pcs x (kit.hashAt ℓ)).1.2.1, ?_⟩, fun hG ↦ hg ?_⟩
  · rw [hroot]
    exact (pcsAnyD_nScalar hv _).mpr (pcsCertS_D_root hv _ hW _ _ (Vector.length_toList ..))
  · rw [hroot] at hpre
    obtain ⟨t, ht⟩ := hpre
    rw [← ht, List.cons_append, pcsAnyG_nScalar hv] at hG
    exact ⟨hv, hG.2 _ _ _ hW (Vector.length_toList ..)
      (List.take_left' (length_pcsRootOf x _))⟩

end Verifier

end LeanPcs

end
