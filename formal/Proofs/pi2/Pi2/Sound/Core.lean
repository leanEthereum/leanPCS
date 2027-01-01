module

public import Pi2.Sound.Frame
public import Pi2.Sound.View
public import PcsUse.Sponge

/-!
# π2's soundness: the view and the bad challenge

What the verifier saw of an accepted outcome (`ViewF`): the setups, the PIOP's input, π2's public input, the verifier's
chain and reduction, the openings' verdicts. The head's facts (`headFacts`), the fold's view of the chain's results
(`viewValues_results`, `viewBlock_results`), and a challenge in its bad set off the chain's rates (`badHit`), at `W`'s
and `Q`'s commitments of a reduction (`wCommit`, `qCommit`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters Spec.Pi2 Pi2.Piop
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Security.Recursion (Setup)
open PcsUse (Always)

/-! ## The view of an accepted outcome -/

/-- **What the verifier saw** of an outcome. -/
structure ViewF where
  st : Setup
  input : Bytes
  statement : Bytes
  publicInput : Bytes
  chain : ChainView
  reduced : Reduced
  verdicts : List Bool

/-- The view's stream: the PIOP's input past the claim. -/
def ViewF.stream (v : ViewF) : Bytes := v.input.drop claimBytesLen

export PcsUse (always_true)

theorem always_reduceF (fold : Fold) (inst : Instance) (input : Bytes) :
    Always (reduceF fold inst input) fun p ↦ ∀ R, p.2 = some R → ∃ c P, p.1 = some c ∧
      publicInputOf (input.take claimBytesLen) = some P ∧
      c.seedMsg = fold.name ++ inst.iv ++ input.take claimBytesLen ∧
      c.segs = segs (input.drop claimBytesLen) 0 0 (blocksOf fold) ∧
      verifyCore fold inst.spec (statementWords P) (input.drop claimBytesLen) c.rates = some R := by
  unfold reduceF
  split
  · exact fun R h ↦ by cases h
  next P hP =>
    refine PcsUse.always_bind (always_true _) fun seed _ ↦ PcsUse.always_bind (always_true _) fun sts _ ↦ ?_
    exact fun R h ↦ ⟨_, P, rfl, hP, rfl, rfl, h⟩

/-! ## The head's facts -/

/-- A slice within bounds has length `b − a`. -/
theorem length_slice {s : Bytes} {a b : Nat} (h : b ≤ s.length) (hab : a ≤ b) : (slice s a b).length = b - a := by
  unfold slice
  simp only [List.length_take, List.length_drop]
  omega

/-- What `Algebra` asks of the head, and `W`'s commitment's parts. -/
structure HeadFacts (statement : List E) (s : Bytes) (head : Head) : Prop where
  hashes : head.hashes.length = 3
  hashLen : ∀ h ∈ head.hashes, h.length = 40
  scalars : head.scalars = statement ++ head.hashes.flatMap hashLimbs
  roots : head.publicRoots = []
  wRoot : head.witnessRoot = slice s 120 136 ++ slice s 136 160
  qRoot : head.quotientRoot = slice s 160 176 ++ slice s 176 200

/-- The head read from a stream of at least `200` bytes satisfies `HeadFacts`: three 40-byte hashes, its scalars, no
  public roots, and `W`'s and `Q`'s roots at their offsets. -/
theorem headFacts (statement : List E) {s : Bytes} (hs : 200 ≤ s.length) (alpha gamma t : E) :
    HeadFacts statement s (headOf statement (slice s 0 40) (slice s 40 80) (slice s 80 120) (slice s 120 136)
      (slice s 136 160) (slice s 160 176) (slice s 176 200) alpha gamma t) where
  hashes := rfl
  hashLen := by
    intro h hh
    simp only [headOf, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl <;> exact length_slice (by omega) (by omega)
  scalars := by simp [headOf, List.append_assoc]
  roots := rfl
  wRoot := rfl
  qRoot := rfl

/-- **D8t's reads, viewed**: off the chain's rates, the head of the stream's slices. -/
theorem viewValues_results (statement : List E) (s : Bytes) (sts : List Bytes) :
    ∃ vv, viewValues statement (results s 0 valuesBlocks sts) = some vv ∧
      vv.head = headOf statement (slice s 0 40) (slice s 40 80) (slice s 80 120) (slice s 120 136)
        (slice s 136 160) (slice s 160 176) (slice s 176 200) vv.head.alpha vv.head.gamma vv.head.t ∧
        vv.a.size = 8 := by
  refine ⟨_, rfl, ?_, rfl⟩
  rfl

/-- **S32's reads, viewed.** -/
theorem viewBlock_results (statement : List E) (s : Bytes) (sts : List Bytes) :
    ∃ bv, viewBlock statement (results s 0 blockBlocks sts) = some bv ∧
      bv.head = headOf statement (slice s 0 40) (slice s 40 80) (slice s 80 120) (slice s 120 136)
        (slice s 136 160) (slice s 160 176) (slice s 176 200) bv.head.alpha bv.head.gamma bv.head.t := by
  refine ⟨_, rfl, ?_⟩
  rfl

theorem blockFinish_head {spec : VerifierSpec} {head : Head} {theta : E} {tl : BlockTail} {x : E} {b : Array E}
    {rho sigma : E} {red : Reduced} (h : blockFinish spec head theta tl x b rho sigma = some red) :
    red.hashes = head.hashes ∧ red.witnessRoot = head.witnessRoot ∧ red.quotientRoot = head.quotientRoot := by
  unfold blockFinish at h
  obtain ⟨q, -, hq⟩ := Option.map_eq_some_iff.mp h
  subst hq
  generalize stackVars spec.logN = sv
  obtain ⟨_, _, _⟩ := sv
  exact ⟨rfl, rfl, rfl⟩

/-- The block tail's reduction keeps the head's hashes and roots. -/
theorem blockTail_head {spec : VerifierSpec} {head : Head} {c : List E} {x : E} {b : Array E} {rho : E}
    {red : Reduced} (h : blockTail spec head c x b rho = some red) :
    red.hashes = head.hashes ∧ red.witnessRoot = head.witnessRoot ∧ red.quotientRoot = head.quotientRoot := by
  unfold blockTail at h
  dsimp only at h
  split at h
  · cases h
  · exact blockFinish_head h

/-! ## The commitments and the bad challenge -/

/-- `W`'s commitment of a reduction. -/
def wCommit (R : Reduced) : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes R.witnessRoot⟩

/-- `Q`'s commitment of a reduction. -/
def qCommit (R : Reduced) : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes R.quotientRoot⟩

/-- **A challenge in its bad set**, off the chain's rates. -/
def badHit (fold : Fold) (bad : BadSets) (inst : Instance) (statement : List E) (s : Bytes) (sts : List Bytes)
    (W : WWords inst) (Q : QWords inst) : Prop :=
  match fold with
  | .values =>
    match viewValues statement (results s 0 valuesBlocks sts) with
    | some vv =>
      bad.alpha inst vv.head.scalars W vv.head.alpha ∨ bad.gamma inst vv.head.scalars W vv.head.alpha vv.head.gamma ∨
        bad.t inst vv.head.scalars W vv.head.alpha vv.head.gamma Q vv.head.t ∨
        bad.rho inst vv.head.scalars W vv.head.alpha vv.head.gamma Q vv.head.t vv.a vv.sigmaT vv.rho
    | none => False
  | .block =>
    match viewBlock statement (results s 0 blockBlocks sts) with
    | some bv =>
      bad.alpha inst bv.head.scalars W bv.head.alpha ∨ bad.gamma inst bv.head.scalars W bv.head.alpha bv.head.gamma ∨
        bad.t inst bv.head.scalars W bv.head.alpha bv.head.gamma Q bv.head.t ∨
        bad.x inst bv.head.scalars W bv.head.alpha bv.head.gamma Q bv.head.t bv.c bv.x ∨
        bad.rhoBlock inst bv.head.scalars W bv.head.alpha bv.head.gamma Q bv.head.t bv.c bv.x bv.b bv.rho
    | none => False

end Pi2.Sound

end
