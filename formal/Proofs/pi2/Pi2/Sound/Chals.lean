module

public import Pi2.Sound.Chan

/-!
# π2's verifier as a script

At an instance whose verifier reads three claim hashes (`Algebra.hReads`), π2's reduction followed by `finish` is a
script (`Pi2.Sound.script`): blocks of reads each ended by a draw of the rate (its challenge `chalOf`, and `γ` the
second of `α`'s), then reads with no challenge, then the stream read whole, then the reduction read off what was read (`reduceValues_script` with the fold values, D8t:
`valuesBlocks`, `coreValues`; `reduceBlock_script` with the block fold, S32: `blockBlocks`, `coreBlock`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec Spec.Field Spec.Keccak Spec.Pi2 Pi2.Piop LeanPcs.Field

/-! ## What the reads give -/

/-- **The head** from the reads before `t`: the statement's words and the three hashes' scalars, the hashes, no
roots, `W`'s and `Q`'s roots (their two parts) and out-of-domain answers, `α, γ, t`. -/
def headOf (statement : List E) (h1 h2 h3 wh wt wo qh qt qo : Bytes) (alpha gamma t : E) : Head :=
  ⟨statement ++ hashLimbs h1 ++ hashLimbs h2 ++ hashLimbs h3, [h1, h2, h3], [], wh ++ wt, qh ++ qt,
    Pi1.scalarOfBytes wo, Pi1.scalarOfBytes qo, alpha, gamma, t⟩

/-- The blocks before `t`'s: three hashes, `W`'s root and answer, then `α, γ` (one rate); `Q`'s root and answer, then
`t`. -/
def headBlocks : List (List Nat) := [[40, 40, 40, 16, 24, 24], [16, 24, 24]]

/-- **D8t's blocks**: the head's, then the eight fold values and `σ(t)`, then `ρ`. -/
def valuesBlocks : List (List Nat) := headBlocks ++ [List.replicate 9 24]

/-- **D8t's reads**: the head, the fold values, `σ(t)`, `ρ`. -/
structure ValuesView where
  head : Head
  a : Array E
  sigmaT : E
  rho : E

/-- D8t's reads off the script's. -/
def viewValues (statement : List E) (rs : List (List Bytes × Bytes)) : Option ValuesView :=
  match rs with
  | [([h1, h2, h3, wh, wt, wo], ag), ([qh, qt, qo], t), ([a0, a1, a2, a3, a4, a5, a6, a7, s], rho)] =>
    some ⟨headOf statement h1 h2 h3 wh wt wo qh qt qo (chalOf ag) (Pi1.challengeAt ag 1) (chalOf t),
      ([a0, a1, a2, a3, a4, a5, a6, a7].map Pi1.scalarOfBytes).toArray, Pi1.scalarOfBytes s, chalOf rho⟩
  | _ => none

/-- **D8t's reduction read off the script's reads.** -/
def coreValues (spec : VerifierSpec) (statement : List E) (rs : List (List Bytes × Bytes)) (_tl : List Bytes) :
    Option Reduced :=
  (viewValues statement rs).bind fun v ↦
    if valuesAll spec v.head v.a v.sigmaT = 0 then none else some (valuesReduced spec v.head v.a v.sigmaT v.rho)

/-- **S32's blocks**: the head's, then `P`'s four coefficients and `x`, then the half row's sixteen values and `ρ`. -/
def blockBlocks : List (List Nat) := headBlocks ++ [List.replicate 4 24, List.replicate 16 24]

/-- **S32's reads**: the head, `P`'s coefficients, `x`, the half row, `ρ`. -/
structure BlockView where
  head : Head
  c : List E
  x : E
  b : Array E
  rho : E

/-- S32's reads off the script's. -/
def viewBlock (statement : List E) (rs : List (List Bytes × Bytes)) : Option BlockView :=
  match rs with
  | [([h1, h2, h3, wh, wt, wo], ag), ([qh, qt, qo], t), ([c0, c1, c2, c3], x),
      ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], rho)] =>
    some ⟨headOf statement h1 h2 h3 wh wt wo qh qt qo (chalOf ag) (Pi1.challengeAt ag 1) (chalOf t),
      [c0, c1, c2, c3].map Pi1.scalarOfBytes, chalOf x,
      ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15].map Pi1.scalarOfBytes).toArray,
      chalOf rho⟩
  | _ => none

/-- **S32's reduction read off the script's reads.** -/
def coreBlock (spec : VerifierSpec) (statement : List E) (rs : List (List Bytes × Bytes)) (_tl : List Bytes) :
    Option Reduced :=
  (viewBlock statement rs).bind fun v ↦ blockTail spec v.head v.c v.x v.b v.rho

section Script

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

omit [LawfulMonad m] in
theorem liftOpt_ite {α : Type} (c : Prop) [Decidable c] (x : α) :
    (Pi2.Piop.liftOpt (if c then none else some x) : ChanM m α) = if c then failure else pure x := by
  split <;> rfl

omit [Monad m] [LawfulMonad m] in
/-- Two channel programs with the same runs are equal. -/
theorem chanM_ext {α : Type} {x y : ChanM m α} (h : ∀ c, runC x c = runC y c) : x = y := by
  funext c
  exact OptionT.ext (h c)

/-- A check before `finish` or after it. -/
theorem check_finish {α : Type} (c : Prop) [Decidable c] (x : α) :
    (do let r ← (if c then failure else pure x : ChanM m α); (finish : ChanM m Unit); pure r) =
      (do (finish : ChanM m Unit); Pi2.Piop.liftOpt (if c then none else some x)) := by
  refine chanM_ext fun ch ↦ ?_
  rw [runC_bind, runC_bind, runC_finish, liftOpt_ite]
  by_cases hc : c
  · simp only [hc, ↓reduceIte, runC_failure, pure_bind]
    split <;> simp
  · simp only [hc, ↓reduceIte, runC_pure, pure_bind, runC_bind, runC_finish]

/-- An optional value before `finish` or after it. -/
theorem liftOpt_finish {α : Type} (o : Option α) :
    (do let r ← (Pi2.Piop.liftOpt o : ChanM m α); (finish : ChanM m Unit); pure r) =
      (do (finish : ChanM m Unit); Pi2.Piop.liftOpt o) := by
  refine chanM_ext fun ch ↦ ?_
  rw [runC_bind, runC_bind, runC_finish, runC_liftOpt]
  cases o with
  | none => split <;> simp [runC_liftOpt]
  | some x => simp only [Option.map_some, pure_bind, runC_bind, runC_finish, runC_pure, runC_liftOpt]

/-- **A challenge is read off a draw of the rate.** -/
theorem sampleWith_eq : (sampleWith π : ChanM m E) = chalOf <$> drawRate π := by
  refine chanM_ext fun ch ↦ ?_
  have e : runC (chalOf <$> drawRate π) ch = (Option.map fun p ↦ (chalOf p.1, p.2)) <$> runC (drawRate π) ch := by
    simp [runC]
  rw [e, runC_sample, runC_drawRate]
  unfold Spec.Pi1.chainStateWith chalOf
  simp [Functor.map_map, List.take_take]

/-- **`α, γ` are read off one draw of the rate.** -/
theorem samplePairWith_eq :
    (samplePairWith π : ChanM m (E × E)) = (fun r ↦ (chalOf r, Pi1.challengeAt r 1)) <$> drawRate π := by
  refine chanM_ext fun ch ↦ ?_
  have e : runC ((fun r ↦ (chalOf r, Pi1.challengeAt r 1)) <$> drawRate π) ch =
      (Option.map fun p ↦ ((chalOf p.1, Pi1.challengeAt p.1 1), p.2)) <$> runC (drawRate π) ch := by
    simp [runC]
  rw [e, runC_samplePair, runC_drawRate]
  simp [Functor.map_map]

theorem nextScalars_eq (n : Nat) :
    (nextScalars n : ChanM m (List E)) = (List.map Pi1.scalarOfBytes) <$> takes (List.replicate n 24) := by
  unfold nextScalars takes
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.mapM_append, ih, List.replicate_succ', List.mapM_append]
    simp [nextScalar, map_eq_bind_pure_comp, bind_assoc]

theorem replicate_eight : List.replicate (2 ^ 3) (24 : Nat) = [24, 24, 24, 24, 24, 24, 24, 24] := rfl

theorem replicate_nine : List.replicate 9 (24 : Nat) = [24, 24, 24, 24, 24, 24, 24, 24, 24] := rfl

/-- **D8t's reduction is a script**: at an instance reading three claim hashes, rows of eight. -/
theorem reduceValues_script (spec : VerifierSpec) (hr : spec.reads = [.hash, .hash, .hash])
    (hf : spec.fold = .values) (hl : spec.logRow = 3) (statement : List E) :
    (do let r ← reduceAnyWith π spec statement; (finish : ChanM m Unit); pure r) =
      script π valuesBlocks [] (coreValues spec statement) := by
  unfold reduceAnyWith
  simp only [hr, hf, reduceValuesWith_eq, hl, nextScalars_eq, replicate_eight, sampleWith_eq π,
    samplePairWith_eq π]
  simp only [readPublic, List.foldlM_cons, List.foldlM_nil, nextRoot, nextScalar, bind_assoc, pure_bind,
    map_eq_bind_pure_comp, Function.comp_apply, check_finish]
  simp only [script, runBlocks, block, takes, valuesBlocks, headBlocks, List.cons_append, List.nil_append,
    replicate_nine, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  simp only [coreValues, viewValues, Option.bind_some, headOf, hashLimbs, List.map_cons, List.map_nil]

theorem replicate_four : List.replicate 4 (24 : Nat) = [24, 24, 24, 24] := rfl

theorem replicate_sixteen : List.replicate (2 ^ (5 - 1)) (24 : Nat) =
    [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24] := rfl

theorem replicate_sixteen' : List.replicate 16 (24 : Nat) =
    [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24] := rfl

/-- **S32's reduction is a script**: at an instance reading three claim hashes, rows of thirty-two. -/
theorem reduceBlock_script (spec : VerifierSpec) (hr : spec.reads = [.hash, .hash, .hash])
    (hf : spec.fold = .block) (hl : spec.logRow = 5) (statement : List E) :
    (do let r ← reduceAnyWith π spec statement; (finish : ChanM m Unit); pure r) =
      script π blockBlocks [] (coreBlock spec statement) := by
  unfold reduceAnyWith
  simp only [hr, hf, reduceBlockWith_eq, hl, nextScalars_eq, replicate_four, replicate_sixteen, sampleWith_eq π,
    samplePairWith_eq π]
  simp only [readPublic, List.foldlM_cons, List.foldlM_nil, nextRoot, nextScalar, bind_assoc, pure_bind,
    map_eq_bind_pure_comp, Function.comp_apply, liftOpt_finish]
  simp only [script, runBlocks, block, takes, blockBlocks, headBlocks, List.cons_append, List.nil_append,
    replicate_four, replicate_sixteen', List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  simp only [coreBlock, viewBlock, Option.bind_some, headOf, hashLimbs, List.map_cons, List.map_nil]

end Script

/-! ## The verifier -/

/-- A fold's blocks. -/
def blocksOf : Spec.Pi2.Fold → List (List Nat)
  | .values => valuesBlocks
  | .block => blockBlocks

/-- A fold's reads after the last challenge: none. -/
def tailOf : Spec.Pi2.Fold → List Nat
  | .values => []
  | .block => []

/-- A fold's reduction read off the script's reads. -/
def coreOf : Spec.Pi2.Fold → VerifierSpec → List E → List (List Bytes × Bytes) → List Bytes → Option Reduced
  | .values => coreValues
  | .block => coreBlock

/-- **The stream's length** a fold's verifier reads whole: `464` bytes with the fold values, `728` with the block
fold. -/
def streamLen (fold : Spec.Pi2.Fold) : Nat := ((blocksOf fold).map List.sum).sum + (tailOf fold).sum

/-- **The verifier read off the chain's states**: the reduction, where the stream has the fold's length. -/
def verifyCore (fold : Spec.Pi2.Fold) (spec : VerifierSpec) (statement : List E) (stream : Bytes) (sts : List Bytes) :
    Option Reduced :=
  if streamLen fold = stream.length then
    coreOf fold spec statement (results stream 0 (blocksOf fold) sts)
      (chunks stream ((blocksOf fold).map List.sum).sum (tailOf fold))
  else none

section Verify

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

theorem reduce_script (fold : Spec.Pi2.Fold) (spec : VerifierSpec) (hr : spec.reads = [.hash, .hash, .hash])
    (hf : spec.fold = fold) (hl : spec.logRow = foldLogRow fold) (statement : List E) :
    (do let r ← reduceAnyWith π spec statement; (finish : ChanM m Unit); pure r) =
      script π (blocksOf fold) (tailOf fold) (coreOf fold spec statement) := by
  cases fold with
  | values => exact reduceValues_script π spec hr hf hl statement
  | block => exact reduceBlock_script π spec hr hf hl statement

/-- **π2's verifier is a chain of SHAKE256 calls, then arithmetic**: the seed of the claim, then the chain over the
segments of the fold's blocks that fit in the stream, the reduction read off the chain's states
(`verifyCore`). -/
theorem verifyWith_eq (inst : Instance) (fold : Spec.Pi2.Fold) (hr : inst.spec.reads = [.hash, .hash, .hash])
    (hf : inst.spec.fold = fold) (hl : inst.spec.logRow = foldLogRow fold) (claim stream : Bytes) :
    inst.verifyWith π claim stream =
      (match publicInputOf claim with
      | none => pure none
      | some publicInput => do
        let seed ← Spec.Pi1.seedWith π fold.name inst.iv claim
        verifyCore fold inst.spec (statementWords publicInput) stream <$>
          chainWith π seed (segs stream 0 0 (blocksOf fold))) := by
  unfold Instance.verifyWith
  cases publicInputOf claim with
  | none => rfl
  | some publicInput =>
    simp only [hf]
    refine bind_congr fun seed ↦ ?_
    have h := runC_script π (blocksOf fold) (tailOf fold) (coreOf fold inst.spec (statementWords publicInput))
      (Chan.init seed stream) (Nat.zero_le _)
    rw [← reduce_script π fold inst.spec hr hf hl] at h
    unfold runC at h
    simp only [map_eq_bind_pure_comp, Chan.init, Nat.zero_add] at h ⊢
    exact Eq.trans (by rfl) (h.trans (by rfl))

end Verify

end Pi2.Sound

end
