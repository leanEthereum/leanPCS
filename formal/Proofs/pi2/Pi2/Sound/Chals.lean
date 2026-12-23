module

public import Pi2.Sound.Chan

/-!
# π2's verifier as a script

At an instance whose verifier reads three claim hashes (`Algebra.hReads`), π2's reduction followed by `finish` is a
script (`Pi2.Sound.script`): blocks of reads each ended by a challenge, then reads with no challenge, then the stream
read whole, then the reduction read off what was read (`reduceValues_script` with the fold values, D8t:
`valuesBlocks`, `coreValues`; `reduceSumcheck_script` with the sumcheck, S32: `sumcheckBlocks`, `coreSumcheck`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics Spec.Pi2 Pi2.Piop

/-! ## What the reads give -/

/-- **The head** from the reads before `t`: the statement's words and the three hashes' scalars, the hashes, no
roots, `W`'s and `Q`'s roots (their two parts) and out-of-domain answers, `α, γ, t`. -/
def headOf (statement : List E) (h1 h2 h3 wh wt wo qh qt qo : Bytes) (alpha gamma t : E) : Head :=
  ⟨statement ++ hashLimbs h1 ++ hashLimbs h2 ++ hashLimbs h3, [h1, h2, h3], [], wh ++ wt, qh ++ qt,
    Pi1.scalarOfBytes wo, Pi1.scalarOfBytes qo, alpha, gamma, t⟩

/-- The blocks before `t`'s: three hashes, `W`'s root and answer, then `α`; nothing, then `γ`; `Q`'s root and answer,
then `t`. -/
def headBlocks : List (List Nat) := [[40, 40, 40, 16, 24, 24], [], [16, 24, 24]]

/-- **D8t's blocks**: the head's, then the eight fold values and `σ(t)`, then `ρ`. -/
def valuesBlocks : List (List Nat) := headBlocks ++ [List.replicate 9 24]

/-- **D8t's reads**: the head, the fold values, `σ(t)`, `ρ`. -/
structure ValuesView where
  head : Head
  a : Array E
  sigmaT : E
  rho : E

/-- D8t's reads off the script's. -/
def viewValues (statement : List E) (rs : List (List Bytes × E)) : Option ValuesView :=
  match rs with
  | [([h1, h2, h3, wh, wt, wo], alpha), (_, gamma), ([qh, qt, qo], t), ([a0, a1, a2, a3, a4, a5, a6, a7, s], rho)] =>
    some ⟨headOf statement h1 h2 h3 wh wt wo qh qt qo alpha gamma t,
      ([a0, a1, a2, a3, a4, a5, a6, a7].map Pi1.scalarOfBytes).toArray, Pi1.scalarOfBytes s, rho⟩
  | _ => none

/-- **D8t's reduction read off the script's reads.** -/
def coreValues (spec : VerifierSpec) (statement : List E) (rs : List (List Bytes × E)) (_tl : List Bytes) :
    Option Reduced :=
  (viewValues statement rs).bind fun v ↦
    if valuesAll spec v.head v.a v.sigmaT = 0 then none else some (valuesReduced spec v.head v.a v.sigmaT v.rho)

/-- **S32's blocks**: the head's, then round `0`'s three coefficients and its challenge, then each later round's two
coefficients and its challenge. -/
def sumcheckBlocks : List (List Nat) := headBlocks ++ [[24, 24, 24]] ++ List.replicate 9 [24, 24]

/-- **S32's reads**: the head, round `0`'s coefficients, the later rounds' messages, the challenges, `g_1, g_2`. -/
structure SumcheckView where
  head : Head
  first : List E
  msgs : List (E × E)
  xs : List E
  g1 : E
  g2 : E

/-- S32's reads off the script's. -/
def viewSumcheck (statement : List E) (rs : List (List Bytes × E)) (tl : List Bytes) : Option SumcheckView :=
  match rs, tl with
  | [([h1, h2, h3, wh, wt, wo], alpha), (_, gamma), ([qh, qt, qo], t), ([f0, f1, f2], x0), ([a1, b1], x1),
      ([a2, b2], x2), ([a3, b3], x3), ([a4, b4], x4), ([a5, b5], x5), ([a6, b6], x6), ([a7, b7], x7), ([a8, b8], x8),
      ([a9, b9], x9)], [g1, g2] =>
    some ⟨headOf statement h1 h2 h3 wh wt wo qh qt qo alpha gamma t, [f0, f1, f2].map Pi1.scalarOfBytes,
      [(a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7), (a8, b8), (a9, b9)].map
        fun p ↦ (Pi1.scalarOfBytes p.1, Pi1.scalarOfBytes p.2),
      [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9], Pi1.scalarOfBytes g1, Pi1.scalarOfBytes g2⟩
  | _, _ => none

/-- **S32's reduction read off the script's reads**: `g_1, g_2` the reads after the last round. -/
def coreSumcheck (spec : VerifierSpec) (statement : List E) (rs : List (List Bytes × E)) (tl : List Bytes) :
    Option Reduced :=
  (viewSumcheck statement rs tl).bind fun v ↦
    sumcheckTail spec v.head (v.first.getD 1 0 + v.first.getD 2 0) (roundsPure 10 v.first v.msgs v.xs).2.2
      (roundsPure 10 v.first v.msgs v.xs).2.1 v.g1 v.g2

theorem roundsPure_ten (first : List E) (m1 m2 m3 m4 m5 m6 m7 m8 m9 : E × E) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : E) :
    roundsPure 10 first [m1, m2, m3, m4, m5, m6, m7, m8, m9] [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] =
      roundStep 10 9 (roundStep 10 8 (roundStep 10 7 (roundStep 10 6 (roundStep 10 5 (roundStep 10 4
        (roundStep 10 3 (roundStep 10 2 (roundStep 10 1 (roundStep 10 0 (initState 10 first) (0, 0) x0) m1 x1)
          m2 x2) m3 x3) m4 x4) m5 x5) m6 x6) m7 x7) m8 x8) m9 x9 := rfl

section Script

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

theorem liftOpt_ite {α : Type} (c : Prop) [Decidable c] (x : α) :
    (Pi2.Piop.liftOpt (if c then none else some x) : ChanM m α) = if c then failure else pure x := by
  split <;> rfl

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
  simp only [hr, hf, reduceValuesWith_eq, hl, nextScalars_eq, replicate_eight]
  simp only [readPublic, List.foldlM_cons, List.foldlM_nil, nextRoot, nextScalar, bind_assoc, pure_bind,
    map_eq_bind_pure_comp, Function.comp_apply, check_finish]
  simp only [script, runBlocks, block, takes, valuesBlocks, headBlocks, List.cons_append, List.nil_append,
    replicate_nine, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  simp only [coreValues, viewValues, Option.bind_some, headOf, hashLimbs, List.map_cons, List.map_nil]

theorem range_ten : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl

theorem replicate_nine_pairs : List.replicate 9 [24, 24] =
    [[24, 24], [24, 24], [24, 24], [24, 24], [24, 24], [24, 24], [24, 24], [24, 24], [(24 : Nat), 24]] := rfl

/-- **S32's reduction is a script**: at an instance reading three claim hashes, rows of thirty-two. -/
theorem reduceSumcheck_script (spec : VerifierSpec) (hr : spec.reads = [.hash, .hash, .hash])
    (hf : spec.fold = .sumcheck) (hl : spec.logRow = 5) (statement : List E) :
    (do let r ← reduceAnyWith π spec statement; (finish : ChanM m Unit); pure r) =
      script π sumcheckBlocks [24, 24] (coreSumcheck spec statement) := by
  unfold reduceAnyWith
  simp only [hr, hf, reduceSumcheckWith_eq, hl, sumcheckRounds_eq, nextScalars_eq,
    show 2 * 5 = 10 from rfl, range_ten, List.foldlM_cons, List.foldlM_nil, sumcheckRound]
  simp only [readPublic, List.foldlM_cons, List.foldlM_nil, nextRoot, nextScalar, bind_assoc, pure_bind,
    map_eq_bind_pure_comp, Function.comp_apply, List.replicate, takes, List.mapM_cons, List.mapM_nil,
    gt_iff_lt, Nat.lt_irrefl, ↓reduceIte, Nat.zero_lt_succ]
  simp only [script, runBlocks, block, takes, sumcheckBlocks, headBlocks, List.cons_append, List.nil_append,
    replicate_nine_pairs, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  simp only [coreSumcheck, viewSumcheck, Option.bind_some, headOf, hashLimbs, List.map_cons, List.map_nil,
    roundsPure_ten, liftOpt_finish]

end Script

/-! ## The verifier -/

/-- A fold's blocks. -/
def blocksOf : Spec.Pi2.Fold → List (List Nat)
  | .values => valuesBlocks
  | .sumcheck => sumcheckBlocks

/-- A fold's reads after the last challenge. -/
def tailOf : Spec.Pi2.Fold → List Nat
  | .values => []
  | .sumcheck => [24, 24]

/-- A fold's reduction read off the script's reads. -/
def coreOf : Spec.Pi2.Fold → VerifierSpec → List E → List (List Bytes × E) → List Bytes → Option Reduced
  | .values => coreValues
  | .sumcheck => coreSumcheck

/-- **The stream's length** a fold's verifier reads whole: `464` bytes with the fold values, `800` with the sumcheck. -/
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
  | sumcheck => exact reduceSumcheck_script π spec hr hf hl statement

/-- **π2's verifier is a chain of Keccak-256 calls, then arithmetic**: the seed of the claim, then the chain over the
segments of the fold's blocks that fit in the stream, the reduction read off the chain's states
(`verifyCore`). -/
theorem verifyWith_eq (inst : Instance) (fold : Spec.Pi2.Fold) (hr : inst.spec.reads = [.hash, .hash, .hash])
    (hf : inst.spec.fold = fold) (hl : inst.spec.logRow = foldLogRow fold) (claim stream : Bytes) :
    inst.verifyWith π claim stream =
      (match publicInputOf claim with
      | none => pure none
      | some publicInput => do
        let seed ← keccak256With π (fold.name ++ inst.iv ++ claim)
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
