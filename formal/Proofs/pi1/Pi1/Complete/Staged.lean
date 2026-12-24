-- New here: π1-rec4's honest prover with each stop of its run named.
module

public import Spec.Pi1.Prover
public import Mathlib.Control.Lawful

/-!
# π1-rec4's honest prover, staged

The honest prover (`Spec.Pi1.proveWith`) stops (`none`) when the witness has no placed trace, a commitment is
missing, a phase of the writer refuses (Flock's prover or `C2`'s data before `C2`'s commitment: `front`; the
verifier's combined claims or the batching sumcheck after it: `back`), or an opening is refused (`opening`, naming
which; `order` when the combined claims are not `C1`'s, `C2`'s and the setup's in this order). **`proveAll`** is
the same run in `ExceptT`, each stop thrown with its name (`Fail`), cut at the commitments: the writer's run before
`C2`'s commitment (`front`) and after it (`back`), each over the channel the previous one leaves, and the openings
(`openOf`) in the order of the combined claims. **`proveWith_eq`**: `proveWith = Except.toOption <$> proveAll`.

The phases (`traceOf`, `qflockOf`, `c1Words`, `flockProve`, `c2Of`, `valuesAt`, `combinedOn`, `batchProve`) are
never unfolded.
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm

/-- **Where the honest run stops.** -/
inductive Fail where
  | setup | trace | commit | front | back | order
  /-- An opening refused: which of `C1`'s, `C2`'s and the setup's. -/
  | opening (c1 c2 setup : Bool)
  deriving DecidableEq

section Stages

variable {m : Type → Type} [Monad m] (fs pcs : KeccakState → m KeccakState) {ε : Type} (err : Fail → ε)

/-- **A value, or the stop `e`.** -/
def someOrS {α : Type} (x : m (Option α)) (e : ε) : ExceptT ε m α := do
  let some a ← (x : m _) | throw e
  pure a

/-- **A commitment, or a stop.** -/
def commitS (shape : LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) : ExceptT ε m (LeanPcs.Prover.Committed shape) :=
  someOrS (LeanPcs.Prover.commit pcs shape words) (err .commit)

/-- `C2`'s words as a vector of its shape. -/
def c2Vector (shape : Shape) (c2 : C2Data) : Vector K (2 ^ (c2Shape shape c2).n) :=
  Vector.ofFn fun i ↦ c2.words.getD i.val 0

/-- **The writer before `C2`'s commitment**: the row counts, `C1`'s root and out-of-domain answer, the bus's wide
draw, Flock's prover, `C2`'s data; `C2`'s data, `α` and `β`, or `none`. -/
def front (shape : Shape) (program : KeccakVm.Program) (trace : Trace) (z : Array K) (c1 : LeanPcs.Commitment) :
    WriterM m (Option (C2Data × List E × E)) := do
  for rows in trace.shape.tableRows do sendInteger rows 4
  sendRoot (LeanPcs.digestBytes c1.root)
  send c1.oodValue
  let bus ← sampleWideW fs 4
  let alphas := busSquares (bus.getD 0 0) 4
  let (beta, gamma, eqFirst) := (bus.getD 1 0, bus.getD 2 0, bus.getD 3 0)
  let some _ ← flockProve fs (keccakR1csLogSize + shape.heights.getD opSha3 0) eqFirst z | pure none
  let some c2 := c2Of trace program z alphas beta gamma | pure none
  pure (some (c2, alphas, beta))

/-- **The writer after `C2`'s commitment**: its root and out-of-domain answer, the point draw, the values at `t`, the
late draw, the verifier's combined claims on the stream so far, the batching sumcheck; the claims' commitments in
order and the batch's point, or `none`. -/
def back (shape : Shape) (seed publicInput : Bytes) (trace : Trace) (c1w fw : Array K) (c2 : C2Data)
    (alphas : List E) (beta : E) (c2com : LeanPcs.Commitment) : WriterM m (Option (List Commitment × List E)) := do
  sendRoot (LeanPcs.digestBytes c2com.root)
  send c2com.oodValue
  let pointDraw ← sampleWideW fs 5
  sendAll (valuesAt trace c1w fw c2 alphas beta (pointDraw.getD 0 0))
  let _ ← sampleWideW fs 4
  let some out ← StateT.lift (combinedOn fs shape seed publicInput (← get).stream.toList) | pure none
  let stacks : Commitment → Array K
    | .c1 => c1w
    | .c2 => c2.words
    | .setup => fw
  let some (point, _) ← batchProve fs out.combined out.layouts out.ringMap out.lambda stacks | pure none
  pure (some (out.combined.map (·.1), point))

/-- **One commitment's opening** at the batch's point. -/
def openOf {s1 s2 s3 : LeanPcs.Shape} (c1 : LeanPcs.Prover.Committed s1) (c2 : LeanPcs.Prover.Committed s2)
    (f : LeanPcs.Prover.Committed s3) (point : List E) : Commitment → m (Option (Bytes × Bytes))
  | .c1 => openingWith pcs c1 point
  | .c2 => openingWith pcs c2 point
  | .setup => openingWith pcs f point

/-- **The seed**: the contract's IV of the setup commitment, then the seed of it and the public input. -/
def seedOf (shape : Shape) (programIv publicInput : Bytes) (f : LeanPcs.Commitment) : m Bytes := do
  let iv ← contractIvWith fs shape programIv f
  seedWith fs name iv publicInput

/-- **The honest prover, staged**: `proveWith`, each stop thrown with its name. -/
def proveAll (shape : Shape) (programIv : Bytes) (program : KeccakVm.Program) (publicInput : Bytes)
    (witness : KeccakVm.Witness) : ExceptT ε m Proof := do
  let some trace := traceOf shape program publicInput witness | throw (err .trace)
  let c1 ← commitS pcs err (c1Shape trace.shape) (c1Words trace (qflockOf trace))
  let f ← commitS pcs err (setupShape shape) (setupWords program shape)
  let seed ← (seedOf fs shape programIv publicInput f.commitment : m _)
  let r ← ((front fs shape program trace (qflockOf trace) c1.commitment).run (KeccakChannel.writer seed) : m _)
  let some (c2, alphas, beta) := r.1 | throw (err .front)
  let c2c ← commitS pcs err (c2Shape shape c2) (c2Vector shape c2)
  let r' ← ((back fs shape seed publicInput trace c1.words.toArray f.words.toArray c2 alphas beta
    c2c.commitment).run r.2 : m _)
  let some (order, point) := r'.1 | throw (err .back)
  match order with
  | [.c1, .c2, .setup] => do
    let o1 ← (openingWith pcs c1 point : m _)
    let o2 ← (openingWith pcs c2c point : m _)
    let o3 ← (openingWith pcs f point : m _)
    match o1, o2, o3 with
    | some a1, some a2, some a3 => pure ⟨r'.2.stream.toList, [a1, a2, a3]⟩
    | _, _, _ => throw (err (.opening o1.isNone o2.isNone o3.isNone))
  | _ => do
    let openings ← (order.mapM (openOf pcs c1 c2c f point) : m _)
    if openings.all Option.isSome then pure ⟨r'.2.stream.toList, openings.filterMap id⟩ else throw (err .order)

end Stages

/-! ## The staged prover is the prover -/

section Eq

variable {m : Type → Type} [Monad m] [LawfulMonad m] {ε α β : Type}

/-- Running a lift then `f` runs `x`, then `f`'s run. -/
theorem run_lift_bind (x : m α) (f : α → ExceptT ε m β) :
    ((monadLift x : ExceptT ε m α) >>= f).run = x >>= fun a ↦ (f a).run := by
  simp only [ExceptT.run_bind, ExceptT.run_monadLift, monadLift_self, bind_map_left]

/-- A bind after `throw` is the `throw`. -/
theorem throw_bind' (e : ε) (f : α → ExceptT ε m β) : (throw e >>= f : ExceptT ε m β) = throw e := by
  apply ExceptT.ext
  simp only [ExceptT.run_bind, ExceptT.run_throw, pure_bind]

theorem res_lift (x : m α) (k : α → ExceptT ε m β) :
    Except.toOption <$> ((monadLift x : ExceptT ε m α) >>= k).run = x >>= fun a ↦ Except.toOption <$> (k a).run := by
  rw [run_lift_bind, map_bind]

theorem res_liftM (x : m α) (k : α → ExceptT ε m β) :
    Except.toOption <$> ((liftM x : ExceptT ε m α) >>= k).run = x >>= fun a ↦ Except.toOption <$> (k a).run :=
  res_lift x k

theorem res_someOrS (x : m (Option α)) (e : ε) (k : α → ExceptT ε m β) :
    Except.toOption <$> (someOrS x e >>= k).run =
      x >>= fun o ↦ match o with
        | some a => Except.toOption <$> (k a).run
        | none => pure none := by
  unfold someOrS
  rw [bind_assoc, res_lift]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | a
  · simp [ExceptT.run_throw, Except.toOption]
  · simp

theorem res_throw (e : ε) : Except.toOption <$> (throw e : ExceptT ε m α).run = pure none := by
  simp [ExceptT.run_throw, Except.toOption]

theorem res_pure (a : α) : Except.toOption <$> (pure a : ExceptT ε m α).run = pure (some a) := by
  simp [ExceptT.run_pure, Except.toOption]

/-- A `StateT.lift` then a continuation, run. -/
theorem stateT_run_lift_bind {σ : Type} (x : m α) (f : α → StateT σ m β) (s : σ) :
    (StateT.lift x >>= f).run s = x >>= fun a ↦ (f a).run s := by
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]

variable (fs pcs : KeccakState → m KeccakState) (err : Fail → ε)

/-- **The staged prover is the prover**, its stops forgotten. -/
theorem proveWith_eq (shape : Shape) (programIv : Bytes) (program : KeccakVm.Program) (publicInput : Bytes)
    (witness : KeccakVm.Witness) :
    proveWith fs pcs shape programIv program publicInput witness =
      Except.toOption <$> (proveAll fs pcs err shape programIv program publicInput witness).run := by
  unfold proveWith proveAll
  rcases ht : traceOf shape program publicInput witness with _ | trace
  · simp only [res_throw]
  · simp only [commitS, res_someOrS, res_lift, seedOf, bind_assoc]
    refine bind_congr fun o1 ↦ ?_
    rcases o1 with _ | c1
    · rfl
    refine bind_congr fun of ↦ ?_
    rcases of with _ | f
    · rfl
    refine bind_congr fun iv ↦ bind_congr fun seed ↦ ?_
    simp only [front, StateT.run_bind, bind_assoc]
    refine bind_congr fun p1 ↦ bind_congr fun p2 ↦ bind_congr fun p3 ↦ bind_congr fun p4 ↦ bind_congr fun p5 ↦ ?_
    rcases p5 with ⟨_ | _, ch5⟩
    · simp only [StateT.run_pure, pure_bind, res_throw]
    rcases hc : c2Of trace program (qflockOf trace) (busSquares (p4.1.getD 0 0) 4) (p4.1.getD 1 0) (p4.1.getD 2 0) with _ | c2
    · simp only [StateT.run_pure, pure_bind, res_throw]
    simp only [StateT.run_pure, pure_bind, stateT_run_lift_bind, res_someOrS, bind_assoc, c2Vector]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | c2c
    · simp only [StateT.run_pure, pure_bind]
    simp only [back, StateT.run_bind, bind_assoc, res_liftM]
    refine bind_congr fun q1 ↦ bind_congr fun q2 ↦ bind_congr fun q3 ↦ bind_congr fun q4 ↦ bind_congr fun q5 ↦
      bind_congr fun q6 ↦ bind_congr fun q7 ↦ ?_
    rcases q7 with ⟨_ | out, ch7⟩
    · simp only [StateT.run_pure, pure_bind, res_throw]
    simp only [StateT.run_bind, bind_assoc]
    refine bind_congr fun q8 ↦ ?_
    rcases q8 with ⟨_ | ⟨point, _⟩, ch8⟩
    · simp only [StateT.run_pure, pure_bind, res_throw]
    simp only [StateT.run_pure, pure_bind]
    split
    · rename_i hord
      rw [hord]
      simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, res_liftM]
      refine bind_congr fun o1 ↦ ?_
      refine bind_congr fun o2 ↦ ?_
      refine bind_congr fun o3 ↦ ?_
      rcases o1 with _ | a1 <;> rcases o2 with _ | a2 <;> rcases o3 with _ | a3 <;> simp [Except.toOption]
    · simp only [res_liftM]
      refine bind_congr fun openings ↦ ?_
      split
      · exact (res_pure _).symm
      · exact (res_throw _).symm

end Eq

end Pi1.Complete

end

/-- info: 'Pi1.Complete.proveWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.proveWith_eq
