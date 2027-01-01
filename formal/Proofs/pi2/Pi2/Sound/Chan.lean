module

public import Pi2.Sound.Algebra
public import PcsUse.Run

/-!
# π2's channel, run

π2's verifier reads its stream through a channel (`Spec.Pi2.ChanM`): `take` reads bytes, `sampleWith` and
`samplePairWith` hash the state with the bytes read since the last challenge, and read one challenge or two off the
hash's rate (`drawRate`, `chalOf`). A channel program run from a channel (`runC`) is a computation of `m` with an
optional result. A **block** (`block`) reads bytes of given sizes then draws a rate; a run of blocks (`runBlocks`) from
a channel is a chain of hashes (`chainWith`, its rates) over the segments of the blocks that fit in the stream
(`runC_runBlocks`), its result there when every block fits.
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization Spec.Pi2

section Chan

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **A channel program run from a channel**: its value and final channel, or `none` where it rejects. -/
def runC {α : Type} (x : ChanM m α) (c : Chan) : m (Option (α × Chan)) := (x.run c).run

omit [LawfulMonad m] in
/-- `pure a` returns `a`, leaving the channel. -/
theorem runC_pure {α : Type} (a : α) (c : Chan) : runC (pure a : ChanM m α) c = pure (some (a, c)) := by
  simp [runC]

omit [LawfulMonad m] in
/-- A failure runs to `none`. -/
theorem runC_failure {α : Type} (c : Chan) : runC (failure : ChanM m α) c = pure none := by
  simp [runC, StateT.run_failure]

omit [LawfulMonad m] in
/-- Running a bind runs `x`, then `f` from its channel, unless `x` failed. -/
theorem runC_bind {α β : Type} (x : ChanM m α) (f : α → ChanM m β) (c : Chan) :
    runC (x >>= f) c = runC x c >>= fun o ↦ match o with
      | none => pure none
      | some (a, c') => runC (f a) c' := by
  simp only [runC, StateT.run_bind, OptionT.run_bind, Option.elimM]
  refine bind_congr fun o ↦ ?_
  cases o <;> rfl

/-- **`take n`, run**: the `n` bytes at the cursor and the cursor past them, if they are in the stream. -/
theorem runC_take (n : Nat) (c : Chan) :
    runC (take n : ChanM m Bytes) c =
      if c.cursor + n ≤ c.data.length then
        pure (some (slice c.data c.cursor (c.cursor + n), { c with cursor := c.cursor + n }))
      else pure none := by
  unfold take
  simp only [runC, StateT.run_bind, StateT.run_get, pure_bind]
  split
  · simp [StateT.run_set]
  · simp [StateT.run_failure]

/-- **A draw of the rate**: the state hashed with the bytes read since the last challenge, the hash's whole rate; the
state becomes its first `40` bytes. `sampleWith` and `samplePairWith` read their challenges off it
(`sampleWith_eq`, `samplePairWith_eq`). -/
def drawRate (π : KeccakState → m KeccakState) : ChanM m Bytes := do
  let c ← get
  let out ← (Spec.Chain.chainRateWith π (c.state ++ slice c.data c.absorbed c.cursor) : m Bytes)
  set { c with absorbed := c.cursor, state := out.take Spec.Chain.stateBytes }
  return out

/-- **The challenge a rate gives** (`sampleWith`'s, the first of `samplePairWith`'s): its state's. -/
def chalOf (r : Bytes) : E := Spec.Chain.challengeOf (r.take Spec.Chain.stateBytes)

/-- **A draw of the rate, run.** -/
theorem runC_drawRate (π : KeccakState → m KeccakState) (c : Chan) :
    runC (drawRate π) c = (fun r ↦ some (r, { c with absorbed := c.cursor, state := r.take Spec.Chain.stateBytes })) <$>
      Spec.Chain.chainRateWith π (c.state ++ slice c.data c.absorbed c.cursor) := by
  unfold drawRate
  simp [runC, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, OptionT.run_bind,
    OptionT.run_monadLift, Option.elimM, map_eq_bind_pure_comp]

/-- **A wide draw of two, run**: the rate's first challenge and its second. -/
theorem runC_samplePair (π : KeccakState → m KeccakState) (c : Chan) :
    runC (samplePairWith π) c = (fun r ↦ some ((chalOf r, Spec.Chain.challengeAt r 1),
      { c with absorbed := c.cursor, state := r.take Spec.Chain.stateBytes })) <$>
      Spec.Chain.chainRateWith π (c.state ++ slice c.data c.absorbed c.cursor) := by
  unfold samplePairWith chalOf
  simp [runC, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, OptionT.run_bind,
    OptionT.run_monadLift, Option.elimM, map_eq_bind_pure_comp]

/-- **A challenge, run**: the state hashed with the bytes read since the last challenge. -/
theorem runC_sample (π : KeccakState → m KeccakState) (c : Chan) :
    runC (sampleWith π) c =
      (fun st ↦ some (Spec.Chain.challengeOf st, { c with absorbed := c.cursor, state := st })) <$>
        Spec.Chain.chainStateWith π (c.state ++ slice c.data c.absorbed c.cursor) := by
  unfold sampleWith
  simp [runC, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, OptionT.run_bind,
    OptionT.run_monadLift, Option.elimM, map_eq_bind_pure_comp]

/-- `finish` succeeds iff the whole stream has been read. -/
theorem runC_finish (c : Chan) :
    runC (finish : ChanM m Unit) c = if c.cursor = c.data.length then pure (some ((), c)) else pure none := by
  unfold finish
  simp only [runC, StateT.run_bind, StateT.run_get, pure_bind]
  split <;> simp [StateT.run_failure]

/-! ## Takes, blocks, runs of blocks -/

/-- `take`s of the sizes `ns`. -/
def takes (ns : List Nat) : ChanM m (List Bytes) := ns.mapM fun n ↦ take n

/-- The slices of `d` of sizes `ns` from `p`. -/
def chunks (d : Bytes) : Nat → List Nat → List Bytes
  | _, [] => []
  | p, n :: ns => slice d p (p + n) :: chunks d (p + n) ns

/-- `takes ns` returns the chunks of sizes `ns`, or fails if they exceed the data. -/
theorem runC_takes (ns : List Nat) (c : Chan) (hc : c.cursor ≤ c.data.length) :
    runC (takes ns : ChanM m (List Bytes)) c =
      if c.cursor + ns.sum ≤ c.data.length then
        pure (some (chunks c.data c.cursor ns, { c with cursor := c.cursor + ns.sum }))
      else pure none := by
  induction ns generalizing c with
  | nil => simp [takes, runC_pure, chunks, hc]
  | cons n ns ih =>
    unfold takes at ih ⊢
    rw [List.mapM_cons, runC_bind, runC_take]
    by_cases h1 : c.cursor + n ≤ c.data.length
    · simp only [h1, ↓reduceIte, pure_bind, runC_bind]
      rw [ih ⟨c.data, c.cursor + n, c.absorbed, c.state⟩ h1]
      by_cases h2 : c.cursor + n + ns.sum ≤ c.data.length
      · simp only [↓reduceIte, pure_bind, runC_pure, List.sum_cons,
          show c.cursor + (n + ns.sum) ≤ c.data.length by omega, chunks, Nat.add_assoc]
      · simp only [h2, ↓reduceIte, pure_bind, List.sum_cons,
          show ¬ c.cursor + (n + ns.sum) ≤ c.data.length by omega]
    · simp only [h1, ↓reduceIte, pure_bind, List.sum_cons,
        show ¬ c.cursor + (n + ns.sum) ≤ c.data.length by omega]

variable (π : KeccakState → m KeccakState)

/-- **A block**: takes of the sizes `ns`, then a draw of the rate. -/
def block (ns : List Nat) : ChanM m (List Bytes × Bytes) := do
  let bs ← takes ns
  let r ← drawRate π
  pure (bs, r)

/-- **A run of blocks.** -/
def runBlocks : List (List Nat) → ChanM m (List (List Bytes × Bytes))
  | [] => pure []
  | ns :: bl => do
    let b ← block π ns
    let bs ← runBlocks bl
    pure (b :: bs)

/-- **A chain of hashes** (`Spec.Chain.chainRateWith`): each state hashed with its segment gives a rate, whose
first `40` bytes are the next state; the rates. -/
def chainWith (st : Bytes) : List Bytes → m (List Bytes)
  | [] => pure []
  | seg :: segs => do
    let r ← Spec.Chain.chainRateWith π (st ++ seg)
    let rs ← chainWith (r.take Spec.Chain.stateBytes) segs
    pure (r :: rs)

/-- **The segments a run of blocks hashes** from the cursor `p`, the bytes absorbed up to `a`: the blocks' that fit,
each the bytes from the last challenge to the block's end. -/
def segs (d : Bytes) (a p : Nat) : List (List Nat) → List Bytes
  | [] => []
  | ns :: bl => if p + ns.sum ≤ d.length then slice d a (p + ns.sum) :: segs d (p + ns.sum) (p + ns.sum) bl else []

/-- **What a run of blocks reads**: each block's slices and its rate. -/
def results (d : Bytes) : Nat → List (List Nat) → List Bytes → List (List Bytes × Bytes)
  | p, ns :: bl, rs => (chunks d p ns, rs.headD []) :: results d (p + ns.sum) bl rs.tail
  | _, [], _ => []

/-- The channel after a run of blocks. -/
def afterBlocks (c : Chan) : List (List Nat) → List Bytes → Chan
  | ns :: bl, rs =>
    afterBlocks
      { c with
        cursor := c.cursor + ns.sum, absorbed := c.cursor + ns.sum,
        state := (rs.headD c.state).take Spec.Chain.stateBytes } bl rs.tail
  | [], _ => c

theorem afterBlocks_cursor : ∀ (c : Chan) (bl : List (List Nat)) (sts : List Bytes),
    (afterBlocks c bl sts).cursor = c.cursor + (bl.map List.sum).sum ∧ (afterBlocks c bl sts).data = c.data
  | c, [], _ => by simp [afterBlocks]
  | c, ns :: bl, sts => by
    obtain ⟨h1, h2⟩ := afterBlocks_cursor
      ⟨c.data, c.cursor + ns.sum, c.cursor + ns.sum, (sts.headD c.state).take Spec.Chain.stateBytes⟩ bl sts.tail
    simp only [afterBlocks, List.map_cons, List.sum_cons]
    exact ⟨by rw [h1]; simp only; omega, h2⟩

theorem runC_block (ns : List Nat) (c : Chan) (hc : c.cursor ≤ c.data.length) :
    runC (block π ns) c =
      if c.cursor + ns.sum ≤ c.data.length then
        (fun r ↦ some ((chunks c.data c.cursor ns, r),
          { c with
            cursor := c.cursor + ns.sum, absorbed := c.cursor + ns.sum,
            state := r.take Spec.Chain.stateBytes })) <$>
          Spec.Chain.chainRateWith π (c.state ++ slice c.data c.absorbed (c.cursor + ns.sum))
      else pure none := by
  unfold block
  rw [runC_bind, runC_takes _ _ hc]
  split
  · simp only [pure_bind, runC_bind, runC_drawRate, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
      runC_pure]
    rfl
  · simp

/-- **A run of blocks, run**: the chain over the segments of the blocks that fit, and its result when all fit. -/
theorem runC_runBlocks (bl : List (List Nat)) (c : Chan) (hc : c.cursor ≤ c.data.length) :
    runC (runBlocks π bl) c =
      (fun sts ↦ if c.cursor + (bl.map List.sum).sum ≤ c.data.length then
          some (results c.data c.cursor bl sts, afterBlocks c bl sts) else none) <$>
        chainWith π c.state (segs c.data c.absorbed c.cursor bl) := by
  induction bl generalizing c with
  | nil => simp [runBlocks, runC_pure, segs, chainWith, results, afterBlocks, hc]
  | cons ns bl ih =>
    rw [runBlocks, runC_bind, runC_block _ _ _ hc]
    by_cases h1 : c.cursor + ns.sum ≤ c.data.length
    · simp only [h1, ↓reduceIte, bind_map_left, segs, chainWith, map_bind]
      refine bind_congr fun r ↦ ?_
      rw [runC_bind, ih _ (by simpa using h1)]
      simp only [bind_map_left, map_pure]
      refine bind_congr fun sts ↦ ?_
      by_cases h2 : c.cursor + ns.sum + (bl.map List.sum).sum ≤ c.data.length
      · simp only [h2, ↓reduceIte, runC_pure, results, afterBlocks, List.map_cons, List.sum_cons,
          show c.cursor + (ns.sum + (bl.map List.sum).sum) ≤ c.data.length by omega, List.headD_cons, List.tail_cons]
      · simp only [h2, ↓reduceIte, List.map_cons, List.sum_cons,
          show ¬ c.cursor + (ns.sum + (bl.map List.sum).sum) ≤ c.data.length by omega]
    · simp only [h1, ↓reduceIte, pure_bind, segs, chainWith, map_pure, List.map_cons, List.sum_cons,
        show ¬ c.cursor + (ns.sum + (bl.map List.sum).sum) ≤ c.data.length by omega]

/-- **A script**: blocks, then takes with no challenge, then the stream read whole, then a value read off what was
read. -/
def script {α : Type} (bl : List (List Nat)) (tl : List Nat)
    (core : List (List Bytes × Bytes) → List Bytes → Option α) : ChanM m α := do
  let bs ← runBlocks π bl
  let ts ← takes tl
  (finish : ChanM m Unit)
  Pi2.Piop.liftOpt (core bs ts)

omit [LawfulMonad m] in
/-- A lifted option returns it, leaving the channel. -/
theorem runC_liftOpt {α : Type} (o : Option α) (c : Chan) :
    runC (Pi2.Piop.liftOpt o : ChanM m α) c = pure (o.map (·, c)) := by
  cases o
  · exact runC_failure c
  · exact runC_pure _ c

/-- **A script, run**: the chain over the segments of the blocks that fit, and the value read off when the stream is
read whole. -/
theorem runC_script {α : Type} (bl : List (List Nat)) (tl : List Nat)
    (core : List (List Bytes × Bytes) → List Bytes → Option α) (c : Chan) (hc : c.cursor ≤ c.data.length) :
    (Option.map Prod.fst) <$> runC (script π bl tl core) c =
      (fun sts ↦ if c.cursor + (bl.map List.sum).sum + tl.sum = c.data.length then
          core (results c.data c.cursor bl sts) (chunks c.data (c.cursor + (bl.map List.sum).sum) tl) else none) <$>
        chainWith π c.state (segs c.data c.absorbed c.cursor bl) := by
  unfold script
  rw [runC_bind, runC_runBlocks _ _ _ hc, bind_map_left, map_bind, map_eq_bind_pure_comp]
  refine bind_congr fun sts ↦ ?_
  obtain ⟨hcur, hdata⟩ := afterBlocks_cursor c bl sts
  by_cases h1 : c.cursor + (bl.map List.sum).sum ≤ c.data.length
  · simp only [h1, ↓reduceIte]
    rw [runC_bind, runC_takes _ _ (by rw [hcur, hdata]; exact h1), hcur, hdata]
    by_cases h2 : c.cursor + (bl.map List.sum).sum + tl.sum ≤ c.data.length
    · simp only [h2, ↓reduceIte, pure_bind, runC_bind, runC_finish]
      by_cases h3 : c.cursor + (bl.map List.sum).sum + tl.sum = c.data.length
      · simp only [h3, ↓reduceIte, pure_bind, runC_liftOpt, Function.comp_apply]
        cases core (results c.data c.cursor bl sts) (chunks c.data (c.cursor + (bl.map List.sum).sum) tl) <;> simp
      · simp [h3]
    · simp [h2, show ¬ c.cursor + (bl.map List.sum).sum + tl.sum = c.data.length by omega]
  · simp [h1, show ¬ c.cursor + (bl.map List.sum).sum + tl.sum = c.data.length by omega]

end Chan

end Pi2.Sound

end
