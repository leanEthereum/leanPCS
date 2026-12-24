module

public import Pi2.Complete.Iface

/-!
# The honest stream

`Spec.Pi2.streamWith` at a permutation of the identity monad, with D8t's fold values: the stream is the reads, `W`'s
root and out-of-domain answer, `Q`'s, the fold values and `σ(t)`; its challenges are the chain's.
-/

@[expose] public section

namespace Pi2.Complete.Alg

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier Spec Spec.Pi2 Pi2.Sound

section Send

variable {m : Type → Type} [Monad m] [LawfulMonad m]

omit [LawfulMonad m] in
/-- `send b` appends `b` to the channel's data and moves the cursor past it. -/
theorem runC_send (b : Bytes) (c : Chan) :
    runC (send b : ChanM m Unit) c =
      pure (some ((), { c with data := c.data ++ b, cursor := c.cursor + b.length })) := by
  unfold send
  simp [runC, StateT.run_modify]

/-- A lifted computation leaves the channel unchanged. -/
theorem runC_liftChan {α : Type} (x : m α) (c : Chan) :
    runC (liftChan x : ChanM m α) c = (fun a ↦ some (a, c)) <$> x := by
  unfold liftChan
  simp [runC, liftM, StateT.run_monadLift, OptionT.run_bind, OptionT.run_monadLift, Option.elimM,
    map_eq_bind_pure_comp]

/-- Sending `f a` for each `a` in `l` appends their concatenation. -/
theorem runC_forIn_send {β : Type} (f : β → Bytes) : ∀ (l : List β) (c : Chan),
    runC (forIn l PUnit.unit fun a _ ↦ do send (f a); pure (ForInStep.yield PUnit.unit) : ChanM m PUnit) c =
      pure (some (PUnit.unit, { c with data := c.data ++ l.flatMap f, cursor := c.cursor + (l.flatMap f).length }))
  | [], c => by simp [runC_pure]
  | a :: l, c => by
    rw [List.forIn_cons, runC_bind, runC_bind, runC_send]
    simp only [pure_bind, runC_pure, runC_forIn_send f l]
    simp [List.append_assoc, Nat.add_assoc]

end Send

theorem slice_all (a : Bytes) (n : Nat) (h : n = a.length) : slice a 0 n = a := by
  subst h; simp [slice]

/-- The slice from `0` to the length is the whole string. -/
theorem slice_zero_length (a : Bytes) : slice a 0 a.length = a := slice_all _ _ rfl

/-- An empty range slices to nothing. -/
theorem slice_same (d : Bytes) (n : Nat) : slice d n n = [] := by simp [slice]

/-- Slicing `a ++ b` past `a`, over `b`'s length, gives `b`. -/
theorem slice_append_right (a b : Bytes) : slice (a ++ b) a.length (a.length + b.length) = b := by
  simp [slice]

/-- Slicing `a ++ b` from `a`'s length to the end gives `b`. -/
theorem slice_append_right' (a b : Bytes) : slice (a ++ b) a.length (a ++ b).length = b := by
  simp [slice]

theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

theorem id_map {α β : Type} (x : Id α) (f : α → β) : f <$> x = f x := rfl

theorem id_pure {α : Type} (a : α) : (pure a : Id α) = a := rfl

variable (g : KeccakState → KeccakState)

/-- The permutation in the identity monad. -/
abbrev pg : KeccakState → Id KeccakState := fun x ↦ pure (g x)

/-- `W`'s words: the witness's `B` coefficients. -/
def wWordsOf (c : Circuit) (w : Array K) : Array K :=
  subsetSums c.logN (Membership.coefficients c.logN 0 (Membership.padTo w (2 ^ c.logN)))

/-- `γ`'s powers as the prover and verifier take them. -/
abbrev gammasAt (c : Circuit) (γ : E) : Nat → E := at! (powers γ ((VerifierSpec.of c).maxGamma + 1))

/-- `h`'s coefficients (`streamWith`'s step 2). -/
def hCOf (c : Circuit) (w : Array K) (α γ : E) : Array E :=
  limbwise (Membership.coefficients c.logN 0) (hValues c w α (gammasAt c γ))

/-- `q`'s coefficients (`streamWith`'s step 3). -/
def qCOf (c : Circuit) (w : Array K) (α γ : E) : Array E :=
  let mm := c.logN
  let n := 2 ^ mm
  let wNovel := Membership.coefficients mm 0 (Membership.padTo w n)
  let sigmaNovel := Membership.coefficients mm 0 (Array.ofFn (n := n) fun i ↦ point (c.sigma.getD i.val 0))
  let kappaNovel := Membership.coefficients mm 0 (kappaValues c)
  let onD := fun (novel : Array K) ↦
    Membership.values (mm + 1) (extensionOffset mm) (Membership.padTo novel (2 * n))
  let qD := qValues (VerifierSpec.of c) (onD wNovel) (onD sigmaNovel) (onD kappaNovel)
    (limbwise onD (hCOf c w α γ)) α (gammasAt c γ)
  limbwise (Membership.coefficients (mm + 1) (extensionOffset mm)) qD

/-- `Q`'s words (`streamWith`'s step 4). -/
def qWordsOf (c : Circuit) (w : Array K) (α γ : E) : Array K := quotientWords c.logN (hCOf c w α γ) (qCOf c w α γ)

/-- A Keccak-256 call at the permutation. -/
abbrev kg (data : Bytes) : Bytes := Id.run (keccak256With (pg g) data)

/-- A commitment's root bytes and out-of-domain answer, as the stream carries them. -/
def comBytes (com : LeanPcs.Commitment) : Bytes := LeanPcs.digestBytes com.root ++ Pi1.scalarBytes com.oodValue

/-- The fold's inputs at `t`. -/
def foldInputsOf (c : Circuit) (w : Array K) (t : E) : FoldInputs :=
  ⟨c.logN, c.logRow, wWordsOf c w, (setupWords c).toArray, digits t c.logN⟩

/-- The fold values' bytes and `σ(t)`'s. -/
def tailBytes (x : FoldInputs) : Bytes := (foldValues x).flatMap Pi1.scalarBytes ++ Pi1.scalarBytes (sigmaAt x)

/-- **The honest stream in closed form** (D8t's fold values). -/
def streamOf (inst : Instance) (claim reads : Bytes) (w : Array K) :
    Option (Bytes × LeanPcs.Prover.Committed inst.circuit.witnessShape ×
      LeanPcs.Prover.Committed ⟨(stackVars inst.circuit.logN).2.1, Frame.logInvRate⟩) :=
  let c := inst.circuit
  let seed := kg g (inst.spec.fold.name ++ inst.iv ++ claim)
  match Id.run (LeanPcs.Prover.commit (pg g) c.witnessShape (stackOf c.witnessShape.n (wWordsOf c w))) with
  | none => none
  | some wCom =>
    let st1 := kg g (seed ++ (reads ++ comBytes wCom.commitment))
    let st2 := kg g (st1 ++ [])
    match Id.run (LeanPcs.Prover.commit (pg g) ⟨(stackVars c.logN).2.1, Frame.logInvRate⟩
        (stackOf _ (qWordsOf c w (Pi1.challengeOf st1) (Pi1.challengeOf st2)))) with
    | none => none
    | some qCom =>
      let st3 := kg g (st2 ++ comBytes qCom.commitment)
      some (reads ++ comBytes wCom.commitment ++ comBytes qCom.commitment ++
        tailBytes (foldInputsOf c w (Pi1.challengeOf st3)), wCom, qCom)

set_option linter.unusedSimpArgs false in
/-- **The honest stream at a permutation**, D8t's fold values: `streamOf`. -/
theorem streamWith_eq (inst : Instance) (hf : inst.spec.fold = .values) (claim reads : Bytes) (w : Array K) :
    Id.run (streamWith (pg g) inst claim reads w) = streamOf g inst claim reads w := by
  have hf' : (VerifierSpec.of inst.circuit).fold = .values := hf
  unfold streamWith streamOf
  have hr : ∀ (α : Type) (x : ChanM Id α) (c : Chan), OptionT.run (StateT.run x c) = runC x c := fun _ _ _ ↦ rfl
  simp only [hr, runC_bind, runC_send, runC_liftChan, pure_bind, bind_map_left, Id.run, wWordsOf, id_bind,
    id_map, id_pure, Chan.init, runC_failure, Option.map_none, runC_sample, List.nil_append, zero_add,
    slice_same, ← List.length_append, slice_zero_length, slice_append_right, List.append_nil, qWordsOf, hCOf, qCOf,
    gammasAt, kg, comBytes, Instance.spec, hf', foldStage, valuesStage]
  rcases hW : LeanPcs.Prover.commit (pg g) inst.circuit.witnessShape (stackOf inst.circuit.witnessShape.n
    (subsetSums inst.circuit.logN (Membership.coefficients inst.circuit.logN 0
      (Membership.padTo w (2 ^ inst.circuit.logN))))) with _ | wCom
  · simp only [runC_failure, id_pure, Option.map_none]
  · simp only [hr, runC_bind, runC_send, runC_liftChan, pure_bind, bind_map_left, Id.run, id_bind,
      id_map, id_pure, runC_failure, Option.map_none, runC_sample, List.nil_append, zero_add,
      slice_same, ← List.length_append, slice_zero_length, slice_append_right, List.append_nil]
    split
    next qCom hQ =>
      simp only [hQ, hr, runC_bind, runC_send, runC_liftChan, pure_bind, bind_map_left, Id.run, id_bind,
        id_map, id_pure, runC_failure, Option.map_none, runC_sample, List.nil_append, zero_add,
        slice_same, ← List.length_append, slice_zero_length, slice_append_right, List.append_nil,
        runC_forIn_send, runC_pure, foldInputsOf, tailBytes, wWordsOf, Option.map_some, slice_append_right']
      simp only [List.append_assoc]
    next hQ =>
      simp only [runC_failure, id_pure, Option.map_none]
      split
      · rfl
      · rename_i q hq
        exact absurd hq (hQ q)

end Pi2.Complete.Alg

/-- info: 'Pi2.Complete.Alg.streamWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.Alg.streamWith_eq

end
