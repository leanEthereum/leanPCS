module

public import Pi2.Complete.Iface
import Base.Facts
public import Pi2.Sound.Chan
public import Spec.Pi2.Prover

/-!
# The honest stream

`Spec.Pi2.streamWith` at a permutation of the identity monad, either fold: the stream is the reads, `W`'s root,
`Q`'s, then the fold's tail (`foldTail`: D8t's fold values and `σ(t)`; the block fold's `P`'s
coefficients and the half row at `x`); its challenges are the chain's (`streamWith_eq`, `streamOf_some`).
-/

@[expose] public section

namespace Pi2.Complete.Alg

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier Spec Spec.Pi2 Pi2.Sound LeanPcs.Field
open LeanVM.Semantics (KeccakState)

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

/-- Slicing `a ++ b` past `a`, over `b`'s length, gives `b`. -/
theorem slice_append_right (a b : Bytes) : slice (a ++ b) a.length (a.length + b.length) = b := by
  simp [slice]

/-- Slicing `a ++ b` from `a`'s length to the end gives `b`. -/
theorem slice_append_right' (a b : Bytes) : slice (a ++ b) a.length (a ++ b).length = b := by
  simp [slice]

theorem id_map {α β : Type} (x : Id α) (f : α → β) : f <$> x = f x := rfl

variable (g : KeccakState → KeccakState)

/-- The permutation in the identity monad. -/
abbrev pg : KeccakState → Id KeccakState := fun x ↦ pure (g x)

/-- `W`'s words: the witness's `B` coefficients. -/
abbrev wWordsOf (c : Circuit) (w : Array K) : Array K :=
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

/-- A call of the chain's hash at the permutation. -/
abbrev kg (data : Bytes) : Bytes := Id.run (Spec.Chain.chainStateWith (pg g) data)

/-- The chain hash's rate at `g` (`α, γ`'s draw reads `γ` off it; `kg` is its first `40` bytes). -/
abbrev rg (data : Bytes) : Bytes := Id.run (Spec.Chain.chainRateWith (pg g) data)

/-- A commitment's root bytes, as the stream carries them. -/
def comBytes (com : Spec.LeanPcs.Commitment) : Bytes := Spec.LeanPcs.digestBytes com.root

/-- The fold's inputs at `t`. -/
def foldInputsOf (c : Circuit) (w : Array K) (t : E) : FoldInputs :=
  ⟨c.logN, c.logRow, wWordsOf c w, (setupWords c).toArray, digits t c.logN⟩

/-- The fold values' bytes and `σ(t)`'s. -/
def tailBytes (x : FoldInputs) : Bytes :=
  (foldValues x).flatMap Spec.Chain.scalarBytes ++ Spec.Chain.scalarBytes (sigmaAt x)

/-- The block stage's inputs at `α, γ, t`. -/
def blockInputsOf (inst : Instance) (claim reads : Bytes) (α γ t : E) : BlockInputs :=
  ⟨inst.spec, publicScalars inst.spec claim reads, α, γ, t⟩

/-- `P`'s coefficients' bytes. -/
def coefBytes (x : FoldInputs) (y : BlockInputs) : Bytes := (blockCoefficients x y).flatMap Spec.Chain.scalarBytes

/-- The half row's bytes at `μ`. -/
def halfBytes (x : FoldInputs) (y : BlockInputs) (μ : E) : Bytes :=
  (blockHalf x y μ).toList.flatMap Spec.Chain.scalarBytes

/-- **The stream after `Q`'s commitment**, at `α`'s state, `γ` and `t`'s state: D8t's fold values and `σ(t)`; the block
fold's `P`'s coefficients, then the half row at the next state's `x`. -/
def foldTail (inst : Instance) (claim reads : Bytes) (w : Array K) (st1 : Bytes) (γ : E) (st3 : Bytes) : Bytes :=
  let x := foldInputsOf inst.circuit w (Spec.Chain.challengeOf st3)
  match inst.spec.fold with
  | .values => tailBytes x
  | .block =>
    let y := blockInputsOf inst claim reads (Spec.Chain.challengeOf st1) γ (Spec.Chain.challengeOf st3)
    coefBytes x y ++ halfBytes x y (Spec.Chain.challengeOf (kg g (st3 ++ coefBytes x y)))

/-- D8t's tail: the fold values and `σ(t)`. -/
theorem foldTail_values {inst : Instance} (hf : inst.spec.fold = .values) (claim reads : Bytes) (w : Array K)
    (st1 : Bytes) (γ : E) (st3 : Bytes) :
    foldTail g inst claim reads w st1 γ st3 = tailBytes (foldInputsOf inst.circuit w (Spec.Chain.challengeOf st3)) := by
  simp only [foldTail, hf]

/-- The block fold's tail: `P`'s coefficients, then the half row at `x`. -/
theorem foldTail_block {inst : Instance} (hf : inst.spec.fold = .block) (claim reads : Bytes) (w : Array K)
    (st1 : Bytes) (γ : E) (st3 R : Bytes) :
    R ++ foldTail g inst claim reads w st1 γ st3 =
      R ++ coefBytes (foldInputsOf inst.circuit w (Spec.Chain.challengeOf st3))
          (blockInputsOf inst claim reads (Spec.Chain.challengeOf st1) γ (Spec.Chain.challengeOf st3)) ++
        halfBytes (foldInputsOf inst.circuit w (Spec.Chain.challengeOf st3))
          (blockInputsOf inst claim reads (Spec.Chain.challengeOf st1) γ (Spec.Chain.challengeOf st3))
          (Spec.Chain.challengeOf (kg g (st3 ++ coefBytes (foldInputsOf inst.circuit w (Spec.Chain.challengeOf st3))
            (blockInputsOf inst claim reads (Spec.Chain.challengeOf st1) γ (Spec.Chain.challengeOf st3))))) := by
  simp only [foldTail, hf, List.append_assoc]

/-- **The honest stream in closed form**: the reads, the two commitments, the fold's tail. -/
def streamOf (inst : Instance) (claim reads : Bytes) (w : Array K) :
    Option (Bytes × Spec.LeanPcs.Prover.Committed inst.circuit.witnessShape ×
      Spec.LeanPcs.Prover.Committed ⟨(stackVars inst.circuit.logN).2.1⟩) :=
  let c := inst.circuit
  let seed := kg g (inst.spec.fold.name ++ inst.iv ++ claim)
  match Id.run (Spec.LeanPcs.Prover.commit (pg g) c.witnessShape (stackOf c.witnessShape.n (wWordsOf c w))) with
  | none => none
  | some wCom =>
    let st1 := kg g (seed ++ (reads ++ comBytes wCom.commitment))
    let r1 := rg g (seed ++ (reads ++ comBytes wCom.commitment))
    match Id.run (Spec.LeanPcs.Prover.commit (pg g) ⟨(stackVars c.logN).2.1⟩
        (stackOf _ (qWordsOf c w (Spec.Chain.challengeOf st1) (Spec.Chain.challengeAt r1 1)))) with
    match Id.run (Spec.LeanPcs.Prover.commit (pg g) ⟨(stackVars c.logN).2.1⟩
        (stackOf _ (qWordsOf c w (Pi1.challengeOf st1) (Pi1.challengeAt r1 1)))) with
    | none => none
    | some qCom =>
      let st3 := kg g (st1 ++ comBytes qCom.commitment)
      some (reads ++ comBytes wCom.commitment ++ comBytes qCom.commitment ++
        foldTail g inst claim reads w st1 (Spec.Chain.challengeAt r1 1) st3,
        wCom, qCom)

/-- A chain hash's rate's first `40` bytes are its state. -/
theorem take_rg (data : Bytes) :
    List.take Spec.Chain.stateBytes (Spec.Chain.chainRateWith (pg g) data : Id Bytes) =
      (Spec.Chain.chainStateWith (pg g) data : Id Bytes) :=
  rfl

/-- **The honest stream at a permutation**, either fold: `streamOf`. -/
theorem streamWith_eq (inst : Instance) (claim reads : Bytes) (w : Array K) :
    Id.run (streamWith (pg g) inst claim reads w) = streamOf g inst claim reads w := by
  unfold streamWith streamOf foldTail
  have hr : ∀ (α : Type) (x : ChanM Id α) (c : Chan), OptionT.run (StateT.run x c) = runC x c := fun _ _ _ ↦ rfl
  simp only [hr, runC_bind, runC_send, runC_liftChan, Id.run, wWordsOf, Base.id_bind,
    id_map, Base.id_pure, Chan.init, List.nil_append, zero_add, qWordsOf, hCOf, qCOf,
    gammasAt, kg, comBytes, Instance.spec, Transcript.seedWith]
  obtain ⟨F, hF⟩ : ∃ F, (VerifierSpec.of inst.circuit).fold = F := ⟨_, rfl⟩
  rw [hF]
  rcases hW : Spec.LeanPcs.Prover.commit (pg g) inst.circuit.witnessShape (stackOf inst.circuit.witnessShape.n
    (subsetSums inst.circuit.logN (Membership.coefficients inst.circuit.logN 0
      (Membership.padTo w (2 ^ inst.circuit.logN))))) with _ | wCom
  · simp only [runC_failure, Base.id_pure, Option.map_none]
  · simp only [runC_bind, runC_send, runC_liftChan, Base.id_bind,
      id_map, Base.id_pure, runC_samplePair, chalOf, take_rg, ← List.length_append, slice_zero_length]
    split
    next qCom hQ =>
      cases F <;>
        simp only [hQ, foldStage, valuesStage, blockStage, runC_bind, runC_send, Base.id_bind, id_map,
          Base.id_pure, runC_sample, ← List.length_append, runC_forIn_send, runC_pure, foldInputsOf, tailBytes,
          coefBytes, halfBytes, blockInputsOf, wWordsOf, Option.map_some, slice_append_right'] <;>
        simp only [List.append_assoc]
      -- the block fold's half row reads `x` at a state the simplifier leaves folded
      rfl
    next hQ =>
      simp only [runC_failure, Base.id_pure, Option.map_none]
      split
      · rfl
      next q hq =>
        exact absurd hq (hQ q)

end Pi2.Complete.Alg

end
