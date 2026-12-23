-- New here: the honest prover's run at a function for the permutation, and the frame check of its proof.
module

public import Membership.Completeness.Frame
public import Membership.Soundness.Trace

/-!
# The honest run at a function

At a function `g` for the permutation (`π = pure ∘ g`) and any coins `draw` in any lawful monad, the honest prover's
proof (`proveWith`) is accepted by the frame check at `g` (`accId`, `Security.Membership.accepts` read in `Id`) unless
the frame's first challenge `α` is degenerate (`alphaBad`): **`honest_run`**, stated with `Sats` (the result satisfies a
predicate on every run: `Sats p x` holds when `x` is the values of a computation of `{a // p a}`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Membership.Completeness

open LeanVM LeanVM.Parameters LeanVM.Semantics Spec Spec.Membership

/-! ## Results satisfying a predicate -/

section Sats

variable {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}

/-- **Every result of `x` satisfies `p`**: `x` is a computation of results with proofs of `p`, forgotten. -/
def Sats (p : α → Prop) (x : m α) : Prop := ∃ y : m {a // p a}, Subtype.val <$> y = x

theorem Sats.pure {p : α → Prop} {a : α} (h : p a) : Sats p (Pure.pure a : m α) :=
  ⟨Pure.pure ⟨a, h⟩, by simp⟩

theorem Sats.trivial (x : m α) : Sats (fun _ ↦ True) x :=
  ⟨(fun a ↦ ⟨a, True.intro⟩) <$> x, by simp⟩

theorem Sats.bind {p : α → Prop} {q : β → Prop} {x : m α} {f : α → m β} (hx : Sats p x)
    (hf : ∀ a, p a → Sats q (f a)) : Sats q (x >>= f) := by
  obtain ⟨y, rfl⟩ := hx
  classical
  refine ⟨y >>= fun a ↦ Classical.choose (hf a.1 a.2), ?_⟩
  simp only [map_bind, bind_map_left]
  exact bind_congr fun a ↦ Classical.choose_spec (hf a.1 a.2)

theorem Sats.bind_trivial {q : β → Prop} {x : m α} {f : α → m β} (hf : ∀ a, Sats q (f a)) :
    Sats q (x >>= f) :=
  (Sats.trivial x).bind fun a _ ↦ hf a

theorem Sats.imp {p q : α → Prop} {x : m α} (h : Sats p x) (hpq : ∀ a, p a → q a) : Sats q x := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨(fun a ↦ ⟨a.1, hpq a.1 a.2⟩) <$> y, by simp⟩

/-- In `StateT σ Id`, every run's result satisfies the predicate. -/
theorem Sats.run {σ : Type} {p : α → Prop} {x : StateT σ Id α} (h : Sats p x) (s : σ) : p (x.run s).1 := by
  obtain ⟨y, rfl⟩ := h
  simp only [StateT.run_map]
  exact (y.run s).1.2

end Sats

/-! ## Monadic computations at a function -/

section Pure

variable {m : Type → Type} [Monad m] [LawfulMonad m] (g : KeccakState → KeccakState)

/-- `Id` into `m`. -/
def liftId {α : Type} (x : Id α) : m α := pure x.run

theorem liftId_pure {α : Type} (a : α) : liftId (m := m) (pure a : Id α) = pure a := rfl

theorem liftId_bind {α β : Type} (x : Id α) (f : α → Id β) :
    liftId (m := m) (x >>= f) = liftId x >>= fun a ↦ liftId (f a) := by
  simp [liftId]

theorem commitWith_pure (index : Index) :
    index.commitWith (m := m) (fun x ↦ pure (g x)) = pure (Id.run (index.commitWith (m := Id) g)) :=
  (commitWith_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind g index).symm

theorem commit_pure (shape : LeanPcs.Shape) (w : Vector K (2 ^ shape.n)) :
    LeanPcs.Prover.commit (M := m) (fun x ↦ pure (g x)) shape w =
      pure (Id.run (LeanPcs.Prover.commit (M := Id) g shape w)) :=
  (LeanPcs.Natural.commit_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind g shape w).symm

theorem prove_pure {shape : LeanPcs.Shape} (c : LeanPcs.Prover.Committed shape) (point : Vector E shape.n) :
    LeanPcs.Prover.prove (M := m) (fun x ↦ pure (g x)) c point =
      pure (Id.run (LeanPcs.Prover.prove (M := Id) g c point)) :=
  (LeanPcs.Natural.prove_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind g c point).symm

theorem initWith_pure (label : Bytes) :
    Chain.initWith (m := m) (fun x ↦ pure (g x)) label = pure (Id.run (Chain.initWith (m := Id) g label)) :=
  (initWith_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind g label).symm

theorem sampleWith_pure (chain : Chain) :
    chain.sampleWith (m := m) (fun x ↦ pure (g x)) = pure (Id.run (chain.sampleWith (m := Id) g)) :=
  (sampleWith_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind g chain).symm

theorem verifyWith_pure (index : LeanPcs.Commitment) (st : Statement) (stream : List E) (logRows : ℕ) :
    verifyWith (m := m) (fun x ↦ pure (g x)) index st stream logRows =
      pure (Id.run (verifyWith (m := Id) g index st stream logRows)) :=
  (verifyWith_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind g index st stream logRows).symm

end Pure

/-! ## The frame check at a function -/

section Check

variable (g : KeccakState → KeccakState)

/-- **The frame check at `g`**: `Security.Membership.accepts` with the permutation a function, in `Id`. -/
def accId (index : LeanPcs.Commitment) (attempt : Security.Frame.Attempt) : Bool :=
  match Frame.piopInput attempt.data, Frame.statement attempt.data with
  | some input, some statement =>
    match Id.run (verifyFrameWith (m := Id) g index input) with
    | some claims =>
      decide (Id.run (Frame.pcsStatementWith (m := Id) g claims) = statement) &&
        Id.run (Frame.blockProvesWith (m := Id) g (Frame.pcsStatementWith (m := Id) g) statement attempt.openings)
    | none => false
  | _, _ => false

/-- **The honest frame at `g`** (`Security.Membership.honestFrame` in `Id`). -/
def frameOf (st : Statement) (proof : Proof) : Security.Frame.Attempt :=
  ⟨Frame.proofFrame st.resolvedClaim (Id.run (Frame.pcsStatementWith (m := Id) g (proof.openings.map Prod.fst)))
    proof.transcript, proof.openings⟩

/-- **The frame's first challenge is not degenerate**: the challenges the PIOP contract draws at `g` on the frame's
input have `α ∉ alphaBad`. -/
def GoodAlpha (index : LeanPcs.Commitment) (attempt : Security.Frame.Attempt) : Prop :=
  ∀ input chals, Frame.piopInput attempt.data = some input →
    Id.run (Membership.Soundness.chalsWith (m := Id) g index input) = some chals → chals.1 ∉ alphaBad

end Check

/-! ## The run -/

section Walk

variable (g : KeccakState → KeccakState) (index : Index) (st : Statement) (cells : Array K)

/-- The columns of the padded cells. -/
abbrev colsOf (padding : List K) : Array K × Array K := columnsOf index cells padding.toArray

/-- `W`'s words. -/
abbrev wTableOf (padding : List K) (ml mh : Array (Array K)) : Array K :=
  wTable (index.vars + 2) (coefficients (index.vars - 1) 0 (colsOf index cells padding).1 ++
    coefficients (index.vars - 1) 0 (colsOf index cells padding).2) (fun x ↦ ml.getD x #[]) fun x ↦ mh.getD x #[]

/-- The chain after `W`. -/
abbrev chainW (ic : LeanPcs.Prover.Committed ⟨index.vars, Frame.logInvRate⟩)
    (wc : LeanPcs.Prover.Committed ⟨index.vars + 2, Frame.logInvRate⟩) : Chain :=
  (Id.run (Chain.initWith (m := Id) g (label ic.commitment st))).absorbAll
    [(rootHalves (LeanPcs.digestBytes wc.commitment.root)).1, (rootHalves (LeanPcs.digestBytes wc.commitment.root)).2,
      wc.commitment.oodValue]

/-- `α`. -/
abbrev alphaOf (ic : LeanPcs.Prover.Committed ⟨index.vars, Frame.logInvRate⟩)
    (wc : LeanPcs.Prover.Committed ⟨index.vars + 2, Frame.logInvRate⟩) : E :=
  (Id.run ((chainW g index st ic wc).sampleWith (m := Id) g)).1

/-- `T`'s data. -/
abbrev tdOf (padding : List K) (ic : LeanPcs.Prover.Committed ⟨index.vars, Frame.logInvRate⟩)
    (wc : LeanPcs.Prover.Committed ⟨index.vars + 2, Frame.logInvRate⟩) : Option TData :=
  let u := (colsOf index cells padding).1
  let v := (colsOf index cells padding).2
  let α := alphaOf g index st ic wc
  let hC := hCoefficients index u v α
  let qd := quotientCoefficients index st.words (coefficients (index.vars - 1) 0 u)
    (coefficients (index.vars - 1) 0 v) hC α
  tableData (2 ^ (index.vars - 1)) qd.1 qd.2 hC
    (index.sigmaU.getD (2 ^ (index.vars - 1) - 1) 0 * index.sigmaV.getD (2 ^ (index.vars - 1) - 1) 0)

/-- `T`'s masks. -/
abbrev tMaskOf (tm : Array (Array K)) : ℕ → ℕ → Array K :=
  fun lane c ↦ tm.getD (lane * (2 ^ kernelBits index.vars / maskChunk index.vars) + c) #[]

/-- `s`. -/
abbrev sOf (ic : LeanPcs.Prover.Committed ⟨index.vars, Frame.logInvRate⟩)
    (wc : LeanPcs.Prover.Committed ⟨index.vars + 2, Frame.logInvRate⟩)
    (tc : LeanPcs.Prover.Committed ⟨index.vars + 4, Frame.logInvRate⟩) : E :=
  (Id.run (((Id.run ((chainW g index st ic wc).sampleWith (m := Id) g)).2.absorbAll
    [(rootHalves (LeanPcs.digestBytes tc.commitment.root)).1, (rootHalves (LeanPcs.digestBytes tc.commitment.root)).2,
      tc.commitment.oodValue]).sampleWith (m := Id) g)).1

/-- The revealed values. -/
abbrev revOf (padding : List K) (ic : LeanPcs.Prover.Committed ⟨index.vars, Frame.logInvRate⟩)
    (wc : LeanPcs.Prover.Committed ⟨index.vars + 2, Frame.logInvRate⟩)
    (tc : LeanPcs.Prover.Committed ⟨index.vars + 4, Frame.logInvRate⟩) : List E :=
  revealedAt index (coefficients (index.vars - 1) 0 (colsOf index cells padding).1)
    (coefficients (index.vars - 1) 0 (colsOf index cells padding).2) (sOf g index st ic wc tc)

/-- The stream. -/
abbrev streamOf (padding : List K) (ic : LeanPcs.Prover.Committed ⟨index.vars, Frame.logInvRate⟩)
    (wc : LeanPcs.Prover.Committed ⟨index.vars + 2, Frame.logInvRate⟩)
    (tc : LeanPcs.Prover.Committed ⟨index.vars + 4, Frame.logInvRate⟩) : List E :=
  [(rootHalves (LeanPcs.digestBytes wc.commitment.root)).1, (rootHalves (LeanPcs.digestBytes wc.commitment.root)).2,
    wc.commitment.oodValue, (rootHalves (LeanPcs.digestBytes tc.commitment.root)).1,
    (rootHalves (LeanPcs.digestBytes tc.commitment.root)).2, tc.commitment.oodValue] ++
    revOf g index st cells padding ic wc tc

/-- The proof. -/
abbrev proofOf (padding : List K) (ic : LeanPcs.Prover.Committed ⟨index.vars, Frame.logInvRate⟩)
    (wc : LeanPcs.Prover.Committed ⟨index.vars + 2, Frame.logInvRate⟩)
    (tc : LeanPcs.Prover.Committed ⟨index.vars + 4, Frame.logInvRate⟩) (commitments : Commitments)
    (claims : Claims) (ow oi ot : Bytes) : Proof :=
  ⟨LeanPcs.digestBytes wc.commitment.root ++ LeanPcs.digestBytes tc.commitment.root ++
      ([wc.commitment.oodValue, tc.commitment.oodValue] ++ revOf g index st cells padding ic wc tc).flatMap
        elementBytes,
    (claims.pcsClaims ic.commitment commitments).zip [ow, oi, ot]⟩

/-- **The honest prover's run at `g`**: a property of every proof it makes, from the values its run computes. -/
theorem walk {m : Type → Type} [Monad m] [LawfulMonad m] (draw : UInt64 → ℕ → m (List K)) (P : Proof → Prop)
    (H : ∀ ic, Id.run (index.commitWith (m := Id) g) = some ic → ∀ padding ml mh wc,
      Id.run (LeanPcs.Prover.commit (M := Id) g ⟨index.vars + 2, Frame.logInvRate⟩
        (toWords (index.vars + 2) (wTableOf index cells padding ml mh))) = some wc →
      ∀ data, tdOf g index st cells padding ic wc = some data → ∀ tm tc,
      Id.run (LeanPcs.Prover.commit (M := Id) g ⟨index.vars + 4, Frame.logInvRate⟩
        (toWords (index.vars + 4) (tTable index.vars data (tMaskOf index tm)))) = some tc →
      ∀ commitments claims, Id.run (verifyWith (m := Id) g ic.commitment st (streamOf g index st cells padding ic wc tc)
        index.circuit.logRows) = some (commitments, claims) →
      ∀ ow, Id.run (LeanPcs.Prover.prove (M := Id) g wc (toPoint (index.vars + 2) claims.witness.point)) = some ow →
      ∀ oi, Id.run (LeanPcs.Prover.prove (M := Id) g ic (toPoint index.vars claims.wiring.point)) = some oi →
      ∀ ot, Id.run (LeanPcs.Prover.prove (M := Id) g tc (toPoint (index.vars + 4) claims.copy.point)) = some ot →
      P (proofOf g index st cells padding ic wc tc commitments claims ow oi ot)) :
    Sats (fun o ↦ ∀ proof, o = some proof → P proof) (proveCellsWith (fun x ↦ pure (g x)) draw index st cells) := by
  unfold proveCellsWith
  simp only [commitWith_pure, commit_pure, prove_pure, initWith_pure, sampleWith_pure, verifyWith_pure, pure_bind]
  split
  · rename_i ic hic
    refine Sats.bind_trivial fun padding ↦ Sats.bind_trivial fun ml ↦ Sats.bind_trivial fun mh ↦ ?_
    split
    · rename_i wc hwc
      split
      · rename_i data hdata
        refine Sats.bind_trivial fun tm ↦ ?_
        split
        · rename_i tc htc
          split
          · rename_i commitments claims hv
            split
            · rename_i ow how
              split
              · rename_i oi hoi
                split
                · rename_i ot hot
                  refine Sats.pure fun proof hp ↦ ?_
                  obtain rfl := Option.some.inj hp
                  exact H ic hic padding ml mh wc hwc data hdata tm tc htc commitments claims hv ow how oi hoi ot hot
                · exact Sats.pure (by simp)
              · exact Sats.pure (by simp)
            · exact Sats.pure (by simp)
          · exact Sats.pure (by simp)
        · exact Sats.pure (by simp)
      · exact Sats.pure (by simp)
    · exact Sats.pure (by simp)
  · exact Sats.pure (by simp)

end Walk

end Membership.Completeness

end
