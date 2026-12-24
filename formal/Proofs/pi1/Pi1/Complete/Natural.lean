-- New here: π1-rec4's honest prover's writer phases through a monad morphism, after membership's `Natural.lean`.
module

public import Pi1.Complete.Staged
public import LeanVM.Pcs.Natural
public import Common.MonadMorphism
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import PcsUse.Honest

/-!
# The writer's phases through a monad morphism

The prover's phases are written over a permutation `π` in any monad `m`, the writer's channel as state
(`WriterM m = StateT KeccakChannel m`). A monad morphism `φ : m → n` commutes with each: the phase over `π`, run and
mapped by `φ`, is the phase over `φ ∘ π`, run (`NatW`). Its parts: Keccak-256's state and rate, the channel's draws,
the writes, Flock's prover (`flockProve_natural`) and the batching sumcheck (`batchProve_natural`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

include hpure hbind

/-! ## Keccak-256 and the channel's draws -/

/-- `φ` commutes with `<$>`. -/
theorem map_natural {α β : Type} (f : α → β) (x : m α) : φ (f <$> x) = f <$> φ x :=
  HashSig.OverPermutation.map_natural φ hpure hbind f x

theorem keccakStateWith_natural (d : Bytes) :
    φ (keccakStateWith π d) = keccakStateWith (fun x ↦ φ (π x)) d := by
  unfold keccakStateWith
  exact LeanVM.Protocol.KeccakHash.absorbWith_natural φ hbind π _ _ _

/-- `keccak256With` commutes with `φ`. -/
theorem keccak256With_natural (d : Bytes) :
    φ (keccak256With π d) = keccak256With (fun x ↦ φ (π x)) d := by
  unfold keccak256With
  rw [map_natural φ hpure hbind, LeanVM.Protocol.KeccakHash.keccak256With_natural φ hpure hbind]

/-- `keccak256RateWith` commutes with `φ`. -/
theorem keccak256RateWith_natural (d : Bytes) :
    φ (keccak256RateWith π d) = keccak256RateWith (fun x ↦ φ (π x)) d := by
  unfold keccak256RateWith
  rw [map_natural φ hpure hbind, keccakStateWith_natural φ hpure hbind]

theorem sampleWith_natural (c : KeccakChannel) :
    φ (c.sampleWith π) = c.sampleWith (fun x ↦ φ (π x)) := by
  unfold KeccakChannel.sampleWith
  rw [hbind, keccak256With_natural φ hpure hbind]
  exact bind_congr fun _ ↦ hpure _

theorem sampleWideWith_natural (c : KeccakChannel) (count : Nat) :
    φ (c.sampleWideWith π count) = c.sampleWideWith (fun x ↦ φ (π x)) count := by
  unfold KeccakChannel.sampleWideWith
  rw [hbind, keccak256RateWith_natural φ hpure hbind]
  exact bind_congr fun _ ↦ hpure _

/-- `seedWith` commutes with `φ`. -/
theorem seedWith_natural (name iv publicInput : Bytes) :
    φ (seedWith π name iv publicInput) = seedWith (fun x ↦ φ (π x)) name iv publicInput :=
  keccak256With_natural φ hpure hbind π _

/-- `contractIvWith` commutes with `φ`. -/
theorem contractIvWith_natural (shape : Shape) (programIv : Bytes) (setup : LeanPcs.Commitment) :
    φ (contractIvWith π shape programIv setup) = contractIvWith (fun x ↦ φ (π x)) shape programIv setup :=
  keccak256With_natural φ hpure hbind π _

/-- `seedOf` commutes with `φ`. -/
theorem seedOf_natural (shape : Shape) (programIv publicInput : Bytes) (f : LeanPcs.Commitment) :
    φ (seedOf π shape programIv publicInput f) = seedOf (fun x ↦ φ (π x)) shape programIv publicInput f := by
  unfold seedOf
  rw [hbind, contractIvWith_natural φ hpure hbind]
  exact bind_congr fun _ ↦ seedWith_natural φ hpure hbind π _ _ _

omit hpure hbind

/-! ## The writer -/

/-- **A writer's computation through `φ`**: run from every channel and mapped by `φ`, it is `y` run. -/
def NatW {α : Type} (x : WriterM m α) (y : WriterM n α) : Prop := ∀ c, φ (x.run c) = y.run c

include hpure hbind

/-- Binds of related writers are related. -/
theorem natW_bind {α β : Type} {x : WriterM m α} {y : WriterM n α} {f : α → WriterM m β} {g : α → WriterM n β}
    (hx : NatW φ x y) (hf : ∀ a, NatW φ (f a) (g a)) : NatW φ (x >>= f) (y >>= g) := fun c ↦ by
  simp only [StateT.run_bind, hbind, hx c]
  exact bind_congr fun p ↦ hf p.1 p.2

/-- `pure` is related to `pure`. -/
theorem natW_pure {α : Type} (a : α) : NatW φ (pure a : WriterM m α) (pure a) := fun _ ↦ hpure _

theorem natW_map {α β : Type} (f : α → β) {x : WriterM m α} {y : WriterM n α} (hx : NatW φ x y) :
    NatW φ (f <$> x) (f <$> y) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact natW_bind φ hpure hbind hx fun a ↦ natW_pure φ hpure hbind (f a)

theorem natW_modify (f : KeccakChannel → KeccakChannel) :
    NatW φ (modify f : WriterM m PUnit) (modify f) := fun _ ↦ hpure _

/-- `get` commutes with `φ`. -/
theorem natW_get : NatW φ (get : WriterM m KeccakChannel) get := fun _ ↦ hpure _

theorem natW_set (c' : KeccakChannel) : NatW φ (set c' : WriterM m PUnit) (set c') := fun _ ↦ hpure _

/-- A lift of `x` with `φ x = y` is related to the lift of `y`. -/
theorem natW_lift {α : Type} {x : m α} {y : n α} (h : φ x = y) :
    NatW φ (StateT.lift x : WriterM m α) (StateT.lift y) := fun c ↦ by
  simp only [StateT.run_lift, hbind, h]
  exact bind_congr fun _ ↦ hpure _

theorem natW_ite {α : Type} (p : Prop) [Decidable p] {x x' : WriterM m α} {y y' : WriterM n α}
    (h1 : NatW φ x y) (h2 : NatW φ x' y') : NatW φ (if p then x else x') (if p then y else y') := by
  split
  · exact h1
  · exact h2

theorem natW_writeBytes (b : Bytes) : NatW φ (writeBytes b : WriterM m Unit) (writeBytes b) :=
  natW_modify φ hpure hbind _

/-- `send` commutes with `φ`. -/
theorem natW_send (x : E) : NatW φ (send x : WriterM m Unit) (send x) := natW_writeBytes φ hpure hbind _

/-- `sendRoot` commutes with `φ`. -/
theorem natW_sendRoot (root : Bytes) : NatW φ (sendRoot root : WriterM m Unit) (sendRoot root) :=
  natW_writeBytes φ hpure hbind _

/-- `sendInteger` commutes with `φ`. -/
theorem natW_sendInteger (value bytes : Nat) :
    NatW φ (sendInteger value bytes : WriterM m Unit) (sendInteger value bytes) := natW_writeBytes φ hpure hbind _

theorem natW_forM {α : Type} (l : List α) (f : α → WriterM m Unit) (g : α → WriterM n Unit)
    (h : ∀ a, NatW φ (f a) (g a)) : NatW φ (l.forM f) (l.forM g) := by
  induction l with
  | nil => exact natW_pure φ hpure hbind ()
  | cons a l ih => exact natW_bind φ hpure hbind (h a) fun _ ↦ ih

/-- `sendAll` commutes with `φ`. -/
theorem natW_sendAll (xs : List E) : NatW φ (sendAll xs : WriterM m Unit) (sendAll xs) :=
  natW_forM φ hpure hbind xs _ _ fun _ ↦ natW_send φ hpure hbind _

/-- A `forIn` of related bodies is related. -/
theorem natW_forIn {α β : Type} (l : List α) (b : β) (f : α → β → WriterM m (ForInStep β))
    (g : α → β → WriterM n (ForInStep β)) (h : ∀ a b, NatW φ (f a b) (g a b)) :
    NatW φ (forIn l b f) (forIn l b g) := by
  induction l generalizing b with
  | nil => exact natW_pure φ hpure hbind b
  | cons a l ih =>
    simp only [List.forIn_cons]
    refine natW_bind φ hpure hbind (h a b) fun r ↦ ?_
    cases r with
    | done b' => exact natW_pure φ hpure hbind b'
    | yield b' => exact ih b'

theorem natW_sampleW : NatW φ (sampleW (m := m) π) (sampleW (m := n) (fun x ↦ φ (π x))) := by
  unfold sampleW
  refine natW_bind φ hpure hbind (natW_get φ hpure hbind) fun c ↦ ?_
  refine natW_bind φ hpure hbind (natW_lift φ hpure hbind (sampleWith_natural φ hpure hbind π c)) fun p ↦ ?_
  exact natW_bind φ hpure hbind (natW_set φ hpure hbind _) fun _ ↦ natW_pure φ hpure hbind _

theorem natW_sampleNarrowW : NatW φ (sampleNarrowW (m := m) π) (sampleNarrowW (m := n) (fun x ↦ φ (π x))) :=
  natW_map φ hpure hbind _ (natW_sampleW φ hpure hbind π)

/-- `sampleWideW` commutes with `φ`. -/
theorem natW_sampleWideW (count : Nat) :
    NatW φ (sampleWideW (m := m) π count) (sampleWideW (m := n) (fun x ↦ φ (π x)) count) := by
  unfold sampleWideW
  refine natW_bind φ hpure hbind (natW_get φ hpure hbind) fun c ↦ ?_
  refine natW_bind φ hpure hbind (natW_lift φ hpure hbind (sampleWideWith_natural φ hpure hbind π c count))
    fun p ↦ ?_
  exact natW_bind φ hpure hbind (natW_set φ hpure hbind _) fun _ ↦ natW_pure φ hpure hbind _

/-! ## Flock's prover -/

theorem natW_zcRounds : ∀ (r chis : List E) (a b c : Array E),
    NatW φ (FlockProver.zcRounds (m := m) π r chis a b c)
      (FlockProver.zcRounds (m := n) (fun x ↦ φ (π x)) r chis a b c)
  | [], _, _, _, _ => natW_pure φ hpure hbind _
  | _ :: rest, chis, a, b, c => by
    simp only [FlockProver.zcRounds]
    refine natW_bind φ hpure hbind (natW_send φ hpure hbind _) fun _ ↦ ?_
    refine natW_bind φ hpure hbind (natW_send φ hpure hbind _) fun _ ↦ ?_
    exact natW_bind φ hpure hbind (natW_sampleW φ hpure hbind π) fun chi ↦ natW_zcRounds rest _ _ _ _

theorem natW_zerocheckProve (logN : Nat) (eqFirst : E) (z : Array UInt64) :
    NatW φ (FlockProver.zerocheckProve (m := m) π logN eqFirst z)
      (FlockProver.zerocheckProve (m := n) (fun x ↦ φ (π x)) logN eqFirst z) := by
  unfold FlockProver.zerocheckProve
  refine natW_bind φ hpure hbind (natW_sendAll φ hpure hbind _) fun _ ↦ ?_
  refine natW_bind φ hpure hbind (natW_sampleW φ hpure hbind π) fun zSkip ↦ ?_
  refine natW_bind φ hpure hbind (natW_zcRounds φ hpure hbind π _ _ _ _ _) fun r ↦ ?_
  refine natW_bind φ hpure hbind (natW_send φ hpure hbind _) fun _ ↦ ?_
  exact natW_bind φ hpure hbind (natW_send φ hpure hbind _) fun _ ↦ natW_pure φ hpure hbind _

theorem natW_linRounds : ∀ (count : Nat) (rs : List E) (u v : Array E),
    NatW φ (FlockProver.linRounds (m := m) π count rs u v)
      (FlockProver.linRounds (m := n) (fun x ↦ φ (π x)) count rs u v)
  | 0, _, _, _ => natW_pure φ hpure hbind _
  | count + 1, rs, u, v => by
    simp only [FlockProver.linRounds]
    refine natW_bind φ hpure hbind (natW_send φ hpure hbind _) fun _ ↦ ?_
    refine natW_bind φ hpure hbind (natW_send φ hpure hbind _) fun _ ↦ ?_
    exact natW_bind φ hpure hbind (natW_sampleW φ hpure hbind π) fun r ↦ natW_linRounds count _ _ _

theorem natW_lincheckProve (zSkip : E) (chi : List E) (z : Array UInt64) :
    NatW φ (FlockProver.lincheckProve (m := m) π zSkip chi z)
      (FlockProver.lincheckProve (m := n) (fun x ↦ φ (π x)) zSkip chi z) := by
  unfold FlockProver.lincheckProve
  refine natW_bind φ hpure hbind (natW_sampleW φ hpure hbind π) fun alpha ↦ ?_
  refine natW_bind φ hpure hbind (natW_linRounds φ hpure hbind π _ _ _ _) fun r ↦ ?_
  exact natW_bind φ hpure hbind (natW_sendAll φ hpure hbind _) fun _ ↦ natW_pure φ hpure hbind _

/-- **Flock's prover through a monad morphism.** -/
theorem flockProve_natural (logN : Nat) (eqFirst : E) (z : Array K) :
    NatW φ (flockProve (m := m) π logN eqFirst z) (flockProve (m := n) (fun x ↦ φ (π x)) logN eqFirst z) := by
  unfold flockProve
  refine natW_ite φ hpure hbind _ (natW_pure φ hpure hbind _) ?_
  refine natW_bind φ hpure hbind (natW_zerocheckProve φ hpure hbind π _ _ _) fun r ↦ ?_
  exact natW_map φ hpure hbind _ (natW_lincheckProve φ hpure hbind π _ _ _)

/-! ## The batching sumcheck -/

theorem natW_batchRounds (scales : List E) (vars : Nat) : ∀ (fuel : Nat) (s : BatchTables × List E × E),
    NatW φ (batchRounds (m := m) π scales vars fuel s)
      (batchRounds (m := n) (fun x ↦ φ (π x)) scales vars fuel s)
  | 0, _ => natW_pure φ hpure hbind _
  | fuel + 1, (t, point, claim) => by
    simp only [batchRounds]
    refine natW_ite φ hpure hbind _ ?_ (natW_ite φ hpure hbind _ ?_ (natW_pure φ hpure hbind _))
    · refine natW_ite φ hpure hbind _ (natW_pure φ hpure hbind _) ?_
      refine natW_bind φ hpure hbind (natW_sendAll φ hpure hbind _) fun _ ↦ ?_
      exact natW_bind φ hpure hbind (natW_sampleNarrowW φ hpure hbind π) fun z ↦
        natW_batchRounds scales vars fuel _
    · refine natW_bind φ hpure hbind (natW_send φ hpure hbind _) fun _ ↦ ?_
      refine natW_bind φ hpure hbind (natW_send φ hpure hbind _) fun _ ↦ ?_
      exact natW_bind φ hpure hbind (natW_sampleNarrowW φ hpure hbind π) fun r ↦
        natW_batchRounds scales vars fuel _

/-- **The batching sumcheck through a monad morphism.** -/
theorem batchProve_natural (combined : List (Commitment × Combined E)) (layouts : List (Commitment × StackLayout))
    (ringMap : List E) (lambda : E) (stk : Commitment → Array K) :
    NatW φ (batchProve (m := m) π combined layouts ringMap lambda stk)
      (batchProve (m := n) (fun x ↦ φ (π x)) combined layouts ringMap lambda stk) := by
  unfold batchProve
  refine natW_bind φ hpure hbind (natW_batchRounds φ hpure hbind π _ _ _ _) fun r ↦ ?_
  rcases r with _ | ⟨t, point, _⟩
  · exact natW_pure φ hpure hbind _
  · exact natW_bind φ hpure hbind (natW_sendAll φ hpure hbind _) fun _ ↦ natW_pure φ hpure hbind _

end Pi1.Complete

end
