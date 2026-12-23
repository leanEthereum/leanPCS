module

public import Pi2
public import LeanVM.Pcs.Natural

/-!
# π2's verifier through a monad morphism

π2's verifier (`Spec.Pi2.Instance.verifyWith`) is written over a permutation `π` in any monad, through the channel's
monad `ChanM m = StateT Chan (OptionT m)`. A monad morphism `φ : m → n` lifts to the channel's (`chanMap`), and
commutes with each of the verifier's steps: the reads (`take`, `nextScalar`, …), the challenges over `π`
(`sampleWith`), the reductions after `t` (by their restatements as reads and arithmetic,
`Pi2.Piop.reduceValuesWith_eq`, `reduceSumcheckWith_eq`, `sumcheckRounds_eq`), so the verifier over `π`, mapped by
`φ`, is the verifier over `φ ∘ π` (`verifyWith_natural`).
-/

@[expose] public section

namespace Recursion.Natural

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics Pi2.Piop

section Morphism

variable {m n : Type → Type} [Monad m] [Monad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))

/-- **The morphism on the channel's monad**: each run mapped by `φ`. -/
def chanMap {α : Type} (x : ChanM m α) : ChanM n α := fun s ↦ OptionT.mk (φ (x s).run)

omit [Monad m] [Monad n] in
theorem chanMap_run {α : Type} (x : ChanM m α) (s : Chan) : ((chanMap φ x) s).run = φ (x s).run := rfl

theorem chan_ext {k : Type → Type} [Monad k] {α : Type} {x y : ChanM k α} (h : ∀ s, (x s).run = (y s).run) :
    x = y := funext fun s ↦ OptionT.ext (h s)

include hpure in
theorem chanMap_pure {α : Type} (a : α) : chanMap φ (pure a : ChanM m α) = pure a :=
  chan_ext fun s ↦ by
    show φ (pure (some (a, s))) = pure (some (a, s))
    exact hpure _

theorem bind_run {k : Type → Type} [Monad k] {α β : Type} (x : ChanM k α) (f : α → ChanM k β) (s : Chan) :
    ((x >>= f) s).run = (x s).run >>= fun o ↦ o.elim (pure none) fun p ↦ (f p.1 p.2).run := by
  change ((x.run s >>= fun p ↦ (f p.1).run p.2) : OptionT k (β × Chan)).run = _
  rw [OptionT.run_bind]
  rfl

include hpure hbind in
theorem chanMap_bind {α β : Type} (x : ChanM m α) (f : α → ChanM m β) :
    chanMap φ (x >>= f) = chanMap φ x >>= fun a ↦ chanMap φ (f a) := by
  refine chan_ext fun s ↦ ?_
  rw [chanMap_run, bind_run, bind_run, hbind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | ⟨a, s'⟩
  · exact hpure _
  · rfl

include hpure in
theorem chanMap_get : chanMap φ (get : ChanM m Chan) = get :=
  chan_ext fun s ↦ hpure (some (s, s))

include hpure in
theorem chanMap_set (c : Chan) : chanMap φ (set c : ChanM m PUnit) = set c :=
  chan_ext fun _ ↦ hpure (some (PUnit.unit, c))

include hpure in
theorem chanMap_failure {α : Type} : chanMap φ (failure : ChanM m α) = failure :=
  chan_ext fun s ↦ by
    rw [chanMap_run]
    change φ ((failure : ChanM m α).run s).run = ((failure : ChanM n α).run s).run
    simp only [StateT.run_failure, OptionT.run_failure, hpure]

theorem lift_run {k : Type → Type} [Monad k] [LawfulMonad k] {α : Type} (z : k α) (s : Chan) :
    ((monadLift z : ChanM k α) s).run = z >>= fun a ↦ pure (some (a, s)) := by
  simp [MonadLift.monadLift, MonadLiftT.monadLift, StateT.lift, OptionT.lift]

include hpure hbind in
theorem chanMap_lift [LawfulMonad m] [LawfulMonad n] {α : Type} (y : m α) :
    chanMap φ (monadLift y : ChanM m α) = monadLift (φ y) := by
  refine chan_ext fun s ↦ ?_
  rw [chanMap_run, lift_run, lift_run, hbind]
  simp only [hpure]

include hpure hbind in
theorem chanMap_mapM [LawfulMonad m] [LawfulMonad n] {α β : Type} (f : α → ChanM m β) (g : α → ChanM n β) (h : ∀ a, chanMap φ (f a) = g a) :
    ∀ l : List α, chanMap φ (l.mapM f) = l.mapM g
  | [] => chanMap_pure φ hpure _
  | a :: l => by
    simp only [List.mapM_cons, chanMap_bind φ hpure hbind, chanMap_pure φ hpure, h,
      chanMap_mapM f g h l]

include hpure hbind in
theorem chanMap_foldlM {α β : Type} (f : β → α → ChanM m β) (g : β → α → ChanM n β)
    (h : ∀ b a, chanMap φ (f b a) = g b a) : ∀ (l : List α) (b : β), chanMap φ (l.foldlM f b) = l.foldlM g b
  | [], b => chanMap_pure φ hpure _
  | a :: l, b => by
    simp only [List.foldlM_cons, chanMap_bind φ hpure hbind, h, chanMap_foldlM f g h l]

include hpure hbind in
theorem chanMap_take (k : Nat) : chanMap φ (take (m := m) k) = take k := by
  unfold take
  rw [chanMap_bind φ hpure hbind, chanMap_get φ hpure]
  refine bind_congr fun c ↦ ?_
  split
  · rw [chanMap_bind φ hpure hbind, chanMap_set φ hpure]
    exact bind_congr fun _ ↦ chanMap_pure φ hpure _
  · exact chanMap_failure φ hpure

include hpure hbind in
theorem chanMap_nextScalar : chanMap φ (nextScalar (m := m)) = nextScalar := by
  unfold nextScalar
  rw [chanMap_bind φ hpure hbind, chanMap_take φ hpure hbind]
  exact bind_congr fun _ ↦ chanMap_pure φ hpure _

include hpure hbind in
theorem chanMap_nextScalars [LawfulMonad m] [LawfulMonad n] (k : Nat) : chanMap φ (nextScalars (m := m) k) = nextScalars k :=
  chanMap_mapM φ hpure hbind _ _ (fun _ ↦ chanMap_nextScalar φ hpure hbind) _

include hpure hbind in
theorem chanMap_nextRoot : chanMap φ (nextRoot (m := m)) = nextRoot := by
  unfold nextRoot
  simp only [chanMap_bind φ hpure hbind, chanMap_take φ hpure hbind, chanMap_pure φ hpure]

include hpure hbind in
theorem chanMap_nextInteger (k : Nat) : chanMap φ (nextInteger (m := m) k) = nextInteger k := by
  unfold nextInteger
  simp only [chanMap_bind φ hpure hbind, chanMap_take φ hpure hbind, chanMap_pure φ hpure]

include hpure hbind in
theorem chanMap_nextNarrow : chanMap φ (nextNarrow (m := m)) = nextNarrow := by
  unfold nextNarrow
  simp only [chanMap_bind φ hpure hbind, chanMap_take φ hpure hbind, chanMap_pure φ hpure]

include hpure in
theorem chanMap_requireNonzero (x : E) : chanMap φ (requireNonzero (m := m) x) = requireNonzero x := by
  unfold requireNonzero
  split
  · exact chanMap_failure φ hpure
  · exact chanMap_pure φ hpure _

include hpure hbind in
theorem chanMap_finish : chanMap φ (finish (m := m)) = finish := by
  unfold finish
  rw [chanMap_bind φ hpure hbind, chanMap_get φ hpure]
  refine bind_congr fun c ↦ ?_
  split
  · exact chanMap_pure φ hpure _
  · exact chanMap_failure φ hpure

include hpure in
theorem chanMap_liftOpt {α : Type} (o : Option α) : chanMap φ (liftOpt (m := m) o) = liftOpt o := by
  cases o
  · exact chanMap_failure φ hpure
  · exact chanMap_pure φ hpure _

include hpure hbind in
theorem chanMap_readPublic (reads : List Read) (statement : List E) :
    chanMap φ (readPublic (m := m) reads statement) = readPublic reads statement := by
  unfold readPublic
  refine chanMap_foldlM φ hpure hbind _ _ (fun acc r ↦ ?_) reads _
  obtain ⟨scalars, hashes, roots⟩ := acc
  cases r <;> simp only [chanMap_bind φ hpure hbind, chanMap_pure φ hpure, chanMap_nextInteger φ hpure hbind,
    chanMap_nextRoot φ hpure hbind, chanMap_nextScalar φ hpure hbind, chanMap_nextNarrow φ hpure hbind,
    chanMap_take φ hpure hbind]

variable [LawfulMonad m] [LawfulMonad n] (π : KeccakState → m KeccakState)

include hpure hbind in
/-- Keccak-256's bytes over `π` through a monad morphism. -/
theorem keccak256With_natural (d : Bytes) : φ (keccak256With (m := m) π d) = keccak256With (m := n) (fun x ↦ φ (π x)) d := by
  unfold keccak256With
  rw [HashSig.OverPermutation.map_natural φ hpure hbind,
    LeanVM.Protocol.KeccakHash.keccak256With_natural φ hpure hbind]

include hpure hbind in
theorem chanMap_sampleWith : chanMap φ (sampleWith (m := m) π) = sampleWith (m := n) (fun x ↦ φ (π x)) := by
  unfold sampleWith
  rw [chanMap_bind φ hpure hbind, chanMap_get φ hpure]
  refine bind_congr fun c ↦ ?_
  rw [chanMap_bind φ hpure hbind, chanMap_lift φ hpure hbind, keccak256With_natural φ hpure hbind]
  refine bind_congr fun st ↦ ?_
  rw [chanMap_bind φ hpure hbind, chanMap_set φ hpure]
  exact bind_congr fun _ ↦ chanMap_pure φ hpure _

include hpure hbind in
theorem chanMap_reduceValuesWith (spec : VerifierSpec) (head : Head) :
    chanMap φ (reduceValuesWith (m := m) π spec head) = reduceValuesWith (m := n) (fun x ↦ φ (π x)) spec head := by
  rw [reduceValuesWith_eq, reduceValuesWith_eq]
  simp only [chanMap_bind φ hpure hbind, chanMap_nextScalars φ hpure hbind, chanMap_nextScalar φ hpure hbind,
    chanMap_sampleWith φ hpure hbind]
  refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun _ ↦ ?_
  split
  · exact chanMap_failure φ hpure
  · exact chanMap_pure φ hpure _

include hpure hbind in
theorem chanMap_sumcheckRound (vars round : Nat) (st : RoundState) :
    chanMap φ (sumcheckRound (m := m) π vars round st) = sumcheckRound (m := n) (fun x ↦ φ (π x)) vars round st := by
  by_cases hr : round > 0
  · simp only [sumcheckRound, hr, ↓reduceIte, bind_assoc, pure_bind, chanMap_bind φ hpure hbind,
      chanMap_nextScalar φ hpure hbind, chanMap_sampleWith φ hpure hbind, chanMap_pure φ hpure]
  · simp only [sumcheckRound, hr, ↓reduceIte, pure_bind, chanMap_bind φ hpure hbind,
      chanMap_sampleWith φ hpure hbind, chanMap_pure φ hpure]

include hpure hbind in
theorem chanMap_sumcheckRounds (vars : Nat) :
    chanMap φ (sumcheckRounds (m := m) π vars) = sumcheckRounds (m := n) (fun x ↦ φ (π x)) vars := by
  rw [sumcheckRounds_eq, sumcheckRounds_eq]
  simp only [chanMap_bind φ hpure hbind, chanMap_nextScalars φ hpure hbind]
  refine bind_congr fun first ↦ ?_
  rw [chanMap_foldlM φ hpure hbind _ _ (fun st round ↦ chanMap_sumcheckRound φ hpure hbind π vars round st)]
  exact bind_congr fun _ ↦ chanMap_pure φ hpure _

include hpure hbind in
theorem chanMap_reduceSumcheckWith (spec : VerifierSpec) (head : Head) :
    chanMap φ (reduceSumcheckWith (m := m) π spec head) = reduceSumcheckWith (m := n) (fun x ↦ φ (π x)) spec head := by
  rw [reduceSumcheckWith_eq, reduceSumcheckWith_eq, chanMap_bind φ hpure hbind,
    chanMap_sumcheckRounds φ hpure hbind]
  refine bind_congr fun ⟨theta, pointX, last⟩ ↦ ?_
  simp only [chanMap_bind φ hpure hbind, chanMap_nextScalar φ hpure hbind, chanMap_liftOpt φ hpure]

include hpure hbind in
theorem chanMap_reduceAnyWith (spec : VerifierSpec) (statement : List E) :
    chanMap φ (reduceAnyWith (m := m) π spec statement) = reduceAnyWith (m := n) (fun x ↦ φ (π x)) spec statement := by
  unfold reduceAnyWith
  simp only [chanMap_bind φ hpure hbind, chanMap_readPublic φ hpure hbind, chanMap_nextRoot φ hpure hbind,
    chanMap_nextScalar φ hpure hbind, chanMap_sampleWith φ hpure hbind]
  refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun _ ↦
    bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun _ ↦ ?_
  split
  · exact chanMap_reduceValuesWith φ hpure hbind π spec _
  · exact chanMap_reduceSumcheckWith φ hpure hbind π spec _

include hpure hbind in
/-- **π2's verifier through a monad morphism** is π2's verifier over `φ ∘ π`. -/
theorem verifyWith_natural (inst : Instance) (claim stream : Bytes) :
    φ (inst.verifyWith (m := m) π claim stream) = inst.verifyWith (m := n) (fun x ↦ φ (π x)) claim stream := by
  unfold Instance.verifyWith
  split
  · exact hpure _
  · rename_i publicInput _
    rw [hbind, keccak256With_natural φ hpure hbind]
    refine bind_congr fun seed ↦ ?_
    rw [hbind]
    have hmap : chanMap φ (do
        let reduced ← reduceAnyWith (m := m) π inst.spec (statementWords publicInput)
        finish
        return reduced : ChanM m Reduced) = (do
        let reduced ← reduceAnyWith (m := n) (fun x ↦ φ (π x)) inst.spec (statementWords publicInput)
        finish
        return reduced : ChanM n Reduced) := by
      simp only [chanMap_bind φ hpure hbind, chanMap_reduceAnyWith φ hpure hbind, chanMap_finish φ hpure hbind,
        chanMap_pure φ hpure]
    have hrun : φ ((StateT.run (do
        let reduced ← reduceAnyWith (m := m) π inst.spec (statementWords publicInput)
        finish
        return reduced : ChanM m Reduced) (Chan.init seed stream)).run) = (StateT.run (do
        let reduced ← reduceAnyWith (m := n) (fun x ↦ φ (π x)) inst.spec (statementWords publicInput)
        finish
        return reduced : ChanM n Reduced) (Chan.init seed stream)).run := by
      rw [← hmap]
      rfl
    rw [hrun]
    exact bind_congr fun _ ↦ hpure _

end Morphism

end Recursion.Natural

/-- info: 'Recursion.Natural.verifyWith_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Natural.verifyWith_natural

end
