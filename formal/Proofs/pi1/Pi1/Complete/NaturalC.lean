-- New here: π1-rec4's verifier (and its prefix the prover runs) through a monad morphism.
module

public import Pi1.Complete.Natural
public import Pi1.Sound.Code.Link

/-!
# The verifier through a monad morphism

The verifier runs in the channel's monad `ChannelM m`, whose reader holds the permutation `π`: a monad morphism
`φ : m → n` does not map `ChannelM m` to `ChannelM n`, so the statement is about runs: a channel program `x` at `m`
and `y` at `n` are related (`NatC`) when `x`'s run over `π`, mapped by `φ`, is `y`'s run over `φ ∘ π`, from every
channel. The relation is closed under the monad's operations and holds of every channel operation; on the verifier's
pieces, normalised to their reads and draws by the soundness side's restatements (`Pi1.Sound.Code`: `tablePart_eq`,
`verifyWalked_eq`, `batch_eq`, …), it holds step by step. So `reduceCombined` (`reduceCombined_natC`), `reduce`
(`reduce_natC`), the prover's `combinedOn` (`combinedOn_natural`) and the verifier `verifyWith`
(`verifyWith_natural`) commute with `φ`.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[LawfulMonad m]`, `[LawfulMonad n]`, `hbind`).
set_option linter.unusedSectionVars false

namespace Pi1.Complete

open Spec.Field Spec.Keccak Spec.LeanIsa Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Sound.Code Pi1.Flock LeanPcs.Field
open LeanPcs.Common.OverPermutation (map_natural)
open PcsUse (keccak256With_natural)

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

/-- **Two channel programs related by `φ`**: `x`'s run over `π`, mapped by `φ`, is `y`'s over `φ ∘ π`. -/
def NatC {α : Type} (x : ChannelM m α) (y : ChannelM n α) : Prop :=
  ∀ c, φ (runC x π c) = runC y (fun s ↦ φ (π s)) c

include hpure hbind

/-- Binds of related channel programs are related. -/
theorem natC_bind {α β : Type} {x : ChannelM m α} {y : ChannelM n α} {f : α → ChannelM m β}
    {g : α → ChannelM n β} (hx : NatC (n := n) @φ π x y) (hf : ∀ a, NatC (n := n) @φ π (f a) (g a)) :
    NatC (n := n) @φ π (x >>= f) (y >>= g) := fun c ↦ by
  rw [runC_bind, runC_bind, hbind, hx c]
  refine bind_congr fun p ↦ ?_
  obtain ⟨r, c'⟩ := p
  cases r with
  | ok a => exact hf a c'
  | error e => exact hpure _

/-- `pure` is related to `pure`. -/
theorem natC_pure {α : Type} (a : α) : NatC (n := n) @φ π (pure a : ChannelM m α) (pure a) := fun c ↦ by
  rw [runC_pure, runC_pure, hpure]

theorem natC_map {α β : Type} (f : α → β) {x : ChannelM m α} {y : ChannelM n α} (hx : NatC (n := n) @φ π x y) :
    NatC (n := n) @φ π (f <$> x) (f <$> y) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact natC_bind @φ hpure hbind π hx fun a ↦ natC_pure @φ hpure hbind π (f a)

/-- A `mapM` of related programs is related. -/
theorem natC_mapM {α β : Type} (f : α → ChannelM m β) (g : α → ChannelM n β) (h : ∀ a, NatC (n := n) @φ π (f a) (g a)) :
    ∀ l : List α, NatC (n := n) @φ π (l.mapM f) (l.mapM g)
  | [] => natC_pure @φ hpure hbind π []
  | a :: l => by
    simp only [List.mapM_cons]
    exact natC_bind @φ hpure hbind π (h a) fun b ↦ natC_bind @φ hpure hbind π (natC_mapM f g h l) fun bs ↦
      natC_pure @φ hpure hbind π _

/-- A `foldlM` of related steps is related. -/
theorem natC_foldlM {α β : Type} (f : β → α → ChannelM m β) (g : β → α → ChannelM n β)
    (h : ∀ b a, NatC (n := n) @φ π (f b a) (g b a)) :
    ∀ (l : List α) (b : β), NatC (n := n) @φ π (l.foldlM f b) (l.foldlM g b)
  | [], b => natC_pure @φ hpure hbind π b
  | a :: l, b => by
    simp only [List.foldlM_cons]
    exact natC_bind @φ hpure hbind π (h b a) fun b' ↦ natC_foldlM f g h l b'

theorem natC_filterMapM {α β : Type} (f : α → ChannelM m (Option β)) (g : α → ChannelM n (Option β))
    (h : ∀ a, NatC (n := n) @φ π (f a) (g a)) (l : List α) :
    NatC (n := n) @φ π (l.filterMapM f) (l.filterMapM g) := by
  unfold List.filterMapM
  suffices ∀ (l : List α) (acc : List β),
      NatC (n := n) @φ π (List.filterMapM.loop f l acc) (List.filterMapM.loop g l acc) from this l []
  intro l
  induction l with
  | nil => intro acc; exact natC_pure @φ hpure hbind π _
  | cons a l ih =>
    intro acc
    simp only [List.filterMapM.loop]
    refine natC_bind @φ hpure hbind π (h a) fun o ↦ ?_
    cases o with
    | none => exact ih acc
    | some b => exact ih (b :: acc)

theorem natC_const (x : E) :
    NatC (n := n) @φ π (Channel.const (S := E) (M := ChannelM m) x) (Channel.const (S := E) (M := ChannelM n) x) :=
  natC_pure @φ hpure hbind π x

theorem natC_one :
    NatC (n := n) @φ π (Spec.Pi1.one (S := E) (M := ChannelM m)) (Spec.Pi1.one (S := E) (M := ChannelM n)) :=
  natC_pure @φ hpure hbind π _

theorem natC_zero :
    NatC (n := n) @φ π (Spec.Pi1.zero (S := E) (M := ChannelM m)) (Spec.Pi1.zero (S := E) (M := ChannelM n)) :=
  natC_pure @φ hpure hbind π _

theorem natC_add (a b : E) :
    NatC (n := n) @φ π (Channel.add (S := E) (M := ChannelM m) a b) (Channel.add (S := E) (M := ChannelM n) a b) :=
  natC_pure @φ hpure hbind π _

theorem natC_mul (a b : E) :
    NatC (n := n) @φ π (Channel.mul (S := E) (M := ChannelM m) a b) (Channel.mul (S := E) (M := ChannelM n) a b) :=
  natC_pure @φ hpure hbind π _

theorem natC_bits (x : E) (shift width : Nat) :
    NatC (n := n) @φ π (Channel.bits (S := E) (M := ChannelM m) x shift width)
      (Channel.bits (S := E) (M := ChannelM n) x shift width) :=
  natC_pure @φ hpure hbind π _

theorem natC_ringWeight (p o : List E) (mp : List E) :
    NatC (n := n) @φ π (Channel.ringWeight (S := E) (M := ChannelM m) p o mp)
      (Channel.ringWeight (S := E) (M := ChannelM n) p o mp) :=
  natC_pure @φ hpure hbind π _

theorem natC_get : NatC (n := n) @φ π (get : ChannelM m KeccakChannel) get := fun c ↦ by
  rw [runC_get, runC_get, hpure]

theorem natC_throw {α : Type} (e : Error) : NatC (n := n) @φ π (throw e : ChannelM m α) (throw e) := fun c ↦ by
  rw [runC_throw, runC_throw, hpure]

/-- `reject` commutes with `φ`. -/
theorem natC_reject {α : Type} (e : Error) :
    NatC (n := n) @φ π (Channel.reject (S := E) (M := ChannelM m) (α := α) e)
        (Channel.reject (S := E) (M := ChannelM n) e) :=
  natC_throw @φ hpure hbind π e

/-- `nextScalar` commutes with `φ`. -/
theorem natC_nextScalar :
    NatC (n := n) @φ π (Channel.nextScalar (S := E) (M := ChannelM m))
        (Channel.nextScalar (S := E) (M := ChannelM n)) :=
  fun c ↦ by simp only [runC_nextScalar, hpure]

/-- `nextRoot` commutes with `φ`. -/
theorem natC_nextRoot :
    NatC (n := n) @φ π (Channel.nextRoot (S := E) (M := ChannelM m)) (Channel.nextRoot (S := E) (M := ChannelM n)) :=
  fun c ↦ by simp only [runC_nextRoot, hpure]

/-- `nextInteger` commutes with `φ`. -/
theorem natC_nextInteger (bytes : Nat) :
    NatC (n := n) @φ π (Channel.nextInteger (S := E) (M := ChannelM m) bytes)
      (Channel.nextInteger (S := E) (M := ChannelM n) bytes) :=
  fun c ↦ by simp only [runC_nextInteger, hpure]

/-- `nextScalars` commutes with `φ`. -/
theorem natC_nextScalars (count : Nat) :
    NatC (n := n) @φ π (nextScalars (S := E) (M := ChannelM m) count) (nextScalars (S := E) (M := ChannelM n) count) :=
  natC_mapM @φ hpure hbind π _ _ (fun _ ↦ natC_nextScalar @φ hpure hbind π) _

/-- `requireZero` commutes with `φ`. -/
theorem natC_requireZero (x : E) :
    NatC (n := n) @φ π (Channel.requireZero (S := E) (M := ChannelM m) x)
        (Channel.requireZero (S := E) (M := ChannelM n) x) :=
  fun c ↦ by simp only [runC_requireZero, hpure]

/-- `sample` commutes with `φ`. -/
theorem natC_sample :
    NatC (n := n) @φ π (Channel.sample (S := E) (M := ChannelM m))
        (Channel.sample (S := E) (M := ChannelM n)) := fun c ↦ by
  simp only [runC_sample, map_natural φ hpure hbind, keccak256With_natural φ hpure hbind]

theorem natC_sampleNarrow :
    NatC (n := n) @φ π (Channel.sampleNarrow (S := E) (M := ChannelM m))
        (Channel.sampleNarrow (S := E) (M := ChannelM n)) :=
  fun c ↦ by simp only [runC_sampleNarrow, map_natural φ hpure hbind, keccak256With_natural φ hpure hbind]

/-- `sampleWide` commutes with `φ`. -/
theorem natC_sampleWide (count : Nat) :
    NatC (n := n) @φ π (Channel.sampleWide (S := E) (M := ChannelM m) count)
      (Channel.sampleWide (S := E) (M := ChannelM n) count) := fun c ↦ by
  simp only [runC_sampleWide, map_natural φ hpure hbind, keccak256RateWith_natural φ hpure hbind]

/-- `sumcheckRound` commutes with `φ`. -/
theorem natC_sumcheckRound (count : Nat) (narrowed : Bool) :
    NatC (n := n) @φ π (sumcheckRound (m := m) count narrowed) (sumcheckRound (m := n) count narrowed) := by
  unfold sumcheckRound
  refine natC_bind @φ hpure hbind π (natC_nextScalars @φ hpure hbind π _) fun _ ↦ ?_
  cases narrowed <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact natC_bind @φ hpure hbind π (natC_sample @φ hpure hbind π) fun _ ↦ natC_pure @φ hpure hbind π _
  · exact natC_bind @φ hpure hbind π (natC_sampleNarrow @φ hpure hbind π) fun _ ↦ natC_pure @φ hpure hbind π _

theorem natC_batchRoundsRead (vars : Nat) :
    NatC (n := n) @φ π (batchRoundsRead (m := m) vars) (batchRoundsRead (m := n) vars) := by
  unfold batchRoundsRead pairRound
  refine natC_bind @φ hpure hbind π (natC_mapM @φ hpure hbind π _ _ (fun _ ↦ natC_bind @φ hpure hbind π
    (natC_nextScalars @φ hpure hbind π _) fun _ ↦ natC_bind @φ hpure hbind π (natC_sampleNarrow @φ hpure hbind π)
      fun _ ↦ natC_pure @φ hpure hbind π _) _) fun _ ↦ ?_
  split
  · exact natC_bind @φ hpure hbind π (natC_map @φ hpure hbind π _ (natC_sumcheckRound @φ hpure hbind π _ _))
      fun _ ↦ natC_pure @φ hpure hbind π _
  · exact natC_bind @φ hpure hbind π (natC_pure @φ hpure hbind π _) fun _ ↦ natC_pure @φ hpure hbind π _

/-- **The walk**: two programs of the same normal form, at `m` and at `n`, related step by step. -/
macro "natc_step" : tactic => `(tactic| first
  | with_reducible refine natC_bind @φ hpure hbind π ?_ fun _ ↦ ?_
  | with_reducible exact natC_pure @φ hpure hbind π _
  | with_reducible refine natC_map @φ hpure hbind π _ ?_
  | with_reducible refine natC_mapM @φ hpure hbind π _ _ (fun _ ↦ ?_) _
  | with_reducible refine natC_foldlM @φ hpure hbind π _ _ (fun _ _ ↦ ?_) _ _
  | with_reducible refine natC_filterMapM @φ hpure hbind π _ _ (fun _ ↦ ?_) _
  | with_reducible exact natC_const @φ hpure hbind π _
  | with_reducible exact natC_add @φ hpure hbind π _ _
  | with_reducible exact natC_one @φ hpure hbind π
  | with_reducible exact natC_zero @φ hpure hbind π
  | with_reducible exact natC_mul @φ hpure hbind π _ _
  | with_reducible exact natC_bits @φ hpure hbind π _ _ _
  | with_reducible exact natC_ringWeight @φ hpure hbind π _ _ _
  | with_reducible exact natC_tablePart @φ hpure hbind π _ _ _ _ _
  | with_reducible exact natC_nextScalar @φ hpure hbind π
  | with_reducible exact natC_nextRoot @φ hpure hbind π
  | with_reducible exact natC_nextInteger @φ hpure hbind π _
  | with_reducible exact natC_nextScalars @φ hpure hbind π _
  | with_reducible exact natC_requireZero @φ hpure hbind π _
  | with_reducible exact natC_sample @φ hpure hbind π
  | with_reducible exact natC_sampleNarrow @φ hpure hbind π
  | with_reducible exact natC_sampleWide @φ hpure hbind π _
  | with_reducible exact natC_sumcheckRound @φ hpure hbind π _ _
  | with_reducible exact natC_batchRoundsRead @φ hpure hbind π _
  | with_reducible exact natC_reject @φ hpure hbind π _
  | with_reducible exact natC_throw @φ hpure hbind π _
  | with_reducible exact natC_get @φ hpure hbind π
  | split
  | simp only [])

/-- The steps, repeated. -/
macro "natc_walk" : tactic => `(tactic| repeat' natc_step)

/-- `tablePart`, unfolded and walked. -/
theorem natC_tablePart (t : KeccakVm.Table) (logHeight : Nat) (weights : List E) (beta : E) (point : List E) :
    NatC (n := n) @φ π (tablePart (S := E) (M := ChannelM m) t logHeight weights beta point)
      (tablePart (S := E) (M := ChannelM n) t logHeight weights beta point) := by
  unfold tablePart linearise equalRelation
  natc_walk

/-- The steps with `tablePart`'s, repeated. -/
macro "natc_walk2" : tactic => `(tactic| repeat' (first | natc_step | exact natC_tablePart @φ hpure hbind π _ _ _ _ _))

/-- **The verifier's prefix through a monad morphism.** -/
theorem reduceCombined_natC (shape : Shape) (pw : List E) :
    NatC (n := n) @φ π (reduceCombined (S := E) (M := ChannelM m) shape pw)
      (reduceCombined (S := E) (M := ChannelM n) shape pw) := by
  unfold reduceCombined
  simp only [bits_eq, mul_eq, add_eq, one_eq, zero_eq, const_eq, mapM_pure_fun, squares_eq, eqKernel_eq, digits_eq,
    activeVanishingFromBits_eq, constraintRelation_eq, quotientTerms_eq,
    combine_eq, target_eq, verifyWalked_eq, equalRelation_eq, ite_pure, bind_assoc]
  natc_walk2

/-- **The verifier's reduction through a monad morphism.** -/
theorem reduce_natC (shape : Shape) (pw : List E) :
    NatC (n := n) @φ π (reduce (S := E) (M := ChannelM m) shape pw) (reduce (S := E) (M := ChannelM n) shape pw) := by
  unfold reduce
  simp only [bits_eq, mul_eq, add_eq, one_eq, zero_eq, const_eq, mapM_pure_fun, squares_eq, eqKernel_eq, digits_eq,
    activeVanishingFromBits_eq, constraintRelation_eq, quotientTerms_eq,
    combine_eq, target_eq, verifyWalked_eq, equalRelation_eq, batch_eq, ite_pure, bind_assoc, 
    ]
  natc_walk2

/-- The check that the whole stream is read, after a program. -/
theorem natC_consumed {α : Type} {x : ChannelM m α} {y : ChannelM n α} (h : NatC (n := n) @φ π x y) :
    NatC (n := n) @φ π (do
        let out ← x
        if (← get).cursor ≠ (← get).stream.size then throw Error.streamNotConsumed
        pure out)
      (do
        let out ← y
        if (← get).cursor ≠ (← get).stream.size then throw Error.streamNotConsumed
        pure out) := by
  refine natC_bind @φ hpure hbind π h fun _ ↦ ?_
  natc_walk

/-- **The prover's combined claims through a monad morphism.** -/
theorem combinedOn_natural (shape : Shape) (seed publicInput stream : Bytes) :
    φ (combinedOn π shape seed publicInput stream) = combinedOn (fun x ↦ φ (π x)) shape seed publicInput stream := by
  unfold combinedOn
  have h := natC_consumed @φ hpure hbind π (reduceCombined_natC @φ hpure hbind π shape (publicWords publicInput))
    (KeccakChannel.start seed stream)
  simp only [runC] at h
  rw [hbind, h]
  exact bind_congr fun _ ↦ hpure _

/-- `KeccakChannel.initWith` commutes with `φ`. -/
theorem initWith_natural (name iv publicInput stream : Bytes) :
    φ (KeccakChannel.initWith π name iv publicInput stream) =
      KeccakChannel.initWith (fun x ↦ φ (π x)) name iv publicInput stream := by
  unfold KeccakChannel.initWith
  rw [hbind, seedWith_natural φ hpure hbind]
  exact bind_congr fun _ ↦ hpure _

/-- **The verifier's run on a stream through a monad morphism.** -/
theorem reduceWith_natural (shape : Shape) (iv publicInput stream : Bytes) :
    φ (reduceWith π shape iv publicInput stream) = reduceWith (fun x ↦ φ (π x)) shape iv publicInput stream := by
  unfold reduceWith
  rw [hbind, initWith_natural φ hpure hbind]
  refine bind_congr fun c ↦ ?_
  have h := natC_consumed @φ hpure hbind π (reduce_natC @φ hpure hbind π shape (publicWords publicInput)) c
  simp only [runC] at h
  exact h

/-- **π1's verifier through a monad morphism.** -/
theorem verifyWith_natural (shape : Shape) (setup : Spec.LeanPcs.Commitment) (programIv publicInput stream : Bytes) :
    φ (verifyWith π shape setup programIv publicInput stream) =
      verifyWith (fun x ↦ φ (π x)) shape setup programIv publicInput stream := by
  unfold verifyWith
  rw [hbind, contractIvWith_natural φ hpure hbind]
  refine bind_congr fun iv ↦ ?_
  rw [hbind, reduceWith_natural φ hpure hbind]
  exact bind_congr fun _ ↦ hpure _

end Pi1.Complete

end
