module

public import Pi1.Proof.KnowledgeCouple
public import Pi1.Proof.FiatShamir.Verifier

/-!
# π1's readings at a fixed permutation

With `π` fixed to `σ` (`atPerm σ`), the chain's hash is its value at `σ` (`atPerm_chainStateWith`). Each run that
reads `π` only through this hash is then a value too. This holds for a channel program of reads and draws (`AtC`,
`atC_runW`), for π1's verifier reading through a chain program that its verifier is (`atPerm_claimsWith`), and for a
recorded graph's run (`atPerm_runWith`).

π1's knowledge soundness at the verifier reading gives it at the recorded reading when, at each `σ`, the recorded
reading accepts only with the verifier reading's claims (`recorded_of_refines`).
-/

@[expose] public section

open Security LeanPcs

namespace Pi1.Proof.Knowledge

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Protocol.KeccakHash Security.Pi1 Pi1.Proof.FiatShamir
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Pi2.Rounds (RoundSpec)

/-- The chain's hash at a fixed permutation. -/
theorem atPerm_chainRateWith (σ : Equiv.Perm KeccakState) (x : Bytes) :
    atPerm σ (Spec.Chain.chainRateWith Rpm.queryPermutation x) =
      pure (Id.run (Spec.Chain.chainRateWith (idPerm σ) x)) := by
  rw [PcsUse.chainRateWith_natural (atPerm σ) (atPerm_pure σ) (atPerm_bind σ)]
  simp only [atPerm_queryPermutation]
  exact (PcsUse.chainRateWith_natural (m := Id) (n := ProbComp) (fun x ↦ pure (Id.run x)) (fun _ ↦ rfl)
    (fun _ _ ↦ by simp) (idPerm σ) x).symm

/-- **The chain's state at a fixed permutation.** -/
theorem atPerm_chainStateWith (σ : Equiv.Perm LeanVM.Semantics.KeccakState) (x : Spec.Bytes) :
    atPerm σ (Spec.Chain.chainStateWith Rpm.queryPermutation x) =
      pure (Id.run (Spec.Chain.chainStateWith (idPerm σ) x)) := by
  rw [Spec.Chain.chainStateWith, atPerm_map, atPerm_chainRateWith, map_pure]
  rfl

/-! ## Channel programs -/

section Channel

variable (σ : Equiv.Perm KeccakState)

/-- A channel program at a fixed permutation. From each channel, its run over the model is the run of `p'` in `Id`
at `σ`. -/
def AtC {α : Type} (p : ChannelM Rpm.Comp α) (p' : ChannelM Id α) : Prop :=
  ∀ c, atPerm σ (runC p Rpm.queryPermutation c) = pure (Id.run (runC p' (idPerm σ) c))

theorem atC_pure {α : Type} (a : α) : AtC σ (pure a) (pure a) := fun _ ↦ atPerm_pure σ _

theorem atC_bind {α β : Type} {x : ChannelM Rpm.Comp α} {x' : ChannelM Id α} {f : α → ChannelM Rpm.Comp β}
    {f' : α → ChannelM Id β} (hx : AtC σ x x') (hf : ∀ a, AtC σ (f a) (f' a)) : AtC σ (x >>= f) (x' >>= f') := by
  intro c
  rw [runC_bind, runC_bind, atPerm_bind, hx c, pure_bind]
  generalize runC x' (idPerm σ) c = q
  obtain ⟨_ | a, c'⟩ := q
  · exact atPerm_pure σ _
  · exact hf a c'

theorem atC_map {α β : Type} (f : α → β) {x : ChannelM Rpm.Comp α} {x' : ChannelM Id α} (hx : AtC σ x x') :
    AtC σ (f <$> x) (f <$> x') := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact atC_bind σ hx fun _ ↦ atC_pure σ _

/-- A program that does not read `π`. -/
theorem atC_of_runC {α : Type} {p : ChannelM Rpm.Comp α} {p' : ChannelM Id α}
    (r : KeccakChannel → Except Error α × KeccakChannel) (h : ∀ c, runC p Rpm.queryPermutation c = pure (r c))
    (h' : ∀ c, runC p' (idPerm σ) c = pure (r c)) : AtC σ p p' := fun c ↦ by
  rw [h, h', atPerm_pure]
  rfl

theorem atC_mapM {α β : Type} {f : α → ChannelM Rpm.Comp β} {f' : α → ChannelM Id β}
    (hf : ∀ a, AtC σ (f a) (f' a)) : ∀ l : List α, AtC σ (l.mapM f) (l.mapM f')
  | [] => atC_pure σ _
  | a :: l => by
    simp only [List.mapM_cons]
    exact atC_bind σ (hf a) fun _ ↦ atC_bind σ (atC_mapM hf l) fun _ ↦ atC_pure σ _

theorem atC_nextScalars (n : Nat) :
    AtC σ (nextScalars (S := E) (M := ChannelM Rpm.Comp) n) (nextScalars (S := E) (M := ChannelM Id) n) :=
  atC_mapM σ (fun _ ↦ atC_of_runC σ _ (runC_nextScalar _) (runC_nextScalar _)) _

theorem atC_requireZeros (zs : List E) : AtC σ (requireZeros zs) (requireZeros zs) :=
  atC_of_runC σ _ (runC_requireZeros zs _) (runC_requireZeros zs _)

theorem atC_draw : ∀ d : Draw, AtC σ d.run d.run
  | .plain => fun c ↦ by
    rw [runC_drawPlain, runC_drawPlain, atPerm_map, atPerm_chainStateWith, map_pure]
    rfl
  | .wide n => fun c ↦ by
    rw [runC_drawWide, runC_drawWide, atPerm_map, atPerm_chainRateWith, map_pure]
    rfl

theorem atC_readRound (L : ChainLayout) (j : Nat) (s : RoundSpec) : AtC σ (readRound L j s) (readRound L j s) := by
  unfold readRound
  refine atC_bind σ (atC_mapM σ (fun _ ↦ atC_of_runC σ _ (runC_nextInteger 4 _) (runC_nextInteger 4 _)) _)
    fun _ ↦ atC_bind σ (atC_nextScalars σ _) fun _ ↦ ?_
  cases s.root <;> refine atC_bind σ ?_ fun _ ↦ atC_bind σ (atC_nextScalars σ _) fun _ ↦ atC_pure σ _
  · exact atC_pure σ _
  · exact atC_map σ _ (atC_of_runC σ _ (runC_nextRoot _) (runC_nextRoot _))

theorem atC_runRoundsW {α : Type} (P : ChainProg α) (L : ChainLayout) :
    ∀ (rs : List RoundSpec) (done : Done), AtC σ (runRoundsW P L rs done) (runRoundsW P L rs done)
  | [], _ => atC_pure σ _
  | s :: rs, done => by
    simp only [runRoundsW_cons]
    exact atC_bind σ (atC_readRound σ L _ s) fun _ ↦ atC_bind σ (atC_requireZeros σ _) fun _ ↦
      atC_bind σ (atC_draw σ _) fun _ ↦ atC_runRoundsW P L rs _

/-- **A chain program at a fixed permutation.** -/
theorem atC_runW {α : Type} (P : ChainProg α) (L : ChainLayout) : AtC σ (runW P L) (runW P L) :=
  atC_bind σ (atC_runRoundsW σ P L _ _) fun _ ↦ atC_bind σ (atC_nextScalars σ _) fun _ ↦
    atC_bind σ (atC_requireZeros σ _) fun _ ↦ atC_pure σ _

end Channel

/-- **M's verifier reading at a fixed permutation**, through a chain program that its verifier is observationally. -/
theorem atPerm_claimsWith (σ : Equiv.Perm LeanVM.Semantics.KeccakState) {layout : Spec.Pi1.Layout} {publicInput :
                                                                                                        Spec.Bytes} {P
                                                                                                                      :
                                                                                                                          Pi1.Proof.FiatShamir.ChainProg (List (Spec.Pi1.Claim LeanVM.Parameters.E))}
    {Lay : Pi1.Proof.FiatShamir.ChainLayout}
    (hobs : ∀ (n : Type → Type) [Monad n] [LawfulMonad n], Pi1.Proof.FiatShamir.ObsEq (m := n)
      (Spec.Pi1.verify layout (Spec.Record.publicWords publicInput)) (Pi1.Proof.FiatShamir.runW P Lay))
    (iv stream : Spec.Bytes) :
    atPerm σ (Pi1.Statement.claimsWith Rpm.queryPermutation layout iv publicInput stream) =
      pure (Id.run (Pi1.Statement.claimsWith (idPerm σ) layout iv publicInput stream)) := by
  rw [claimsWith_eq_of_obsEq _ (hobs Rpm.Comp), claimsWith_eq_of_obsEq _ (hobs Id)]
  unfold Spec.Pi1.seedWith Spec.Transcript.seedWith
  rw [atPerm_bind, atPerm_chainStateWith, pure_bind, atPerm_map, atC_runW σ P Lay, map_pure]
  rfl

/-! ## Recorded graphs -/

section Graph

variable (σ : Equiv.Perm KeccakState)

theorem atPerm_foldlM {α β : Type} {f : β → α → Rpm.Comp β} {f' : β → α → Id β}
    (h : ∀ b a, atPerm σ (f b a) = pure (Id.run (f' b a))) :
    ∀ (l : List α) (b : β), atPerm σ (l.foldlM f b) = pure (Id.run (l.foldlM f' b))
  | [], b => atPerm_pure σ b
  | a :: l, b => by
    rw [List.foldlM_cons, atPerm_bind, h, pure_bind]
    exact atPerm_foldlM h l _

/-- One node's value pushed on the values before it. -/
theorem atPerm_push (g : Spec.Record.Graph) (seedPrefix publicInput stream : Bytes)
    (values : Array Spec.Record.Value) (node : Spec.Record.Node) :
    atPerm σ (do pure (values.push (← node.evalWith Rpm.queryPermutation g seedPrefix publicInput stream values))) =
      pure (Id.run (do pure (values.push (← node.evalWith (idPerm σ) g seedPrefix publicInput stream values)))) := by
  rw [atPerm_bind]
  cases node <;> simp only [Spec.Record.Node.evalWith, atPerm_pure, atPerm_bind, atPerm_chainRateWith, pure_bind] <;>
    rfl

end Graph

/-- **A recorded graph's run at a fixed permutation.** -/
theorem atPerm_runWith (σ : Equiv.Perm LeanVM.Semantics.KeccakState) (g : Spec.Record.Graph)
    (iv publicInput stream : Spec.Bytes) :
    atPerm σ (g.runWith Rpm.queryPermutation iv publicInput stream) =
      pure (Id.run (g.runWith (idPerm σ) iv publicInput stream)) := by
  unfold Spec.Record.Graph.runWith
  split_ifs
  · exact atPerm_pure σ _
  · simp only [← Array.foldlM_toList]
    rw [atPerm_bind, atPerm_foldlM σ (atPerm_push σ g _ publicInput stream), pure_bind, Id.run_bind]
    split_ifs <;> exact atPerm_pure σ _

/-! ## The recorded reading -/

/-- `checked` after the claims, on the claims as a list. -/
def checkClaims (a : Attempt) : Option (List Bytes) → Rpm.Comp Bool
  | none => pure false
  | some claims => do
    if a.openings.toList.map Prod.fst != claims || !claims.all Spec.Frame.wellFormed then
      return false
    let verdicts ← a.openings.toList.mapM fun (c, o) ↦
      Spec.LeanPcs.verifyBytesWith Rpm.queryPermutation c o
    return verdicts.all id

/-- `checked` reads the claims only as a list. -/
theorem checked_eq (m : Protocol) (r : Reading) (root : Root) (a : Attempt) :
    checked m r Rpm.queryPermutation root a =
      (·.map Vector.toList) <$> m.claimsWith r Rpm.queryPermutation root a.input a.stream >>= checkClaims a := by
  rw [bind_map_left]
  unfold checked
  refine bind_congr fun o ↦ ?_
  cases o <;> rfl

/-- **The recorded reading from the verifier reading.** If at every fixed permutation the recorded reading accepts only
with the verifier reading's claims, π1's knowledge soundness at the verifier reading gives it at the recorded one. -/
theorem recorded_of_refines {m : Protocol} {extract : Extractor}
    (V R : Equiv.Perm LeanVM.Semantics.KeccakState → Root → Input → Spec.Bytes → Option (List Spec.Bytes))
    (hV : ∀ σ root i stream, atPerm σ ((·.map Vector.toList) <$>
      m.claimsWith .verifier Rpm.queryPermutation root i stream) = pure (V σ root i stream))
    (hR : ∀ σ root i stream, atPerm σ ((·.map Vector.toList) <$>
      m.claimsWith .recorded Rpm.queryPermutation root i stream) = pure (R σ root i stream))
    (hRV : ∀ σ root i stream claims, R σ root i stream = some claims → V σ root i stream = some claims)
    (hks : KnowledgeSoundness m .verifier extract) : KnowledgeSoundness m .recorded extract := by
  intro a q hq
  refine le_trans (Pr_le _ _ _ _ fun σ ↦ ?_) (hks a q hq)
  unfold soundGame
  rw [atPerm_bind, atPerm_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun x ↦ ?_
  obtain ⟨_ | f, setupLog⟩ := x
  · exact le_rfl
  · rw [atPerm_bind, atPerm_bind]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun y ↦ ?_
    obtain ⟨attempt, log⟩ := y
    dsimp only
    rw [checked_eq, checked_eq, bind_assoc, bind_assoc, atPerm_bind, atPerm_bind, hR, hV, pure_bind, pure_bind]
    cases h : R σ f attempt.input attempt.stream with
    | none =>
      simp only [checkClaims, pure_bind, Bool.false_eq_true, ↓reduceIte, atPerm_pure]
      simp
    | some claims => rw [hRV _ _ _ _ _ h]

end Pi1.Proof.Knowledge

end
