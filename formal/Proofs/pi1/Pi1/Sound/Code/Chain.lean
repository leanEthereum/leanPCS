-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Code.Prog

/-!
# Chain programs on the channel: the tools of the link

* `ZeroBlind` holds of `pure` and is closed under `bind` and `mapM` (`zeroBlind_pure`, `zeroBlind_bind`,
  `zeroBlind_mapM`): every program of reads, draws and pure steps is blind to the values required zero;
* **values required zero move past such a program**, observationally (`obsEq_requireZeros_read`);
* `runRoundsW` on no round, on a round then the rest, and on a concatenation of rounds (`runRoundsW_nil`,
  `runRoundsW_cons`, `runRoundsW_append`).
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics UniSound

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-! ## Blindness to the zeros -/

theorem zeroBlind_pure {α : Type} (a : α) : ZeroBlind (pure a : ChannelM m α) := fun _ _ _ ↦ by
  simp [runC_pure]

theorem zeroBlind_bind {α β : Type} {p : ChannelM m α} {f : α → ChannelM m β} (hp : ZeroBlind p)
    (hf : ∀ a, ZeroBlind (f a)) : ZeroBlind (p >>= f) := by
  intro π c x
  rw [runC_bind, runC_bind, hp π c x, map_eq_bind_pure_comp, bind_assoc, map_bind]
  refine bind_congr fun q ↦ ?_
  obtain ⟨_ | a, c'⟩ := q
  · simp
  · simp only [Function.comp_apply, pure_bind]
    exact hf a π c' x

/-- `mapM` of blind programs is blind to the values required zero. -/
theorem zeroBlind_mapM {α β : Type} (f : α → ChannelM m β) (hf : ∀ a, ZeroBlind (f a)) :
    ∀ l : List α, ZeroBlind (l.mapM f)
  | [] => zeroBlind_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact zeroBlind_bind (hf a) fun _ ↦ zeroBlind_bind (zeroBlind_mapM f hf l) fun _ ↦ zeroBlind_pure _

/-! ## Moving zeros -/

omit [LawfulMonad m] in
/-- Requiring no zeros does nothing. -/
theorem requireZeros_nil : (requireZeros [] : ChannelM m Unit) = pure () := rfl

omit [LawfulMonad m] in
theorem requireZeros_cons (z : E) (zs : List E) :
    (requireZeros (z :: zs) : ChannelM m Unit) =
      Channel.requireZero (S := E) (M := ChannelM m) z >>= fun _ ↦ requireZeros zs := rfl

/-- **Values required zero move past a program blind to them**, observationally. -/
theorem obsEq_requireZeros_read {α β : Type} (zs : List E) (p : ChannelM m α) (hp : ZeroBlind p)
    (k : α → ChannelM m β) :
    ObsEq (requireZeros zs >>= fun _ ↦ p >>= k) (p >>= fun a ↦ requireZeros zs >>= fun _ ↦ k a) := by
  induction zs with
  | nil => simp only [requireZeros_nil, pure_bind]; exact ObsEq.refl _
  | cons z zs ih =>
    simp only [requireZeros_cons, bind_assoc]
    exact (ObsEq.bind_right _ fun _ ↦ ih).trans (obsEq_requireZero_read z p hp _)

/-! ## Rounds -/

section Rounds

variable {α : Type} (P : ChainProg α) (L : Layout)

omit [LawfulMonad m] in
theorem runRoundsW_nil (done : Done) : (runRoundsW (m := m) P L [] done) = pure done := rfl

omit [LawfulMonad m] in
/-- Running `s :: rs` reads `s`'s message, checks its zeros, draws, then runs `rs`. -/
theorem runRoundsW_cons (s : Compose.RoundSpec) (rs : List Compose.RoundSpec) (done : Done) :
    (runRoundsW (m := m) P L (s :: rs) done) = (do
      let msg ← readRound L done.length s
      requireZeros (P.zeros done msg)
      let chs ← (L.draw done.length).run
      runRoundsW P L rs (done ++ [(msg, chs)])) := rfl

/-- Running `rs₁ ++ rs₂` runs `rs₁`, then `rs₂` from its transcript. -/
theorem runRoundsW_append (rs₁ rs₂ : List Compose.RoundSpec) (done : Done) :
    (runRoundsW (m := m) P L (rs₁ ++ rs₂) done) = runRoundsW P L rs₁ done >>= runRoundsW P L rs₂ := by
  induction rs₁ generalizing done with
  | nil => simp [runRoundsW_nil]
  | cons s rs ih => simp only [List.cons_append, runRoundsW_cons, ih, bind_assoc]

end Rounds

end Pi1.Sound.Code

end

/-- info: 'Pi1.Sound.Code.obsEq_requireZeros_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Code.obsEq_requireZeros_read
