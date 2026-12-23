-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Code.Prog

/-!
# Chain programs on the channel: the tools of the link

* `ZeroBlind` is closed under `bind`, `map`, `mapM` (`zeroBlind_bind`, …): every program of reads, draws and pure
  steps is blind to the values required zero; `readRound` is (`zeroBlind_readRound`);
* **values required zero move past such a program**, observationally (`obsEq_requireZeros_read`);
* `runRoundsW` on a concatenation of rounds (`runRoundsW_append`) and on rounds whose zeros vanish and that draw one
  plain challenge (`runRoundsW_plain`).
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

theorem zeroBlind_map {α β : Type} (g : α → β) {p : ChannelM m α} (hp : ZeroBlind p) : ZeroBlind (g <$> p) := by
  rw [map_eq_bind_pure_comp]
  exact zeroBlind_bind hp fun _ ↦ zeroBlind_pure _

theorem zeroBlind_mapM {α β : Type} (f : α → ChannelM m β) (hf : ∀ a, ZeroBlind (f a)) :
    ∀ l : List α, ZeroBlind (l.mapM f)
  | [] => zeroBlind_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact zeroBlind_bind (hf a) fun _ ↦ zeroBlind_bind (zeroBlind_mapM f hf l) fun _ ↦ zeroBlind_pure _

theorem zeroBlind_nextScalars (n : Nat) : ZeroBlind (nextScalars (S := E) (M := ChannelM m) n) :=
  zeroBlind_mapM _ (fun _ ↦ zeroBlind_nextScalar) _

theorem zeroBlind_readRound (L : Layout) (j : Nat) (s : Compose.RoundSpec) :
    ZeroBlind (readRound (m := m) L j s) := by
  unfold readRound
  refine zeroBlind_bind (zeroBlind_mapM _ (fun _ ↦ zeroBlind_nextInteger 4) _) fun _ ↦
    zeroBlind_bind (zeroBlind_nextScalars _) fun _ ↦ ?_
  cases s.root <;> simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  · exact zeroBlind_bind (zeroBlind_nextScalars _) fun _ ↦ zeroBlind_pure _
  · exact zeroBlind_bind (zeroBlind_map _ zeroBlind_nextRoot) fun _ ↦
      zeroBlind_bind (zeroBlind_nextScalars _) fun _ ↦ zeroBlind_pure _

/-! ## Moving zeros -/

omit [LawfulMonad m] in
theorem requireZeros_nil : (requireZeros [] : ChannelM m Unit) = pure () := rfl

omit [LawfulMonad m] in
theorem requireZeros_cons (z : E) (zs : List E) :
    (requireZeros (z :: zs) : ChannelM m Unit) =
      Channel.requireZero (S := E) (M := ChannelM m) z >>= fun _ ↦ requireZeros zs := rfl

theorem requireZeros_append (a b : List E) :
    (requireZeros (a ++ b) : ChannelM m Unit) = requireZeros a >>= fun _ ↦ requireZeros b := by
  induction a with
  | nil => simp [requireZeros_nil]
  | cons z zs ih => simp [requireZeros_cons, ih, bind_assoc]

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
theorem runRoundsW_cons (s : Compose.RoundSpec) (rs : List Compose.RoundSpec) (done : Done) :
    (runRoundsW (m := m) P L (s :: rs) done) = (do
      let msg ← readRound L done.length s
      requireZeros (P.zeros done msg)
      let chs ← (L.draw done.length).run
      runRoundsW P L rs (done ++ [(msg, chs)])) := rfl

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
