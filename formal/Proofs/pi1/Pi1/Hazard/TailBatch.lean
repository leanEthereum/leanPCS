-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Hazard.Safe
public import Pi1.Sound.Code.BatchLink

/-!
# The batch on `E`, read through its claims

On `E`, `combineAll` is pure (`combineAll_eq`, `combineAllE`), and `batch` reads its claims only through their number,
their commitments, their values and their weights (`weightAtE`) at points of at most the batch's variables
(`batch_congr`): two lists of claims that agree on those (`SameRead`) give one batch.
-/

@[expose] public section

namespace Pi1.Hazard

open LeanVM.Parameters Spec Spec.Pi1 Pi1.Sound.Code

/-- **`combineAll` on `E`**: one claim a commitment that has relations. -/
def combineAllE (rels : List (Relation E)) (rho : E) : List (Commitment × Combined E) :=
  commitments.filterMap fun c ↦ (combineE rels c rho).map (c, ·)

section Lawful

variable {m : Type → Type} [Monad m] [LawfulMonad m]

theorem filterMapM_pure {α β : Type} (f : α → Option β) : ∀ l : List α,
    (l.filterMapM fun a ↦ (pure (f a) : ChannelM m (Option β))) = pure (l.filterMap f)
  | [] => by simp
  | a :: l => by
    rw [List.filterMapM_cons, pure_bind]
    rcases h : f a with _ | b <;> simp [h, filterMapM_pure f l]

/-- `combineAll` on `E` is `pure` of `combineAllE`. -/
theorem combineAll_eq (rels : List (Relation E)) (rho : E) :
    (combineAll rels rho : ChannelM m (List (Commitment × Combined E))) = pure (combineAllE rels rho) := by
  unfold combineAll combineAllE
  simp only [combine_eq, pure_bind]
  exact filterMapM_pure _ _

end Lawful

/-! ## Two lists of claims the batch reads alike -/

/-- **Two claims the batch reads alike** at points of at most `n` coordinates: one commitment, one value, one weight. -/
def SameRead (layouts : List (Commitment × StackLayout)) (n : Nat) (a b : Commitment × Combined E) : Prop :=
  a.1 = b.1 ∧ a.2.value = b.2.value ∧ ∀ r : List E, r.length ≤ n → ∀ k rm,
    weightAtE a.2 (layoutAt layouts a.1) r k rm = weightAtE b.2 (layoutAt layouts a.1) r k rm

theorem foldl_forall₂ {α β σ : Type} {R : α → β → Prop} {f : σ → α → σ} {g : σ → β → σ}
    (h : ∀ s a b, R a b → f s a = g s b) {l1 : List α} {l2 : List β} (hl : List.Forall₂ R l1 l2) :
    ∀ s, l1.foldl f s = l2.foldl g s := by
  induction hl with
  | nil => intro s; rfl
  | cons hab _ ih =>
    intro s
    rw [List.foldl_cons, List.foldl_cons, h s _ _ hab]
    exact ih _

theorem forall₂_zip {α β γ : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β} (hl : List.Forall₂ R l1 l2) :
    ∀ vs : List γ, List.Forall₂ (fun x y ↦ R x.1 y.1 ∧ x.2 = y.2) (l1.zip vs) (l2.zip vs) := by
  induction hl with
  | nil => intro vs; exact List.Forall₂.nil
  | cons hab _ ih =>
    intro vs
    cases vs with
    | nil => exact List.Forall₂.nil
    | cons v vs => exact List.Forall₂.cons ⟨hab, rfl⟩ (ih vs)

theorem forall₂_zipIdx {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β} (hl : List.Forall₂ R l1 l2) :
    ∀ n, List.Forall₂ (fun x y ↦ R x.1 y.1 ∧ x.2 = y.2) (l1.zipIdx n) (l2.zipIdx n) := by
  induction hl with
  | nil => intro n; exact List.Forall₂.nil
  | cons hab _ ih =>
    intro n
    rw [List.zipIdx_cons, List.zipIdx_cons]
    exact List.Forall₂.cons ⟨hab, rfl⟩ (ih (n + 1))

theorem batchTargetE_congr {layouts : List (Commitment × StackLayout)} {n : Nat}
    {l1 l2 : List (Commitment × Combined E)} (h : List.Forall₂ (SameRead layouts n) l1 l2) (lambda : E) :
    batchTargetE l1 lambda = batchTargetE l2 lambda := by
  unfold batchTargetE
  rw [foldl_forall₂ (fun s a b hab ↦ ?_) h]
  obtain ⟨ca, cba⟩ := a
  obtain ⟨cb, cbb⟩ := b
  obtain ⟨-, hv, -⟩ := hab
  dsimp only at hv ⊢
  rw [hv]

theorem batchEndE_congr {layouts : List (Commitment × StackLayout)} {n : Nat}
    {l1 l2 : List (Commitment × Combined E)} (h : List.Forall₂ (SameRead layouts n) l1 l2) (ringMap : List E)
    (lambda : E) (r : List E) (hr : r.length ≤ n) (last : E) (values : List E) :
    batchEndE l1 layouts ringMap lambda r last values = batchEndE l2 layouts ringMap lambda r last values := by
  unfold batchEndE
  rw [foldl_forall₂ (fun s x y hxy ↦ ?_) (forall₂_zipIdx (forall₂_zip h values) 0)]
  obtain ⟨⟨⟨ca, cba⟩, va⟩, ka⟩ := x
  obtain ⟨⟨⟨cb, cbb⟩, vb⟩, kb⟩ := y
  obtain ⟨⟨⟨hc, -, hw⟩, hv⟩, hk⟩ := hxy
  dsimp only at hc hv hk hw
  subst hc hv hk
  unfold batchStepE
  have := hw r hr (10000 * ka) ringMap
  simp only [layoutAt] at this
  dsimp only
  rw [this]

/-! ## The batch -/

theorem length_append_toArray (a : Array E) (l : List E) : (a ++ l.toArray).toList.length = a.size + l.length := by
  simp

theorem pairStepE_size (acc : Array E × Array E × E) (rz : List E × E) :
    (pairStepE acc rz).1.size = acc.1.size + 2 := by
  obtain ⟨point, ch, cl⟩ := acc
  simp [pairStepE]

theorem foldl_pairStepE_size : ∀ (l : List (List E × E)) (acc : Array E × Array E × E),
    (l.foldl pairStepE acc).1.size = acc.1.size + 2 * l.length
  | [], acc => by simp
  | rz :: l, acc => by
    rw [List.foldl_cons, foldl_pairStepE_size l, pairStepE_size, List.length_cons]
    omega

/-- **The paired sumcheck's point** has at most its variables. -/
theorem sumcheckPairsE_length (claim : E) (vars : Nat) (rounds : List (List E × E)) :
    (sumcheckPairsE claim 2 vars rounds).1.length ≤ vars := by
  rw [sumcheckPairsE_eq]
  have h1 := foldl_pairStepE_size (rounds.take (vars / 2)) (#[], #[], claim)
  have h2 : (rounds.take (vars / 2)).length ≤ vars / 2 := by simp
  dsimp only
  split
  · rename_i hodd
    have h3 := sumcheckFold_length [none] (rounds.drop (vars / 2))
      ((rounds.take (vars / 2)).foldl pairStepE (#[], #[], claim)).2.2
    have h4 : ([none].zip (rounds.drop (vars / 2)) : List (Option E × List E × E)).length ≤ 1 := by
      simp [List.length_zip]
    rw [length_append_toArray, h1, h3]
    simp only [Array.size_empty]
    omega
  · rename_i hodd
    rw [Array.length_toList, h1]
    simp only [Array.size_empty]
    omega

/-- **Two lists of claims the batch reads alike give one batch**, on the batch's variables (at most `64`). -/
theorem batch_congr {layouts : List (Commitment × StackLayout)} (hL : batchVarsOf layouts ≤ 64)
    {l1 l2 : List (Commitment × Combined E)} (h : List.Forall₂ (SameRead layouts 64) l1 l2) (ringMap : List E)
    (lambda : E) :
    (batch l1 layouts ringMap lambda : ChannelM Id (List (Commitment × List E × E))) =
      batch l2 layouts ringMap lambda := by
  rw [batch_eq, batch_eq, h.length_eq, batchTargetE_congr h]
  refine bind_congr fun rs ↦ bind_congr fun values ↦ ?_
  dsimp only
  rw [batchEndE_congr h ringMap lambda _
    ((sumcheckPairsE_length _ _ rs).trans hL)]

end Pi1.Hazard

end

/-- info: 'Pi1.Hazard.batch_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.batch_congr
