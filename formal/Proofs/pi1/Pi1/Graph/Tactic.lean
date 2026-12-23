module

public import Pi1.Graph.Reads

/-!
# Simulating generic code

The verifier's code is generic over `Channel S M`; on the paired run and on `E` it is the same code. Its simulation
composes:

* the loops and maps: `List.foldlM`, `List.mapM`, `forIn` over a list, `List.filterMapM`, `List.flatMapM`, on
  related lists;
* `rel_up hw`: moves every relation hypothesis at `w` to `w'` (`hw : w.Le w'`), so that the hypotheses in scope are
  at the current valuation;
* `sim`: steps through the code, `bind` by `bind`, each step by a simulation lemma of `sim_lemmas` (the operations,
  then the generic functions), the related values by `rel`.
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics

variable {env : Env}

/-! ## More related values -/

instance {σ σ' : Type} [Rel σ σ'] : Rel (ForInStep σ) (ForInStep σ') where
  R w s s' := match s, s' with
    | .done a, .done b => Rel.R w a b
    | .yield a, .yield b => Rel.R w a b
    | _, _ => False
  mono := by
    intro _ _ h s s' hs
    cases s <;> cases s' <;> simp_all only
    all_goals exact Rel.mono h hs

/-- Data that is not a scalar, related by equality (a lower priority than the structural instances). -/
instance (priority := low) Rel.refl' {α : Type} : Rel α α := Rel.eq α

/-- **Data**: a relation that is equality. -/
class Rel.Data (α : Type) [Rel α α] : Prop where
  eq : ∀ {w : Val} {a b : α}, Rel.R w a b → a = b
  refl : ∀ (w : Val) (a : α), Rel.R w a a

instance {α : Type} : @Rel.Data α Rel.refl' := @Rel.Data.mk α Rel.refl' (fun h ↦ h) (fun _ _ ↦ rfl)
instance : Rel.Data Nat := ⟨fun h ↦ h, fun _ _ ↦ rfl⟩
instance : Rel.Data Bool := ⟨fun h ↦ h, fun _ _ ↦ rfl⟩
instance : Rel.Data E := ⟨fun h ↦ h, fun _ _ ↦ rfl⟩
instance : Rel.Data Column := ⟨fun h ↦ h, fun _ _ ↦ rfl⟩
instance : Rel.Data Commitment := ⟨fun h ↦ h, fun _ _ ↦ rfl⟩

instance {α : Type} [Rel α α] [Rel.Data α] : Rel.Data (List α) where
  eq h := by
    induction h with
    | nil => rfl
    | cons hx _ ih => rw [Rel.Data.eq hx, ih]
  refl w l := List.forall₂_same.mpr fun a _ ↦ Rel.Data.refl w a

instance {α : Type} [Rel α α] [Rel.Data α] : Rel.Data (Array α) where
  eq h := Array.toList_inj.mp (Rel.Data.eq (α := List α) h)
  refl w l := Rel.Data.refl (α := List α) w l.toList

instance {α β : Type} [Rel α α] [Rel.Data α] [Rel β β] [Rel.Data β] : Rel.Data (α × β) where
  eq h := Prod.ext (Rel.Data.eq h.1) (Rel.Data.eq h.2)
  refl w p := ⟨Rel.Data.refl w p.1, Rel.Data.refl w p.2⟩

theorem Rel.default {w : Val} : Rel.R w (default : Nat × E) (default : E) :=
  ⟨rfl, w.zero, w.pos⟩

/-! ## Moving hypotheses to a larger valuation -/

open Lean Elab Tactic Meta in
/-- **`rel_up hw`**, `hw : w.Le w'`: every hypothesis `Rel.R w a b` becomes `Rel.R w' a b` (the relation
hypotheses keep their order, so a name refers to the latest). -/
elab "rel_up " hw:term : tactic => withMainContext do
  let hwE ← elabTerm hw none
  let hwTy ← instantiateMVars (← inferType hwE)
  unless hwTy.isAppOfArity ``Val.Le 2 do throwError "rel_up: {hwTy} is not a `Val.Le`"
  let w := hwTy.appFn!.appArg!
  let mut g ← getMainGoal
  let mut moved := false
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``Rel.R 6 then
      if ← isDefEq (ty.getArg! 3) w then
        let newE ← mkAppM ``Rel.mono #[hwE, ldecl.toExpr]
        let g1 ← g.assert ldecl.userName (← inferType newE) newE
        let (_, g2) ← g1.intro1P
        g ← g2.tryClear ldecl.fvarId
        moved := true
      else if moved then
        let g1 ← g.assert ldecl.userName ty ldecl.toExpr
        let (_, g2) ← g1.intro1P
        g ← g2.tryClear ldecl.fvarId
  replaceMainGoal [g]

/-! ## Loops -/

theorem SimAt.foldlM {w : Val} {ι ι' σ σ' : Type} [Rel ι ι'] [Rel σ σ'] {f : σ → ι → PM env σ}
    {g : σ' → ι' → ChannelM Id σ'}
    (hf : ∀ w' a b x x', w.Le w' → Rel.R w' a b → Rel.R w' x x' → SimAt env w' (f a x) (g b x')) :
    ∀ {xs : List ι} {xs' : List ι'} {a : σ} {b : σ'}, Rel.R w xs xs' → Rel.R w a b →
      SimAt env w (xs.foldlM f a) (xs'.foldlM g b)
  | [], [], _, _, _, hab => SimAt.pure hab
  | x :: xs, x' :: xs', a, b, hxs, hab => by
    cases hxs with
    | cons hx hxs =>
      simp only [List.foldlM_cons]
      exact SimAt.bind (hf w a b x x' (Val.Le.refl w) hab hx) fun w' a' b' hw hab' ↦
        SimAt.foldlM (fun w'' a b x x' hw' ↦ hf w'' a b x x' (hw.trans hw')) (Rel.mono hw hxs) hab'

theorem SimAt.mapM {w : Val} {ι ι' α β : Type} [Rel ι ι'] [Rel α β] {f : ι → PM env α} {g : ι' → ChannelM Id β}
    (hf : ∀ w' x x', w.Le w' → Rel.R w' x x' → SimAt env w' (f x) (g x')) :
    ∀ {xs : List ι} {xs' : List ι'}, Rel.R w xs xs' → SimAt env w (xs.mapM f) (xs'.mapM g)
  | [], [], _ => SimAt.pure List.Forall₂.nil
  | x :: xs, x' :: xs', hxs => by
    cases hxs with
    | cons hx hxs =>
      simp only [List.mapM_cons]
      exact SimAt.bind (hf w x x' (Val.Le.refl w) hx) fun w' a b hw hab ↦
        SimAt.bind (SimAt.mapM (fun w'' x x' hw' ↦ hf w'' x x' (hw.trans hw')) (Rel.mono hw hxs))
          fun w'' as bs hw' habs ↦ SimAt.pure (List.Forall₂.cons (Rel.mono hw' hab) habs)

theorem SimAt.forIn {w : Val} {ι ι' σ σ' : Type} [Rel ι ι'] [Rel σ σ'] {f : ι → σ → PM env (ForInStep σ)}
    {g : ι' → σ' → ChannelM Id (ForInStep σ')}
    (hf : ∀ w' x x' a b, w.Le w' → Rel.R w' x x' → Rel.R w' a b → SimAt env w' (f x a) (g x' b)) :
    ∀ {xs : List ι} {xs' : List ι'} {a : σ} {b : σ'}, Rel.R w xs xs' → Rel.R w a b →
      SimAt env w (forIn xs a f) (forIn xs' b g)
  | [], [], _, _, _, hab => SimAt.pure hab
  | x :: xs, x' :: xs', a, b, hxs, hab => by
    cases hxs with
    | cons hx hxs =>
      simp only [List.forIn_cons]
      refine SimAt.bind (hf w x x' a b (Val.Le.refl w) hx hab) fun w' s s' hw hs ↦ ?_
      cases s <;> cases s' <;> simp only [Rel.R] at hs
      · exact SimAt.pure hs
      · exact SimAt.forIn (fun w'' x x' a b hw' ↦ hf w'' x x' a b (hw.trans hw')) (Rel.mono hw hxs) hs

/-! ## Conditionals -/

theorem SimAt.ite {w : Val} {α β : Type} [Rel α β] (c : Prop) [Decidable c] {x₁ x₂ : PM env α}
    {y₁ y₂ : ChannelM Id β} (h₁ : c → SimAt env w x₁ y₁) (h₂ : ¬c → SimAt env w x₂ y₂) :
    SimAt env w (if c then x₁ else x₂) (if c then y₁ else y₂) := by
  by_cases h : c
  · rw [ite_pos h, ite_pos h]; exact h₁ h
  · rw [ite_neg h, ite_neg h]; exact h₂ h

/-- **A join point after a conditional** (the do-notation's `__do_jp`, inlined by `dsimp only`): both branches
continue with the same code. -/
theorem SimAt.jp_ite {w : Val} {α β γ δ : Type} [Rel α β] [Rel γ δ] (c : Prop) [Decidable c] {x₁ x₂ : PM env α}
    {y₁ y₂ : ChannelM Id β} {k : α → PM env γ} {k' : β → ChannelM Id δ}
    (h : SimAt env w (if c then x₁ else x₂) (if c then y₁ else y₂))
    (hk : ∀ w' a b, w.Le w' → Rel.R w' a b → SimAt env w' (k a) (k' b)) :
    SimAt env w (if c then x₁ >>= k else x₂ >>= k) (if c then y₁ >>= k' else y₂ >>= k') := by
  by_cases hc : c
  · rw [ite_pos hc, ite_pos hc] at h ⊢; exact SimAt.bind h hk
  · rw [ite_neg hc, ite_neg hc] at h ⊢; exact SimAt.bind h hk

/-! ## Related lists and arrays -/

section Lists

variable {w : Val} {α β : Type} [Rel α β]

theorem rel_refl_list {γ : Type} [Rel γ γ] (hrefl : ∀ a : γ, Rel.R w a a) (l : List γ) : Rel.R w l l :=
  List.forall₂_same.mpr fun a _ ↦ hrefl a

theorem rel_data_list {γ : Type} [Rel γ γ] [Rel.Data γ] (l : List γ) : Rel.R w l l :=
  rel_refl_list (Rel.Data.refl w) l

theorem rel_nil : Rel.R w ([] : List α) ([] : List β) := List.Forall₂.nil

theorem rel_cons {a : α} {b : β} {l : List α} {l' : List β} (h : Rel.R w a b) (hl : Rel.R w l l') :
    Rel.R w (a :: l) (b :: l') := List.Forall₂.cons h hl

theorem rel_append {l₁ l₂ : List α} {l₁' l₂' : List β} (h₁ : Rel.R w l₁ l₁') (h₂ : Rel.R w l₂ l₂') :
    Rel.R w (l₁ ++ l₂) (l₁' ++ l₂') := List.rel_append h₁ h₂

theorem rel_take (n : Nat) {l : List α} {l' : List β} (h : Rel.R w l l') : Rel.R w (l.take n) (l'.take n) :=
  List.forall₂_take n h

theorem rel_drop (n : Nat) {l : List α} {l' : List β} (h : Rel.R w l l') : Rel.R w (l.drop n) (l'.drop n) :=
  List.forall₂_drop n h

theorem rel_arr_append {l₁ l₂ : Array α} {l₁' l₂' : Array β} (h₁ : Rel.R w l₁ l₁') (h₂ : Rel.R w l₂ l₂') :
    Rel.R w (l₁ ++ l₂) (l₁' ++ l₂') := by
  show List.Forall₂ _ (l₁ ++ l₂).toList (l₁' ++ l₂').toList
  rw [Array.toList_append, Array.toList_append]
  exact List.rel_append h₁ h₂

theorem rel_zip {γ δ : Type} [Rel γ δ] {l : List α} {l' : List β} {m : List γ} {m' : List δ}
    (h : Rel.R w l l') (hm : Rel.R w m m') : Rel.R w (l.zip m) (l'.zip m') := by
  induction h generalizing m m' with
  | nil => exact List.Forall₂.nil
  | cons hx _ ih =>
    cases hm with
    | nil => exact List.Forall₂.nil
    | cons hy hm => exact List.Forall₂.cons ⟨hx, hy⟩ (ih hm)

theorem rel_zipIdx {l : List α} {l' : List β} (h : Rel.R w l l') (n : Nat) :
    Rel.R w (l.zipIdx n) (l'.zipIdx n) := by
  induction h generalizing n with
  | nil => exact List.Forall₂.nil
  | cons hx _ ih => exact List.Forall₂.cons ⟨hx, rfl⟩ (ih (n + 1))

theorem rel_filter {l : List α} {l' : List β} (h : Rel.R w l l') {p : α → Bool} {p' : β → Bool}
    (hp : ∀ a b, Rel.R w a b → p a = p' b) : Rel.R w (l.filter p) (l'.filter p') := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hx _ ih =>
    simp only [List.filter_cons, hp _ _ hx]
    split
    · exact List.Forall₂.cons hx ih
    · exact ih

theorem rel_map {γ δ : Type} [Rel γ δ] {l : List α} {l' : List β} (h : Rel.R w l l') {f : α → γ} {g : β → δ}
    (hf : ∀ a b, Rel.R w a b → Rel.R w (f a) (g b)) : Rel.R w (l.map f) (l'.map g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hx _ ih => exact List.Forall₂.cons (hf _ _ hx) ih

theorem rel_reverse {l : List α} {l' : List β} (h : Rel.R w l l') : Rel.R w l.reverse l'.reverse :=
  List.forall₂_reverse_iff.mpr h

theorem rel_getElem! [Inhabited α] [Inhabited β] (hd : Rel.R w (default : α) (default : β)) :
    ∀ {l : List α} {l' : List β}, Rel.R w l l' → ∀ i : Nat, Rel.R w l[i]! l'[i]!
  | [], [], _, _ => hd
  | _ :: _, _ :: _, h, 0 => by cases h with | cons h _ => exact h
  | _ :: _, _ :: _, h, i + 1 => by cases h with | cons _ h => exact rel_getElem! hd h i

theorem rel_toArray {l : List α} {l' : List β} (h : Rel.R w l l') : Rel.R w l.toArray l'.toArray := h

theorem rel_toList {l : Array α} {l' : Array β} (h : Rel.R w l l') : Rel.R w l.toList l'.toList := h

theorem rel_push {l : Array α} {l' : Array β} {a : α} {b : β} (h : Rel.R w l l') (ha : Rel.R w a b) :
    Rel.R w (l.push a) (l'.push b) := by
  show List.Forall₂ _ (l.push a).toList (l'.push b).toList
  rw [Array.toList_push, Array.toList_push]
  exact List.rel_append h (List.Forall₂.cons ha List.Forall₂.nil)

theorem rel_arr_getElem! [Inhabited α] [Inhabited β] (hd : Rel.R w (default : α) (default : β)) {l : Array α}
    {l' : Array β} (h : Rel.R w l l') (i : Nat) : Rel.R w l[i]! l'[i]! := by
  have := rel_getElem! hd (rel_toList h) i
  simpa only [Array.getElem!_toList] using this

theorem rel_set {l : List α} {l' : List β} (h : Rel.R w l l') (i : Nat) {a : α} {b : β} (ha : Rel.R w a b) :
    Rel.R w (l.set i a) (l'.set i b) := by
  induction h generalizing i with
  | nil => exact List.Forall₂.nil
  | cons hx _ ih =>
    cases i with
    | zero => exact List.Forall₂.cons ha (by assumption)
    | succ i => exact List.Forall₂.cons hx (ih i)

theorem rel_set! {l : Array α} {l' : Array β} (h : Rel.R w l l') (i : Nat) {a : α} {b : β} (ha : Rel.R w a b) :
    Rel.R w (l.set! i a) (l'.set! i b) := by
  show List.Forall₂ _ (l.set! i a).toList (l'.set! i b).toList
  rw [Array.set!_eq_setIfInBounds, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds,
    Array.toList_setIfInBounds]
  exact rel_set h i ha

theorem rel_replicate (n : Nat) {a : α} {b : β} (h : Rel.R w a b) :
    Rel.R w (List.replicate n a) (List.replicate n b) := by
  induction n with
  | zero => exact List.Forall₂.nil
  | succ n ih => exact List.Forall₂.cons h ih

theorem rel_arr_replicate (n : Nat) {a : α} {b : β} (h : Rel.R w a b) :
    Rel.R w (Array.replicate n a) (Array.replicate n b) := by
  show List.Forall₂ _ (Array.replicate n a).toList (Array.replicate n b).toList
  rw [Array.toList_replicate, Array.toList_replicate]
  exact rel_replicate n h

theorem rel_isEmpty {l : List α} {l' : List β} (h : Rel.R w l l') : l.isEmpty = l'.isEmpty := by
  cases h <;> rfl

theorem rel_length' {l : List α} {l' : List β} (h : Rel.R w l l') : l.length = l'.length :=
  List.Forall₂.length_eq h

theorem rel_arr_size {l : Array α} {l' : Array β} (h : Rel.R w l l') : l.size = l'.size := by
  rw [← Array.length_toList, ← Array.length_toList]; exact List.Forall₂.length_eq h

end Lists

/-! ## Arrays -/

theorem SimAt.foldlM_arr {w : Val} {ι ι' σ σ' : Type} [Rel ι ι'] [Rel σ σ'] {f : σ → ι → PM env σ}
    {g : σ' → ι' → ChannelM Id σ'}
    (hf : ∀ w' a b x x', w.Le w' → Rel.R w' a b → Rel.R w' x x' → SimAt env w' (f a x) (g b x'))
    {xs : Array ι} {xs' : Array ι'} {a : σ} {b : σ'} (hxs : Rel.R w xs xs') (hab : Rel.R w a b) :
    SimAt env w (xs.foldlM f a) (xs'.foldlM g b) := by
  rw [← Array.foldlM_toList, ← Array.foldlM_toList]
  exact SimAt.foldlM hf hxs hab

theorem SimAt.forIn_arr {w : Val} {ι ι' σ σ' : Type} [Rel ι ι'] [Rel σ σ'] {f : ι → σ → PM env (ForInStep σ)}
    {g : ι' → σ' → ChannelM Id (ForInStep σ')}
    (hf : ∀ w' x x' a b, w.Le w' → Rel.R w' x x' → Rel.R w' a b → SimAt env w' (f x a) (g x' b))
    {xs : Array ι} {xs' : Array ι'} {a : σ} {b : σ'} (hxs : Rel.R w xs xs') (hab : Rel.R w a b) :
    SimAt env w (ForIn.forIn xs a f) (ForIn.forIn xs' b g) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  exact SimAt.forIn hf hxs hab

theorem SimAt.mapM_arr {w : Val} {ι ι' α β : Type} [Rel ι ι'] [Rel α β] {f : ι → PM env α}
    {g : ι' → ChannelM Id β} (hf : ∀ w' x x', w.Le w' → Rel.R w' x x' → SimAt env w' (f x) (g x'))
    {xs : Array ι} {xs' : Array ι'} (hxs : Rel.R w xs xs') : SimAt env w (xs.mapM f) (xs'.mapM g) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]
  exact SimAt.bind (SimAt.mapM hf hxs) fun _ _ _ _ h ↦ SimAt.pure h

theorem SimAt.map {w : Val} {α β γ δ : Type} [Rel α β] [Rel γ δ] {x : PM env α} {y : ChannelM Id β}
    {f : α → γ} {g : β → δ} (hx : SimAt env w x y) (hf : ∀ w' a b, Rel.R w' a b → Rel.R w' (f a) (g b)) :
    SimAt env w (f <$> x) (g <$> y) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]
  exact SimAt.bind hx fun w' a b _ h ↦ SimAt.pure (hf w' a b h)

theorem SimAt.filterMapM {w : Val} {ι ι' α β : Type} [Rel ι ι'] [Rel α β] {f : ι → PM env (Option α)}
    {g : ι' → ChannelM Id (Option β)}
    (hf : ∀ w' x x', w.Le w' → Rel.R w' x x' → SimAt env w' (f x) (g x')) :
    ∀ {xs : List ι} {xs' : List ι'}, Rel.R w xs xs' → SimAt env w (xs.filterMapM f) (xs'.filterMapM g)
  | [], [], _ => SimAt.pure List.Forall₂.nil
  | x :: xs, x' :: xs', hxs => by
    cases hxs with
    | cons hx hxs =>
      simp only [List.filterMapM_cons]
      refine SimAt.bind (hf w x x' (Val.Le.refl w) hx) fun w' o o' hw ho ↦ ?_
      cases o <;> cases o' <;> simp only [Rel.R] at ho
      · exact SimAt.filterMapM (fun w'' x x' hw' ↦ hf w'' x x' (hw.trans hw')) (Rel.mono hw hxs)
      · exact SimAt.bind (SimAt.filterMapM (fun w'' x x' hw' ↦ hf w'' x x' (hw.trans hw')) (Rel.mono hw hxs))
          fun w'' as bs hw' habs ↦ SimAt.pure (List.Forall₂.cons (Rel.mono hw' ho) habs)

theorem SimAt.flatMapM {w : Val} {ι ι' α β : Type} [Rel ι ι'] [Rel α β] {f : ι → PM env (List α)}
    {g : ι' → ChannelM Id (List β)}
    (hf : ∀ w' x x', w.Le w' → Rel.R w' x x' → SimAt env w' (f x) (g x')) :
    ∀ {xs : List ι} {xs' : List ι'}, Rel.R w xs xs' → SimAt env w (xs.flatMapM f) (xs'.flatMapM g)
  | [], [], _ => by simp only [List.flatMapM_nil]; exact SimAt.pure List.Forall₂.nil
  | x :: xs, x' :: xs', hxs => by
    cases hxs with
    | cons hx hxs =>
      simp only [List.flatMapM_cons]
      exact SimAt.bind (hf w x x' (Val.Le.refl w) hx) fun w' as bs hw habs ↦
        SimAt.bind (SimAt.flatMapM (fun w'' x x' hw' ↦ hf w'' x x' (hw.trans hw')) (Rel.mono hw hxs))
          fun w'' cs ds hw' hcds ↦ SimAt.pure (List.rel_append (Rel.mono hw' habs) hcds)

/-! ## Tactics -/

/-- **`rel`**: a related pair of values from the hypotheses, structurally; fails unless it closes the goal. -/
syntax "rel_core" : tactic
macro_rules | `(tactic| rel_core) => `(tactic| repeat' (first
  | assumption
  | exact Rel.default
  | exact List.Forall₂.nil
  | exact rel_nil
  | exact (trivial : True)
  | refine List.Forall₂.cons ?_ ?_
  | refine rel_push ?_ ?_
  | refine rel_append ?_ ?_
  | refine rel_arr_append ?_ ?_
  | refine rel_arr_getElem! Rel.default ?_ _
  | refine rel_getElem! Rel.default ?_ _
  | refine rel_take _ ?_
  | refine rel_drop _ ?_
  | refine rel_toList ?_
  | refine rel_set! ?_ _ ?_
  | refine ⟨?_, ?_⟩
  | rfl))

macro "rel" : tactic => `(tactic| (rel_core <;> done))

/-- **`sstep e`**: the next step of the code is simulated by `e` (its relation hypotheses from the context); the
continuation's values are related at the new valuation, and the hypotheses moved there. -/
macro "sstep " e:term : tactic =>
  `(tactic| ((refine SimAt.bind $e (fun _ _ _ hw _ ↦ ?_)) <;> (first | (rel_up hw) | rel)))

/-- **`sdone`**: the code returns related values. -/
macro "sdone" : tactic => `(tactic| (refine SimAt.pure ?_; rel))

/-- **`sop`**: the next step is an operation of the machine or a generic function with a simulation lemma (the
`macro_rules` below and in the files after this one). -/
syntax "sop" : tactic

macro_rules | `(tactic| sop) => `(tactic| sstep (sim_add ?_ ?_))
macro_rules | `(tactic| sop) => `(tactic| sstep (sim_mul ?_ ?_))
macro_rules | `(tactic| sop) => `(tactic| sstep (sim_const _))
macro_rules | `(tactic| sop) => `(tactic| sstep (sim_bits ?_ _ _))
macro_rules | `(tactic| sop) => `(tactic| sstep (sim_ringWeight ?_ ?_ ?_))
macro_rules | `(tactic| sop) => `(tactic| sstep (sim_requireZero ?_))
macro_rules | `(tactic| sop) => `(tactic| sstep sim_nextScalar)
macro_rules | `(tactic| sop) => `(tactic| sstep (sim_nextInteger _))
macro_rules | `(tactic| sop) => `(tactic| sstep sim_sample)
macro_rules | `(tactic| sop) => `(tactic| sstep sim_sampleNarrow)
macro_rules | `(tactic| sop) => `(tactic| sstep (sim_sampleWide _))

/-- **`sauto`**: `sop` while it applies, then `sdone` if the code returns. -/
macro "sauto" : tactic => `(tactic| ((repeat sop) <;> try sdone))

end Pi1.Graph

end
