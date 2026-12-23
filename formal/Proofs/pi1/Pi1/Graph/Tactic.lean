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

theorem Rel.default {w : Val} : Rel.R w (default : Nat × E) (default : E) :=
  ⟨rfl, w.zero, w.pos⟩

/-! ## Moving hypotheses to a larger valuation -/

open Lean Elab Tactic Meta in
/-- **`rel_up hw`**, `hw : w.Le w'`: every hypothesis `Rel.R w a b` becomes `Rel.R w' a b`. -/
elab "rel_up " hw:term : tactic => withMainContext do
  let hwE ← elabTerm hw none
  let hwTy ← instantiateMVars (← inferType hwE)
  unless hwTy.isAppOfArity ``Val.Le 2 do throwError "rel_up: {hwTy} is not a `Val.Le`"
  let w := hwTy.appFn!.appArg!
  let mut g ← getMainGoal
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``Rel.R 6 then
      if ← isDefEq (ty.getArg! 3) w then
        let newE ← mkAppM ``Rel.mono #[hwE, ldecl.toExpr]
        let g1 ← g.assert ldecl.userName (← inferType newE) newE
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

/-! ## Related lists and arrays -/

section Lists

variable {w : Val} {α β : Type} [Rel α β]

theorem rel_refl_list {γ : Type} [Rel γ γ] (hrefl : ∀ a : γ, Rel.R w a a) (l : List γ) : Rel.R w l l :=
  List.forall₂_same.mpr fun a _ ↦ hrefl a

theorem rel_data_list {γ : Type} (l : List γ) : Rel.R (self := @instRelList γ γ Rel.refl') w l l :=
  rel_refl_list (fun _ ↦ rfl) l

theorem rel_nil : Rel.R w ([] : List α) ([] : List β) := List.Forall₂.nil

theorem rel_cons {a : α} {b : β} {l : List α} {l' : List β} (h : Rel.R w a b) (hl : Rel.R w l l') :
    Rel.R w (a :: l) (b :: l') := List.Forall₂.cons h hl

theorem rel_append {l₁ l₂ : List α} {l₁' l₂' : List β} (h₁ : Rel.R w l₁ l₁') (h₂ : Rel.R w l₂ l₂') :
    Rel.R w (l₁ ++ l₂) (l₁' ++ l₂') := List.rel_append h₁ h₂

theorem rel_take (n : Nat) {l : List α} {l' : List β} (h : Rel.R w l l') : Rel.R w (l.take n) (l'.take n) :=
  List.forall₂_take n h

theorem rel_drop (n : Nat) {l : List α} {l' : List β} (h : Rel.R w l l') : Rel.R w (l.drop n) (l'.drop n) :=
  List.forall₂_drop n h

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

end Pi1.Graph

end
