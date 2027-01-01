-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from `Pi1/Graph/Tactic.lean` and
-- `Pi1/Graph/GTables.lean` of `formal/Proofs/pi1` at `9c933c59a`.
module

public import Middle.Proof.RecordReads

/-!
# Simulating generic code

The verifier's code is generic over `Channel S M`; on the recorder and on `E` it is the same code. Its simulation
composes:

* the loops and maps: `List.foldlM`, `List.mapM`, `forIn` over a list, on related lists;
* `rel_up hw`: moves every relation hypothesis at `w` to `w'` (`hw : w.Le w'`), so that the hypotheses in scope are
  at the current valuation;
* `sim`: steps through the code, `bind` by `bind`, each step by a simulation lemma of `sim_lemmas` (the operations,
  then the generic functions), the related values by `rel`.
-/

open LeanPCS

@[expose] public section

namespace Middle.Proof.Record

open Spec Spec.Pi1 Spec.Field Spec.Record Spec.Middle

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

/-- `ForInStep.yield` of related values is related. -/
theorem rel_yield {w : Val} {σ σ' : Type} [Rel σ σ'] {a : σ} {b : σ'} (h : Rel.R w a b) :
    Rel.R w (ForInStep.yield a) (ForInStep.yield b) := h

/-- `some` of related values is related. -/
theorem rel_some {w : Val} {σ σ' : Type} [Rel σ σ'] {a : σ} {b : σ'} (h : Rel.R w a b) :
    Rel.R w (some a) (some b) := h

/-- Two `some`s are related exactly when their contents are. -/
theorem rel_some_iff {w : Val} {α β : Type} [Rel α β] {a : α} {b : β} :
    Rel.R w (some a) (some b) ↔ Rel.R w a b := Iff.rfl

/-- **Data**: a relation that is equality. -/
class Rel.Data (α : Type) [Rel α α] : Prop where
  eq : ∀ {w : Val} {a b : α}, Rel.R w a b → a = b
  refl : ∀ (w : Val) (a : α), Rel.R w a a

instance {α : Type} : @Rel.Data α Rel.refl' := @Rel.Data.mk α Rel.refl' (fun h ↦ h) (fun _ _ ↦ rfl)
instance : Rel.Data Nat := ⟨fun h ↦ h, fun _ _ ↦ rfl⟩
instance : Rel.Data E := ⟨fun h ↦ h, fun _ _ ↦ rfl⟩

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

instance {α : Type} [Rel α α] [Rel.Data α] : Rel.Data (Option α) where
  eq {w a b} h := by
    cases a <;> cases b
    · rfl
    · exact (h : False).elim
    · exact (h : False).elim
    · exact congrArg some (Rel.Data.eq (w := w) h)
  refl w o := by
    cases o
    · exact trivial
    · exact Rel.Data.refl (α := α) w _

theorem Rel.default {w : Val} : Rel.R w (default : Nat) (default : E) :=
  ⟨w.pos, w.zero⟩

/-! ## Moving hypotheses to a larger valuation -/

open Lean Elab Tactic Meta in
/-- **`rel_up hw`**, `hw : w.Le w'`: every hypothesis `Rel.R w a b` becomes `Rel.R w' a b` (the relation
hypotheses keep their order, so a name refers to the latest). -/
elab "rel_up " hw:term : tactic => withMainContext do
  let hwE ← elabTerm hw none
  let hwTy ← instantiateMVars (← inferType hwE)
  unless hwTy.isAppOfArity ``Val.Le 2 do
    throwError "rel_up: {hwTy} is not a `Val.Le`"
  let w := hwTy.appFn!.appArg!
  let mut hyps : Array Hypothesis := #[]
  let mut old : Array FVarId := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``Rel.R 6 then
      if ← isDefEq (ty.getArg! 3) w then
        let newE ← mkAppM ``Rel.mono #[hwE, ldecl.toExpr]
        hyps := hyps.push { userName := ldecl.userName, type := ← inferType newE, value := newE }
        old := old.push ldecl.fvarId
      else if !hyps.isEmpty then
        hyps := hyps.push { userName := ldecl.userName, type := ty, value := ldecl.toExpr }
        old := old.push ldecl.fvarId
  let (_, g) ← (← getMainGoal).assertHypotheses hyps
  replaceMainGoal [← g.tryClearMany old]

open Lean Elab Tactic Meta in
/-- **`rel_split`**: every related pair of local pairs `Rel.R w p q` is split into its components (and the code's
`match` on them reduced). A bus is taken apart on both sides, its data fields made one. Split
a builder only when the goal applies a builder operation to it. -/
elab "rel_split" : tactic => do
  let structs : List (Name × Nat) := [(`LeanPCS.Spec.Middle.Claim, 3), (`LeanPCS.Spec.Middle.Aff, 2),
      (`LeanPCS.Spec.Middle.Draws, 5),
    (`LeanPCS.Spec.Middle.Generic.Terminal, 2), (`LeanPCS.Spec.Middle.Generic.Steps, 4)]
  let mut progress := true
  let mut any := false
  let mut tried : List Name := []
  while progress do
    progress := false
    if (← getGoals).isEmpty then break
    -- Candidates: (kind, hypothesis, p, q) with kind 0 data, 1 pair, 2 structure (its arity), 3 builder or bus.
    let cands ← withMainContext do
      let mut out : Array (Nat × Name × Name × Name × Nat) := #[]
      let tgt ← instantiateMVars (← getMainTarget)
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        unless ty.isAppOfArity ``Rel.R 6 do continue
        let p := ty.getArg! 4
        let q := ty.getArg! 5
        let pTy ← whnfR (← inferType p)
        if let some n := pTy.getAppFn.constName? then
          -- Passing a builder through a fold needs just its relation. Splitting all eight fields
          -- makes every later bind transport the relations for each field separately.
          if n == ``Spec.Middle.Builder &&
              (tgt.find? fun e ↦ e.isApp && e.appArg! == p &&
                e.getAppFn.constName?.any (fun f ↦ f.getPrefix == n)).isNone then
            continue
          if let some (_, k) := structs.find? (·.1 == n) then
            out := out.push (2, ldecl.userName, .anonymous, .anonymous, k)
            continue
          if (n == ``Spec.Middle.Builder || n == ``Spec.Middle.Bus) && p.isFVar && q.isFVar then
            out := out.push (3, ldecl.userName, ← p.fvarId!.getUserName, ← q.fvarId!.getUserName,
              if n == ``Spec.Middle.Builder then 8 else 3)
            continue
        unless p.isFVar && q.isFVar && p != q do continue
        let pn ← p.fvarId!.getUserName
        let qn ← q.fvarId!.getUserName
        if (← inferType p) == (← inferType q) then
          out := out.push (0, ldecl.userName, pn, qn, 0)
          continue
        unless pTy.isAppOf ``Prod do continue
        unless (← whnfR (← inferType q)).isAppOf ``Prod do continue
        out := out.push (1, ldecl.userName, pn, qn, 0)
      return out
    for (kind, hn, pn, qn, k) in cands do
      if tried.contains hn then continue
      let h := mkIdent hn
      let ok ← try
          match kind with
          | 0 => evalTactic (← `(tactic| cases Rel.Data.eq $h))
          | 1 =>
            evalTactic (← `(tactic| obtain ⟨_, _⟩ := $(mkIdent pn)))
            evalTactic (← `(tactic| obtain ⟨_, _⟩ := $(mkIdent qn)))
            evalTactic (← `(tactic| obtain ⟨_, _⟩ := $h))
            evalTactic (← `(tactic| try dsimp only at *))
          | 3 =>
            let e := mkIdent `rfl
            if k == 8 then
              evalTactic (← `(tactic| obtain ⟨_, _, _, _, _, _, _, _⟩ := $(mkIdent pn)))
              evalTactic (← `(tactic| obtain ⟨_, _, _, _, _, _, _, _⟩ := $(mkIdent qn)))
              evalTactic (← `(tactic| obtain ⟨$e, _, _, $e, $e, _, _, $e⟩ := $h))
            else
              evalTactic (← `(tactic| obtain ⟨_, _, _⟩ := $(mkIdent pn)))
              evalTactic (← `(tactic| obtain ⟨_, _, _⟩ := $(mkIdent qn)))
              evalTactic (← `(tactic| obtain ⟨_, $e, _⟩ := $h))
            evalTactic (← `(tactic| try dsimp only at *))
          | _ => match k with
            | 2 => evalTactic (← `(tactic| obtain ⟨_, _⟩ := $h))
            | 3 => evalTactic (← `(tactic| obtain ⟨_, _, _⟩ := $h))
            | 4 => evalTactic (← `(tactic| obtain ⟨_, _, _, _⟩ := $h))
            | _ => evalTactic (← `(tactic| obtain ⟨_, _, _, _, _⟩ := $h))
          pure true
        catch _ => pure false
      if ok then
        progress := true
        any := true
        break
      else tried := hn :: tried
  if any && !(← getGoals).isEmpty then evalTactic (← `(tactic| try dsimp only))

/-! ## Loops -/

theorem SimAt.foldlM {w : Val} {ι ι' σ σ' : Type} [Rel ι ι'] [Rel σ σ'] {f : σ → ι → RecordM σ}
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

theorem SimAt.mapM {w : Val} {ι ι' α β : Type} [Rel ι ι'] [Rel α β] {f : ι → RecordM α} {g : ι' → ChannelM Id β}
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

theorem SimAt.forIn {w : Val} {ι ι' σ σ' : Type} [Rel ι ι'] [Rel σ σ'] {f : ι → σ → RecordM (ForInStep σ)}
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

theorem SimAt.ite {w : Val} {α β : Type} [Rel α β] (c : Prop) [Decidable c] {x₁ x₂ : RecordM α}
    {y₁ y₂ : ChannelM Id β} (h₁ : c → SimAt env w x₁ y₁) (h₂ : ¬c → SimAt env w x₂ y₂) :
    SimAt env w (if c then x₁ else x₂) (if c then y₁ else y₂) := by
  by_cases h : c
  · rw [ite_pos h, ite_pos h]; exact h₁ h
  · rw [ite_neg h, ite_neg h]; exact h₂ h

theorem SimAt.ite' {w : Val} {α β : Type} [Rel α β] {c c' : Prop} [Decidable c] [Decidable c'] (hc : c = c')
    {x₁ x₂ : RecordM α} {y₁ y₂ : ChannelM Id β} (h₁ : c → SimAt env w x₁ y₁) (h₂ : ¬c → SimAt env w x₂ y₂) :
    SimAt env w (if c then x₁ else x₂) (if c' then y₁ else y₂) := by
  subst hc
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact h₁ h
  · simp only [h, ↓reduceIte]; exact h₂ h

/-- **A join point after a conditional** (the do-notation's `__do_jp`, inlined by `dsimp only`): both branches
continue with the same code. -/
theorem SimAt.jp_ite {w : Val} {α β γ δ : Type} [Rel α β] [Rel γ δ] (c : Prop) [Decidable c] {x₁ x₂ : RecordM α}
    {y₁ y₂ : ChannelM Id β} {k : α → RecordM γ} {k' : β → ChannelM Id δ}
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

/-- A list of data is related to itself. -/
theorem rel_data_list {γ : Type} [Rel γ γ] [Rel.Data γ] (l : List γ) : Rel.R w l l :=
  rel_refl_list (Rel.Data.refl w) l

/-- The empty lists are related. -/
theorem rel_nil : Rel.R w ([] : List α) ([] : List β) := List.Forall₂.nil

/-- Consing related heads onto related lists gives related lists. -/
theorem rel_cons {a : α} {b : β} {l : List α} {l' : List β} (h : Rel.R w a b) (hl : Rel.R w l l') :
    Rel.R w (a :: l) (b :: l') := List.Forall₂.cons h hl

/-- Appends of related lists are related. -/
theorem rel_append {l₁ l₂ : List α} {l₁' l₂' : List β} (h₁ : Rel.R w l₁ l₁') (h₂ : Rel.R w l₂ l₂') :
    Rel.R w (l₁ ++ l₂) (l₁' ++ l₂') := List.rel_append h₁ h₂

/-- `take` keeps lists related. -/
theorem rel_take {n n' : Nat} (hn : n = n') {l : List α} {l' : List β} (h : Rel.R w l l') :
    Rel.R w (l.take n) (l'.take n') :=
  hn ▸ List.forall₂_take n h

/-- `drop` keeps lists related. -/
theorem rel_drop {n n' : Nat} (hn : n = n') {l : List α} {l' : List β} (h : Rel.R w l l') :
    Rel.R w (l.drop n) (l'.drop n') :=
  hn ▸ List.forall₂_drop n h

/-- Appends of related arrays are related. -/
theorem rel_arr_append {l₁ l₂ : Array α} {l₁' l₂' : Array β} (h₁ : Rel.R w l₁ l₁') (h₂ : Rel.R w l₂ l₂') :
    Rel.R w (l₁ ++ l₂) (l₁' ++ l₂') := by
  show List.Forall₂ _ (l₁ ++ l₂).toList (l₁' ++ l₂').toList
  rw [Array.toList_append, Array.toList_append]
  exact List.rel_append h₁ h₂

/-- Zips of related lists are related. -/
theorem rel_zip {γ δ : Type} [Rel γ δ] {l : List α} {l' : List β} {m : List γ} {m' : List δ}
    (h : Rel.R w l l') (hm : Rel.R w m m') : Rel.R w (l.zip m) (l'.zip m') := by
  induction h generalizing m m' with
  | nil => exact List.Forall₂.nil
  | cons hx _ ih =>
    cases hm with
    | nil => exact List.Forall₂.nil
    | cons hy hm => exact List.Forall₂.cons ⟨hx, hy⟩ (ih hm)

/-- `zipIdx` keeps lists related. -/
theorem rel_zipIdx {l : List α} {l' : List β} (h : Rel.R w l l') (n : Nat) :
    Rel.R w (l.zipIdx n) (l'.zipIdx n) := by
  induction h generalizing n with
  | nil => exact List.Forall₂.nil
  | cons hx _ ih => exact List.Forall₂.cons ⟨hx, rfl⟩ (ih (n + 1))

/-- Mapping related lists by functions that preserve the relation gives related lists. -/
theorem rel_map {γ δ : Type} [Rel γ δ] {l : List α} {l' : List β} (h : Rel.R w l l') {f : α → γ} {g : β → δ}
    (hf : ∀ a b, Rel.R w a b → Rel.R w (f a) (g b)) : Rel.R w (l.map f) (l'.map g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hx _ ih => exact List.Forall₂.cons (hf _ _ hx) ih

/-- `flatMap` of related lists by functions that preserve the relation gives related lists. -/
theorem rel_flatMap {γ δ : Type} [Rel γ δ] {l : List α} {l' : List β} (h : Rel.R w l l') {f : α → List γ}
    {g : β → List δ} (hf : ∀ a b, Rel.R w a b → Rel.R w (f a) (g b)) : Rel.R w (l.flatMap f) (l'.flatMap g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hx _ ih => exact List.rel_append (hf _ _ hx) ih

/-- `concat` of related values keeps lists related. -/
theorem rel_concat {l : List α} {l' : List β} (h : Rel.R w l l') {a : α} {b : β} (ha : Rel.R w a b) :
    Rel.R w (l.concat a) (l'.concat b) := by
  rw [List.concat_eq_append, List.concat_eq_append]
  exact List.rel_append h (List.Forall₂.cons ha List.Forall₂.nil)

/-- `reverse` keeps lists related. -/
theorem rel_reverse {l : List α} {l' : List β} (h : Rel.R w l l') : Rel.R w l.reverse l'.reverse :=
  List.forall₂_reverse_iff.mpr h

/-- `getElem!` on related lists with related defaults gives related values. -/
theorem rel_getElem! [Inhabited α] [Inhabited β] (hd : Rel.R w (default : α) (default : β)) :
    ∀ {l : List α} {l' : List β}, Rel.R w l l' → ∀ i : Nat, Rel.R w l[i]! l'[i]!
  | [], [], _, _ => hd
  | _ :: _, _ :: _, h, 0 => by cases h with | cons h _ => exact h
  | _ :: _, _ :: _, h, i + 1 => by cases h with | cons _ h => exact rel_getElem! hd h i

/-- `getElem!` on related lists at equal indices. -/
theorem rel_getElem!' [Inhabited α] [Inhabited β] (hd : Rel.R w (default : α) (default : β)) {l : List α}
    {l' : List β} (h : Rel.R w l l') {i i' : Nat} (hi : i = i') : Rel.R w l[i]! l'[i']! :=
  hi ▸ rel_getElem! hd h i

/-- `toArray` keeps lists related. -/
theorem rel_toArray {l : List α} {l' : List β} (h : Rel.R w l l') : Rel.R w l.toArray l'.toArray := h

/-- `toList` keeps arrays related. -/
theorem rel_toList {l : Array α} {l' : Array β} (h : Rel.R w l l') : Rel.R w l.toList l'.toList := h

/-- Pushing related values on related arrays keeps them related. -/
theorem rel_push {l : Array α} {l' : Array β} {a : α} {b : β} (h : Rel.R w l l') (ha : Rel.R w a b) :
    Rel.R w (l.push a) (l'.push b) := by
  show List.Forall₂ _ (l.push a).toList (l'.push b).toList
  rw [Array.toList_push, Array.toList_push]
  exact List.rel_append h (List.Forall₂.cons ha List.Forall₂.nil)

/-- `getElem!` on related arrays with related defaults gives related values. -/
theorem rel_arr_getElem! [Inhabited α] [Inhabited β] (hd : Rel.R w (default : α) (default : β)) {l : Array α}
    {l' : Array β} (h : Rel.R w l l') (i : Nat) : Rel.R w l[i]! l'[i]! := by
  have := rel_getElem! hd (rel_toList h) i
  simpa only [Array.getElem!_toList] using this

/-- `getElem!` on related arrays at equal indices. -/
theorem rel_arr_getElem!' [Inhabited α] [Inhabited β] (hd : Rel.R w (default : α) (default : β)) {l : Array α}
    {l' : Array β} (h : Rel.R w l l') {i i' : Nat} (hi : i = i') : Rel.R w l[i]! l'[i']! :=
  hi ▸ rel_arr_getElem! hd h i

/-- `set` of related values keeps lists related. -/
theorem rel_set {l : List α} {l' : List β} (h : Rel.R w l l') (i : Nat) {a : α} {b : β} (ha : Rel.R w a b) :
    Rel.R w (l.set i a) (l'.set i b) := by
  induction h generalizing i with
  | nil => exact List.Forall₂.nil
  | cons hx _ ih =>
    cases i with
    | zero => exact List.Forall₂.cons ha (by assumption)
    | succ i => exact List.Forall₂.cons hx (ih i)

/-- `set!` of related values keeps arrays related. -/
theorem rel_set! {l : Array α} {l' : Array β} (h : Rel.R w l l') (i : Nat) {a : α} {b : β} (ha : Rel.R w a b) :
    Rel.R w (l.set! i a) (l'.set! i b) := by
  show List.Forall₂ _ (l.set! i a).toList (l'.set! i b).toList
  rw [Array.set!_eq_setIfInBounds, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds,
    Array.toList_setIfInBounds]
  exact rel_set h i ha

/-- Replicates of related values are related lists. -/
theorem rel_replicate {n n' : Nat} (hn : n = n') {a : α} {b : β} (h : Rel.R w a b) :
    Rel.R w (List.replicate n a) (List.replicate n' b) := by
  subst hn
  induction n with
  | zero => exact List.Forall₂.nil
  | succ n ih => exact List.Forall₂.cons h ih

/-- Replicates of related values are related arrays. -/
theorem rel_arr_replicate {n n' : Nat} (hn : n = n') {a : α} {b : β} (h : Rel.R w a b) :
    Rel.R w (Array.replicate n a) (Array.replicate n' b) := by
  show List.Forall₂ _ (Array.replicate n a).toList (Array.replicate n' b).toList
  rw [Array.toList_replicate, Array.toList_replicate]
  exact rel_replicate hn h

/-- Ranges of equal lengths are related. -/
theorem rel_range {n n' : Nat} (hn : n = n') : Rel.R w (List.range n) (List.range n') := by
  subst hn; exact rel_data_list _

/-- Related lists have the same length. -/
theorem rel_length' {l : List α} {l' : List β} (h : Rel.R w l l') : l.length = l'.length :=
  List.Forall₂.length_eq h

/-- Related arrays have the same size. -/
theorem rel_arr_size {l : Array α} {l' : Array β} (h : Rel.R w l l') : l.size = l'.size := by
  rw [← Array.length_toList, ← Array.length_toList]; exact List.Forall₂.length_eq h

/-- `getD` on related lists with related defaults gives related values. -/
theorem rel_getD {l : List α} {l' : List β} (h : Rel.R w l l') (i : Nat) {d : α} {d' : β} (hd : Rel.R w d d') :
    Rel.R w (l.getD i d) (l'.getD i d') := by
  induction h generalizing i with
  | nil => exact hd
  | cons hx _ ih => cases i with
    | zero => exact hx
    | succ i => exact ih i

theorem rel_lookup {κ : Type} [BEq κ] (k : κ) : ∀ {l : List (κ × α)} {l' : List (κ × β)},
    List.Forall₂ (fun a b ↦ a.1 = b.1 ∧ Rel.R w a.2 b.2) l l' → Rel.R w (l.lookup k) (l'.lookup k)
  | [], [], _ => trivial
  | (ka, va) :: _, (kb, vb) :: _, .cons hx hl => by
    obtain ⟨h1, h2⟩ := hx
    simp only at h1 h2
    subst h1
    rw [List.lookup_cons, List.lookup_cons]
    cases k == ka
    · exact rel_lookup k hl
    · exact h2

/-- Looking a data key up in related association lists gives related results. -/
theorem rel_lookup' {κ : Type} [BEq κ] [Rel κ κ] [Rel.Data κ] {l : List (κ × α)} {l' : List (κ × β)}
    (h : Rel.R w l l') (k : κ) : Rel.R w (l.lookup k) (l'.lookup k) :=
  rel_lookup k (h.imp fun _ _ hab ↦ ⟨Rel.Data.eq hab.1, hab.2⟩)

/-- Looking a data key up in related maps in the order of their keys gives related results. -/
theorem rel_lookupOrdered {κ : Type} [Ord κ] [Rel κ κ] [Rel.Data κ] {l : List (κ × α)} {l' : List (κ × β)}
    (h : Rel.R w l l') (k : κ) : Rel.R w (lookupOrdered l k) (lookupOrdered l' k) := by
  unfold lookupOrdered
  induction h with
  | nil => exact trivial
  | cons hx _ ih =>
    rw [List.find?_cons, List.find?_cons, Rel.Data.eq hx.1]
    split
    · exact hx.2
    · exact ih

/-- Inserting related entries of a data key in related maps in the order of their keys keeps them related. -/
theorem rel_insertOrdered {κ : Type} [Ord κ] [Rel κ κ] [Rel.Data κ] {e : κ × α} {e' : κ × β} (he : Rel.R w e e')
    {l : List (κ × α)} {l' : List (κ × β)} (h : Rel.R w l l') :
    Rel.R w (insertOrdered e l) (insertOrdered e' l') := by
  have hk : e.1 = e'.1 := Rel.Data.eq he.1
  induction h with
  | nil => exact List.Forall₂.cons he List.Forall₂.nil
  | cons hx hl ih =>
    simp only [insertOrdered, hk, Rel.Data.eq hx.1]
    split
    · exact List.Forall₂.cons he (List.Forall₂.cons hx hl)
    · exact List.Forall₂.cons he hl
    · exact List.Forall₂.cons hx ih

/-- `getD` on related options with related defaults gives related values. -/
theorem rel_opt_getD {o : Option α} {o' : Option β} (h : Rel.R w o o') {d : α} {d' : β} (hd : Rel.R w d d') :
    Rel.R w (o.getD d) (o'.getD d') := by
  cases o <;> cases o' <;> first | exact (h : False).elim | exact hd | exact h

end Lists

/-! ## Arrays -/

theorem SimAt.foldlM_arr {w : Val} {ι ι' σ σ' : Type} [Rel ι ι'] [Rel σ σ'] {f : σ → ι → RecordM σ}
    {g : σ' → ι' → ChannelM Id σ'}
    (hf : ∀ w' a b x x', w.Le w' → Rel.R w' a b → Rel.R w' x x' → SimAt env w' (f a x) (g b x'))
    {xs : Array ι} {xs' : Array ι'} {a : σ} {b : σ'} (hxs : Rel.R w xs xs') (hab : Rel.R w a b) :
    SimAt env w (xs.foldlM f a) (xs'.foldlM g b) := by
  rw [← Array.foldlM_toList, ← Array.foldlM_toList]
  exact SimAt.foldlM hf hxs hab

theorem SimAt.forIn_arr {w : Val} {ι ι' σ σ' : Type} [Rel ι ι'] [Rel σ σ'] {f : ι → σ → RecordM (ForInStep σ)}
    {g : ι' → σ' → ChannelM Id (ForInStep σ')}
    (hf : ∀ w' x x' a b, w.Le w' → Rel.R w' x x' → Rel.R w' a b → SimAt env w' (f x a) (g x' b))
    {xs : Array ι} {xs' : Array ι'} {a : σ} {b : σ'} (hxs : Rel.R w xs xs') (hab : Rel.R w a b) :
    SimAt env w (ForIn.forIn xs a f) (ForIn.forIn xs' b g) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  exact SimAt.forIn hf hxs hab

theorem SimAt.mapM_arr {w : Val} {ι ι' α β : Type} [Rel ι ι'] [Rel α β] {f : ι → RecordM α}
    {g : ι' → ChannelM Id β} (hf : ∀ w' x x', w.Le w' → Rel.R w' x x' → SimAt env w' (f x) (g x'))
    {xs : Array ι} {xs' : Array ι'} (hxs : Rel.R w xs xs') : SimAt env w (xs.mapM f) (xs'.mapM g) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]
  exact SimAt.bind (SimAt.mapM hf hxs) fun _ _ _ _ h ↦ SimAt.pure h

/-! ## Tactics -/

/-- **`rel`**: a related pair of values from the hypotheses, structurally; fails unless it closes the goal. -/
theorem rel_fst {w : Val} {α β γ δ : Type} [Rel α β] [Rel γ δ] {p : α × γ} {q : β × δ} (h : Rel.R w p q) :
    Rel.R w p.1 q.1 := h.1

/-- Second components of related pairs are related. -/
theorem rel_snd {w : Val} {α β γ δ : Type} [Rel α β] [Rel γ δ] {p : α × γ} {q : β × δ} (h : Rel.R w p q) :
    Rel.R w p.2 q.2 := h.2

/-- Branches related under their conditions give related `if`s. -/
theorem rel_ite {w : Val} {α β : Type} [Rel α β] (c : Prop) [Decidable c] {a b : α} {a' b' : β}
    (h₁ : c → Rel.R w a a') (h₂ : ¬c → Rel.R w b b') : Rel.R w (if c then a else b) (if c then a' else b') := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact h₁ h
  · simp only [h, ↓reduceIte]; exact h₂ h

/-- The two `none`s are related. -/
theorem rel_none {w : Val} {σ σ' : Type} [Rel σ σ'] : Rel.R w (none : Option σ) (none : Option σ') := trivial

/-- Equal data are related. -/
theorem Rel.Data.of_eq {w : Val} {α : Type} [Rel α α] [Rel.Data α] {a b : α} (h : a = b) : Rel.R w a b :=
  h ▸ Rel.Data.refl w a

/-- **`spred`**: two predicates (or functions) agree on related values. -/
syntax "spred" : tactic
macro_rules | `(tactic| spred) => `(tactic| (intro _ _ _; rel_split; try rfl))

open Lean Meta in
/-- A projection of a structure that is not a class, applied to its constructor: the field (recursively). With
`delta`, the structure is unfolded to its constructor. -/
meta partial def reduceProj (delta : Bool) (e : Expr) : MetaM Expr := do
  let e := (← whnfCore e).consumeMData
  let some f := e.getAppFn.constName? | return e
  let some info ← getProjectionFnInfo? f | return e
  if info.fromClass then return e
  let args := e.getAppArgs
  unless args.size == info.numParams + 1 do return e
  let s ← reduceProj delta args[info.numParams]!
  let s ← if delta then whnf s else pure s
  unless s.isAppOf info.ctorName do return e
  let fields := s.getAppArgs.extract info.numParams s.getAppArgs.size
  match fields[info.i]? with
  | some x => reduceProj delta x
  | none => return e

open Lean Elab Tactic Meta in
/-- **`rel`**: a related pair of values `Rel.R w a b`, by the shape of `a`: the structural lemma of its head
(appends, conses, pushes, sets, `getElem!`, takes, drops, maps, replicas, pairs, options, loop steps), else a
hypothesis. Fails unless it closes the goal. -/
meta partial def relGoal (g : MVarId) : TacticM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let ty := ty.consumeMData
  -- A hypothesis first (reducible unification, the values' heads equal).
  if ty.isAppOfArity ``Rel.R 6 then
    let ga := (ty.getArg! 4).consumeMData
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let lt ← instantiateMVars ldecl.type
      unless lt.isAppOfArity ``Rel.R 6 do continue
      let ha := (lt.getArg! 4).consumeMData
      unless ha.getAppFn == ga.getAppFn && ha.getAppNumArgs == ga.getAppNumArgs do continue
      if ← withReducible (isDefEq lt ty) then
        g.assign ldecl.toExpr
        return
  if ty.isAppOfArity ``And 2 then
    let gs ← Elab.Tactic.run g (evalTactic (← `(tactic| refine ⟨?_, ?_⟩)))
    for g' in gs do relGoal g'
    return
  unless ty.isAppOfArity ``Rel.R 6 do
    -- An equality of data, or `True`.
    let s ← saveState
    let closed ← try
        let gs ← Elab.Tactic.run g (evalTactic (← `(tactic| first | exact rfl | exact trivial | assumption)))
        pure gs.isEmpty
      catch _ => s.restore; pure false
    if closed then return
    let some (_, l, r) := ty.eq? | throwError "rel: cannot close {ty}"
    let l ← reduceProj true l
    let r ← reduceProj true r
    let g ← g.replaceTargetDefEq (← mkEq l r)
    -- The sizes of related arrays and lists, else equal parts.
    let sizeLemma : Option Name :=
      if l.getAppNumArgs != 2 || r.getAppNumArgs != 2 || l.getArg! 0 == r.getArg! 0 then none
      else if l.isAppOf ``Array.size && r.isAppOf ``Array.size then some ``rel_arr_size
      else if l.isAppOf ``List.length && r.isAppOf ``List.length then some ``rel_length'
      else none
    let gs ← match sizeLemma with
      | some n => g.apply (← mkConstWithFreshMVarLevels n) (cfg := { allowSynthFailures := true })
      | none => g.congrN 1
    if gs.any (· == g) then throwError "rel: cannot close {ty}"
    for g' in gs do
      unless ← g'.isAssigned do relGoal g'
    return
  let a ← reduceProj false (ty.getArg! 4)
  let b ← reduceProj false (ty.getArg! 5)
  -- Projections of built structures give the goal on their fields.
  if a != ty.getArg! 4 || b != ty.getArg! 5 then
    relGoal (← g.replaceTargetDefEq (mkAppN ty.getAppFn ((ty.getAppArgs.set! 4 a).set! 5 b)))
    return
  -- Defaults: a scalar's, data's, a pair's componentwise.
  if a.isAppOf ``Inhabited.default then
    let s ← saveState
    let ok ← try
        let gs ← Elab.Tactic.run g (evalTactic
          (← `(tactic| first | exact Rel.default | exact rfl | exact trivial | exact List.Forall₂.nil)))
        pure gs.isEmpty
      catch _ => s.restore; pure false
    if ok then return
    -- A structure's default relates by its fields' defaults.
    let a' ← whnf a
    let b' ← whnf b
    if a'.isAppOf ``Inhabited.default then throwError "rel: cannot relate {a}"
    relGoal (← g.replaceTargetDefEq (mkAppN ty.getAppFn ((ty.getAppArgs.set! 4 a').set! 5 b')))
    return
  -- A component of a pair that is not built here: the pair's relation.
  if (a.isAppOfArity ``Prod.fst 3 && b.isAppOfArity ``Prod.fst 3) ||
      (a.isAppOfArity ``Prod.snd 3 && b.isAppOfArity ``Prod.snd 3) then
    let l := if a.isAppOfArity ``Prod.fst 3 then ``rel_fst else ``rel_snd
    let gs ← Elab.Tactic.run g do
      let e ← mkConstWithFreshMVarLevels l
      let gs ← (← getMainGoal).apply e
      replaceMainGoal gs
    for g' in gs do
      if (← g'.isAssigned) then continue
      relGoal g'
    return
  let fn := a.getAppFn.constName?.getD .anonymous
  let lem : Option Name := match fn with
    | ``HAppend.hAppend => if (ty.getArg! 0).isAppOf ``Array then some ``rel_arr_append else some ``rel_append
    | ``List.cons => some ``rel_cons
    | ``List.nil => some ``rel_nil
    | ``Array.push => some ``rel_push
    | ``Array.set! => some ``rel_set!
    | ``List.set => some ``rel_set
    | ``GetElem?.getElem! => if (a.getArg! 0).isAppOf ``Array then some ``rel_arr_getElem!' else some ``rel_getElem!'
    | ``List.take => some ``rel_take
    | ``List.drop => some ``rel_drop
    | ``List.reverse => some ``rel_reverse
    | ``List.concat => some ``rel_concat
    | ``Array.toList => some ``rel_toList
    | ``List.toArray => some ``rel_toArray
    | ``List.replicate => some ``rel_replicate
    | ``Array.replicate => some ``rel_arr_replicate
    | ``List.range => some ``rel_range
    | ``List.zip => some ``rel_zip
    | ``List.zipIdx => some ``rel_zipIdx
    | ``List.flatMap => some ``rel_flatMap
    | ``Option.some => some ``rel_some
    | ``Option.none => some ``rel_none
    | ``ForInStep.yield => some ``rel_yield
    | ``List.lookup => some ``rel_lookup'
    | ``List.getD => some ``rel_getD
    | ``Option.getD => some ``rel_opt_getD
    | ``Spec.Middle.lookupOrdered => some ``rel_lookupOrdered
    | ``Spec.Middle.insertOrdered => some ``rel_insertOrdered
    | ``Spec.Middle.Point.eq => some `Middle.Proof.Record.rel_pointEq
    | ``Spec.Middle.Point.sum => some `Middle.Proof.Record.rel_pointSum
    | ``Spec.Middle.Aff.ofConstant => some `Middle.Proof.Record.rel_ofConstant
    | _ => none
  match lem with
  | some l =>
    let gs ← Elab.Tactic.run g do
      let e ← mkConstWithFreshMVarLevels l
      let gs ← (← getMainGoal).apply e (cfg := { allowSynthFailures := true })
      replaceMainGoal gs
    for g' in gs do
      let t ← instantiateMVars (← g'.getType)
      if t.isAppOfArity ``Val.Le 2 then continue
      if t.isForall && !(← g'.isAssigned) then
        let gs' ← Elab.Tactic.run g' (evalTactic (← `(tactic| spred)))
        for g'' in gs' do relGoal g''
        continue
      if (← g'.isAssigned) then continue
      relGoal g'
  | none =>
    if fn == ``Prod.mk then
      let gs ← Elab.Tactic.run g (evalTactic (← `(tactic| refine ⟨?_, ?_⟩)))
      for g' in gs do relGoal g'
      return
    -- A conditional value: each branch.
    if fn == ``ite then
      let gs ← Elab.Tactic.run g (evalTactic (← `(tactic| refine rel_ite _ (fun _ ↦ ?_) (fun _ ↦ ?_))))
      for g' in gs do relGoal g'
      return
    -- A list map: of `some`, or by related values.
    if fn == ``List.map then
      let gs ← Elab.Tactic.run g (evalTactic (← `(tactic| refine rel_map ?_ ?_)))
      for g' in gs do
        if (← g'.isAssigned) then continue
        let t ← instantiateMVars (← g'.getType)
        if t.isForall then
          let gs' ← Elab.Tactic.run g' (evalTactic (← `(tactic| (intro _ _ h; (try cases Rel.Data.eq h); rel_split))))
          for g'' in gs' do relGoal g''
        else relGoal g'
      return
    -- Data, or a hypothesis up to unfolding.
    let done ← try
        let gs ← Elab.Tactic.run g (evalTactic (← `(tactic| first | exact rfl | (with_reducible assumption) |
          exact Rel.Data.refl _ _)))
        pure gs.isEmpty
      catch _ => pure false
    if done then return
    -- Projections of structures that a definition builds give the goal on their fields.
    let a' ← reduceProj true a
    let b' ← reduceProj true b
    if a' != a || b' != b then
      relGoal (← g.replaceTargetDefEq (mkAppN ty.getAppFn ((ty.getAppArgs.set! 4 a').set! 5 b')))
      return
    -- Data whose two sides differ is equal in its parts.
    let s ← saveState
    let eqGoals ← try Elab.Tactic.run g (evalTactic (← `(tactic| refine Rel.Data.of_eq ?_)))
      catch _ => s.restore; pure [g]
    unless eqGoals.any (· == g) do
      for g' in eqGoals do relGoal g'
      return
    -- A structure related componentwise.
    let gs ← Elab.Tactic.run g (evalTactic (← `(tactic| refine ⟨?_, ?_⟩)))
    for g' in gs do relGoal g'

open Lean Elab Tactic Meta in
elab "srel" : tactic => do
  let g ← getMainGoal
  relGoal g
  replaceMainGoal []

/-- **`sstep e`**: the next step of the code is simulated by `e` (its relation hypotheses from the context); the
continuation's values are related at the new valuation, and the hypotheses moved there. -/
macro "sstep " e:term : tactic =>
  `(tactic| ((refine SimAt.bind $e (fun _ _ _ hw _ ↦ ?_)) <;> (first | (rel_up hw; rel_split) | srel)))

/-- **`sdone`**: the code returns related values. -/
macro "sdone" : tactic => `(tactic| (refine SimAt.pure ?_; srel))

theorem SimAt.of_bind_pure {w : Val} {α β : Type} [Rel α β] {x : RecordM α} {y : ChannelM Id β}
    (h : SimAt env w (x >>= Pure.pure) (y >>= Pure.pure)) : SimAt env w x y := by
  rwa [bind_pure, bind_pure] at h

/-- A map over data (an array of a range), each element by `sauto`. -/
syntax "smapA" : tactic
/-- A map over data (a list), each element by `sauto`. -/
syntax "smapL" : tactic
/-- A sum over data, each term by `sauto`. -/
syntax "ssum" : tactic
/-- **`sauto`**: `sop` while it applies. -/
syntax "sauto" : tactic
/-- A fold over data or related values, each step by `sauto`. -/
syntax "sfold" : tactic
/-- A `match` of the code, on related or equal discriminants. -/
syntax "smatch" : tactic

open Lean Elab Tactic Meta in
/-- The constant at the head of the recorder's next step, and whether more code follows it. -/
meta def nextHead (goal : Expr) : MetaM (Option (Name × Bool)) := do
  let goal := (← instantiateMVars goal).consumeMData
  unless goal.isAppOfArity ``SimAt 7 do return none
  let x := (goal.getArg! 5).consumeMData
  if x.isLet then return some (``letFun, false)
  if x.isAppOfArity ``Bind.bind 6 then
    return ((x.getArg! 4).consumeMData.getAppFn.constName?.map (·, true))
  return x.getAppFn.constName?.map (·, false)

open Lean Elab Tactic Meta in
/-- The simulation lemma of a step, its relation hypotheses `?_`. -/
meta def stepLemma : Name → Option (TacticM Term)
  | ``Spec.Pi1.Channel.add => some `($(mkIdent ``sim_add) ?_ ?_)
  | ``Spec.Pi1.Channel.mul => some `($(mkIdent ``sim_mul) ?_ ?_)
  | ``Spec.Pi1.Channel.const => some `($(mkIdent ``sim_const) _)
  | ``Spec.Pi1.Channel.requireZero => some `($(mkIdent ``sim_requireZero) ?_)
  | ``Spec.Pi1.Channel.nextScalar => some `($(mkIdent ``sim_nextScalar))
  | ``Spec.Pi1.Channel.sample => some `($(mkIdent ``sim_sample))
  | ``Spec.Pi1.Channel.sampleWide => some `($(mkIdent ``sim_sampleWide) _ (by decide))
  | ``Pure.pure => some `($(mkIdent ``SimAt.pure) ?_)
  | ``Spec.Pi1.zero => some `($(mkIdent `_root_.Middle.Proof.Record.sim_zero))
  | ``Spec.Pi1.one => some `($(mkIdent `_root_.Middle.Proof.Record.sim_one))
  | ``Spec.Pi1.square => some `($(mkIdent `_root_.Middle.Proof.Record.sim_square) ?_)
  | ``Spec.Pi1.squareN => some `($(mkIdent `_root_.Middle.Proof.Record.sim_squareN) _ ?_)
  | ``Spec.Pi1.pow => some `($(mkIdent `_root_.Middle.Proof.Record.sim_pow) ?_ _)
  | ``Spec.Pi1.sumList => some `($(mkIdent `_root_.Middle.Proof.Record.sim_sumList) ?_)
  | ``Spec.Pi1.powers => some `($(mkIdent `_root_.Middle.Proof.Record.sim_powers) ?_ _)
  | ``Spec.Pi1.eqKernel => some `($(mkIdent `_root_.Middle.Proof.Record.sim_eqKernel) ?_)
  | ``Spec.Pi1.dot => some `($(mkIdent `_root_.Middle.Proof.Record.sim_dot) ?_ ?_)
  | ``Spec.Pi1.polyEval => some `($(mkIdent `_root_.Middle.Proof.Record.sim_polyEval) ?_ ?_)
  | ``Spec.Pi1.nextScalars => some `($(mkIdent `_root_.Middle.Proof.Record.sim_nextScalars) _)
  | ``Spec.Middle.digits => some `($(mkIdent `_root_.Middle.Proof.Record.sim_digits) ?_ _)
  | ``Spec.Middle.extend => some `($(mkIdent `_root_.Middle.Proof.Record.sim_extend) ?_ ?_)
  | ``Spec.Middle.ratio => some `($(mkIdent `_root_.Middle.Proof.Record.sim_ratio) ?_ _ _)
  | ``Spec.Middle.coordinates => some `($(mkIdent `_root_.Middle.Proof.Record.sim_coordinates) ?_ _)
  | ``Spec.Middle.Generic.phi => some `($(mkIdent `_root_.Middle.Proof.Record.sim_phi) ?_ _)
  | ``Spec.Middle.Generic.psi => some `($(mkIdent `_root_.Middle.Proof.Record.sim_psi) ?_ _)
  | ``Spec.Middle.Generic.roundConstants => some `($(mkIdent `_root_.Middle.Proof.Record.sim_roundConstants) _ ?_ ?_)
  | ``Spec.Middle.Generic.factors => some `($(mkIdent `_root_.Middle.Proof.Record.sim_factors) ?_)
  | ``Spec.Middle.Generic.moment => some `($(mkIdent `_root_.Middle.Proof.Record.sim_moment) ?_ ?_)
  | ``Spec.Middle.Generic.rawMoments => some `($(mkIdent `_root_.Middle.Proof.Record.sim_rawMoments) ?_)
  | ``Spec.Middle.Generic.Steps.new => some `($(mkIdent `_root_.Middle.Proof.Record.sim_steps) ?_)
  | ``Spec.Middle.Generic.Steps.column => some `($(mkIdent `_root_.Middle.Proof.Record.sim_column) ?_ _)
  | ``Spec.Middle.Generic.terminal => some `($(mkIdent `_root_.Middle.Proof.Record.sim_terminal) _ ?_ ?_ ?_ ?_)
  | ``Spec.Middle.Generic.rawTerminal => some `($(mkIdent `_root_.Middle.Proof.Record.sim_rawTerminal) _ ?_ ?_ ?_ ?_)
  | ``Spec.Middle.Generic.cover => some `($(mkIdent `_root_.Middle.Proof.Record.sim_cover) ?_ ?_ ?_ ?_)
  | ``Spec.Middle.entryAdd => some `($(mkIdent `_root_.Middle.Proof.Record.sim_entryAddMul) ?_ _ ?_ ?_)
  | ``Spec.Middle.Point.at => some `($(mkIdent `_root_.Middle.Proof.Record.sim_pointAt) ?_ ?_)
  | ``Spec.Middle.Aff.add => some `($(mkIdent `_root_.Middle.Proof.Record.sim_affAdd) ?_ ?_ ?_)
  | ``Spec.Middle.Aff.scaled => some `($(mkIdent `_root_.Middle.Proof.Record.sim_affScaled) ?_ ?_)
  | ``Spec.Middle.Aff.at => some `($(mkIdent `_root_.Middle.Proof.Record.sim_affAt) ?_ ?_)
  | ``Spec.Middle.Builder.pulls => some `($(mkIdent `_root_.Middle.Proof.Record.sim_pulls) ?_ _ _)
  | ``Spec.Middle.Builder.point => some `($(mkIdent `_root_.Middle.Proof.Record.sim_point) ?_ _ _)
  | ``Spec.Middle.Builder.read => some `($(mkIdent `_root_.Middle.Proof.Record.sim_read) ?_ _ _)
  | ``Spec.Middle.Builder.limbs => some `($(mkIdent `_root_.Middle.Proof.Record.sim_limbs) ?_ _ _)
  | ``Spec.Middle.others => some `($(mkIdent `_root_.Middle.Proof.Record.sim_others) ?_)
  | ``Spec.Middle.selector => some `($(mkIdent `_root_.Middle.Proof.Record.sim_selector) ?_ _ _ ?_)
  | ``Spec.Middle.bus => some `($(mkIdent `_root_.Middle.Proof.Record.sim_bus) _ ?_ ?_)
  | ``Spec.Middle.Bus.combine => some `($(mkIdent `_root_.Middle.Proof.Record.sim_combine) ?_ ?_ ?_ ?_ _ ?_)
  | ``Spec.Middle.Bus.weights => some `($(mkIdent `_root_.Middle.Proof.Record.sim_weights) ?_ ?_ ?_)
  | ``Spec.Middle.round => some `($(mkIdent `_root_.Middle.Proof.Record.sim_round) ?_ _ ?_)
  | _ => none

open Lean Elab Tactic Meta in
/-- **`sop`**: the recorder's next step is an operation of the machine or a generic function with a simulation
lemma (`stepLemma`, chosen by the step's head constant), applied, its relations by `rel`, the continuation's
hypotheses moved to the new valuation; or a map or a sum over data, each element by `sauto`. A last step is first
followed by `pure`. -/
elab "sop" : tactic => withMainContext do
  let some (n, more) ← nextHead (← getMainTarget) | throwError "sop: not a simulation goal: {← getMainTarget}"
  if n == ``letFun then
    evalTactic (← `(tactic| dsimp only))
    return
  if n == ``ite && !more then
    evalTactic (← `(tactic| ((refine SimAt.ite' ?_ (fun _ ↦ ?_) (fun _ ↦ ?_)) <;>
      first | rfl | sauto)))
    return
  if n == ``ite then
    evalTactic (← `(tactic| ((refine SimAt.bind (SimAt.ite' ?_ (fun _ ↦ ?_) (fun _ ↦ ?_)) (fun _ _ _ hw _ ↦ ?_)) <;>
      first | rfl | (rel_up hw; rel_split) | sauto)))
    return
  if ← isMatcher n then
    evalTactic (← `(tactic| smatch))
    return
  -- A match on values in the step's arguments: split first.
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  let x := (goal.getArg! 5).consumeMData
  let x := if x.isAppOfArity ``Bind.bind 6 then (x.getArg! 4).consumeMData else x
  let env ← getEnv
  if (x.find? fun e ↦ isMatcherAppCore env e && !e.hasLooseBVars).isSome then
    evalTactic (← `(tactic| smatch))
    return
  if n == ``Bind.bind then
    evalTactic (← `(tactic| simp only [bind_assoc]))
    return
  unless more do
    if n == ``Pure.pure then
      evalTactic (← `(tactic| sdone))
      return
    evalTactic (← `(tactic| refine SimAt.of_bind_pure ?_))
  match n with
  | ``Spec.Pi1.sumMap => evalTactic (← `(tactic| ssum))
  | ``Array.mapM => evalTactic (← `(tactic| smapA))
  | ``List.mapM => evalTactic (← `(tactic| smapL))
  | ``List.foldlM => evalTactic (← `(tactic| sfold))
  | ``Array.foldlM => evalTactic (← `(tactic| sfold))
  | _ =>
    let some mk := stepLemma n | throwError "sop: no simulation lemma for {n}"
    let e ← mk
    -- The lemma must exist (a recursive function's own lemma does not yet).
    let head := (if e.raw.isIdent then e.raw else e.raw.getArg 0).getId
    unless (← getEnv).contains (head.replacePrefix `_root_ .anonymous) do
      throwError "sop: {head} is not proved yet"
    evalTactic (← `(tactic| sstep $e))

macro_rules | `(tactic| smapA) => `(tactic|
    ((refine SimAt.bind (SimAt.mapM_arr (fun _ _ _ hw hg ↦ ?_) (by srel))
        (fun _ _ _ hw' _ ↦ ?_)) <;> first | (rel_up hw; rel_split; sauto) | (rel_up hw'; rel_split)))
macro_rules | `(tactic| smapA) => `(tactic|
    ((refine SimAt.bind (SimAt.mapM_arr (fun _ _ _ hw hg ↦ ?_) (rel_toArray (rel_data_list _)))
        (fun _ _ _ hw' _ ↦ ?_)) <;> first | (cases Rel.Data.eq hg; rel_up hw; sauto) | (rel_up hw'; rel_split)))
macro_rules | `(tactic| smapL) => `(tactic|
    ((refine SimAt.bind (SimAt.mapM (fun _ _ _ hw hg ↦ ?_) (by srel))
        (fun _ _ _ hw' _ ↦ ?_)) <;> first | (rel_up hw; rel_split; sauto) | (rel_up hw'; rel_split)))
macro_rules | `(tactic| smapL) => `(tactic|
    ((refine SimAt.bind (SimAt.mapM (fun _ _ _ hw hg ↦ ?_) (rel_data_list _))
        (fun _ _ _ hw' _ ↦ ?_)) <;> first | (cases Rel.Data.eq hg; rel_up hw; sauto) | (rel_up hw'; rel_split)))
macro_rules | `(tactic| sfold) => `(tactic|
    ((refine SimAt.bind (SimAt.foldlM (fun _ _ _ _ _ hw _ _ ↦ ?_) (by srel) (by srel))
        (fun _ _ _ hw' _ ↦ ?_)) <;> first | (rel_up hw; rel_split; sauto) | (rel_up hw'; rel_split)))
macro_rules | `(tactic| sfold) => `(tactic|
    ((refine SimAt.bind (SimAt.foldlM_arr (fun _ _ _ _ _ hw _ _ ↦ ?_) (by srel) (by srel))
        (fun _ _ _ hw' _ ↦ ?_)) <;> first | (rel_up hw; rel_split; sauto) | (rel_up hw'; rel_split)))
macro_rules | `(tactic| sfold) => `(tactic|
    ((refine SimAt.bind (SimAt.foldlM (fun _ _ _ _ _ hw _ hg ↦ ?_) (rel_data_list _) (by srel))
        (fun _ _ _ hw' _ ↦ ?_)) <;>
        first | (cases Rel.Data.eq hg; rel_up hw; rel_split; sauto) | (rel_up hw'; rel_split)))
macro_rules | `(tactic| sauto) => `(tactic| repeat' sop)

open Lean Elab Tactic Meta in
/-- **`smatch`**: the code's next step is a `match` on both sides: on related options, each pair of discriminants
generalized with its relation, both `none` or both `some` (related values); on equal data, split once. -/
elab_rules : tactic
  | `(tactic| smatch) => do
  evalTactic (← `(tactic| rel_split))
  withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  unless goal.isAppOfArity ``SimAt 7 || goal.isAppOfArity ``SimG 8 do throwError "smatch: not a simulation goal"
  let w := goal.getArg! 4
  let x := (goal.getArg! 5).consumeMData
  let y := (goal.getArg! 6).consumeMData
  let x := if x.isAppOfArity ``Bind.bind 6 then (x.getArg! 4).consumeMData else x
  let y := if y.isAppOfArity ``Bind.bind 6 then (y.getArg! 4).consumeMData else y
  let env ← getEnv
  let isM := fun (e : Expr) ↦ (isMatcherAppCore env e) && !e.hasLooseBVars
  let some x := x.find? isM | throwError "smatch: no match in {x}"
  let some y := y.find? isM | throwError "smatch: no match in {y}"
  let some mx ← matchMatcherApp? x | throwError "smatch: no match in {x}"
  let some my ← matchMatcherApp? y | throwError "smatch: no match in {y}"
  if mx.discrs == my.discrs then
    -- Equal data: generalized, then split on its cases.
    for d in mx.discrs do
      unless d.isFVar do
        let ds ← Term.exprToSyntax d
        evalTactic (← `(tactic| generalize $ds:term = o))
    evalTactic (← `(tactic| split <;> (try dsimp only)))
    return
  let ws ← Term.exprToSyntax w
  let n := mx.discrs.size
  let isOpt ← (List.range n).mapM fun i ↦ do return (← whnfR (← inferType mx.discrs[i]!)).isAppOf ``Option
  for i in [0:n] do
    let xs ← Term.exprToSyntax mx.discrs[i]!
    let ys ← Term.exprToSyntax my.discrs[i]!
    let o := mkIdent (.mkSimple s!"o{i}")
    let o' := mkIdent (.mkSimple s!"o'{i}")
    let ho := mkIdent (.mkSimple s!"ho{i}")
    let hX := mkIdent (.mkSimple s!"hX{i}")
    let hY := mkIdent (.mkSimple s!"hY{i}")
    evalTactic (← `(tactic| obtain ⟨$o, $o', $ho, $hX, $hY⟩ : ∃ o o', Rel.R $ws o o' ∧ $xs = o ∧ $ys = o' :=
      ⟨_, _, by srel, rfl, rfl⟩))
    evalTactic (← `(tactic| rw [$hX:ident, $hY:ident]))
  for i in [0:n] do
    if isOpt[i]! then
      let o := mkIdent (.mkSimple s!"o{i}")
      let o' := mkIdent (.mkSimple s!"o'{i}")
      let ho := mkIdent (.mkSimple s!"ho{i}")
      evalTactic (← `(tactic| all_goals (rcases $o:ident with _ | $o:ident <;> rcases $o':ident with _ | $o':ident <;>
        (try exact ($ho : False).elim) <;> (try rw [rel_some_iff] at $ho:ident))))
  evalTactic (← `(tactic| all_goals (rel_split; try dsimp only)))

/-- **`gop`**: a step of the code under `SimG`: a `let`, or the step by `sauto`, but a constant. -/
syntax "gop" : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| gop) => withMainContext do
    let goal := (← instantiateMVars (← getMainTarget)).consumeMData
    unless goal.isAppOfArity ``SimG 8 do throwError "gop: not a SimG goal"
    let x := (goal.getArg! 5).consumeMData
    if x.isLet || x.isAppOf ``letFun then
      evalTactic (← `(tactic| dsimp only))
      return
    unless x.isAppOfArity ``Bind.bind 6 do
      if isMatcherAppCore (← getEnv) x then evalTactic (← `(tactic| smatch)); return
      throwError "gop: no step"
    -- A constant is left to `SimG.bind_const`, which records its node.
    if (x.getArg! 4).consumeMData.isAppOf ``Spec.Pi1.Channel.const then throwError "gop: a constant"
    evalTactic (← `(tactic| ((refine SimG.bind ?_ (fun _ _ _ hw _ ↦ ?_)) <;>
      first | (rel_up hw; rel_split) | (sauto; done))))

/-- **`gauto`**: `gop` while it applies. -/
macro "gauto" : tactic => `(tactic| repeat' gop)

end Middle.Proof.Record

end
