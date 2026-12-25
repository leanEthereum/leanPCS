module

public import Pi1.Graph.GTerminal

/-!
# The generic helpers simulate: claims, relations and the stacks' eq products (`Tables.lean`)
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 Spec.Field LeanPcs.Semantics LeanPcs.Field

variable {env : Env}

/-! ## The claims' structures, related componentwise -/

instance : Rel (Term Nat) (Term E) where
  R w t t' := t.column = t'.column ∧ Rel.R w t.point t'.point ∧ t.twist = t'.twist ∧
    Rel.R w t.coefficient t'.coefficient
  monoV := by
    intro _ _ h _ _ ht
    exact ⟨ht.1, Rel.monoV h ht.2.1, ht.2.2.1, Rel.monoV h ht.2.2.2⟩

instance : Rel (Relation Nat) (Relation E) where
  R w r r' := Rel.R w r.terms r'.terms ∧ Rel.R w r.value r'.value
  monoV := by
    intro _ _ h _ _ hr
    exact ⟨Rel.monoV h hr.1, Rel.monoV h hr.2⟩

instance : Rel (Combined Nat) (Combined E) where
  R w c c' := Rel.R w c.points c'.points ∧ Rel.R w c.terms c'.terms ∧ Rel.R w c.value c'.value ∧
    c.relations = c'.relations
  monoV := by
    intro _ _ h _ _ hc
    exact ⟨Rel.monoV h hc.1, Rel.monoV h hc.2.1, Rel.monoV h hc.2.2.1, hc.2.2.2⟩

instance : Rel (TablePart Nat) (TablePart E) where
  R w p p' := Rel.R w p.pull p'.pull ∧ Rel.R w p.push p'.push ∧ Rel.R w p.sent p'.sent
  monoV := by
    intro _ _ h _ _ hp
    exact ⟨Rel.monoV h hp.1, Rel.monoV h hp.2.1, Rel.monoV h hp.2.2⟩

/-- Related table parts have related `pull`s. -/
theorem rel_tpull {w : Val} {p : TablePart Nat} {p' : TablePart E} (h : Rel.R w p p') :
    Rel.R w p.pull p'.pull := h.1

/-- Related table parts have related `push`es. -/
theorem rel_tpush {w : Val} {p : TablePart Nat} {p' : TablePart E} (h : Rel.R w p p') :
    Rel.R w p.push p'.push := h.2.1

theorem rel_tsent {w : Val} {p : TablePart Nat} {p' : TablePart E} (h : Rel.R w p p') :
    Rel.R w p.sent p'.sent := h.2.2

/-- The default table parts are related. -/
theorem rel_default_tablePart {w : Val} : Rel.R w (default : TablePart Nat) (default : TablePart E) :=
  ⟨Rel.default, Rel.default, List.Forall₂.nil⟩

instance : Rel (EqCache Nat) (EqCache E) where
  R w c c' := Rel.R w c.r c'.r ∧ Rel.R w c.onePlusR c'.onePlusR ∧ Rel.R w c.rows c'.rows ∧
    Rel.R w c.selectors c'.selectors ∧ Rel.R w c.twisted c'.twisted
  monoV := by
    intro _ _ h _ _ hc
    exact ⟨Rel.monoV h hc.1, Rel.monoV h hc.2.1, Rel.monoV h hc.2.2.1, Rel.monoV h hc.2.2.2.1,
      Rel.monoV h hc.2.2.2.2⟩

instance : Rel (Reduced Nat) (Reduced E) where
  R w r r' := Rel.R w r.roots r'.roots ∧ Rel.R w r.oods r'.oods ∧ Rel.R w r.openings r'.openings ∧
    r.relations = r'.relations ∧ r.stackVars = r'.stackVars
  monoV := by
    intro _ _ h _ _ hr
    exact ⟨Rel.monoV h hr.1, Rel.monoV h hr.2.1, Rel.monoV h hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩

/-- `term` at related points and coefficients gives related terms. -/
theorem rel_term {w : Val} (column : Column) {point : List Nat} {point' : List E}
    (hp : Rel.R w point point') {c : Nat} {c' : E} (hc : Rel.R w c c') :
    Rel.R w (term column point c) (term column point' c') := ⟨rfl, hp, rfl, hc⟩

theorem rel_commitment {w : Val} {r : Relation Nat} {r' : Relation E}
    (h : Rel.R w r.terms r'.terms) : r.commitment = r'.commitment := by
  unfold Relation.commitment
  have h' : List.Forall₂ (Rel.R w) r.terms r'.terms := h
  generalize r.terms = ts at h' ⊢
  generalize r'.terms = ts' at h' ⊢
  cases h' with
  | nil => rfl
  | cons ht _ => simp only [List.head?_cons, Option.map_some, Option.getD_some, ht.1]

macro_rules | `(tactic| spred) => `(tactic| (intro _ _ _; rel_split; first
  | rfl
  | (rw [rel_commitment (by assumption)])))

/-! ## Searches on related lists -/

section Search

variable {w : Val} {α β : Type} [Rel α β]

theorem rel_findIdx? {l : List α} {l' : List β} (h : Rel.R w l l') {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, Rel.R w a b → p a = q b) : l.findIdx? p = l'.findIdx? q := by
  induction h with
  | nil => rfl
  | cons hx _ ih => rw [List.findIdx?_cons, List.findIdx?_cons, hpq _ _ hx, ih]

theorem rel_arr_findIdx? {l : Array α} {l' : Array β} (h : Rel.R w l l') {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, Rel.R w a b → p a = q b) : l.findIdx? p = l'.findIdx? q := by
  rw [← Array.toArray_toList (xs := l), ← Array.toArray_toList (xs := l'), List.findIdx?_toArray,
    List.findIdx?_toArray]
  exact rel_findIdx? h hpq

/-- `findIdx?` on related arrays with agreeing predicates gives related results. -/
theorem rel_arr_findIdx?R {l : Array α} {l' : Array β} (h : Rel.R w l l') {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, Rel.R w a b → p a = q b) : Rel.R w (l.findIdx? p) (l'.findIdx? q) := by
  rw [rel_arr_findIdx? h hpq]; exact Rel.Data.refl _ _

theorem rel_findIdx?R {l : List α} {l' : List β} (h : Rel.R w l l') {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, Rel.R w a b → p a = q b) : Rel.R w (l.findIdx? p) (l'.findIdx? q) := by
  rw [rel_findIdx? h hpq]; exact Rel.Data.refl _ _

/-- `find?` on related lists with agreeing predicates gives related results. -/
theorem rel_find? {l : List α} {l' : List β} (h : Rel.R w l l') {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, Rel.R w a b → p a = q b) : Rel.R w (l.find? p) (l'.find? q) := by
  induction h with
  | nil => exact trivial
  | cons hx _ ih =>
    rw [List.find?_cons, List.find?_cons, hpq _ _ hx]
    split
    · exact hx
    · exact ih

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

end Search

/-- Two `some`s are related exactly when their contents are. -/
theorem rel_some_iff {w : Val} {α β : Type} [Rel α β] {a : α} {b : β} :
    Rel.R w (some a) (some b) ↔ Rel.R w a b := Iff.rfl

/-- `getD` on related lists with related defaults gives related values. -/
theorem rel_getD {w : Val} {α β : Type} [Rel α β] {l : List α} {l' : List β} (h : Rel.R w l l') (i : Nat) {d : α}
    {d' : β} (hd : Rel.R w d d') : Rel.R w (l.getD i d) (l'.getD i d') := by
  induction h generalizing i with
  | nil => exact hd
  | cons hx _ ih => cases i with
    | zero => exact hx
    | succ i => exact ih i

/-- `getD` on related arrays with related defaults gives related values. -/
theorem rel_arr_getD {w : Val} {α β : Type} [Rel α β] {l : Array α} {l' : Array β} (h : Rel.R w l l') (i : Nat)
    {d : α} {d' : β} (hd : Rel.R w d d') : Rel.R w (l.getD i d) (l'.getD i d') := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, ← Array.getElem?_toList,
    ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
  exact rel_getD h i hd

/-- `getD` on related options with related defaults gives related values. -/
theorem rel_opt_getD {w : Val} {α β : Type} [Rel α β] {o : Option α} {o' : Option β} (h : Rel.R w o o')
    {d : α} {d' : β} (hd : Rel.R w d d') : Rel.R w (o.getD d) (o'.getD d') := by
  cases o <;> cases o' <;> first | exact (h : False).elim | exact hd | exact h

/-- `join` of related nested options is related. -/
theorem rel_join {w : Val} {α β : Type} [Rel α β] {o : Option (Option α)} {o' : Option (Option β)}
    (h : Rel.R w o o') : Rel.R w o.join o'.join := by
  cases o <;> cases o' <;> first | exact (h : False).elim | exact trivial | exact h

/-- `getElem?` on related arrays gives related options. -/
theorem rel_arr_getElem? {w : Val} {α β : Type} [Rel α β] {l : Array α} {l' : Array β} (h : Rel.R w l l')
    (i : Nat) : Rel.R w l[i]? l'[i]? := by
  rw [← Array.getElem?_toList, ← Array.getElem?_toList]
  have h' : List.Forall₂ (Rel.R w) l.toList l'.toList := h
  generalize l.toList = L at h' ⊢
  generalize l'.toList = L' at h' ⊢
  induction h' generalizing i with
  | nil => exact trivial
  | cons hx _ ih => cases i with
    | zero => exact hx
    | succ i => exact ih i

open Lean Elab Tactic Meta in
/-- **`smatch`**: the code's next step is a `match` on both sides: on related options, each pair of discriminants
generalized with its relation, both `none` or both `some` (related values); on equal data, split once. -/
elab_rules : tactic
  | `(tactic| smatch) => do
  evalTactic (← `(tactic| rel_split))
  withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  unless goal.isAppOfArity ``SimAt 7 || goal.isAppOfArity ``SimG 9 do throwError "smatch: not a simulation goal"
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

/-! ## The stacks' eq products -/

/-- `EqCache.new` on the recorder simulates it on `E`. -/
theorem sim_eqCacheNew {w : Val} {r : List Nat} {r' : List E} (h : Rel.R w r r') :
    SimAt env w (EqCache.new (M := RecordM) r) (EqCache.new (M := ChannelM Id) r') := by
  unfold EqCache.new
  refine SimAt.bind (SimAt.mapM (fun w1 x x' hw1 hx ↦ ?_) h) fun w2 o o' hw2 ho ↦ ?_
  · sauto
  · rel_up hw2
    exact SimAt.pure ⟨by srel, ho, List.Forall₂.nil, List.Forall₂.nil, List.Forall₂.nil⟩

theorem sim_twistedPoint {w : Val} {c : EqCache Nat} {c' : EqCache E} (hc : Rel.R w c c') (id : Nat)
    {point : List Nat} {point' : List E} (hp : Rel.R w point point') :
    ∀ twist : Nat, SimAt env w (EqCache.twistedPoint (M := RecordM) c id point twist)
      (EqCache.twistedPoint (M := ChannelM Id) c' id point' twist)
  | 0 => by unfold EqCache.twistedPoint; exact SimAt.pure ⟨hp, hc⟩
  | twist + 1 => by
    unfold EqCache.twistedPoint
    smatch
    · sstep (sim_twistedPoint ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩ id ‹_› twist)
      sauto
    · sauto

/-- `EqCache.row` on the recorder simulates it on `E`. -/
theorem sim_eqCacheRow {w : Val} {c : EqCache Nat} {c' : EqCache E} (hc : Rel.R w c c') (id : Nat)
    {point : List Nat} {point' : List E} (hp : Rel.R w point point') (len twist : Nat) :
    SimAt env w (EqCache.row (M := RecordM) c id point len twist)
        (EqCache.row (M := ChannelM Id) c' id point' len twist) := by
  unfold EqCache.row
  smatch
  · sstep (sim_twistedPoint ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩ id ‹_› twist)
    sauto
  · sauto

/-- `EqCache.rowFrom` on the recorder simulates it on `E`. -/
theorem sim_eqCacheRowFrom {w : Val} {c : EqCache Nat} {c' : EqCache E} (hc : Rel.R w c c') (id : Nat)
    {point : List Nat} {point' : List E} (hp : Rel.R w point point') (start : Nat) :
    SimAt env w (EqCache.rowFrom (M := RecordM) c id point start)
      (EqCache.rowFrom (M := ChannelM Id) c' id point' start) := by
  unfold EqCache.rowFrom
  smatch
  · sauto
  · sauto

/-- `limbBasis` on the recorder simulates `limbBasis` on `E`. -/
theorem sim_limbBasis {w : Val} :
    SimAt env w (limbBasis (S := Nat) (M := RecordM)) (limbBasis (S := E) (M := ChannelM Id)) := by
  unfold limbBasis
  refine SimAt.mapM (fun w1 x x' hw1 hx ↦ ?_) (rel_data_list _)
  cases Rel.Data.eq hx
  exact sim_const _

end Pi1.Graph

end
