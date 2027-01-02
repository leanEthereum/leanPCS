module

public import VerifierCircuit.Proof.BusBlocks
public import VerifierCircuit.Proof.BusTableWeights
import Mathlib.Data.List.Forall2

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

abbrev FormGrid := Array (Array SymForm)
abbrev StockGrid := List (List LeanVM.Protocol.Verifier.Form)

def GridMatches (w : Word → UInt64) (fs : FormGrid) (gs : StockGrid) :=
  List.Forall₂ (fun (row : Array SymForm) row' => List.Forall₂ (FormMatches w) row.toList row') fs.toList gs

private theorem paired_get {α β : Type} [Inhabited α] [Inhabited β] {R : α → β → Prop}
    {xs : List α} {ys : List β} (rel : List.Forall₂ R xs ys) (d : R default default) (i : Nat) :
    R xs[i]! ys[i]! := by
  induction rel generalizing i with
  | nil => simpa using d
  | cons h _ ih => cases i with | zero => exact h | succ i => exact ih i

private theorem paired_set {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (rel : List.Forall₂ R xs ys) {a : α} {b : β} (ab : R a b) (i : Nat) :
    List.Forall₂ R (xs.set i a) (ys.set i b) := by
  induction rel generalizing i with
  | nil => exact .nil
  | cons h tail ih => cases i with | zero => exact .cons ab tail | succ i => exact .cons h (ih i)

private theorem empty_match (w : Word → UInt64) : FormMatches w ({} : SymForm) ({} : LeanVM.Protocol.Verifier.Form) :=
    fun _ => rfl

theorem grid_row {w : Word → UInt64} {fs : FormGrid} {gs : StockGrid} (rel : GridMatches w fs gs) (i : Nat) :
    List.Forall₂ (FormMatches w) fs[i]!.toList gs[i]! := by
  simpa only [Array.getElem!_toList] using paired_get rel (.nil : List.Forall₂ (FormMatches w) [] []) i

theorem grid_get {w : Word → UInt64} {fs : FormGrid} {gs : StockGrid}
    (rel : GridMatches w fs gs) (i j : Nat) : FormMatches w fs[i]![j]! gs[i]![j]! := by
  have row := paired_get rel (.nil : List.Forall₂ (FormMatches w) [] []) i
  have atCell := paired_get row (empty_match w) j
  simpa only [Array.getElem!_toList] using atCell

theorem grid_write {w : Word → UInt64} {fs : FormGrid} {gs : StockGrid} (rel : GridMatches w fs gs)
    (i j : Nat) (a : SymForm) (f : LeanVM.Protocol.Verifier.Form → LeanVM.Protocol.Verifier.Form)
    (val : FormMatches w a (f gs[i]![j]!)) :
    GridMatches w (fs.modify i (·.set! j a)) (gs.modify i (fun row => row.modify j f)) := by
  have row := paired_get rel (.nil : List.Forall₂ (FormMatches w) [] []) i
  unfold GridMatches
  simp only [Array.toList_modify,List.modify_eq_set]
  apply paired_set rel
  simp only [Array.toList_set!]
  simpa using paired_set row val j

theorem emptyGrid_stock (w : Word → UInt64) (n m : Nat) :
    GridMatches w (Array.replicate n (Array.replicate m ({} : SymForm)))
      (List.replicate n (List.replicate m ({} : LeanVM.Protocol.Verifier.Form))) := by
  have go {α β : Type} {R : α → β → Prop} {x : α} {y : β} (h : R x y) (n : Nat) :
      List.Forall₂ R (List.replicate n x) (List.replicate n y) := by
    induction n with | zero => exact .nil | succ n ih => exact .cons h ih
  unfold GridMatches
  rw [Array.toList_replicate]
  apply go
  rw [Array.toList_replicate]
  exact go (empty_match w) m

/-- Every recorder grid has an extensional stock representative before an update. -/
theorem grid_model (w : Word → UInt64) (fs : FormGrid) : ∃ gs, GridMatches w fs gs := by
  let repr := fun f : SymForm => (⟨f.toList.map fun (m,c) => (m,eval w c)⟩ : LeanVM.Protocol.Verifier.Form)
  have cell (f : SymForm) : FormMatches w f (repr f) := by
    intro col
    simp only [repr,formValue,form_evaluate_terms,List.map_map,Function.comp_def]
    rfl
  have map {α β : Type} {R : α → β → Prop} (f : α → β) (h : ∀ a, R a (f a)) (xs : List α) :
      List.Forall₂ R xs (xs.map f) := by
    induction xs with | nil => exact .nil | cons a _ ih => exact .cons (h a) ih
  exact ⟨_,map (fun row : Array SymForm => row.toList.map repr) (fun row => map repr cell row.toList) fs.toList⟩

theorem Reads.follow {α β : Type} {w : Word → UInt64} {f : Build α} {g : α → Build β}
    {P : α → Prop} {Q : β → Prop} (hf : Reads w f P) (raw : ∀ a, Reads w (g a) (fun _ => True))
    (hg : ∀ a, P a → Reads w (g a) Q) : Reads w (f >>= g) Q := by
  constructor
  intro s y t he ht
  change (f.run s).bind (fun (a,b) => (g a).run b) = _ at he
  obtain ⟨⟨a,b⟩,e₁,e₂⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨hs,hp⟩ := hf.read e₁ ((raw a).read e₂ ht).1
  exact ⟨hs,((hg a hp).read e₂ ht).2⟩

theorem Reads.foldRel {α β γ : Type} {w : Word → UInt64} (f : β → α → Build β) (g : γ → α → γ)
    (R : β → γ → Prop) (model : ∀ b, ∃ c, R b c)
    (xs : List α) (each : ∀ b c x, x ∈ xs → R b c → Reads w (f b x) (fun y => R y (g c x)))
    (b : β) (c : γ) (init : R b c) :
    Reads w (xs.foldlM f b) (fun y => R y (xs.foldl g c)) := by
  induction xs generalizing b c with
  | nil => exact Reads.pure w _ init
  | cons x xs ih =>
    have tail := fun b c x' (hx : x' ∈ xs) => each b c x' (List.mem_cons_of_mem _ hx)
    apply (each b c x (by simp) init).follow
    · intro a; obtain ⟨z,hz⟩ := model a
      exact (ih tail a z hz).imp (fun _ _ => trivial)
    · exact fun a ha => ih tail a (g c x) ha

def sideBlock (ws pads : List Val) (shift : Val) (side : Nat)
    (state : FormGrid × Val) (p : Val × LeanVM.Protocol.Verifier.BusBlock) : Build (FormGrid × Val) := do
  let (selector,block) := p
  let form ← blockFormCells block ws shift
  let f ← state.1[block.owner]![side]!.addTerms form.toList selector
  let forms := state.1.modify block.owner (·.set! side f)
  let row := LeanVM.Protocol.Verifier.tables[block.owner]!.padding.map Val.constant
  let selected ← selector.mul pads[block.owner]!
  let pad ← state.2.add (← selected.mul (← (← form.evaluate row).add (.constant 1)))
  return (forms,pad)

def stockSideBlock (ws : List E) (shift : E) (side : Nat) (point : List E)
    (state : StockGrid × E) (p : E × LeanVM.Protocol.Verifier.BusBlock) :=
  let (selector,block) := p
  let form := LeanVM.Protocol.Verifier.blockForm block ws shift
  let padding := (LeanVM.Protocol.Verifier.tables.getD block.owner default).padding
  (state.1.modify block.owner (fun row => row.modify side (fun f => f.addScaled form selector)),
   state.2 + selector * LeanVM.Protocol.Verifier.paddingWeight (point.take block.logRows) block.rows *
       (form.evaluate (padding.getD · 0) + 1))

def SideMatches (w : Word → UInt64) (a : FormGrid × Val) (b : StockGrid × E) :=
  GridMatches w a.1 b.1 ∧ eval w a.2 = b.2

theorem sideBlock_stock (w : Word → UInt64) (h : BaseWords w) (ws pads : List Val) (shift selector : Val)
    (side : Nat) (pt : List E) (block : LeanVM.Protocol.Verifier.BusBlock) (a : FormGrid × Val) (b : StockGrid × E)
    (hab : SideMatches w a b)
    (pad : eval w pads[block.owner]! = LeanVM.Protocol.Verifier.paddingWeight (pt.take block.logRows) block.rows) :
    Reads w (sideBlock ws pads shift side a (selector,block)) (fun out =>
      SideMatches w out (stockSideBlock (ws.map (eval w)) (eval w shift) side pt b (eval w selector,block))) := by
  let i := block.owner
  let sf := LeanVM.Protocol.Verifier.blockForm block (ws.map (eval w)) (eval w shift)
  let row := LeanVM.Protocol.Verifier.tables[i]!.padding.map Val.constant
  let col := ((row.map (eval w)).getD · 0)
  let grid := fun f => a.1.modify i (·.set! side f)
  let old := a.1[i]![side]!
  have cw : col = ((LeanVM.Protocol.Verifier.tables.getD i default).padding.getD · 0) := by
    funext j; simp [col,row,List.map_map,Function.comp_def,List.getD]
  have read (form : SymForm) (f : SymForm) :
      Reads w (do let sc ← selector.mul pads[i]!; let v ← form.evaluate row
                  let u ← v.add (.constant 1); let prod ← sc.mul u
                  pure (grid f,← a.2.add prod))
        (fun out => out.1 = grid f ∧ eval w out.2 = eval w a.2 +
          eval w selector * eval w pads[i]! * (formValue w form col + 1)) := by
    let value := fun (q : FormGrid × Val) => (q.1,eval w q.2)
    suffices result : Reads w _ (fun out => value out = (grid f,eval w a.2 +
        eval w selector * eval w pads[i]! * (formValue w form col + 1))) by
      exact result.imp (fun _ e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩)
    apply Reads.calc (v := eval w) (fun sc => (grid f,eval w a.2+sc*(formValue w form col+1))) (mul_reads w h.oneExt
        h.zeroExt selector pads[i]!)
    intro sc
    apply Reads.calc (v := eval w) (fun v => (grid f,eval w a.2+eval w sc*(v+1))) (form_evaluate_stock w h form row)
    intro v
    apply Reads.calc (v := eval w) (fun u => (grid f,eval w a.2+eval w sc*u))
      (by simpa using Emits.reads (add_emits w h.oneExt v (.constant 1)))
    intro u
    apply Reads.calc (v := eval w) (fun prod => (grid f,eval w a.2+prod)) (mul_reads w h.oneExt h.zeroExt sc u)
    intro prod
    apply (Emits.reads (add_emits w h.oneExt a.2 prod)).bind (fun p => Reads.pure w _ (P := (· = (grid f,p))) rfl)
    rintro p _ hp rfl
    exact Prod.ext rfl hp
  have add (form : SymForm) :
      Reads w (old.addTerms form.toList selector) (fun f => ∀ col, formValue w f col =
        formValue w old col + eval w selector * formValue w form col) :=
    Reads.forallOf (fun col => addForm_values w h old form selector col)
  apply (blockForm_stock w h block ws shift).bind (Q := fun form out =>
    (∀ col, formValue w form col = sf.evaluate col) →
      SideMatches w out (stockSideBlock (ws.map (eval w)) (eval w shift) side pt b (eval w selector,block)))
  · intro form
    apply (add form).bind (read form)
    rintro f out hf ⟨hg,hp⟩ formEq
    refine ⟨?_,?_⟩
    · rw [hg]
      apply grid_write hab.1
      intro col
      rw [hf,form_addScaled_value,formEq,grid_get hab.1 i side col]
    · simpa only [stockSideBlock,hab.2,pad,formEq,cw,i] using hp
  · exact fun _ _ hf ho => ho hf

def sideTerms (blocks : List LeanVM.Protocol.Verifier.BusBlock) (ts ws pads : List Val) (shift : Val) (side : Nat)
    (fs : FormGrid) : Build (FormGrid × Val) :=
  (ts.zip blocks).foldlM (sideBlock ws pads shift side) (fs,.constant 0)

def sideTableValues (blocks : List LeanVM.Protocol.Verifier.BusBlock) (ts ws : List E) (shift : E) (side : Nat)
    (pt : List E) (fs : StockGrid) :=
  (ts.zip blocks).foldl (stockSideBlock ws shift side pt) (fs,0)

theorem sideTerms_stock (w : Word → UInt64) (h : BaseWords w) (blocks : List LeanVM.Protocol.Verifier.BusBlock)
    (ts ws pads : List Val) (shift : Val) (side : Nat) (pt : List E) (fs : FormGrid) (gs : StockGrid)
    (rel : GridMatches w fs gs) (pad : ∀ b ∈ blocks, eval w pads[b.owner]! =
      LeanVM.Protocol.Verifier.paddingWeight (pt.take b.logRows) b.rows) :
    Reads w (sideTerms blocks ts ws pads shift side fs) (fun out => SideMatches w out
      (sideTableValues blocks (ts.map (eval w)) (ws.map (eval w)) (eval w shift) side pt gs)) := by
  let step := fun p (x : Val × LeanVM.Protocol.Verifier.BusBlock) =>
    stockSideBlock (ws.map (eval w)) (eval w shift) side pt p (eval w x.1,x.2)
  have eq : (ts.map (eval w)).zip blocks = (ts.zip blocks).map (fun (x,b) => (eval w x,b)) := by
    clear pad
    induction ts generalizing blocks with
    | nil => simp
    | cons t ts ih => cases blocks <;> simp [ih]
  unfold sideTerms sideTableValues
  rw [eq,List.foldl_map]
  refine Reads.foldRel _ step (SideMatches w) ?_ (ts.zip blocks) ?_ _ _ ?_
  · rintro ⟨fs,v⟩; obtain ⟨gs,hg⟩ := grid_model w fs; exact ⟨(gs,eval w v),hg,rfl⟩
  · intro a b x hx hab
    exact sideBlock_stock w h ws pads shift x.1 side pt x.2 a b hab (pad x.2 (List.of_mem_zip hx).2)
  · exact ⟨rel,eval_constant w 0⟩

theorem total_reads (w : Word → UInt64) (h : BaseWords w) (fs ts : List Val)
    (tree known pad : Val) (grid : FormGrid) :
    Reads w (do let ones ← (← sum (fs++ts)).add (.constant 1)
                pure (grid,← (← (← tree.add known).add ones).add pad))
      (fun p => p.1 = grid ∧ eval w p.2 = eval w tree+eval w known+
        (LeanVM.Protocol.Verifier.sumE ((fs++ts).map (eval w))+1)+eval w pad) := by
  let out := fun (p : FormGrid × Val) => (p.1,eval w p.2)
  suffices result : Reads w _ (fun p => out p = (grid,eval w tree+eval w known+
      (LeanVM.Protocol.Verifier.sumE ((fs++ts).map (eval w))+1)+eval w pad)) by
    exact result.imp fun _ hp => ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩
  apply Reads.calc (v := eval w) (fun a => (grid,eval w tree+eval w known+(a+1)+eval w pad)) (sum_reads w h (fs++ts))
  intro a
  apply Reads.calc (v := eval w) (fun b => (grid,eval w tree+eval w known+b+eval w pad))
    (by simpa using Emits.reads (add_emits w h.oneExt a (.constant 1)))
  intro b
  apply Reads.calc (v := eval w) (fun v => (grid,v+eval w b+eval w pad)) (Emits.reads (add_emits w h.oneExt tree known))
  intro c
  apply Reads.calc (v := eval w) (fun v => (grid,v+eval w pad)) (Emits.reads (add_emits w h.oneExt c b))
  intro d
  apply (Emits.reads (add_emits w h.oneExt d pad)).bind (fun e => Reads.pure w _ (P := (· = (grid,e))) rfl)
  rintro e _ he rfl; exact Prod.ext rfl he

end VerifierCircuit.Proof
