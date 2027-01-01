module

public import VerifierCircuit.Proof.WalkSumcheck
public import VerifierCircuit.Proof.BusBlocks

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (Table Form)

abbrev TableTerm := Table × Nat × List Form × E
abbrev StockRows := List (List E × List E)

def termAt (cp fp : List E) (t : Table) (forms : List Form) (weight : E)
    (vs : List E) (state : Nat × E) : Nat × E :=
  let c := t.nConstraints
  let sum := Spec.Verifier.dot ((cp.drop state.1).take c) (t.constraints vs)
  let fs := forms.map (·.evaluate (vs.getD · 0))
  (state.1+c,state.2+weight*(sum+Spec.Verifier.dot fp fs))

def stockTerminal (cp fp : List E) : List TableTerm → StockRows → Nat × E → Nat × E
  | (t,_,forms,weight)::ts, (_,vs)::rows, acc => stockTerminal cp fp ts rows (termAt cp fp t forms weight vs acc)
  | _,_,acc => acc

def stockTableRows (pt : List E) : List (Table × Nat) → VerifierProgram StockRows
  | [] => pure []
  | (t,k)::ts => do
    let vs ← VerifierProgram.readScalars t.width
    let rest ← stockTableRows pt ts
    pure ((pt.take k,vs)::rest)

theorem stock_bind_assoc {α β γ : Type} (p : VerifierProgram α) (f : α → VerifierProgram β)
    (g : β → VerifierProgram γ) :
    (p >>= f) >>= g = p >>= fun x => f x >>= g := by
  change (p.bind f).bind g = p.bind _
  induction p <;> simp [VerifierProgram.bind, *]
  rfl

theorem ret_bind {α β : Type} (a : α) (k : α → VerifierProgram β) : (Pure.pure a >>= k) = k a := rfl

theorem tableTerms_split (cp fp pt : List E) (ts : List TableTerm) (cursor : Nat) (v : E) :
    Spec.Verifier.tableTerms cp fp pt ts cursor v =
      (do let rs ← stockTableRows pt (ts.map fun (t,k,_,_) => (t,k))
          pure ((stockTerminal cp fp ts rs (cursor,v)).2,rs)) := by
  induction ts generalizing cursor v with
  | nil => rfl
  | cons d ts ih =>
    rcases d with ⟨t,k,forms,weight⟩
    simp only [Spec.Verifier.tableTerms,List.map_cons,stockTableRows,stock_bind_assoc,ret_bind]
    congr 1
    funext vs
    rw [ih]
    simp only [stock_bind_assoc,ret_bind,stockTerminal,termAt]

def rowValues (w : Word → UInt64) (r : TableEvaluations) := (r.1.map (eval w),r.2.map (eval w))

theorem evaluateForms_stock (w : Word → UInt64) (h : BaseWords w) (xs : List Val) (fs : Array SymForm) (gs : List Form)
    (rel : List.Forall₂ (FormMatches w) fs.toList gs) :
    Reads w (fs.toList.mapM (·.evaluate xs)) (fun vs => vs.map (eval w) =
      gs.map (·.evaluate ((xs.map (eval w)).getD · 0))) := by
  generalize e : fs.toList = ss at *
  clear e
  induction rel with
  | nil => exact Reads.pure w _ rfl
  | @cons f g _ gs hf _ ih =>
    simp only [List.mapM_cons,List.map_cons]
    let tail := gs.map (·.evaluate ((xs.map (eval w)).getD · 0))
    apply (form_evaluate_stock w h f xs).bind (Q := fun v out => out.map (eval w) = eval w v :: tail)
    · intro v; apply ih.map (v :: ·); intro ys hy; simp [hy,tail]
    · intro v out hv ho; simpa only [hv,hf ((xs.map (eval w)).getD · 0),tail] using ho

def tableTermCells (cp fp : List Val) (t : Table) (fs : Array SymForm) (wt : Val) (vs : List Val) (state : Nat × Val) :
    Build (Nat × Val) := do
  let cs ← constraints t vs
  let v ← dot ((cp.drop state.1).take cs.length) cs
  let formValues ← fs.toList.mapM (·.evaluate vs)
  let sum ← v.add (← dot fp formValues)
  let out ← state.2.add (← wt.mul sum)
  return (state.1+cs.length,out)

theorem tableTerm_stock (w : Word → UInt64) (h : BaseWords w) (cp fp : List Val) (t : Table)
    (ht : t ∈ Spec.Verifier.tables) (fs : Array SymForm) (gs : List Form) (wt : Val) (vs : List Val)
    (state : Nat × Val) (rel : List.Forall₂ (FormMatches w) fs.toList gs) :
    Reads w (tableTermCells cp fp t fs wt vs state) (fun out => (out.1,eval w out.2) =
      termAt (cp.map (eval w)) (fp.map (eval w)) t gs (eval w wt) (vs.map (eval w)) (state.1,eval w state.2)) := by
  let vals := List.map (eval w)
  let dotC := fun (n : Nat) (cs : List E) => Spec.Verifier.dot (((vals cp).drop state.1).take n) cs
  let dotF := Spec.Verifier.dot (vals fp)
  let fg := gs.map (·.evaluate ((vals vs).getD · 0))
  let result := fun n v => (state.1+n,eval w state.2 + eval w wt * v)
  apply Reads.calc (v := fun cs : List Val => (cs.length,vals cs)) (b := (t.nConstraints,t.constraints (vals vs)))
    (fun p => result p.1 (dotC p.1 p.2 + dotF fg))
    ((constraints_stock w h t ht vs).imp (fun _ hc => Prod.ext hc.2 hc.1))
  intro cs
  apply Reads.calc (v := eval w) (fun a => result cs.length (a+dotF fg))
    (by simpa only [dotC,vals,List.map_take,List.map_drop] using dot_reads w h ((cp.drop state.1).take cs.length) cs)
  intro v
  apply Reads.calc (v := vals) (fun fs => result cs.length (eval w v + dotF fs)) (evaluateForms_stock w h vs fs gs rel)
  intro ys
  apply Reads.calc (v := eval w) (fun x => result cs.length (eval w v+x)) (dot_reads w h fp ys)
  intro b
  apply Reads.calc (v := eval w) (result cs.length) (Emits.reads (add_emits w h.oneExt v b))
  intro c
  apply Reads.calc (v := eval w) (fun x => (state.1+cs.length,eval w state.2 + x)) (mul_reads w h.oneExt h.zeroExt wt c)
  intro d
  apply (Emits.reads (add_emits w h.oneExt state.2 d)).bind
    (fun out => Reads.pure w _ (P := (· = (state.1+cs.length,out))) rfl)
  rintro out _ hv rfl
  exact Prod.ext rfl hv

end VerifierCircuit.Proof
