module

public import VerifierCircuit.Proof.WalkSumcheck
public import VerifierCircuit.Proof.BusBlocks

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Table Form)

abbrev TableTerm := Table × Nat × List Form × E
abbrev StockRows := List (List E × List E)

def termAt (fp : List E) (forms : List Form) (weight : E) (vs : List E) (state : E) : E :=
  state+weight*LeanVM.Protocol.Verifier.dot fp (forms.map (·.evaluate (vs.getD · 0)))

def stockTerminal (fp : List E) : List TableTerm → StockRows → E → E
  | (_,_,forms,weight)::ts, (_,vs)::rows, acc => stockTerminal fp ts rows (termAt fp forms weight vs acc)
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

theorem tableTerms_split (fp pt : List E) (ts : List TableTerm) (v : E) :
    LeanVM.Protocol.Verifier.tableTerms fp pt ts v =
      (do let rs ← stockTableRows pt (ts.map fun (t,k,_,_) => (t,k))
          pure (stockTerminal fp ts rs v,rs)) := by
  induction ts generalizing v with
  | nil => rfl
  | cons d ts ih =>
    rcases d with ⟨t,k,forms,weight⟩
    simp only [LeanVM.Protocol.Verifier.tableTerms,List.map_cons,stockTableRows,stock_bind_assoc,ret_bind]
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

def tableTermCells (fp : List Val) (fs : Array SymForm) (wt : Val) (vs : List Val) (state : Val) : Build Val := do
  let formValues ← fs.toList.mapM (·.evaluate vs)
  state.add (← wt.mul (← dot fp formValues))

theorem tableTerm_stock (w : Word → UInt64) (h : BaseWords w) (fp : List Val)
    (fs : Array SymForm) (gs : List Form) (wt : Val) (vs : List Val)
    (state : Val) (rel : List.Forall₂ (FormMatches w) fs.toList gs) :
    Reads w (tableTermCells fp fs wt vs state) (fun out => eval w out =
      termAt (fp.map (eval w)) gs (eval w wt) (vs.map (eval w)) (eval w state)) := by
  let dotF := LeanVM.Protocol.Verifier.dot (fp.map (eval w))
  let result := fun v => eval w state + eval w wt * v
  apply Reads.calc (v := List.map (eval w)) (fun fs => result (dotF fs)) (evaluateForms_stock w h vs fs gs rel)
  intro ys
  apply Reads.calc (v := eval w) result (dot_reads w h fp ys)
  intro b
  apply Reads.calc (v := eval w) (fun x => eval w state + x) (mul_reads w h.oneExt h.zeroExt wt b)
  intro d
  exact Emits.reads (add_emits w h.oneExt state d)

end VerifierCircuit.Proof
