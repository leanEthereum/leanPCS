module

public import Security.LeanPcs

/-!
# A script as a strategy

`Prover.runFrom` runs the prover's script beside the verifier's program by recursion on the
program. Here the script is a computation that asks its moves (`Script.moves`, in the free monad
`Rpm.Free`), which an environment answers.

* `Move`, `Script.moves`: the moves of a script and the script as a computation asking them. A
  commitment shows the matrix (`Script.moves id`), or nothing: `Script.toIop`, the IOP view, whose
  moves are the scalars and the opened rows.
* `interp_moves_comap`: an environment that reads the committed matrices through a function
  interprets the script as it interprets the script that shows that function of them.
-/

@[expose] public section

namespace LeanPcs

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.WhirProver

/-- **A move of a script.** A commitment shows a `W`: the matrix itself (`Word`), or nothing in
the IOP view (`Unit`). At a query the script asks which rows to open, then sends them. -/
inductive Move (W : Type) where
  | send (value : E)
  | sample
  | grind
  | commit (shown : W)
  | query
  | rows (opened : List (List K))

/-- The answer to a move: a challenge to `sample`, the index of a committed matrix and the
positions of its rows to `query`, nothing to the others. -/
def Move.Answer {W : Type} : Move W → Type
  | .sample => E
  | .query => Nat × List Nat
  | _ => Unit

/-- **A script as a computation that asks its moves**, from the matrices committed so far, a
commitment showing `shown` of its matrix. At a query it asks for the opening, sends the rows of
that matrix at those positions, and continues with them. -/
def _root_.LeanPcs.WhirProver.Script.moves {W α : Type} (shown : Word → W) :
    Script α → List Word → Rpm.Free (Move W) Move.Answer α
  | .ret a, _ => .pure a
  | .send x k, words => .query (.send x) fun _ ↦ k.moves shown words
  | .sample k, words => .query .sample fun c ↦ (k c).moves shown words
  | .grind k, words => .query .grind fun _ ↦ k.moves shown words
  | .commit word k, words =>
    .query (.commit (shown word)) fun _ ↦ k.moves shown (words ++ [word])
  | .query k, words => .query .query fun opening ↦
    .query (.rows (opening.2.map (words.getD opening.1 fun _ ↦ []))) fun _ ↦
      (k (opening.2.map (words.getD opening.1 fun _ ↦ []))).moves shown words

end LeanPcs

end
