module

public import Spec.Evm.Run
public import Test.Fast.Base
public import Test.Hex

/-!
# `lake exe evm-graph-diff FILE`

Checks `Spec.Evm.run` against a deployed contract's bytecode: `FILE` holds a recorded graph in `Spec.Evm`'s language
and calldata with what the contract returns on each in the pure context (revm), written by the Rust
(`crates/membership/evm/src/lean_evm.rs`, `crates/leanvm/rec/tests/lean_evm_graph.rs`). The run must return the same
40 bytes, or revert where the contract reverts. It prints each difference and exits with `1` if there is one.

The file, a line each: `nodes N` and `N` nodes (`c c0 c1 c2`, `d offset len`, `+ a b`, `* a b`, `f a`, `s`,
`h state from to`, `a state scalars…`, `S`, `A state scalars…`, `l h`, `n h`, `w h k`, `b v shift width`,
`r kernel n`); `kernels K` and `K` lines of node ids; `zero ids…`; `nonzero ids…`; `given offset count`; `claims C`
and `C` lines `head tail ood value point…` of words (`n<node>`, `c<32 bytes>`, `d<offset>`); `seed <hex>`;
`seedLen N`; `key k`; `msg m`; `inputLen N`; `cases M` and `M` lines `calldata output` (`-` for a revert).
-/

@[expose] public section

namespace Test.EvmGraph

open Spec Spec.Field

/-- A line's words. -/
def wordsOf (line : String) : List String := (line.splitOn " ").filter (· ≠ "")

/-- Numbers. -/
def nats (ws : List String) : Except String (List Nat) :=
  ws.mapM fun w ↦ match w.toNat? with
    | some n => .ok n
    | none => .error s!"not a number: {w}"

/-- A node. -/
def node (ws : List String) : Except String Evm.Node := do
  let tag :: rest := ws | .error "an empty node"
  let ns ← nats rest
  match tag, ns with
  | "c", [a, b, c] => pure (.const ⟨K.ofLane a.toUInt64, K.ofLane b.toUInt64, K.ofLane c.toUInt64⟩)
  | "d", [o, l] => pure (.calldata o l)
  | "+", [a, b] => pure (.add a b)
  | "*", [a, b] => pure (.mul a b)
  | "f", [a] => pure (.frob a)
  | "s", [] => pure .seed
  | "h", [st, fr, upto] => pure (.hash st fr upto)
  | "a", st :: scalars => pure (.absorb st scalars)
  | "S", [] => pure .shakeSeed
  | "A", st :: scalars => pure (.shakeAbsorb st scalars)
  | "l", [h] => pure (.low h)
  | "w", [h, k] => pure (.wide h k)
  | "b", [v, sh, wd] => pure (.bits v sh wd)
  | "r", [k, n] => pure (.ringWeight k n)
  | _, _ => .error s!"a node: {ws}"

/-- A word of a claim. -/
def word (w : String) : Except String Evm.Word :=
  match w.toList with
  | 'n' :: r => match (String.ofList r).toNat? with
    | some i => .ok (.node i)
    | none => .error s!"a word: {w}"
  | 'd' :: r => match (String.ofList r).toNat? with
    | some i => .ok (.calldata i)
    | none => .error s!"a word: {w}"
  | 'c' :: r => .ok (.const (beNat (unhex (String.ofList r))))
  | _ => .error s!"a word: {w}"

/-- A claim's words: head, tail, answer, value, point. -/
def claim (ws : List String) : Except String Evm.Claim := do
  let h :: t :: o :: v :: point := ws | .error "a claim"
  pure ⟨← word h, ← word t, ← word o, ← point.mapM word, ← word v⟩

/-- The line `key …`, its other words. -/
def field (key : String) : List String → Except String (List String)
  | k :: rest => if k = key then .ok rest else .error s!"expected {key}, read {k}"
  | [] => .error s!"expected {key}"

/-- The count of a `key N` line and the `N` lines after it. -/
def block (key : String) (lines : List (List String)) :
    Except String (List (List String) × List (List String)) := do
  let line :: rest := lines | .error s!"expected {key}"
  let [n] ← nats (← field key line) | .error s!"{key} N"
  pure (rest.take n, rest.drop n)

/-- One number of a `key N` line. -/
def one (key : String) (lines : List (List String)) : Except String (Nat × List (List String)) := do
  let line :: rest := lines | .error s!"expected {key}"
  let [n] ← nats (← field key line) | .error s!"{key} N"
  pure (n, rest)

/-- The graph and the cases of a file. -/
def parse (text : String) : Except String (Evm.Graph × List (Bytes × Option Bytes)) := do
  let lines := ((text.splitOn "\n").map wordsOf).filter (· ≠ [])
  let (nodes, lines) ← block "nodes" lines
  let nodes ← nodes.mapM node
  let (kernels, lines) ← block "kernels" lines
  let kernels ← kernels.mapM nats
  let zero :: nonzero :: given :: lines := lines | .error "checks"
  let zero ← nats (← field "zero" zero)
  let nonzero ← nats (← field "nonzero" nonzero)
  let [givenAt, givenCount] ← nats (← field "given" given) | .error "given"
  let (claims, lines) ← block "claims" lines
  let claims ← claims.mapM claim
  let seed :: lines := lines | .error "seed"
  let [seed] ← field "seed" seed | .error "seed"
  let (seedLen, lines) ← one "seedLen" lines
  let (keyLen, lines) ← one "key" lines
  let (msgLen, lines) ← one "msg" lines
  let (inputLen, lines) ← one "inputLen" lines
  let (cases, _) ← block "cases" lines
  let cases ← cases.mapM fun
    | [d, o] => .ok (unhex d, if o = "-" then none else some (unhex o))
    | [o] => .ok ([], if o = "-" then none else some (unhex o))
    | _ => .error "a case"
  pure (⟨nodes.toArray, kernels.toArray, zero, nonzero, (givenAt, givenCount), claims, unhex seed, seedLen, keyLen,
    msgLen, inputLen⟩, cases)

end Test.EvmGraph

open Test.EvmGraph in
/-- Check every case of the file. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: evm-graph-diff FILE"; return 2
  match parse (← IO.FS.readFile path) with
  | .error e => IO.eprintln s!"evm-graph-diff: {e}"; return 2
  | .ok (graph, cases) =>
    let mut failed := 0
    for ((data, expected), i) in cases.zipIdx do
      if Spec.Evm.run graph data != expected then
        IO.println s!"FAIL case {i}"
        failed := failed + 1
    IO.println s!"evm-graph-diff: {graph.nodes.size} nodes, {cases.length - failed} of {cases.length} cases agree"
    return if failed = 0 then 0 else 1

end
