import Test.Fast.Chain
import Test.Hex
import Test.Common
import Test.Capacity

/-!
# `middle-graph-diff`: M's recorded verifier against the Rust's

Reads the vectors `crates/leanvm/rec/tests/lean_middle_data.rs` writes (`LEAN_MIDDLE_OUT`): the Rust's recording of
M's verifier at the deployed layout (`middle.graph`) and one honest run (`middle.run`: the public input, M's stream and
its three claims). It checks that the Lean recording at the deployed fixed root
(`Spec.Inner.graph Spec.Inner.fixedRoot`) is the Rust's (the nodes, the checks, the claims' words, the stream's length,
the name and the IV), and that the recorded graph run on the honest stream at Keccak-f[1600] gives the Rust's claims.
With `xmss`, it checks the recording of the deployment at the capacity (`Test.Capacity`) at its fixed root.

`lake exe middle-graph-diff middle.graph middle.run [xmss]`
-/

open LeanPCS

open Spec Spec.Record Test

namespace MiddleGraph

def words (l : String) : List String := (l.splitOn " ").filter (· ≠ "")

def parseNode : List String → Option Node
  | ["C", a, b, c] => some (.const a.toNat!.toUInt64 b.toNat!.toUInt64 c.toNat!.toUInt64)
  | ["S", k] => some (.statement k.toNat!)
  | ["I", o, n] => some (.input o.toNat! n.toNat!)
  | ["A", a, b] => some (.add a.toNat! b.toNat!)
  | ["M", a, b] => some (.mul a.toNat! b.toNat!)
  | ["D"] => some .seed
  | ["H", s, f, t] => some (.hash s.toNat! f.toNat! t.toNat!)
  | ["L", h] => some (.low h.toNat!)
  | ["V", h, k] => some (.wide h.toNat! k.toNat!)
  | ["B", v, s, w] => some (.bits v.toNat! s.toNat! w.toNat!)
  | _ => none

def parseWord (w : String) : Word :=
  let rest := String.ofList (w.toList.drop 1)
  match w.front with
  | 'n' => .node rest.toNat!
  | 'c' => .const (hexNat rest)
  | _ => .stream rest.toNat!

/-- The Rust's recording (`graph_text`), with its name and IV. -/
def parseGraph (lines : Array String) : Graph × Bytes × Bytes := Id.run do
  let mut g : Graph := default
  let mut name : Bytes := []
  let mut iv : Bytes := []
  for l in lines do
    match words l with
    | ["name", h] => name := unhex h
    | ["iv", h] => iv := unhex h
    | ["stream_len", n] => g := { g with streamLen := n.toNat! }
    | "zero" :: _ :: rest => g := { g with zero := rest.map String.toNat! }
    | "nonzero" :: _ :: rest => g := { g with nonzero := rest.map String.toNat! }
    | "call" :: _ :: rest => g := { g with calls := g.calls ++ [rest.map parseWord] }
    | ws => if let some n := parseNode ws then g := { g with nodes := g.nodes.push n }
  return (g, name, iv)

/-- The value of key `k` in a run's lines, and its claims. -/
def parseRun (lines : Array String) : (String → Bytes) × List Bytes :=
  let pairs := lines.toList.filterMap fun l ↦ match words l with
    | [k, v] => some (k, v)
    | _ => none
  (fun k ↦ unhex (((pairs.find? (·.1 == k)).map (·.2)).getD ""),
    (pairs.filter (·.1 == "claim")).map fun (_, c) ↦ unhex c)

def check (what : String) (ok : Bool) : IO Bool := do
  IO.println s!"  {if ok then "ok  " else "FAIL"} {what}"
  return ok

end MiddleGraph

open MiddleGraph in
def main (args : List String) : IO UInt32 := do
  let (graphPath, runPath, lean, leanIv) ← match args with
    | [graphPath, runPath] =>
      pure (graphPath, runPath, Spec.Inner.graph Spec.Inner.fixedRoot, Spec.Inner.ivAt Spec.Inner.fixedRoot)
    | [graphPath, runPath, "xmss"] =>
      let k := Test.Capacity.data
      pure (graphPath, runPath, k.graph k.fixedRoot, k.ivAt k.fixedRoot)
    | _ =>
      IO.println "usage: middle-graph-diff middle.graph middle.run [xmss]"
      return 1
  let (rust, name, iv) := parseGraph (← IO.FS.lines graphPath)
  let (field, claims) := parseRun (← IO.FS.lines runPath)
  IO.println s!"{graphPath}: {rust.nodes.size} nodes, {rust.calls.length} claims, stream {rust.streamLen} bytes"
  let results ← [
    check s!"the nodes ({lean.nodes.size})" (lean.nodes == rust.nodes),
    check "the zero and nonzero checks" (lean.zero == rust.zero && lean.nonzero == rust.nonzero),
    check "the claims' words" (lean.calls == rust.calls),
    check "the stream's length" (lean.streamLen == rust.streamLen),
    check "the name" (lean.name == name),
    check "the IV of the fixed root, the shape and the circuit" (iv == leanIv),
    check "the graph run on the honest stream gives the Rust's claims"
      (lean.run iv (field "public") (field "stream") == some claims)].mapM id
  Test.verdict "middle-graph-diff" [("graph", rust.nodes.size), ("claims", claims.length)]
    (results.filter (!·)).length
