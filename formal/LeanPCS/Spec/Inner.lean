module

public import LeanPCS.Spec.Record
public import LeanPCS.Spec.Middle.Verifier

/-!
# M's recorded verifier

`crates/leanvm/rec/src/inner.rs` (`Recording::middle`, `claim_words`): M's verifier (`Spec.Middle.verify`) run on the
recording scalar at a layout. The recording is what π2's circuit is compiled from. `Data.lean` holds the layout of the
deployment, and `middle-graph-diff` compares this recording with the Rust's.
-/

@[expose] public section

namespace LeanPCS.Spec.Inner

open Spec.Field Spec.Record

/-- M's transcript name (`verifier::NAME`), which the seed hashes. -/
def name : Bytes := ascii "leanVM-middle-v1"

/-- A claim's words (`claim_words`). A root that the stream holds is the stream's two words at its offset. The fixed
root is two constant words, its first 32 bytes and then its last 8 bytes followed by zeros. Then the point and the
value. -/
def claimWords (nodes : Array Node) (fixed : Bytes) (claim : Middle.Claim Nat) : List Word :=
  let root := match nodes[claim.root.1]? with
    | some (.input at_ 16) => [Word.stream at_, .stream (at_ + 32)]
    | _ => [.const (wordNat (fixed.take 32)), .const (wordNat (fixed.drop 32 ++ List.replicate 24 0))]
  root ++ claim.point.map Word.node ++ [.node claim.value]

/-- **M's verifier recorded** (`Recording::middle`) at `layout`. The seed is node `0`, the public input's four words
are the next nodes. -/
def record (layout : Middle.Layout) : Graph :=
  let run : RecordM (List (Middle.Claim Nat)) := do
    let seed ← Sym.node .seed
    modify fun r ↦ { r with state := seed }
    Middle.verify layout (← (List.range 4).mapM fun k ↦ Sym.node (.statement k))
  match (run.run).run ⟨#[], {}, #[], #[], 0, 0, 0, #[]⟩ with
  | (.ok claims, r) =>
    ⟨r.nodes, r.zero.toList, [], r.kernels, claims.map (claimWords r.nodes layout.fixed), r.cursor, name⟩
  | (.error _, _) => default

/-- M's IV (`Setup::new`): the chain's state of the tag, the fixed root, the shape's bytes and the Keccak-256 digest of
the serialized circuit. -/
def iv (root shape circuitDigest : Bytes) : Bytes :=
  Id.run (Spec.Chain.chainStateWith keccakPerm (ascii "leanVM-middle-iv" ++ root ++ shape ++ circuitDigest))

end LeanPCS.Spec.Inner

end
