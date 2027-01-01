module

public import Spec.Record
public import Spec.Pi1.Verifier

/-!
# π1's recorded verifier

`crates/leanvm/rec_2/src/inner.rs` (`Recording::pi1`, `claim_words`): π1's verifier (`Spec.Pi1.verify`) run on the
recording scalar at a layout. The recording is what π2's circuit is compiled from. `Data.lean` holds the layout of the
deployment, and `pi1-graph-diff` compares this recording with the Rust's.
-/

@[expose] public section

namespace Spec.Inner

open LeanVM.Parameters Spec.Record
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- π1's transcript name (`verifier::NAME`), which the seed hashes. -/
def name : Bytes := ascii "leanVM-middle-v1"

/-- A claim's words (`claim_words`). A root that the stream holds is the stream's two words at its offset. The fixed
root is two constant words, its first 32 bytes and then its last 8 bytes followed by zeros. Then the point and the
value. -/
def claimWords (nodes : Array Node) (fixed : Bytes) (claim : Pi1.Claim Nat) : List Word :=
  let root := match nodes[claim.root.1]? with
    | some (.input at_ 16) => [Word.stream at_, .stream (at_ + 32)]
    | _ => [.const (wordNat (fixed.take 32)), .const (wordNat (fixed.drop 32 ++ List.replicate 24 0))]
  root ++ claim.point.map Word.node ++ [.node claim.value]

/-- **π1's verifier recorded** (`Recording::pi1`) at `layout`. The seed is node `0`, the public input's four words
are the next nodes. -/
def record (layout : Pi1.Layout) : Graph :=
  let run : RecordM (List (Pi1.Claim Nat)) := do
    let seed ← Sym.node .seed
    modify fun r ↦ { r with state := seed }
    Pi1.verify layout (← (List.range 4).mapM fun k ↦ Sym.node (.statement k))
  match (run.run).run ⟨#[], {}, #[], #[], 0, 0, 0, #[]⟩ with
  | (.ok claims, r) =>
    ⟨r.nodes, r.zero.toList, [], r.kernels, claims.map (claimWords r.nodes layout.fixed), r.cursor, name⟩
  | (.error _, _) => default

/-- π1's IV (`Setup::new`): the chain's state of the tag, the fixed root, the shape's bytes and the Keccak-256 digest of
the serialized circuit. -/
def iv (root shape circuitDigest : Bytes) : Bytes :=
  Id.run (Spec.Chain.chainStateWith keccakPerm (ascii "leanVM-middle-iv" ++ root ++ shape ++ circuitDigest))

end Spec.Inner

end
