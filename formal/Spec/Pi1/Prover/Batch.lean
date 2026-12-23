module

public import Spec.Pi1.Prover.Writer
public import Spec.Pi1.Verifier

/-!
# π1-rec4's prover: the combined claims and the batching sumcheck

`crates/leanvm/univariate/src/verifier.rs` (`reduce_combined`, `expand_ring`) and
`crates/leanvm/univariate/src/prover/{weight,batch}.rs` (`Weight::new`, `prove_pairs`) and `prove.rs` steps 8–9: the
combined claims, as the verifier makes them on the stream so far; each claim's weight on its stack; the paired
batching sumcheck (two variables a round, narrow challenges), then the stacks' values at its point.

STUB(WP-π1c fork B): `combinedOn` and `batchProve` are placeholders.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters LeanVM.Semantics

/-- **The combined claims, the stacks' layouts, the ring switch's map and `λ`**, as the verifier makes them over `π`
on the stream so far from the seed (`reduce_combined`: it reads nothing after the late draw), or `none` if it
rejects. STUB. -/
def combinedOn {m : Type → Type} [Monad m] (_π : KeccakState → m KeccakState) (_shape : Shape) (_seed : Bytes)
    (_publicInput _stream : Bytes) :
    m (Option (List (Commitment × Combined E) × List (Commitment × StackLayout) × List E × E)) :=
  pure none

/-- **The batching sumcheck** (`prove_pairs`) over `π` on the combined claims with `λ`, each claim's stack's words
given: its rounds written, then the stacks' values at its point; the point and the values, or `none`. STUB. -/
def batchProve {m : Type → Type} [Monad m] (_π : KeccakState → m KeccakState)
    (_combined : List (Commitment × Combined E)) (_layouts : List (Commitment × StackLayout)) (_ringMap : List E)
    (_lambda : E) (_stacks : Commitment → Array K) : WriterM m (Option (List E × List E)) :=
  pure none

end Spec.Pi1

end
