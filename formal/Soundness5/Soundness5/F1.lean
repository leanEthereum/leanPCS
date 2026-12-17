-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from this repository's `formal/EndToEnd/Soundness/PcsF1.lean` (`StackRel`) to v5z's witness table.
import Soundness5.Extractor
import Kc5Circuit.Deployed
import Kc5.Protocol
import WhirBridge.Pcs

/-!
# What a satisfying first message must spell (v5z)

The extractor (`PcsQuotient5.secretOfStack5`) reads a candidate stack (`2^26` words) as `W`: its data at
`h = 1, a = 0` are `ũ`'s and `ṽ`'s novel-basis coefficients, `Domain.values` takes them to the cells, and the input
rows' `V` cells are the secret's bits. **`StackRel5 P readW`**: a stack whose read first message (`readW`, `W`'s
column read as `formal/Kc5`'s `(ũ, ṽ)`) satisfies `Kc5`'s relation for the statement's pinned values
(`Kc5Deployed.stmtOf`) spells a secret of the statement.
-/

namespace Soundness5

open LeanVM.Parameters LeanVM.Protocol WhirBridge WhirBridge.Pcs

/-- **A satisfying first message spells a secret** (v5z). -/
def StackRel5 (P : V5zCore.Kc5.Params K) (readW : Column 26 → Kc5.Msg₁ P) : Prop :=
  ∀ (stmt : PcsQuotient.Statement) (st : Vector K (2 ^ 26)),
    P.Sat (Kc5Deployed.stmtOf stmt) (Kc5.cells P (readW ⟨st⟩).1) →
      PcsQuotient.Relation stmt (PcsQuotient5.secretOfStack5 PcsBridge5.halfCircuit22 st)

end Soundness5
