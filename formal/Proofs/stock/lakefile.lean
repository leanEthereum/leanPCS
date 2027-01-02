import Lake
open Lake DSL

package «eip-stock» where
  packagesDir := "../../.packages"
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩, ⟨`pp.unicode.fun, true⟩,
    ⟨`weak.linter.unreachableTactic, false⟩, ⟨`weak.linter.unnecessarySeqFocus, false⟩,
    ⟨`linter.extra.unreachableTactic, true⟩, ⟨`linter.extra.unnecessarySeqFocus, true⟩]

require «eip-chain» from "../chain"

@[default_target]
lean_lib Stock where
  roots := #[`Stock]
  globs := #[.one `Stock, .submodules `Stock]
