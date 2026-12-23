-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Transcribed from `crates/membership/quotient/src/v5z/{prover,layout}.rs` (`Randomness`, `masked_witness`,
-- `kernel_masks`): what of a proof is random. The fields are leanerVM's (`Statement/Field.lean`, branch `mumbai`,
-- commit 6175f1a0, MIT OR Apache-2.0).
import Statement.Field

/-!
# v5z's randomness

A v5z proof draws (`docs/membership/V5Z.md` §1–§2):

* the **padding rows**' words: row `usedRows + k` gets `X, Y, C` uniform and `V = Y + C + X C` (`pad k`);
* **`W`'s masks**: every word of the masked witness table that is not a data word (`maskW i`, `i` the table
  position; read only off the data positions, `Layout.lean`'s `MaskHA.isData`);
* **`T`'s masks** (the kernel layout with partner lanes, `ZK_PLAIN_WHIR.md` §9): at lane group `g` and in-lane
  position `x`, a multiple `μ κ` of `κ = (1, 0, 1, 1)` on the four `a = 0` limb slots (`muT g x`) and four words on
  the `a = 1` slots (`freeT g f x`, `f` the slot); read only where the layout masks (`MaskKer.masked`).

The Rust draws them from ChaCha12 keyed by a Keccak-256 KDF of a fresh seed (`Random.lean`: `RunCoins.ofKey`), a
CSPRNG; the theorems take them uniform. The fields are functions on `ℕ` (the executable prover reads them at the
positions the layouts name), not the finite types of `V5zCore.Coins5` (the abstract interface, the mask coordinates in
`V5zCore.wLayout`'s and `tLayout`'s order), so that one structure serves every circuit size; `Prover.lean`'s
`RunCoins.ofCoins5` reads `V5zCore.Coins5` at the deployed size.
-/

namespace PcsQuotient5

open LeanVM.Parameters

/-- **A v5z proof's randomness, as the executable prover reads it** (`Randomness`, `prover.rs`, and the masks `layout.rs` draws). -/
structure RunCoins where
  /-- Padding row `usedRows + k`'s `X, Y, C` (its `V` is the gate's: `Y + C + X C`). -/
  pad : ℕ → K × K × K
  /-- `W`'s word at table position `i`, wherever `i` is not a data position. -/
  maskW : ℕ → K
  /-- `T`'s `μ` at lane group `g`, in-lane position `x` (the multiple of `κ` on the `a = 0` slots). -/
  muT : ℕ → ℕ → K
  /-- `T`'s word at lane group `g`, `a = 1`, limb slot `f`, in-lane position `x`. -/
  freeT : ℕ → ℕ → ℕ → K

end PcsQuotient5

