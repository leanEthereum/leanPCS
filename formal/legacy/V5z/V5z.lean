-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the aggregate of v5z's end theorems (`docs/membership/V5Z.md`, `docs/LEAN_V5Z_PLAN.md`).
import V5z.End

/-!
# `V5z`: v5z's end theorems in one library

`import V5z` brings the membership protocol's (v5z's) end statements under stable names, `V5z.End.*`
(`V5z/End.lean`), each a restatement of the theorem its library proves, with its axioms checked: knowledge
soundness (`Soundness5`), zero knowledge over plain WHIR (`ZK5End`), the contract is the verifier (`Evm5`), the
deployed pole condition (`Kc5Circuit`), completeness (`Completeness5`); completeness and zero knowledge on one coin
sampler and one prover run (`V5z/Coins.lean`), and the deployed ChaCha12 coins read from an ideal stream
(`V5z/Stream.lean`). Build: `formal/v5z-build.sh` (every v5z library, the executables, this one).
-/
