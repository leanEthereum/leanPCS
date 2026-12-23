-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the private emulation of the experiment, run in the model with its calls logged, as one implementation.
import SE5.Couple

/-!
# The emulation, logged, in the model: one implementation

Knowledge soundness's experiment runs its adversary (the private emulation of `seProg`, `layerF`) with its calls
logged against the lazily sampled permutation; with the coins left out, that is `loggedRandomPermutationOracles`
(`LeanVM.logged_run`). With the record (`shadow`) inside `seProg`, a query of the free program passes through three
layers. **`fz`** is the three on one query; **`fuse`**: the three layers on a program are `fz` on it.
-/

namespace V5z.SE

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open V5z.Multi
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- **The two outer layers on a free program**: the emulation (`layerF`), then the lazily sampled permutation with
its calls of `π`, `π⁻¹` logged (`loggedRandomPermutationOracles`). -/
def C2 {α : Type} (W : OracleComp FSpec α) (l : Layer) (s : PE × LeanVM.PermutationTranscript) :
    ProbComp ((α × Layer) × (PE × LeanVM.PermutationTranscript)) :=
  (simulateQ LeanVM.loggedRandomPermutationOracles ((simulateQ layerF W).run l)).run s

theorem C2_pure {α : Type} (a : α) (l : Layer) (s : PE × LeanVM.PermutationTranscript) :
    C2 (pure a) l s = pure ((a, l), s) := by
  simp [C2]

theorem C2_bind {α β : Type} (W : OracleComp FSpec α) (f : α → OracleComp FSpec β) (l : Layer)
    (s : PE × LeanVM.PermutationTranscript) :
    C2 (W >>= f) l s = C2 W l s >>= fun z ↦ C2 (f z.1.1) z.1.2 z.2 := by
  simp only [C2, simulateQ_bind, StateT.run_bind]

theorem C2_map {α β : Type} (g : α → β) (W : OracleComp FSpec α) (l : Layer) (s : PE × LeanVM.PermutationTranscript) :
    C2 (g <$> W) l s = (fun z ↦ ((g z.1.1, z.1.2), z.2)) <$> C2 W l s := by
  simp only [C2, simulateQ_map, StateT.run_map]

/-- The fused state: the record, the emulation's layer, the permutation's edges and the logged calls. -/
abbrev FS : Type := Sh × Layer × (PE × LeanVM.PermutationTranscript)

/-- **The three layers on one query.** -/
def fz : QueryImpl FSpec (StateT FS ProbComp) := fun q ↦ StateT.mk fun st ↦
  (fun z ↦ (z.1.1.1, (z.1.1.2, z.1.2, z.2))) <$> C2 ((shadow q).run st.1) st.2.1 st.2.2

/-- **The three layers on a program are `fz` on it.** -/
theorem fuse {α : Type} (P : OracleComp FSpec α) (st : FS) :
    C2 ((simulateQ shadow P).run st.1) st.2.1 st.2.2 =
      (fun w ↦ (((w.1, w.2.1), w.2.2.1), w.2.2.2)) <$> (simulateQ fz P).run st := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure a =>
    rcases st with ⟨sh, l, s⟩
    simp [C2_pure]
  | query_bind q k ih =>
    rcases st with ⟨sh, l, s⟩
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, C2_bind, map_bind]
    simp only [fz, StateT.run_mk, bind_map_left]
    refine bind_congr fun z ↦ ?_
    exact ih z.1.1.1 (z.1.1.2, z.1.2, z.2)

end

end V5z.SE
