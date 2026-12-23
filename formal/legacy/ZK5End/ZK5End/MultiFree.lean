-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (several proofs): the simulator as a free program, the distinguisher with its requests flattened into
-- one, the simulator's world with a ghost (`trueG`), and the private emulation of the programming (`layerF`,
-- `emulF`). The private lookup is `PlainZkTable.Emulate`'s and `EmulateShadow`'s, with a log for each direction.
import ZK5End.MultiSim

/-!
# The simulator as a free program, and its programming emulated

* **`FSpec`**: the model's oracles, **programming** a list of edges (`progQ V`), and a **mark** (`markQ`, the start
  of a simulated proof). `simFree stmt = simulatorG freeOps circuit5 stmt` (each operation one query, the coin draws
  lifted). **`flat X`**: a distinguisher of several proofs with every request in the relation replaced by a mark and
  `simFree`.
* **The simulator's world** (`trueF`): `progOracle`, the programming prepended to the programmed edges, the mark
  free. **`simulateQ_trueF_simFree`**: `simFree` run there is `simulator5`; **`trueMulti_eq`**: the ideal world's
  answers are `flat`'s run there.
* **With a ghost** (`trueG`): at a mark, the state's edges are recorded (`ref`) and the inverse calls' edges reset
  (`invNew`); a programming sets a **flag** if one of its edges has its input an input of `ref` or `invNew`, or its
  output an output of `ref` or of the state's own edges (`badProg`). **`proj_trueG`**: the ghost changes nothing.
* **The private emulation** (`layerF`, a model computation keeping its own state `Layer`): a forward call answered
  from its log of forward answers `Lf`, else the edges it programmed `V`, else passed on to `π` (the answer logged
  in `Lf`); an inverse call likewise with its log of inverse answers `Li`; a programming kept in `V`; a mark free.
  **`emulRun X`**: `flat X` run so, a computation of the model. **`run_emulRun`**: run in the simulator's model from
  `(E, P₀)`, it is `emulF P₀` (the same on the edges, `P₀` fixed).
-/

namespace V5z.Multi

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open V5z.StepWT (MH simHom)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-! ### The free spec -/

/-- Programming a list of edges. -/
abbrev ProgSpec : OracleSpec PE := PE →ₒ Unit

/-- A mark. -/
abbrev MarkSpec : OracleSpec Unit := Unit →ₒ Unit

/-- **The free spec**: the model's oracles, programming, a mark. -/
abbrev FSpec := RandomPermutationOracles + (ProgSpec + MarkSpec)

/-- The model's oracles in the free spec. -/
def rpoLift : QueryImpl RandomPermutationOracles (OracleComp FSpec) := fun q ↦ liftM (FSpec.query (.inl q))

/-- A programming query. -/
def progQ (V : PE) : OracleComp FSpec Unit := liftM (FSpec.query (.inr (.inl V)))

/-- A mark. -/
def markQ : OracleComp FSpec Unit := liftM (FSpec.query (.inr (.inr ())))

/-- **The simulator's operations as queries.** -/
def freeOps : SimOps (OracleComp FSpec) where
  F x := rpoLift (.inr (.forward x))
  ys N := simulateQ rpoLift (sampleYs N)
  table L claim z a := simulateQ rpoLift (fakeTable L claim z a)
  coin := simulateQ rpoLift coinE
  prog V := progQ V

/-- **The simulator as a free program.** -/
def simFree (stmt : Statement) : OracleComp FSpec (Option Proof5) := simulatorG freeOps circuit5 stmt

open Classical in
/-- A distinguisher's queries as free programs: the model's passed on; a request in the relation a mark and
`simFree` on its statement, `none` outside the relation. -/
def flatImpl : QueryImpl MultiSpec (OracleComp FSpec)
  | .inl q => rpoLift q
  | .inr r => if Relation r.1 r.2 then markQ >>= fun _ ↦ simFree r.1 else pure none

/-- **A distinguisher of several proofs, flattened.** -/
def flat {α : Type} (X : OracleComp MultiSpec α) : OracleComp FSpec α := simulateQ flatImpl X

/-- The cost counting the calls of `π`, `π⁻¹` in the free spec. -/
def costPiF : FSpec.Domain → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 0

/-- The cost counting the programmed edges in the free spec. -/
def costProgF : FSpec.Domain → ℕ
  | .inr (.inl V) => V.length
  | _ => 0

/-! ### The simulator's world -/

/-- **The simulator's world on the free spec**: `progOracle`, the programming prepended, the mark free. -/
def trueF : QueryImpl FSpec (StateT SimState ProbComp)
  | .inl q => progOracle q
  | .inr (.inl V) => modify fun s ↦ (s.1, V ++ s.2)
  | .inr (.inr _) => pure ()

open Classical in
/-- **The ideal world's answers from a state** (`idealImpl simulator5 progOracle`). -/
def trueMulti : QueryImpl MultiSpec (StateT SimState ProbComp) := idealImpl simulator5 progOracle

theorem trueF_comp_rpoLift : trueF ∘ₛ rpoLift = progOracle := by
  funext q
  simp [QueryImpl.apply_compose, rpoLift, trueF]

theorem trueOps_eq : freeOps.map (simHom trueF) = trueOps := by
  have h : ∀ {α : Type} (X : OracleComp RandomPermutationOracles α),
      simulateQ trueF (simulateQ rpoLift X) = liftSim X := fun X ↦ by
    rw [← QueryImpl.simulateQ_compose, trueF_comp_rpoLift]
    rfl
  simp only [SimOps.map, freeOps, simHom, trueOps, h, simCoinE]
  congr 1

/-- **`simFree` run in the simulator's world is `simulator5`.** -/
theorem simulateQ_trueF_simFree (stmt : Statement) : simulateQ trueF (simFree stmt) = simulator5 stmt := by
  rw [simulator5_eq_G, simFree, show simulateQ trueF (simulatorG freeOps circuit5 stmt) =
    (simHom trueF).app (simulatorG freeOps circuit5 stmt) from rfl, simulatorG_hom, trueOps_eq]

/-- **The ideal world's answers are the flattened distinguisher's, run in the simulator's world.** -/
theorem trueMulti_eq {α : Type} (X : OracleComp MultiSpec α) : simulateQ trueMulti X = simulateQ trueF (flat X) := by
  rw [flat, ← QueryImpl.simulateQ_compose]
  congr 1
  funext q
  rcases q with q | r
  · simp [trueMulti, idealImpl, QueryImpl.apply_compose, flatImpl, rpoLift, trueF]
  · simp only [trueMulti, idealImpl, QueryImpl.apply_compose, flatImpl]
    split
    · simp [markQ, trueF, simulateQ_trueF_simFree]
    · simp

/-! ### The ghost -/

/-- **The ghost**: the edges at the last mark, the inverse calls' edges since, a flag. -/
structure Ghost where
  ref : PE
  invNew : PE
  flag : Bool

/-- **A bad programming**: one of the edges `V` has its input an input of `ref` or `invNew`, or its output an
output of `ref` or of the state's edges `E`. -/
def badProg (V ref invNew E : PE) : Prop :=
  ∃ e ∈ V, e.1 ∈ (ref ++ invNew).map Prod.fst ∨ e.2 ∈ (ref ++ E).map Prod.snd

open Classical in
/-- **The simulator's world with the ghost.** -/
def trueG : QueryImpl FSpec (StateT (SimState × Ghost) ProbComp)
  | .inl (.inl n) => StateT.mk fun s ↦ (fun u ↦ (u, s)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))
  | .inl (.inr (.forward x)) => StateT.mk fun s ↦
      (fun p ↦ (p.1, ((p.2, s.1.2), s.2))) <$> (MerkleHide.permWith s.1.2 (.forward x)).run s.1.1
  | .inl (.inr (.inverse y)) => StateT.mk fun s ↦
      (fun p ↦ (p.1, ((p.2, s.1.2), { s.2 with invNew := (p.1, y) :: s.2.invNew }))) <$>
        (MerkleHide.permWith s.1.2 (.inverse y)).run s.1.1
  | .inr (.inl V) => StateT.mk fun s ↦
      pure ((), ((s.1.1, V ++ s.1.2), { s.2 with flag := s.2.flag || decide (badProg V s.2.ref s.2.invNew s.1.1) }))
  | .inr (.inr _) => StateT.mk fun s ↦ pure ((), (s.1, { s.2 with ref := s.1.1 ++ s.1.2, invNew := [] }))

theorem proj_trueG_step (q : FSpec.Domain) (s : SimState) (g : Ghost) :
    Prod.map id Prod.fst <$> (trueG q).run (s, g) = (trueF q).run s := by
  rcases q with (n | (x | y)) | (V | u)
  · simp only [trueG, trueF, progOracle, StateT.run_mk, Functor.map_map]
    rfl
  · simp only [trueG, trueF, progOracle, StateT.run_mk, Functor.map_map]
    rfl
  · simp only [trueG, trueF, progOracle, StateT.run_mk, Functor.map_map]
    rfl
  · simp only [trueG, trueF, StateT.run_mk, map_pure]
    rfl
  · simp only [trueG, trueF, StateT.run_mk, map_pure, StateT.run_pure]
    rfl

/-- **The ghost changes nothing.** -/
theorem proj_trueG {α : Type} (Z : OracleComp FSpec α) (s : SimState) (g : Ghost) :
    Prod.map id Prod.fst <$> (simulateQ trueG Z).run (s, g) = (simulateQ trueF Z).run s := by
  induction Z using OracleComp.inductionOn generalizing s g with
  | pure a => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    rw [← proj_trueG_step q s g, bind_map_left]
    exact bind_congr fun z ↦ ih z.1 z.2.1 z.2.2

/-! ### The private emulation -/

/-- **The emulation's own state**: its log of forward answers, of inverse answers, the edges it programmed. -/
structure Layer where
  Lf : PE
  Li : PE
  V : PE

/-- The empty layer. -/
def Layer.empty : Layer := ⟨[], [], []⟩

/-- **The private emulation**, a computation of the model with its own state. -/
def layerF : QueryImpl FSpec (StateT Layer (OracleComp RandomPermutationOracles))
  | .inl (.inl n) => StateT.mk fun l ↦ (fun u ↦ (u, l)) <$> liftM (RandomPermutationOracles.query (.inl n))
  | .inl (.inr (.forward x)) => StateT.mk fun l ↦
      match forwardLookup l.Lf x with
      | some y => pure (y, l)
      | none => match forwardLookup l.V x with
        | some y => pure (y, l)
        | none => (fun y ↦ (y, { l with Lf := (x, y) :: l.Lf })) <$>
            liftM (RandomPermutationOracles.query (.inr (.forward x)))
  | .inl (.inr (.inverse y)) => StateT.mk fun l ↦
      match inverseLookup l.Li y with
      | some x => pure (x, l)
      | none => match inverseLookup l.V y with
        | some x => pure (x, l)
        | none => (fun x ↦ (x, { l with Li := (x, y) :: l.Li })) <$>
            liftM (RandomPermutationOracles.query (.inr (.inverse y)))
  | .inr (.inl V) => StateT.mk fun l ↦ pure ((), { l with V := V ++ l.V })
  | .inr (.inr _) => StateT.mk fun l ↦ pure ((), l)

/-- **The emulated run of a distinguisher of several proofs**: a computation of the model. -/
def emulRun {α : Type} (X : OracleComp MultiSpec α) : OracleComp RandomPermutationOracles α :=
  (simulateQ layerF (flat X)).run' Layer.empty

/-- **The emulation run in the simulator's model, on the edges**, the programmed edges `P₀` fixed. -/
def emulF (P₀ : PE) : QueryImpl FSpec (StateT (Layer × PE) ProbComp)
  | .inl (.inl n) => StateT.mk fun s ↦ (fun u ↦ (u, s)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))
  | .inl (.inr (.forward x)) => StateT.mk fun s ↦
      match forwardLookup s.1.Lf x with
      | some y => pure (y, s)
      | none => match forwardLookup s.1.V x with
        | some y => pure (y, s)
        | none => (fun p ↦ (p.1, ({ s.1 with Lf := (x, p.1) :: s.1.Lf }, p.2))) <$>
            (MerkleHide.permWith P₀ (.forward x)).run s.2
  | .inl (.inr (.inverse y)) => StateT.mk fun s ↦
      match inverseLookup s.1.Li y with
      | some x => pure (x, s)
      | none => match inverseLookup s.1.V y with
        | some x => pure (x, s)
        | none => (fun p ↦ (p.1, ({ s.1 with Li := (p.1, y) :: s.1.Li }, p.2))) <$>
            (MerkleHide.permWith P₀ (.inverse y)).run s.2
  | .inr (.inl V) => StateT.mk fun s ↦ pure ((), ({ s.1 with V := V ++ s.1.V }, s.2))
  | .inr (.inr _) => StateT.mk fun s ↦ pure ((), s)

theorem run_layerF_step (P₀ : PE) (q : FSpec.Domain) (l : Layer) (E : PE) :
    (simulateQ progOracle ((layerF q).run l)).run (E, P₀) =
      (fun z ↦ ((z.1, z.2.1), (z.2.2, P₀))) <$> (emulF P₀ q).run (l, E) := by
  rcases q with (n | (x | y)) | (V | u)
  · simp only [layerF, emulF, StateT.run_mk, simulateQ_map, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_map, Functor.map_map]
    simp only [progOracle, StateT.run_mk, Functor.map_map]
    rfl
  · simp only [layerF, emulF, StateT.run_mk]
    rcases forwardLookup l.Lf x with _ | y
    · rcases forwardLookup l.V x with _ | y
      · simp only [simulateQ_map, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
          StateT.run_map, progOracle, StateT.run_mk, Functor.map_map]
      · simp
    · simp
  · simp only [layerF, emulF, StateT.run_mk]
    rcases inverseLookup l.Li y with _ | x
    · rcases inverseLookup l.V y with _ | x
      · simp only [simulateQ_map, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
          StateT.run_map, progOracle, StateT.run_mk, Functor.map_map]
      · simp
    · simp
  · simp [layerF, emulF]
  · simp [layerF, emulF]

/-- **The emulation in the simulator's model is `emulF`.** -/
theorem run_layerF {α : Type} (P₀ : PE) (Z : OracleComp FSpec α) (l : Layer) (E : PE) :
    (simulateQ progOracle ((simulateQ layerF Z).run l)).run (E, P₀) =
      (fun z ↦ ((z.1, z.2.1), (z.2.2, P₀))) <$> (simulateQ (emulF P₀) Z).run (l, E) := by
  induction Z using OracleComp.inductionOn generalizing l E with
  | pure a => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind]
    rw [run_layerF_step, bind_map_left, map_bind]
    exact bind_congr fun z ↦ ih z.1 z.2.1 z.2.2

/-- **`emulRun` in the simulator's model**: its output is `emulF`'s. -/
theorem run'_emulRun {α : Type} (X : OracleComp MultiSpec α) (E P₀ : PE) :
    (liftSim (emulRun X)).run' (E, P₀) = Prod.fst <$> (simulateQ (emulF P₀) (flat X)).run (Layer.empty, E) := by
  unfold emulRun liftSim
  rw [StateT.run'_eq, StateT.run'_eq, simulateQ_map, StateT.run_map, run_layerF, Functor.map_map,
    Functor.map_map]

end

end V5z.Multi
