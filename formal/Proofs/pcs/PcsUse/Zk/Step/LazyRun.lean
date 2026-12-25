module

public import PcsUse.Zk.Hybrids

/-!
# The run of the Merkle-lazy game's oracles, a call at a time

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/Fresh.lean` (vendored in
`formal/Proofs/lean_vm`).

The Merkle-lazy game runs against the indifferentiability simulator over two lazily sampled
random oracles, `H` and `F` (`lazyImpl plainBase`).

* `runS`: the run of a computation from a state of the simulator and a cache; `runS_bind`,
  `runS_pure`, `runS_map`, `runS_query`, `runS_query_inl`: the run of a bind, a value, a map and a
  query.
* `simStep`: the simulator's answer to a call of `π` or `π⁻¹`.
* `runS_hash`, `runS_perm`, `runS_note`, `runS_program`, `runS_coin`, `runS_liftCoins`: the run of
  each call of the game.
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec

/-! ## The run -/

/-- The run of a computation of the Merkle-lazy game's oracles from the states of the two random
oracles. -/
noncomputable abbrev runS {α : Type} (x : OracleComp LSpec α) (s : RomSim) (c : RomCache) :
    ProbComp ((α × RomSim) × RomCache) :=
  ((simulateQ (lazyImpl plainBase) x).run s).run c

/-- `runS` of a bind runs the first part, then the second from the states it left. -/
theorem runS_bind {α β : Type} (x : OracleComp LSpec α) (f : α → OracleComp LSpec β) (s : RomSim)
    (c : RomCache) :
    runS (x >>= f) s c = runS x s c >>= fun w ↦ runS (f w.1.1) w.1.2 w.2 := by
  simp only [runS, simulateQ_bind, StateT.run_bind]

/-- `runS` of `pure a` returns `a` and keeps the states. -/
theorem runS_pure {α : Type} (a : α) (s : RomSim) (c : RomCache) :
    runS (pure a) s c = pure ((a, s), c) := by
  simp only [runS, simulateQ_pure, StateT.run_pure]

/-- `runS` commutes with `map`. -/
theorem runS_map {α β : Type} (f : α → β) (x : OracleComp LSpec α) (s : RomSim) (c : RomCache) :
    runS (f <$> x) s c = (fun w ↦ ((f w.1.1, w.1.2), w.2)) <$> runS x s c := by
  simp only [runS, simulateQ_map, StateT.run_map]

/-- The run of one query is its implementation's. -/
theorem runS_query (t : LSpec.Domain) (s : RomSim) (c : RomCache) :
    runS (liftM (LSpec.query t)) s c = ((lazyImpl plainBase t).run s).run c := by
  simp only [runS, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]

/-- A call of `ZSpec`: the indifferentiability simulator over the two random oracles. -/
theorem runS_query_inl (t : ZSpec.Domain) (s : RomSim) (c : RomCache) :
    runS (liftM (LSpec.query (.inl t))) s c =
      (simulateQ HFS.romImpl
        ((simulateQ (Common.advImpl2 Common.padding320) (toRSpec t)).run s)).run c := by
  simp [runS, lazyImpl, plainBase]

/-! ## The simulator's step -/

/-- **The simulator's answer** to a call of `π` or `π⁻¹`, against the two random oracles. -/
noncomputable abbrev simStep (q : Common.PermutationQuery Common.KState320) (s : RomSim)
    (c : RomCache) : ProbComp ((Common.KState320 × RomSim) × RomCache) :=
  (simulateQ HFS.romImpl
    ((Common.simulator2 (Msg := Bytes) Common.padding320 q).run s)).run c

/-! ## One call -/

/-- **A call of SHAKE256-320** is a step of the random oracle `H` at the input of the hash for
the data, the simulator untouched. -/
theorem runS_hash (data : Bytes) (s : RomSim) (c : RomCache) :
    runS (lazyOps.hash data) s c =
      (fun w ↦ ((digest320Equiv.symm w.1, s), w.2)) <$>
        Common.roStep (hs := HFS) (.inl (hKey data)) c := by
  rw [show lazyOps.hash data = liftM (LSpec.query (.inl (.inr (.inl data)))) from rfl,
    runS_query]
  simp only [lazyImpl, plainBase, toRSpec, StateT.run_mk, simulateQ_map, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, Common.advImpl2, StateT.run_map,
    StateT.run_monadLift, monadLift_self, Common.run_hq, bind_pure_comp, Functor.map_map]
  rfl

/-- **A call of `π` or `π⁻¹`** is the simulator's step on the bytes of the state. -/
theorem runS_permQuery (q : Common.PermutationQuery KeccakState) (s : RomSim) (c : RomCache) :
    runS (liftM (LSpec.query (.inl (.inr (.inr q))))) s c =
      (fun w ↦ ((state320Equiv.symm w.1.1, w.1.2), w.2)) <$>
        simStep (RpmVcv.mapQ state320Equiv q) s c := by
  rw [runS_query]
  simp only [lazyImpl, plainBase, toRSpec, StateT.run_mk, simulateQ_map, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, Common.advImpl2, StateT.run_map]

/-- **A call of `π`** is the simulator's step on the bytes of the state. -/
theorem runS_perm (x : KeccakState) (s : RomSim) (c : RomCache) :
    runS (lazyOps.perm x) s c =
      (fun w ↦ ((state320Equiv.symm w.1.1, w.1.2), w.2)) <$>
        simStep (.forward (state320Equiv x)) s c :=
  runS_permQuery (.forward x) s c

/-- **Recording the leaves of a planted tree** changes nothing. -/
theorem runS_note (leaves : List Bytes) (s : RomSim) (c : RomCache) :
    runS (lazyOps.note leaves) s c = pure (((), s), c) := by
  rw [show lazyOps.note leaves = liftM (LSpec.query (.inr (.inr leaves))) from rfl, runS_query]
  simp [lazyImpl, plainBase]

/-- **Programming `H` at a point** writes the answer in the cache, at the input of the hash for
the point. -/
theorem runS_program (data : Bytes) (digest : Digest320) (s : RomSim) (c : RomCache) :
    runS (lazyOps.program data digest) s c =
      pure (((), s), c.cacheQuery (.inl (hKey data)) (digest320Equiv digest)) := by
  rw [show lazyOps.program data digest = liftM (LSpec.query (.inr (.inl (data, digest)))) from rfl,
    runS_query]
  simp [lazyImpl, plainBase]

/-- A coin of the game is a uniform draw, the states untouched. -/
theorem runS_coin (n : Nat) (s : RomSim) (c : RomCache) :
    runS (liftM (LSpec.query (.inl (.inl n)))) s c = (fun i ↦ ((i, s), c)) <$> $[0..n] := by
  rw [runS_query]
  simp only [lazyImpl, toRSpec, StateT.run_mk, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, Common.advImpl2, StateT.run_monadLift, monadLift_self,
    plainBase, bind_pure_comp]
  rfl

/-- **Coins** are drawn as they are, the states untouched. -/
theorem runS_liftCoins {α : Type} (coins : Rpm.Coins α) (s : RomSim) (c : RomCache) :
    runS (lazyOps.lift (Rpm.liftCoins coins)) s c = (fun a ↦ ((a, s), c)) <$> coins.toProbComp := by
  induction coins with
  | pure a => exact (runS_pure a s c).trans (by simp)
  | query n k ih =>
    have e : lazyOps.lift (Rpm.liftCoins (Rpm.Free.query n k)) =
        liftM (LSpec.query (.inl (.inl n))) >>= fun i ↦ lazyOps.lift (Rpm.liftCoins (k i)) := by
      simp only [lazyOps, Rpm.liftCoins, Rpm.Free.interp_query, Rpm.Free.bind_def,
        Rpm.Free.interp_bind, Rpm.Free.interp_ask, askL]
      rfl
    rw [e, runS_bind, runS_coin, Rpm.Coins.toProbComp_query, bind_map_left, map_bind]
    exact bind_congr fun i ↦ ih i

end LeanPcs.Zk.Masked

end
