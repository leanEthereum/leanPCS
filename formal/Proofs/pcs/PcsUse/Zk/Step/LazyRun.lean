module

public import PcsUse.Zk.Hybrids
public import LeanVM.Pcs.Zk.Step.Fresh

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

/-- A call of `ZSpec`: the indifferentiability simulator over the two random oracles. -/
theorem runS_query_inl (t : ZSpec.Domain) (s : RomSim) (c : RomCache) :
    runS (liftM (LSpec.query (.inl t))) s c =
      (simulateQ HFS.romImpl
        ((simulateQ (Common.advImpl2 Common.padding320) (toRSpec t)).run s)).run c := by
  simp [runS, lazyImpl, plainBase]

/-! ## The simulator's step -/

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
