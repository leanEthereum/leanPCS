module

public import PcsUse.Zk.Step.MerkleUntilBad

/-!
# Computations of the game as an environment's

What a protocol runs beside one opening (the openings of its other commitments, honest or
Merkle-lazy) is a computation of the game (`OracleComp LSpec`): it may program `H` and record
planted leaves. An environment (`Environment`, `Hybrids.lean`) may not record leaves, and asks `H`
at a point before it programs it. `toE` turns the one into the other: a record dropped, a
programming asked of `H` first (`lspecToE`). In the two-oracle random-oracle model the two run
alike (`relTriple_toE`): the record does nothing there, and the answer of `H` at the point is
overwritten. `envOps` is the game's calls in an environment, so that a Merkle-lazy commitment or
opening run with them is an environment's computation (`toE_lazyOps_hash`, `toE_lazyOps_perm`,
`toE_lazyOps_program`, `toE_lazyOps_note`, `toE_lazyOps_lift`: each is `toE` of the game's).
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`, `[ZkLayoutFacts]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational

variable {α : Type}

/-- **A query of the game as an environment's**: a query of `ZSpec` as itself, a programming as a
reprogramming, a record of leaves as nothing. -/
def lspecToE : QueryImpl LSpec (OracleComp ESpec)
  | .inl t => liftM (ESpec.query (.inl t))
  | .inr (.inl (data, digest)) => liftM (ESpec.query (.inr (data, digest)))
  | .inr (.inr _) => pure ()

/-- **A computation of the game as an environment's.** -/
def toE (y : OracleComp LSpec α) : OracleComp ESpec α := simulateQ lspecToE y

/-- **The game's calls in an environment**: a coin, `H`, `π` as queries of `ZSpec`, the lift of a
computation of the statement's model (`liftE`), a programming as a reprogramming, a record as
nothing. -/
def envOps : LazyOps (OracleComp ESpec) where
  hash data := liftM (ESpec.query (.inl (.inr (.inl data))))
  perm x := liftM (ESpec.query (.inl (.inr (.inr (.forward x)))))
  lift c := liftE c
  env x := x
  program data digest := liftM (ESpec.query (.inr (data, digest)))
  note _ := pure ()

/-- A cache written twice at a point holds the second answer. -/
theorem cacheQuery_cacheQuery_self (c : RomCache) (t : HFS.Domain) (u v : HFS.Range t) :
    (c.cacheQuery t u).cacheQuery t v = c.cacheQuery t v := by
  refine QueryCache.ext fun t' ↦ ?_
  by_cases h : t' = t
  · subst h
    rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ h, QueryCache.cacheQuery_of_ne _ _ h,
      QueryCache.cacheQuery_of_ne _ _ h]

/-- **`H` asked at a point, then programmed there, runs as the programming alone** in the
two-oracle random-oracle model: the answer of `H` is overwritten. -/
theorem relTriple_reprogram (data : Bytes) (digest : Digest320) (σ : RomSim) (c : RomCache) :
    RelTriple (runS (lazyOps.hash data >>= fun _ ↦ lazyOps.program data digest) σ c)
      (runS (lazyOps.program data digest) σ c) fun z w ↦ z = w := by
  cases hc : c (.inl (hKey data)) with
  | some u =>
    rw [runS_bind, runS_hash, bind_map_left, runS_program, Common.roStep_of_some hc, pure_bind]
    simp only [runS_program]
    exact relTriple_pure_pure rfl
  | none =>
    rw [runS_bind, runS_hash, bind_map_left, runS_program, Common.roStep_of_none hc]
    simp only [bind_assoc, pure_bind]
    simp only [runS_program, cacheQuery_cacheQuery_self]
    refine relTriple_post_mono (relTriple_prod (P := fun z ↦ z = (((), σ),
        c.cacheQuery (.inl (hKey data)) (digest320Equiv digest)))
      (Q := fun w ↦ w = (((), σ), c.cacheQuery (.inl (hKey data)) (digest320Equiv digest)))
      (fun z hz ↦ by simpa using hz) (fun w hw ↦ by simpa using hw)) fun z w h ↦ h.1.trans h.2.symm

/-- **A query of the game and the same query as an environment's run alike** in the two-oracle
random-oracle model. -/
theorem relTriple_lspecToE (t : LSpec.Domain) (σ : RomSim) (c : RomCache) :
    RelTriple (runS (embedE (lspecToE t)) σ c) (runS (liftM (LSpec.query t)) σ c)
      fun z w ↦ z = w := by
  rcases t with t | ⟨data, digest⟩ | leaves
  · have h : embedE (lspecToE (.inl t)) = liftM (LSpec.query (.inl t)) := by
      simp [embedE, lspecToE, askE]
    rw [h]
    exact relTriple_post_mono (relTriple_refl _) fun a b hab ↦ hab
  · have h : embedE (lspecToE (.inr (.inl (data, digest)))) =
        lazyOps.hash data >>= fun _ ↦ lazyOps.program data digest := by
      simp [embedE, lspecToE, askE, lazyOps]
    rw [h]
    exact relTriple_reprogram data digest σ c
  · have h : embedE (lspecToE (.inr (.inr leaves))) = pure () := by
      simp [embedE, lspecToE]
    rw [h, runS_pure, show (liftM (LSpec.query (.inr (.inr leaves))) : OracleComp LSpec Unit) =
      lazyOps.note leaves from rfl, runS_note]
    exact relTriple_pure_pure rfl

/-- **A computation of the game, read as an environment's, runs as itself** in the two-oracle
random-oracle model: the same value, state of the simulator and cache. -/
theorem relTriple_toE (y : OracleComp LSpec α) (σ : RomSim) (c : RomCache) :
    RelTriple (runS (embedE (toE y)) σ c) (runS y σ c) fun z w ↦ z = w := by
  induction y using OracleComp.inductionOn generalizing σ c with
  | pure a =>
    simp only [toE, simulateQ_pure, embedE_pure, runS_pure]
    exact relTriple_pure_pure rfl
  | query_bind t k ih =>
    have e : embedE (toE (liftM (LSpec.query t) >>= k)) =
        embedE (lspecToE t) >>= fun u ↦ embedE (toE (k u)) := by
      simp only [toE, simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
        OracleQuery.input_query, id_map, embedE_bind]
    rw [e, runS_bind, runS_bind]
    refine relTriple_bind (relTriple_lspecToE t σ c) fun z w h ↦ ?_
    subst h
    exact ih z.1.1 z.1.2 z.2

/-- **A Merkle-lazy computation run with the game's calls in an environment** is the game's,
read as an environment's: for any computation built from the calls (`LazyOps`) naturally, as
`lazyCommit` and `lazyProve` are. -/
theorem toE_lazyOps_hash (data : Bytes) : toE (lazyOps.hash data) = envOps.hash data := by
  simp [toE, lazyOps, envOps, lspecToE]

/-- As an environment's, the game's `π` call is the environment's `π` call. -/
theorem toE_lazyOps_perm (x : KeccakState) : toE (lazyOps.perm x) = envOps.perm x := by
  simp [toE, lazyOps, envOps, lspecToE]

/-- As an environment's, the game's programming is the environment's programming. -/
theorem toE_lazyOps_program (data : Bytes) (digest : Digest320) :
    toE (lazyOps.program data digest) = envOps.program data digest := by
  simp [toE, lazyOps, envOps, lspecToE]

/-- As an environment's, the game's record of leaves is the environment's, which does nothing. -/
theorem toE_lazyOps_note (leaves : List Bytes) : toE (lazyOps.note leaves) = envOps.note leaves := by
  simp [toE, lazyOps, envOps, lspecToE]

/-- As an environment's, a lifted model computation is the environment's lift of it. -/
theorem toE_lazyOps_lift (c : Rpm.Comp α) : toE (lazyOps.lift c) = envOps.lift c := by
  induction c with
  | pure a => simp [toE, lazyOps, envOps, liftE]
  | query q k ih =>
    simp only [lazyOps, envOps, liftE, Rpm.Free.interp_query] at ih ⊢
    simp only [toE, simulateQ_bind] at ih ⊢
    rw [show (fun r ↦ simulateQ lspecToE ((k r).interp askL)) = fun r ↦ (k r).interp askEnv from
      funext ih]
    rcases q with n | x | y <;> simp [askL, askEnv, lspecToE]

/-- info: 'LeanPcs.Zk.Masked.relTriple_toE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relTriple_toE

end LeanPcs.Zk.Masked

end
