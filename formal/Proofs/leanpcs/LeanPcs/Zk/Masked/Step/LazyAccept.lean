module

public import LeanPcs.Zk.Masked.Step.LazyWalk
public import LeanPcs.Zk.Masked.Step.LazyOracle
public import LeanPcs.Zk.Masked.Step.M2Defs
public import LeanPcs.Zk.Masked.Step.Strategy
public import LeanPcs.Zk.Masked.Step.MerkleGame
public import LeanPcs.Complete.Deterministic

/-!
# The verifier accepts the Merkle-lazy opening of the honest table

In the Merkle-lazy world on the honest table, the verifier's run inside the opening accepts the
proof the driver wrote, unless a grind found no nonce, and its fold challenges of level `0` are
the first six challenges of the history of the prover's moves. So the opening is none only if
one of those six challenges is in `K`.

One event is excepted, of small probability: two leaves of the committed table have the same
bytes (`plantedLeaves` has a duplicate): the planted tree gives them two digests, and `H`,
programmed at both, holds one.

* `lazyOpen_accepted`: the driver's run and the verifier's, from a state of the oracles that holds
  the nodes of the planted tree and answers the seed.
* `lazyEnd_none`: the end of an opening of `Step/Strategy.lean` is none only for a failed grind
  or a fold challenge of level `0` in `K`.
* `attempt_end`, `gameStrategy_end`: the game's strategy in the environment of
  `Step/Strategy.lean`, then its end: the environment decides on a proof that is none, on a
  point that hides the data, only for one of the causes of `OpenCause`.
* `refusal_causes`, `prEvent_refusal_le`: for an environment whose choices count the refusals
  (`CountsRefusals`), the bit is false only for one of those causes, so the world says `false` at most as often as the
  strategy's run ends with a cause
  (`refusalCauses`).
-/

@[expose] public section

open Security

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanVM.Protocol.Verifier LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Protocol.Compile
open LeanVM.Prover hiding Tree Tree.root Tree.openingBytes levelsM buildTreeM runFrom
open LeanVM.Protocol.EndToEnd (laneBits)
open LeanVM.Prover (stackWordFast grindTries)
open LeanVM.Prover (findNonceBelow)
open Spec.LeanPcs.Prover LeanPcs.Prover
open OracleComp OracleSpec

attribute [local irreducible] LeanVM.Prover.stackWordFast

/-! ## The opening -/

/-- **The verifier accepts the Merkle-lazy opening of the honest table, where no fold challenge of
level `0` is in `K`**. In every outcome of the run of the prover's moves in `driveLazy`: a grind
found no nonce; or one of the first six challenges of the history is in `K`; or the driver wrote a
proof on which every outcome of the verifier's run returns fold challenges, those of level `0` the
first six challenges of the history. -/
theorem lazyOpen_accepted [ZkLayoutFacts L] {n r : ℕ} (hvalid : L.Valid n r)
    (data : Vector K (L.dataLen n)) (masks : Vector K (2 ^ (n + 2)))
    (levels : Array (Array Digest320)) (p : Vector E n) (seed : KeccakState) (σ : RomSim)
    (c : RomCache)
    (hseed : ∀ π : KeccakState → Id KeccakState, PermExt σ π →
      Spec.LeanPcs.claimSeedWith (M := Id) π ⟨n + 2, r⟩ ⟨plantedRoot n r levels⟩ ⟨L.point p, L.value data p⟩ =
        seed)
    (hnodes : NodesIn c (zkHeight n r) levels)
    (hnd : (plantedLeaves L n r data masks).Nodup) :
    ∀ z ∈ support (runS (((tableMoves (zkLevels n r) (n + 2) r (L.point p).toList
        (L.table data masks)).interp (driveLazy lazyOps grindTries fun _ ↦ (0, []))).run
        (openDriver L n r levels p (L.value data p) seed)) σ c),
      z.1.1.2.failed = true ∨
        (∃ x ∈ (challengesOf z.1.1.2.heard).take LeanVM.Parameters.Whir.initialFold, inK x = true) ∨
        ∃ proof, z.1.1.2.proof = some proof ∧
          ∀ w ∈ support (runS (verifyFoldsH lazyOps.hash lazyOps.perm ⟨n + 2, r⟩
              ⟨plantedRoot n r levels⟩ ⟨L.point p, L.value data p⟩ proof) z.1.2 z.2),
            ∃ folds, w.1.1 = some folds ∧ folds.take LeanVM.Parameters.Whir.initialFold =
              (challengesOf z.1.1.2.heard).take LeanVM.Parameters.Whir.initialFold := by
  intro z hz
  obtain ⟨first, rest, hl, -, -, -, hq⟩ := LeanPcs.Complete.exists_ladder hvalid.zk.1
  obtain ⟨first', rest', hl', hfold, -⟩ := ladder_zkValid hvalid.zk
  obtain ⟨rfl, rfl⟩ := List.cons.inj (Option.some.inj (hl'.symm.trans hl))
  have hzl : zkLevels n r = first' :: rest' := by simp only [zkLevels, hl', Option.getD_some]
  have hzh : zkHeight n r = levelHeight (n + 2) first'.whir := by
    simp only [zkHeight, zkLevels, hl', Option.getD_some, List.head?_cons, Option.map_some]
  have hheight : zkHeight n r = n - 4 + r := hzh.trans (levelHeight_first hvalid.zk hl')
  have hn : 16 ≤ n := by
    have := hvalid.zk.2
    simp only [Zk.minVariables] at this
    omega
  have hshape : WellShaped (2 ^ laneBits) (stackWordFast (n + 2) r 64 (L.table data masks).toArray) :=
    LeanPcs.Complete.wellShaped_word0 (shape := ⟨n + 2, r⟩) hvalid.zk.1 (L.table data masks)
  have hlen : ∀ x, (leafBytesOf ⟨zkHeight n r,
      stackWordFast (n + 2) r 64 (L.table data masks).toArray, levels⟩ x).length = 512 := by
    intro x
    show ((stackWordFast (n + 2) r 64 (L.table data masks).toArray x).flatMap K.toBytes).length = 512
    rw [length_flatMap_toBytes, hshape x]
    rfl
  have hclash : ∀ x < 2 ^ zkHeight n r, ∀ x' < 2 ^ zkHeight n r,
      leafBytesOf ⟨zkHeight n r, stackWordFast (n + 2) r 64 (L.table data masks).toArray, levels⟩ x =
        leafBytesOf ⟨zkHeight n r, stackWordFast (n + 2) r 64 (L.table data masks).toArray, levels⟩
          x' →
      leafDigestOf ⟨zkHeight n r, stackWordFast (n + 2) r 64 (L.table data masks).toArray, levels⟩
          x =
        leafDigestOf ⟨zkHeight n r, stackWordFast (n + 2) r 64 (L.table data masks).toArray, levels⟩
          x' := by
    intro x hx x' hx' he
    rw [hheight] at hx hx'
    have hinj := List.inj_on_of_nodup_map (f := fun x ↦
      (stackWordFast (n + 2) r 64 (L.table data masks).toArray x).flatMap K.toBytes)
      (l := List.range (2 ^ (n - 4 + r))) hnd
    rw [hinj (List.mem_range.mpr hx) (List.mem_range.mpr hx') he]
  have hF : Whir.Complete.Follows (fun _ _ _ ↦ True)
      (proveWhir (first' :: rest') (n + 2) (L.table data masks).toArray (L.point p).toList)
      (Spec.LeanPcs.verifyWhir (first' :: rest') (n + 2) (L.point p).toList (L.value data p))
      (cmts ⟨zkHeight n r, stackWordFast (n + 2) r 64 (L.table data masks).toArray, levels⟩
        (2 ^ laneBits) []) := by
    have h := LeanPcs.Complete.follows_verifyWhir (shape := ⟨n + 2, r⟩) hvalid.zk.1 hl'
      (L.table data masks) (L.point p).toList (by simp)
    have hcm : cmts ⟨zkHeight n r, stackWordFast (n + 2) r 64 (L.table data masks).toArray, levels⟩
        (2 ^ laneBits) [] =
        [(n + 2 - laneBits + r, 2 ^ laneBits,
          stackWordFast (n + 2) r 64 (L.table data masks).toArray)] := by
      show [(zkHeight n r, 2 ^ laneBits, stackWordFast (n + 2) r 64 (L.table data masks).toArray)] = _
      rw [hheight, show n - 4 + r = n + 2 - laneBits + r by show n - 4 + r = n + 2 - 6 + r; omega]
    rw [show multilinearEval ((L.table data masks).toList.map ofK) (L.point p).toList =
      L.value data p from ZkLayoutFacts.layoutEval hvalid data masks p] at h
    rw [hcm]
    exact h
  have hM := LeanPcs.Complete.moves_verifyWhir (B := LeanVM.Parameters.Whir.queryGrindingBits) le_rfl
    (first' :: rest') hq (n + 2) (L.point p).toList (L.value data p)
  have hT := tracks_verifyWhir (p := fun w ↦ 8 * w ≠ 512)
    (fun f ↦ by show 8 * (3 * 2 ^ f) ≠ 512; omega) first' rest' hfold (n + 2)
    (L.point p).toList (L.value data p)
  unfold tableMoves openDriver at hz
  rw [hzl] at hz
  rcases lazyWalkStop grindTries (fun _ ↦ (0, [])) 0 LeanVM.Parameters.Whir.initialFold (read := {})
      ⟨zkHeight n r, stackWordFast (n + 2) r 64 (L.table data masks).toArray, levels⟩
      (2 ^ laneBits) 512 hshape hlen (by norm_num) hclash
      (Spec.LeanPcs.verifyWhir (first' :: rest') (n + 2) (L.point p).toList (L.value data p))
      (proveWhir (first' :: rest') (n + 2) (L.table data masks).toArray (L.point p).toList) 0
      LeanVM.Parameters.Whir.initialFold ⟨seed, [], none⟩ [] [] [] [] σ c (by simp [challengesOf])
      (by simp [challengesOf]) (by simp [challengesOf]) hF hM hT (.inl rfl) hnodes
      (fun b hb ↦ absurd hb List.not_mem_nil) z hz with
    hfail | hK | ⟨he, -, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
  · exact Or.inl hfail
  · rw [List.drop_zero] at hK
    exact Or.inr (Or.inl hK)
  · refine Or.inr (Or.inr ⟨F ++ Bk, ?_, fun w hw ↦ ?_⟩)
    · rw [LazyDriver.proof, hnf, hfront, hback]
      simp
    · obtain ⟨he', hc', hfz⟩ := (isHP_verifyFoldsH ⟨n + 2, r⟩ ⟨plantedRoot n r levels⟩
        ⟨L.point p, L.value data p⟩ (F ++ Bk)).frozen z.1.2 z.2 w hw
      obtain ⟨H, π, hH, hπ⟩ := exists_ext w.1.2 w.2
      have hπσ : PermExt σ π := (hπ.mono he').mono he
      have hrun' := hrun H π (hH.mono hc') (hπ.mono he')
      have hroots : vRoots ⟨zkHeight n r, stackWordFast (n + 2) r 64 (L.table data masks).toArray,
          levels⟩ (2 ^ laneBits) [] =
          [(plantedRoot n r levels, levelHeight (n + 2) first'.whir, (⟨n + 2, r⟩ : Shape).lanes)] := by
        show [(plantedRoot n r levels, zkHeight n r, (⟨n + 2, r⟩ : Shape).lanes)] = _
        rw [hzh]
      rw [hroots, ← hseed π hπσ] at hrun'
      refine ⟨a, ?_, hQ⟩
      rw [← hfz H π hH hπ]
      unfold verifyFoldsH
      simp only [hl']
      have key : ∀ o : Option (List E × LeanPcsState), o = some (a, st) →
          (match o with
            | some (folds, s) => if s.proof.isEmpty then some folds else none
            | none => none) = some a := by
        rintro _ rfl
        simp [hst]
      exact key _ hrun'

/-- **The start of an opening, in the run**: the oracles keep what they held, and the simulator
answers the seed. -/
theorem mem_support_runS_openStep {n r : ℕ} {commitment : Commitment} {p : Vector E n} {value : E}
    {σ : RomSim} {c : RomCache} {y : (KeccakState × RomSim) × RomCache}
    (hy : y ∈ support (runS (openStep L n r commitment p value) σ c)) :
    c ≤ y.2 ∧ ∀ π : KeccakState → Id KeccakState, PermExt y.1.2 π →
      Spec.LeanPcs.claimSeedWith (M := Id) π ⟨n + 2, r⟩ commitment ⟨L.point p, value⟩ = y.1.1 := by
  obtain ⟨-, hc, hf⟩ := (isHP_claimSeed ⟨n + 2, r⟩ commitment ⟨L.point p, value⟩).frozen_perm σ c
    y hy
  exact ⟨hc, hf⟩

/-- **The end of an opening the verifier accepts**: if a grind found no nonce, or one of the six
fold challenges of level `0`, the first six challenges of the history, is in `K`, or the
verifier's run on the driver's proof returns fold challenges, those of level `0` the first six
challenges of the history, then the opening is none only if a grind found no nonce or one of those
six challenges is in `K`. -/
theorem lazyEnd_none {n r : ℕ} {commitment : Commitment} {p : Vector E n} {value : E}
    {driver : LazyDriver (List E)} {σ : RomSim} {c : RomCache}
    (hacc : driver.failed = true ∨
      (∃ x ∈ (challengesOf driver.heard).take LeanVM.Parameters.Whir.initialFold, inK x = true) ∨
      ∃ proof, driver.proof = some proof ∧
      ∀ w ∈ support (runS (verifyFoldsH lazyOps.hash lazyOps.perm ⟨n + 2, r⟩ commitment
          ⟨L.point p, value⟩ proof) σ c),
        ∃ folds, w.1.1 = some folds ∧ folds.take LeanVM.Parameters.Whir.initialFold =
          (challengesOf driver.heard).take LeanVM.Parameters.Whir.initialFold) :
    ∀ u ∈ support (runS (lazyEnd L n r commitment p value driver) σ c), u.1.1 = none →
      driver.failed = true ∨
        ∃ x ∈ (challengesOf driver.heard).take LeanVM.Parameters.Whir.initialFold, inK x = true := by
  intro u hu hnone
  rcases hacc with hfail | hK | ⟨proof, hproof, hacc⟩
  · exact Or.inl hfail
  · exact Or.inr hK
  · simp only [lazyEnd, hproof] at hu
    rw [runS_bind, mem_support_bind_iff] at hu
    obtain ⟨w, hw, hu⟩ := hu
    obtain ⟨folds, hfolds, htake⟩ := hacc w hw
    rw [hfolds] at hu
    simp only [runS_pure, support_pure, Set.mem_singleton_iff] at hu
    rw [hu] at hnone
    by_cases hall : ((folds.take LeanVM.Parameters.Whir.initialFold).all fun x ↦ !inK x) = true
    · simp [hall] at hnone
    · rw [List.all_eq_true] at hall
      push Not at hall
      obtain ⟨x, hx, hxK⟩ := hall
      exact Or.inr ⟨x, by rw [← htake]; exact hx, by simpa using hxK⟩

/-! ## The game's strategy in the environment -/

/-- **Why an opening of the honest table gives no proof**, from the last state of its driver: a
grind found no nonce; one of the six fold challenges of level `0`, the first six challenges of the
history, is in `K`; or `collide`, two leaves of the committed table with the same bytes. -/
def OpenCause (driver : LazyDriver (List E)) (collide : Prop) : Prop :=
  driver.failed = true ∨
    (∃ x ∈ (challengesOf driver.heard).take LeanVM.Parameters.Whir.initialFold, inK x = true) ∨
    collide

/-- **The commitment announced and opened, then the end.** From a state of the game that holds
the levels of a planted tree whose nodes the cache holds, the environment's choice of the point
keeping the cache: the commitment of the honest table on the masks `m` is announced and opened,
and at the end the environment decides, with the function its choice of the point `p` gave
(`Φ`), on a proof that is none, if `p` hides the data, only for a cause of `OpenCause`. -/
theorem attempt_end [ZkLayoutFacts L] (choice : EnvChoice L)
    (hvalid : L.Valid choice.n choice.logInvRate)
    (Φ : Vector E choice.n → (Option Proof → OracleComp ESpec Bool) → Prop)
    (hΦ : ∀ (commitment : Commitment) (σ : RomSim) (c : RomCache),
      ∀ y ∈ support (runS (lazyOps.env (choice.choosePoint commitment)) σ c),
        Φ y.1.1.1 y.1.1.2 ∧ c ≤ y.2)
    (m : Vector K (2 ^ (choice.n + 2))) (g : GameState choice.n) (σ : RomSim)
    (c : RomCache) (hnodes : NodesIn c (zkHeight choice.n choice.logInvRate) g.levels) :
    ∀ z ∈ support (runS (((attemptMoves L (realPick L choice.n choice.data) choice.logInvRate
        m).interp (gameMove choice)).run g) σ c),
      ∃ (p : Vector E choice.n) (decide : Option Proof → OracleComp ESpec Bool),
        z.1.1.2.decide = some decide ∧ Φ p decide ∧
        ∀ w ∈ support (runS (gameEnd choice z.1.1.2) z.1.2 z.2),
          ∃ (proof : Option Proof) (σ' : RomSim) (c' : RomCache),
            w ∈ support (runS (lazyOps.env (decide proof)) σ' c') ∧
            (L.hides p = true → proof = none → OpenCause z.1.1.2.driver
              (¬ (plantedLeaves L choice.n choice.logInvRate choice.data m).Nodup)) := by
  intro z hz
  rw [attemptMoves, Rpm.Free.interp_query, StateT.run_bind, gameMove_announce_run] at hz
  simp only [bind_assoc] at hz
  rw [runS_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  obtain ⟨hΦy, hc₁⟩ := hΦ _ σ c y hy
  cases hh : L.hides y.1.1.1
  · simp only [hh, Bool.false_eq_true, ↓reduceIte, pure_bind, openingMoves,
      Rpm.Free.interp_pure, StateT.run_pure, runS_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨y.1.1.1, y.1.1.2, rfl, hΦy, fun w hw ↦ ⟨none, _, _, hw, fun h ↦
      absurd h (by simp [hh])⟩⟩
  · simp only [hh, ↓reduceIte, bind_assoc, pure_bind, openingMoves, interp_iopMoves,
      interp_iop_run] at hz
    rw [runS_bind, mem_support_bind_iff] at hz
    obtain ⟨y₂, hy₂, hz⟩ := hz
    obtain ⟨y₃, hy₃, rfl⟩ := mem_support_runS_map hz
    obtain ⟨hc₂, hseed⟩ := mem_support_runS_openStep hy₂
    refine ⟨y.1.1.1, y.1.1.2, rfl, hΦy, fun w hw ↦ ?_⟩
    have hw' : w ∈ support (runS (lazyEnd L choice.n choice.logInvRate
        ⟨plantedRoot choice.n choice.logInvRate g.levels⟩ y.1.1.1
        (L.value choice.data y.1.1.1) y₃.1.1.2 >>= fun proof ↦
          lazyOps.env (y.1.1.2 proof)) y₃.1.2 y₃.2) := hw
    rw [runS_bind, mem_support_bind_iff] at hw'
    obtain ⟨u, hu, hw'⟩ := hw'
    refine ⟨u.1.1, u.1.2, u.2, hw', fun _ hnone ↦ ?_⟩
    by_cases hndp : (plantedLeaves L choice.n choice.logInvRate choice.data m).Nodup
    swap
    · exact Or.inr (Or.inr hndp)
    rcases lazyEnd_none (lazyOpen_accepted hvalid choice.data m g.levels y.1.1.1 y₂.1.1
        y₂.1.2 y₂.2 hseed (fun l hl j hj ↦ hc₂ (hc₁ (hnodes l hl j hj))) hndp y₃ hy₃) u hu
        hnone with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- **The game's strategy on the honest table, then the end.** From a state of the game, the
environment's choice of the point keeping the cache: the environment decides, with the function
its choice of the point `p` gave (`Φ`), on a proof that is none, if `p` hides the data, only for a
cause of `OpenCause`. -/
theorem gameStrategy_end [ZkLayoutFacts L] (choice : EnvChoice L)
    (hvalid : L.Valid choice.n choice.logInvRate)
    (Φ : Vector E choice.n → (Option Proof → OracleComp ESpec Bool) → Prop)
    (hΦ : ∀ (commitment : Commitment) (σ : RomSim) (c : RomCache),
      ∀ y ∈ support (runS (lazyOps.env (choice.choosePoint commitment)) σ c),
        Φ y.1.1.1 y.1.1.2 ∧ c ≤ y.2)
    (masks : Vector K (2 ^ (choice.n + 2))) (g : GameState choice.n) (σ : RomSim)
    (c : RomCache) :
    ∀ z ∈ support (runS (((gameStrategy L (realPick L choice.n choice.data) choice.logInvRate
        masks).interp (gameMove choice)).run g) σ c),
      ∃ (p : Vector E choice.n) (decide : Option Proof → OracleComp ESpec Bool),
        z.1.1.2.decide = some decide ∧ Φ p decide ∧
        ∀ w ∈ support (runS (gameEnd choice z.1.1.2) z.1.2 z.2),
          ∃ (proof : Option Proof) (σ' : RomSim) (c' : RomCache),
            w ∈ support (runS (lazyOps.env (decide proof)) σ' c') ∧
            (L.hides p = true → proof = none → OpenCause z.1.1.2.driver
              (PlantedCollide L choice.n choice.logInvRate choice.data masks)) := by
  intro z hz
  rw [gameStrategy, Rpm.Free.interp_query, StateT.run_bind, gameMove_plant_run] at hz
  simp only [bind_assoc, pure_bind] at hz
  rw [runS_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  exact attempt_end choice hvalid Φ hΦ masks { g with levels := y.1.1 } y.1.2 y.2
    (mem_support_runS_plantLevels _ hy) z hz

/-! ## The environment that counts the refusals -/

/-- A run in the random-oracle model over the two random oracles lazily sampled is the real
run. -/
theorem mem_support_inRom_run {α : Type} {X : OracleComp LSpec α} {s : RomSim × RomCache}
    {b : α × (RomSim × RomCache)} (hb : b ∈ support ((inRom plainBase X).run s)) :
    ((b.1, b.2.1), b.2.2) ∈ support (runS X s.1 s.2) := by
  rw [inRom_run, support_map] at hb
  obtain ⟨r, hr, rfl⟩ := hb
  exact hr

/-- The run of the game's moves in the environment is the real run of the moves in the game. -/
theorem mem_support_gameEnv_run {choice : EnvChoice L} {α : Type}
    (x : Rpm.Free (GMove choice.n) GMove.Answer α) (g : GameState choice.n)
    (s : RomSim × RomCache) {z : α × GameState choice.n × (RomSim × RomCache)}
    (hz : z ∈ support ((x.interp (gameEnv plainBase choice)).run (g, s))) :
    (((z.1, z.2.1), z.2.2.1), z.2.2.2) ∈
      support (runS ((x.interp (gameMove choice)).run g) s.1 s.2) := by
  have h : ((z.1, z.2.1), z.2.2) ∈
      support ((inRom plainBase ((x.interp (gameMove choice)).run g)).run s) := by
    rw [inRom_interp, support_map]
    exact ⟨z, hz, rfl⟩
  exact mem_support_inRom_run h

variable (L) in
/-- **How an environment that counts the refusals decides**, from its point `p`: false exactly
when `p` hides the data and it is given no proof; or always true. -/
def RefusalDecides {n : ℕ} (p : Vector E n) (decide : Option Proof → OracleComp ESpec Bool) :
    Prop :=
  decide = (fun proof ↦ pure (!(L.hides p && proof.isNone))) ∨ decide = fun _ ↦ pure true

/-- **A choice that counts the refusals**: admitted, its choice of the point keeping the cache and
deciding as `RefusalDecides` says. -/
def CountsRefusals (choice : EnvChoice L) : Prop :=
  L.Valid choice.n choice.logInvRate ∧
    ∀ (commitment : Commitment) (σ : RomSim) (c : RomCache),
      ∀ y ∈ support (runS (lazyOps.env (choice.choosePoint commitment)) σ c),
        RefusalDecides L y.1.1.1 y.1.1.2 ∧ c ≤ y.2

/-- The run of the strategy on the honest table in the environment, from the game's first state
and the state the environment's choice left. -/
noncomputable abbrev strategyEndRun (c : EnvChoice L × (RomSim × RomCache))
    (masks : Vector K (2 ^ (c.1.n + 2))) :
    ProbComp (Unit × GameState c.1.n × (RomSim × RomCache)) :=
  ((gameStrategy L (realPick L c.1.n c.1.data) c.1.logInvRate masks).interp
    (gameEnv plainBase c.1)).run (GameState.start c.1.n, c.2)

/-- **A cause of a refusal**, of the last state of the strategy's run: a cause of `OpenCause`. -/
def RefusalCause (c : EnvChoice L × (RomSim × RomCache)) (masks : Vector K (2 ^ (c.1.n + 2)))
    (z : Unit × GameState c.1.n × (RomSim × RomCache)) : Prop :=
  OpenCause z.2.1.driver (PlantedCollide L c.1.n c.1.logInvRate c.1.data masks)

/-- **The refusals of the Merkle-lazy world on the honest table.** For a choice that counts the
refusals, at the end of the strategy's run in the environment, on any masks, the bit is false only
for a cause of a refusal (`RefusalCause`), on the last state of the game: a grind found no nonce,
one of the six fold challenges of level `0` is in `K`, or two leaves of the table of the masks
have the same bytes. -/
theorem refusal_causes [ZkLayoutFacts L] (c : EnvChoice L × (RomSim × RomCache))
    (hc : CountsRefusals c.1) (masks : Vector K (2 ^ (c.1.n + 2))) :
    ∀ z ∈ support (strategyEndRun c masks),
    ∀ b ∈ support (gamePost plainBase c.1 z), b.1 = false → RefusalCause c masks z := by
  intro z hz b hb hfalse
  have hz' := mem_support_gameEnv_run _ _ _ hz
  have hb' : ((b.1, b.2.1), b.2.2) ∈
      support (runS (gameEnd c.1 z.2.1) z.2.2.1 z.2.2.2) :=
    mem_support_inRom_run hb
  obtain ⟨p, decide, -, hΦ, hend⟩ := gameStrategy_end c.1 hc.1 (RefusalDecides L) hc.2 masks
    (GameState.start _) c.2.1 c.2.2 _ hz'
  obtain ⟨proof, σ', c', hw, hcause⟩ := hend _ hb'
  rcases hΦ with rfl | rfl
  · simp only [lazyOps_env, embedE_pure, runS_pure, support_pure, Set.mem_singleton_iff] at hw
    have hb1 : b.1 = !(L.hides p && proof.isNone) := congrArg (fun t ↦ t.1.1) hw
    have h2 : (L.hides p && proof.isNone) = true := by
      rw [hfalse] at hb1
      simpa using hb1.symm
    rw [Bool.and_eq_true] at h2
    exact hcause h2.1 (Option.isNone_iff_eq_none.mp h2.2)
  · simp only [lazyOps_env, embedE_pure, runS_pure, support_pure, Set.mem_singleton_iff] at hw
    have hb1 : b.1 = true := congrArg (fun t ↦ t.1.1) hw
    rw [hfalse] at hb1
    cases hb1

/-- **Whether the strategy's run ends with a cause of a refusal**, after the environment's
choice and the state it leaves: on an admitted layout the masks are drawn and the strategy on the
honest table runs in the environment. Never on another layout. -/
noncomputable def refusalCauses (c : EnvChoice L × (RomSim × RomCache)) : ProbComp Prop :=
  if L.Valid c.1.n c.1.logInvRate then
    masksLaw (c.1.n + 2) >>= fun masks ↦ RefusalCause c masks <$> strategyEndRun c masks
  else pure False

/-- **The Merkle-lazy world on the honest table says `false` to an environment whose choices count
the refusals at most as often as the strategy's run ends with a cause of a refusal**: a grind
that found no nonce, a fold challenge of level `0` in `K`, or two leaves of the committed table
with the same bytes. -/
theorem prEvent_refusal_le [ZkLayoutFacts L] (env : Environment L)
    (hcount : ∀ c ∈ support (choiceRun plainBase env
      (Common.SimState.init Common.KState320.zero, ∅)), CountsRefusals c.1) :
    Pr{let b ← lazyWorld (realPick L) env}[b = false] ≤
      Pr{let x ← choiceRun plainBase env
            (Common.SimState.init Common.KState320.zero, ∅) >>= refusalCauses}[x] := by
  rw [lazyWorld_eq_strategyWorld, strategyWorld, prEvent_map, strategyRun]
  have hc : ∀ c ∈ support (choiceRun plainBase env
      (Common.SimState.init Common.KState320.zero, ∅)),
      Pr{let y ← strategyTail plainBase (realPick L) c}[y.1 = false] ≤
        Pr{let x ← refusalCauses c}[x] := by
    intro c hc
    have hcount' := hcount c hc
    have hcause := refusal_causes c hcount'
    have hm : ∀ masks : Vector K (2 ^ (c.1.n + 2)),
        Pr{let y ← strategyEndRun c masks >>= gamePost plainBase c.1}[y.1 = false] ≤
          Pr{let z ← strategyEndRun c masks}[RefusalCause c masks z] := fun masks ↦
      prEvent_bind_le_prEvent_of_support (m := ProbComp) _ _ _ _ fun z hz hnot ↦
        prEvent_eq_zero_of_forall_mem_support (m := ProbComp) _ _ fun b hb hfalse ↦
          hnot (hcause masks z hz b hb hfalse)
    have h2 := prEvent_bind_mono_of_forall_le_of_support (m := ProbComp) (masksLaw (c.1.n + 2))
      (fun masks ↦ strategyEndRun c masks >>= gamePost plainBase c.1)
      (fun masks ↦ RefusalCause c masks <$> strategyEndRun c masks)
      (fun y ↦ y.1 = false) (fun x ↦ x) (fun masks _ ↦ by
        rw [prEvent_map]
        exact hm masks)
    simp only [strategyTail, refusalCauses, hcount'.1, ↓reduceIte]
    simpa only [id_map'] using h2
  have key := prEvent_bind_mono_of_forall_le_of_support (m := ProbComp)
    (choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅))
    (strategyTail plainBase (realPick L)) refusalCauses (fun y ↦ y.1 = false) (fun x ↦ x)
    (fun c hc' ↦ by simpa only [id_map'] using hc c hc')
  simpa only [id_map'] using key

end LeanPcs.Zk.Masked

end
