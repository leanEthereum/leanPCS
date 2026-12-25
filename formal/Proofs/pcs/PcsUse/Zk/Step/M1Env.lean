module

public import PcsUse.Zk.Step.M1Defs
public import LeanVM.Pcs.Zk.Step.M1Env

/-!
# What the environment over `quietBase` writes in the log

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/M1Env.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

The facts on the environment of the game's moves that the bound on `M1` reads, each on the
support of one move.

* `EnvInv`: every row a history sends for the tree of level `0` is opened in the log, and after a
  `query` answered by the matrix `0` at some positions the run awaits their rows.
* `envInv_step`: a move keeps `EnvInv` and appends to the log queries of `H` only, or programmed
  points only.
* `gamePost_log`: the end of the game appends queries of `H` only.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`, `[ZkLayoutFacts]`, `[ZkLayoutM2]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts] [ZkLayoutM2]

open LeanPcs.Natural (absorb_natural squeeze_natural absorbNonce_natural
  findNonceBelow_natural arrayMapM_natural claimSeedWith_natural oodPointWith_natural)

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script findNonceBelow stackWordFast grindTries)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-- The log of a state of the strategy's run. -/
def logOf {n : Nat} (s : GameState n × (RomSim × QState)) : List LazyEvent := s.2.2.2

/-- **What the environment keeps along a history**: every row the history sends for the tree of
level `0` is opened in the log, and if the history ends with a `query` answered by the matrix `0`
at some positions, the run of the opening awaits their rows. -/
def EnvInv {n : Nat} (τ : GHistory n) (s : GameState n × (RomSim × QState)) : Prop :=
  (∀ g, SentRow τ g → LazyEvent.opened g ∈ logOf s) ∧
    ∀ (τ₀ : GHistory n) (ps : List Nat),
      τ = τ₀ ++ [(⟨.iop .query, (0, ps)⟩ : (q : GMove n) × q.Answer)] →
        ps = [] ∨ Awaiting s.1.driver ps

/-- The empty history keeps `EnvInv` at every state. -/
theorem envInv_nil {n : Nat} (s : GameState n × (RomSim × QState)) : EnvInv [] s := by
  refine ⟨?_, fun τ₀ ps h ↦ absurd h (by simp)⟩
  rintro g ⟨before, after, ps, opened, row, h, -⟩
  exact absurd h (by simp)

/-! ## What a computation of the game appends to the log -/

variable {α β : Type}

/-- The programming of a point appends the point. -/
theorem logs_program (data : Bytes) (digest : Digest320) :
    Logs (lazyOps.program data digest) fun _ w ↦ w = [LazyEvent.opened data] := by
  intro s z hz
  have hrun : (inRom quietBase (lazyOps.program data digest)).run s =
      pure ((), (s.1, (s.2.1.cacheQuery (.inl (hKey data)) (digest320Equiv digest),
        s.2.2 ++ [.opened data]))) := rfl
  rw [hrun, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨_, rfl, rfl⟩

omit [ZkLayoutFacts] [ZkLayoutM2] in
theorem hashOnly_hash (data : Bytes) : HashOnly (lazyOps.hash data) := hashOnly_inl _

omit [ZkLayoutFacts] [ZkLayoutM2] in
theorem hashOnly_perm (x : KeccakState) : HashOnly (lazyOps.perm x) := hashOnly_inl _

omit [ZkLayoutFacts] [ZkLayoutM2] in
/-- A computation of the statement's model appends queries of `H` only. -/
theorem hashOnly_lift (c : Rpm.Comp α) : HashOnly (lazyOps.lift c) := by
  show HashOnly (c.interp askL)
  induction c with
  | pure a => exact hashOnly_pure a
  | query q k ih =>
    rw [Rpm.Free.interp_query]
    refine HashOnly.bind ?_ ih
    rcases q with n | x | y <;> exact hashOnly_inl _

/-- **An environment's computation appends to the log**: queries of `H`, and the points it
reprograms. -/
theorem logs_env (x : OracleComp ESpec α) : Logs (lazyOps.env x) fun _ _ ↦ True := by
  refine embedE_induction (P := fun y ↦ Logs y fun _ _ ↦ True)
    (fun a ↦ (logs_pure a).mono fun _ _ _ ↦ trivial)
    (fun hx hf ↦ Logs.bind hx hf fun _ _ _ _ _ _ ↦ trivial) (fun t ↦ ?_) x
  rcases t with t | ⟨data, digest⟩
  · exact (hashOnly_inl t).mono fun _ _ _ ↦ trivial
  · exact Logs.bind (hashOnly_inl _) (fun _ ↦ logs_program data digest)
      fun _ _ _ _ _ _ ↦ trivial

/-! ## The computations that append queries of `H` only, a monad -/

/-- The tree hash, among the computations that append queries of `H` only. -/
def hashH (data : Bytes) : HashComp Digest320 := ⟨lazyOps.hash data, hashOnly_hash data⟩

/-- The permutation, among the computations that append queries of `H` only. -/
def permH (x : KeccakState) : HashComp KeccakState := ⟨lazyOps.perm x, hashOnly_perm x⟩

/-- Absorbing a scalar appends queries of `H` only. -/
theorem hashOnly_absorb (sp : Sponge) (x : E) (t : Nat) :
    HashOnly (absorb lazyOps.perm sp x t) :=
  HashComp.hashOnly _ (absorb_natural (m := HashComp) (n := OracleComp LSpec) HashComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) permH sp x t)

/-- Squeezing appends queries of `H` only. -/
theorem hashOnly_squeeze (sp : Sponge) : HashOnly (squeeze lazyOps.perm sp) :=
  HashComp.hashOnly _ (squeeze_natural (m := HashComp) (n := OracleComp LSpec) HashComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) permH sp)

/-- Absorbing a nonce appends queries of `H` only. -/
theorem hashOnly_absorbNonce (sp : Sponge) (x : E) : HashOnly (absorbNonce lazyOps.perm sp x) :=
  HashComp.hashOnly _ (absorbNonce_natural (m := HashComp) (n := OracleComp LSpec) HashComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) permH sp x)

/-- The nonce search appends queries of `H` only. -/
theorem hashOnly_findNonceBelow (bits : Nat) (sp : Sponge) (fuel : Nat) :
    HashOnly (findNonceBelow lazyOps.perm bits sp fuel) :=
  HashComp.hashOnly _ (findNonceBelow_natural (m := HashComp) (n := OracleComp LSpec) HashComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) permH bits sp fuel)

theorem hashOnly_levelsH (k : Nat) (level : Array Digest320) :
    HashOnly (levelsH lazyOps.hash k level) :=
  HashComp.hashOnly _ (levelsH_natural (m := HashComp) (n := OracleComp LSpec) HashComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) hashH k level)

/-- Building a tree appends queries of `H` only. -/
theorem hashOnly_buildTreeH (height : Nat) (word : Word) :
    HashOnly (buildTreeH lazyOps.hash height word) :=
  HashComp.hashOnly _ (buildTreeH_natural (m := HashComp) (n := OracleComp LSpec) HashComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) hashH height word)

theorem hashOnly_oodPointWith (shape : Shape) (root : Digest320) :
    HashOnly (oodPointWith lazyOps.perm shape root) :=
  HashComp.hashOnly _ (oodPointWith_natural (m := HashComp) (n := OracleComp LSpec) HashComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) permH shape root)

theorem hashOnly_claimSeedWith (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) : HashOnly (claimSeedWith lazyOps.perm shape commitment claim) :=
  HashComp.hashOnly _ (claimSeedWith_natural (m := HashComp) (n := OracleComp LSpec)
    HashComp.val (fun _ ↦ rfl) (fun _ _ ↦ rfl) permH shape commitment claim)

theorem hashOnly_verifyFoldsH (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    HashOnly (verifyFoldsH lazyOps.hash lazyOps.perm shape commitment claim proof) :=
  HashComp.hashOnly _ (verifyFoldsH_natural (m := HashComp) (n := OracleComp LSpec)
    HashComp.val (fun _ ↦ rfl) (fun _ _ ↦ rfl) hashH permH shape commitment claim proof)

theorem hashOnly_plantLevels (height : Nat) : HashOnly (plantLevels lazyOps height) := by
  unfold plantLevels
  exact (hashOnly_arrayMapM _ (fun _ ↦ hashOnly_lift _) _).bind fun leaves ↦
    (hashOnly_levelsH _ _).bind fun _ ↦ hashOnly_pure _

/-- Steps of a proof that a computation appends queries of `H` only: the pieces, sequences and
cases. -/
local macro "hash_steps" : tactic => `(tactic| repeat' first
  | with_reducible exact hashOnly_pure _
  | with_reducible exact hashOnly_absorb _ _ _
  | with_reducible exact hashOnly_squeeze _
  | with_reducible exact hashOnly_absorbNonce _ _
  | with_reducible exact hashOnly_findNonceBelow _ _ _
  | with_reducible exact hashOnly_buildTreeH _ _
  | with_reducible refine HashOnly.bind ?_ fun _ ↦ ?_
  | split)

/-! ## The moves -/

/-- A move of the script other than `query` and `rows` appends queries of `H` only. -/
theorem hashOnly_driveLazy (fuel : Nat) (fallback : History → Nat × List Nat) {A : Type}
    (q : Move Word) (hq : q ≠ .query) (hrows : ∀ opened, q ≠ .rows opened) (d : LazyDriver A) :
    HashOnly ((driveLazy lazyOps fuel fallback q).run d) := by
  cases q with
  | query => exact absurd rfl hq
  | rows opened => exact absurd rfl (hrows opened)
  | send x => simp only [driveLazy, StateT.run]; hash_steps
  | sample => simp only [driveLazy, StateT.run]; hash_steps
  | grind => simp only [driveLazy, StateT.run]; hash_steps
  | commit word => simp only [driveLazy, StateT.run]; hash_steps

/-- **A `query` is answered without a call**, and if it is answered by the matrix `0` at some
positions the run awaits their rows. -/
theorem driveLazy_query (fuel : Nat) (d : LazyDriver (List E)) :
    ∃ v : Move.Answer (Move.query : Move Word) × LazyDriver (List E),
      (driveLazy lazyOps fuel (fun _ ↦ (0, [])) .query).run d = pure v ∧
        ∀ ps : List Nat, v.1 = ((0, ps) : Move.Answer (Move.query : Move Word)) →
          ps = [] ∨ Awaiting v.2 ps := by
  simp only [driveLazy, StateT.run]
  split
  · split
    · exact ⟨_, rfl, fun ps h ↦ .inl (Prod.mk.inj h).2.symm⟩
    · refine ⟨_, rfl, fun ps' h ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact .inr ⟨by assumption, rfl, _, _, _, _, by assumption, by assumption, rfl⟩
  · exact ⟨_, rfl, fun ps h ↦ .inl (Prod.mk.inj h).2.symm⟩

/-- **A `rows` move programs points only**, and if the run awaits the rows of the matrix `0` at
some positions, the rows paired with them are among the programmed points. -/
theorem logs_rows (fuel : Nat) (opened : List (List K)) (d : LazyDriver (List E)) :
    Logs ((driveLazy lazyOps fuel (fun _ ↦ (0, [])) (.rows opened)).run d) fun _ w ↦
      AllOpened w ∧ ∀ ps, Awaiting d ps → ∀ row ∈ (ps.zip opened).map Prod.snd,
        LazyEvent.opened (rowBytes row) ∈ w := by
  simp only [driveLazy, StateT.run]
  split
  · rename_i i ps k hstop hawait hprog
    split
    · rename_i htree
      refine (logs_pure _).mono fun _ w h ↦ ⟨h.2 ▸ allOpened_nil, ?_⟩
      rintro ps' ⟨-, -, ps₀, k', tree', row', hprog', htree', -⟩
      rw [hprog] at hprog'
      obtain ⟨rfl, -, -⟩ := VerifierProgram.query.inj hprog'
      rw [htree] at htree'
      exact absurd htree' (by simp)
    · rename_i tree row htree
      split
      · rename_i hi
        refine Logs.bind (logs_forM _ (fun y ↦ rowBytes y.2) (fun ⟨_, _⟩ ↦ logs_program _ _) _)
          (fun _ ↦ logs_pure _) ?_
        rintro _ w₁ _ w₂ hw₁ ⟨-, rfl⟩
        rw [List.append_nil, hw₁]
        refine ⟨fun e he ↦ ?_, ?_⟩
        · obtain ⟨y, -, rfl⟩ := List.mem_map.mp he
          exact ⟨_, rfl⟩
        · rintro ps' ⟨-, -, ps₀, k', tree', row', hprog', htree', rfl⟩ leaf hleaf
          rw [hprog] at hprog'
          obtain ⟨-, rfl, -⟩ := VerifierProgram.query.inj hprog'
          subst hi
          rw [htree] at htree'
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj htree')
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hleaf
          exact List.mem_map.mpr ⟨y, hy, rfl⟩
      · rename_i hi
        refine (logs_pure _).mono fun _ w h ↦ ⟨h.2 ▸ allOpened_nil, ?_⟩
        rintro ps' ⟨-, -, ps₀, k', tree', row', hprog', -, -⟩
        rw [hprog] at hprog'
        obtain ⟨rfl, -, -⟩ := VerifierProgram.query.inj hprog'
        exact absurd rfl hi
  · rename_i hne
    refine (logs_pure _).mono fun _ w h ↦ ⟨h.2 ▸ allOpened_nil, ?_⟩
    rintro ps' ⟨hstop, hawait, ps₀, k', tree', row', hprog', -, -⟩
    exact absurd hprog' (hne _ _ _ hstop hawait)

/-- Planting a tree appends queries of `H` only. -/
theorem hashOnly_plantStep (n logInvRate : Nat) : HashOnly (plantStep n logInvRate) := by
  unfold plantStep
  exact (hashOnly_plantLevels _).bind fun _ ↦ (hashOnly_oodPointWith _ _).bind fun _ ↦
    (hashOnly_oodPointWith _ _).bind fun _ ↦ hashOnly_pure _

/-- Starting an opening appends queries of `H` only. -/
theorem hashOnly_openStep (n logInvRate : Nat) (commitment : Commitment) (p : Vector E n)
    (value : E) : HashOnly (openStep n logInvRate commitment p value) := by
  unfold openStep
  exact (hashOnly_oodPointWith _ _).bind fun _ ↦ (hashOnly_claimSeedWith _ _ _).bind fun _ ↦
    hashOnly_pure _

omit [ZkLayoutFacts] [ZkLayoutM2] in
/-- **A move of the script in the game appends what it appends in the run of the opening.** -/
theorem logs_gameMove_iop (choice : EnvChoice) (mv : Move Word)
    (g : GameState choice.n) {R : mv.Answer × LazyDriver (List E) → List LazyEvent → Prop}
    (h : Logs ((driveLazy lazyOps grindTries (fun _ ↦ (0, [])) mv).run g.driver) R) :
    Logs ((gameMove choice (.iop mv)).run g) fun y w ↦
      ∃ a, (a.1, { g with driver := a.2 }) = y ∧ R a w := by
  show Logs ((fun y ↦ (y.1, { g with driver := y.2 })) <$>
    (driveLazy lazyOps grindTries (fun _ ↦ (0, [])) mv).run g.driver) _
  exact h.map _

/-- A move of the game other than a `query` and a `rows` move of the script appends to the log:
queries of `H`, and for `announce` what the environment's choice of the point appends. -/
theorem logs_gameMove (choice : EnvChoice) (q : GMove choice.n)
    (hq : q ≠ .iop .query) (hrows : ∀ opened, q ≠ .iop (.rows opened))
    (g : GameState choice.n) : Logs ((gameMove choice q).run g) fun _ _ ↦ True := by
  cases q with
  | plant =>
    rw [gameMove_plant_run]
    exact ((hashOnly_plantStep _ _).bind fun _ ↦ hashOnly_pure _).mono fun _ _ _ ↦ trivial
  | announce o =>
    rw [gameMove_announce_run]
    refine Logs.bind (logs_env _) (S := fun _ _ _ ↦ True) (fun pd ↦ ?_)
      fun _ _ _ _ _ _ ↦ trivial
    split
    · exact ((hashOnly_openStep _ _ _ _ _).bind fun _ ↦ hashOnly_pure _).mono
        fun _ _ _ ↦ trivial
    · exact (hashOnly_pure _).mono fun _ _ _ ↦ trivial
  | iop mv =>
    exact (logs_gameMove_iop choice mv g (hashOnly_driveLazy _ _ mv (fun h ↦ hq (congrArg _ h))
      (fun opened h ↦ hrows opened (congrArg _ h)) g.driver)).mono fun _ _ _ ↦ trivial

theorem hashOnly_lazyEnd (n logInvRate : Nat) (commitment : Commitment) (p : Vector E n)
    (value : E) (driver : LazyDriver (List E)) :
    HashOnly (lazyEnd n logInvRate commitment p value driver) := by
  unfold lazyEnd
  split
  · exact hashOnly_pure _
  · refine (hashOnly_verifyFoldsH _ _ _ _).bind fun r ↦ ?_
    split <;> exact hashOnly_pure _

/-- The end of the game appends to the log: the verifier's queries of `H`, and what the
environment's decision appends. -/
theorem logs_gameEnd (choice : EnvChoice) (g : GameState choice.n) :
    Logs (gameEnd choice g) fun _ _ ↦ True := by
  unfold gameEnd
  split
  · exact (logs_pure _).mono fun _ _ _ ↦ trivial
  · split
    · exact logs_env _
    · exact Logs.bind (hashOnly_lazyEnd _ _ _ _ _ _) (fun _ ↦ logs_env _)
        fun _ _ _ _ _ _ ↦ trivial

/-! ## The environment -/

/-- **A `query` of the script in the game** returns one answer and state, with no call. -/
theorem gameMove_query_run (choice : EnvChoice) (g : GameState choice.n) :
    ∃ v : Move.Answer (Move.query : Move Word) × LazyDriver (List E),
      (gameMove choice (.iop .query)).run g = pure (v.1, { g with driver := v.2 }) ∧
        ∀ ps : List Nat, v.1 = ((0, ps) : Move.Answer (Move.query : Move Word)) →
          ps = [] ∨ Awaiting v.2 ps := by
  obtain ⟨v, hv, hprop⟩ := driveLazy_query grindTries g.driver
  refine ⟨v, ?_, hprop⟩
  show (fun y ↦ (y.1, { g with driver := y.2 })) <$>
    (driveLazy lazyOps grindTries (fun _ ↦ (0, [])) .query).run g.driver = _
  rw [hv]
  rfl

omit [ZkLayoutFacts] in
/-- The support of a move of the environment over `quietBase`. -/
theorem mem_support_gameEnv {choice : EnvChoice} {q : GMove choice.n}
    {s : GameState choice.n × (RomSim × QState)}
    {z : q.Answer × GameState choice.n × (RomSim × QState)}
    (hz : z ∈ support ((gameEnv quietBase choice q).run s)) :
    ((z.1, z.2.1), z.2.2) ∈ support ((inRom quietBase ((gameMove choice q).run s.1)).run s.2) := by
  rw [gameEnv, inRomS_run, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact hr

/-- **A move of the environment keeps `EnvInv` and appends to the log**: a `rows` move programmed
points only. -/
theorem envInv_step (choice : EnvChoice) (τ : GHistory choice.n) (q : GMove choice.n)
    (s : GameState choice.n × (RomSim × QState)) (h : EnvInv τ s) :
    ∀ z ∈ support ((gameEnv quietBase choice q).run s),
      EnvInv (τ ++ [⟨q, z.1⟩]) z.2 ∧
        ∃ w, logOf z.2 = logOf s ++ w ∧ ∀ opened, q = .iop (.rows opened) → AllOpened w := by
  intro z hz
  have hz' := mem_support_gameEnv hz
  -- what the move appends
  have hkind : ∃ w, logOf z.2 = logOf s ++ w ∧
      ∀ opened, q = .iop (.rows opened) → AllOpened w := by
    by_cases hq : q = .iop .query
    · subst hq
      obtain ⟨v, hrun, -⟩ := gameMove_query_run choice s.1
      rw [hrun] at hz'
      obtain ⟨w, hw, -, rfl⟩ := logs_pure _ _ _ hz'
      exact ⟨[], hw, fun _ _ ↦ allOpened_nil⟩
    by_cases hrows : ∃ opened, q = .iop (.rows opened)
    · obtain ⟨opened, rfl⟩ := hrows
      obtain ⟨w, hw, -, -, hall, -⟩ :=
        logs_gameMove_iop choice _ s.1 (logs_rows grindTries opened s.1.driver) _ _ hz'
      exact ⟨w, hw, fun _ _ ↦ hall⟩
    · obtain ⟨w, hw, -⟩ := logs_gameMove choice q hq
        (fun opened h ↦ hrows ⟨opened, h⟩) s.1 _ _ hz'
      exact ⟨w, hw, fun opened h ↦ absurd ⟨opened, h⟩ hrows⟩
  refine ⟨⟨fun g hg ↦ ?_, fun τ₀ ps hlast ↦ ?_⟩, hkind⟩
  · obtain ⟨w, hw, -⟩ := hkind
    rw [hw]
    rcases (sentRow_concat_iff τ q z.1 g).mp hg with
      hsent | ⟨τ₀, ps, opened, row, hτ, rfl, hrow, rfl⟩
    · exact List.mem_append_left _ (h.1 g hsent)
    · rcases h.2 τ₀ ps hτ with rfl | hawait
      · simp at hrow
      · obtain ⟨w', hw', -, -, -, hmem⟩ :=
          logs_gameMove_iop choice _ s.1 (logs_rows grindTries opened s.1.driver) _ _ hz'
        have hww : w = w' := List.append_cancel_left (hw.symm.trans hw')
        rw [hww]
        exact List.mem_append_right _ (hmem ps hawait row hrow)
  · obtain ⟨-, hlast'⟩ := List.append_inj' hlast rfl
    obtain ⟨hq, hans⟩ := Sigma.mk.inj (List.singleton_inj.mp hlast')
    subst hq
    obtain ⟨v, hrun, hprop⟩ := gameMove_query_run choice s.1
    rw [hrun] at hz'
    obtain ⟨-, -, hval, -⟩ := logs_pure _ _ _ hz'
    obtain ⟨h1, h2⟩ := Prod.mk.inj hval
    rcases hprop ps (h1.symm.trans (eq_of_heq hans)) with hnil | hawait
    · exact .inl hnil
    · refine .inr ?_
      rw [h2]
      exact hawait

/-- **The end of the game appends to the log.** -/
theorem gamePost_log (choice : EnvChoice)
    (z : Unit × GameState choice.n × (RomSim × QState)) :
    ∀ out ∈ support (gamePost quietBase choice z), ∃ w, out.2.2.2 = logOf z.2 ++ w :=
  fun out hout ↦ (logs_gameEnd choice z.2.1 z.2.2 out hout).imp fun _ h ↦ h.1

end LeanPcs.Zk.Masked

end
