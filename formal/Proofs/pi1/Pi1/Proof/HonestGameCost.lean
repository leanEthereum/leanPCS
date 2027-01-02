module

public import Pi1.Proof.HonestGameOpen
public import Pi1.Proof.HonestGameNatural
public import Pi1.Proof.HonestPorts
public import Pi1.Proof.KnowledgeBound
public import Pi1.Proof.Knowledge
public import PcsUse.Cost

/-!
# The honest run's calls before an opening

Each part of the honest run makes a bounded number of calls of `π`. At a stack of at most `32` variables, a commitment
makes at most `5 · 2^27` calls and an opening at most `19 · 2^27` (`commit_le`, `open_le`). The setup's
commitment is the same. Each part of the chain makes at most `2^10` calls. These parts are the IV (`iv_cost`), the seed
(`seed_cost`), the first round (`firstRound_cost`), the rounds after `C2`'s commitment (`streamTail_cost`, one block
for each round of at most three scalars) and the verifier reading (`claimsOf_cost`, the `2^9` blocks of the chain
program). So the run before the point of each opening makes at most `2^33` calls in addition to the calls of the
adversary (`pre0_cost`, `mid0_cost` and the same for the other openings).
-/

@[expose] public section

namespace Pi1.Proof.Game

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Pi1.Statement Pi1.Proof.Honest
open Pi1.Proof.FiatShamir Security
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Security.Pi1
open Spec.Transcript (KeccakChannel)
open Spec.VerifierCircuit (Circuit)
open LeanPcs.Zk.Masked.Calls (commitCost openCost)
open LeanPcs.Sound.Calls (blocks blocks_mono)
open Pi2.Sound (Calls calls_map_iff calls_bind)
open PcsUse (Always)
open PcsUse.Chain (cost_bind_always cost_map cost_mono cost_pure)
open PcsUse.Honest (CostE costE_bind costE_bind_always costE_lift costE_mono costE_pure costE_someOr costE_throw
  alwaysOk_lift someOr)

/-! ## leanPCS at the stacks' sizes -/

/-- The calls of a commitment and an opening at the shapes of `16` to `32` variables. -/
theorem costs_le {n : ℕ} (h1 : 16 ≤ n) (h2 : n ≤ 32) :
    openCost LeanVM.Prover.grindTries n ≤ 19 * 2 ^ 27 ∧ commitCost n ≤ 5 * 2 ^ 27 := by
  interval_cases n <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-- **A commitment of a stack of at most `32` variables makes at most `5 · 2^27` calls.** -/
theorem commit_le {L : Layout} {g : ℕ} (hv : Spec.LeanPcs.ValidSize (stackShape L g)) (hg : L.stacks.getD g 0 ≤ 32) :
    commitCost (stackShape L g) ≤ 5 * 2 ^ 27 :=
  (costs_le hv.1 hg).2

/-- **An opening of a stack of at most `32` variables makes at most `19 · 2^27` calls.** -/
theorem open_le {L : Layout} {g : ℕ} (hv : Spec.LeanPcs.ValidSize (stackShape L g)) (hg : L.stacks.getD g 0 ≤ 32) :
    openCost LeanVM.Prover.grindTries (stackShape L g) ≤ 19 * 2 ^ 27 :=
  (costs_le hv.1 hg).1

/-! ## The chain -/

/-- The bytes a draw hashes after a write to a channel that has absorbed what it read. -/
theorem length_absorbing_writeBytes {ch : KeccakChannel} (ha : ch.absorbed = ch.cursor) (b : Bytes) :
    (writeBytes ch b).absorbing.length ≤ ch.state.length + b.length := by
  simp only [KeccakChannel.absorbing, writeBytes, List.length_append, Array.length_toList, Array.size_extract,
    Array.size_append, List.size_toArray, ha]
  omega

theorem drawWith_cost (d : Draw) (ch : KeccakChannel) :
    Calls (drawWith Rpm.queryPermutation d ch) (blocks ch.absorbing.length) := by
  cases d with
  | plain =>
    refine (calls_map_iff _ _ _).2 ?_
    rw [← Nat.add_zero (blocks _)]
    exact calls_bind (Pi2.Sound.chainStateWith_calls _) fun _ ↦ trivial
  | wide n =>
    rw [← Nat.add_zero (blocks _)]
    exact calls_bind (Pi2.Sound.chainRateWith_calls _) fun _ ↦ trivial

/-- **A round written makes a call a block of the state and its bytes.** -/
theorem writeRound_cost (root : Bytes) (values : List E) (d : Draw) {ch : KeccakChannel}
    (ha : ch.absorbed = ch.cursor) (hs : ch.state.length = Spec.Chain.stateBytes) {n : ℕ}
    (hn : 40 + root.length + 24 * values.length ≤ n) :
    Calls (writeRound Rpm.queryPermutation root values d ch) (blocks n) := by
  refine cost_mono (drawWith_cost d _) (blocks_mono ?_)
  have h := length_absorbing_writeBytes ha (root ++ values.flatMap Spec.Chain.scalarBytes)
  simp only [List.length_append, List.length_flatMap, Pi2.Bytes.length_scalarBytes, List.map_const',
    List.sum_replicate, smul_eq_mul, hs] at h
  rw [show Spec.Chain.stateBytes = 40 from rfl] at h
  omega

/-- **Rounds written of at most three scalars each make a call each.** -/
theorem writeRounds_cost (L : ChainLayout) (msg : Done → List E) (hmsg : ∀ d, (msg d).length ≤ 3) :
    ∀ (n : ℕ) (done : Done) {ch : KeccakChannel}, ch.absorbed = ch.cursor →
      ch.state.length = Spec.Chain.stateBytes → Calls (writeRounds Rpm.queryPermutation L msg n done ch) n
  | 0, _, _, _, _ => trivial
  | n + 1, done, ch, ha, hs => by
    rw [writeRounds, Nat.add_comm n 1]
    refine cost_bind_always (cost_mono (writeRound_cost [] (msg done) _ ha hs le_rfl) ?_)
      (always_writeRound _ _ _ _) fun ⟨_, _⟩ hr ↦ writeRounds_cost L msg hmsg n _ hr.1 hr.2
    have := hmsg done
    unfold blocks
    simp only [List.length_nil]
    omega

/-- The honest tail's message has at most three scalars. -/
theorem length_honest (t : Tail) (pre : List E) : (Tail.honest t pre).length ≤ 3 := by
  rw [Tail.honest.eq_1, Tail.honestMsg]
  split_ifs
  · simp [honestSent]
  · simp [Tail.honestA]
  · exact JointSum.length_honestRow_le _ _ _ _
  · simp [JointSum.honestSlot, honestSent]

/-- The packs have at most two tables. -/
theorem length_tables_le (packs : Spec.Pi1.Keccak.Packs) : packs.tables.length ≤ 2 := by
  unfold Spec.Pi1.Keccak.Packs.tables
  split <;> simp

/-- The seed hashes one block of the name, the IV and the input. -/
theorem seed_cost {iv : Bytes} (hiv : iv.length = Spec.Chain.stateBytes) (i : Input) :
    Calls (Spec.Pi1.seedWith Rpm.queryPermutation iv i.toList) 1 := by
  unfold Spec.Pi1.seedWith Spec.Transcript.seedWith
  refine cost_mono (Pi2.Sound.chainStateWith_calls _) ?_
  have hname : (ascii "leanVM-pi1-v1").length = 13 := by decide
  simp only [List.length_append, hname, hiv, Vector.length_toList]
  decide

theorem always_seed (iv publicInput : Bytes) :
    Always (Spec.Pi1.seedWith Rpm.queryPermutation iv publicInput) (·.length = Spec.Chain.stateBytes) := by
  unfold Spec.Pi1.seedWith Spec.Transcript.seedWith
  exact Pi2.Sound.always_chainStateWith_length _

/-- The IV hashes at most `2^10` blocks. -/
theorem iv_cost (c : Circuit) {shape : Bytes} (hshape : shape.length ≤ 2 ^ 16) (root : Root) :
    Calls (Spec.Chain.chainStateWith Rpm.queryPermutation (ivInput c shape root)) (2 ^ 10) := by
  refine cost_mono (Pi2.Sound.chainStateWith_calls _) ?_
  simp only [ivInput, blocks, List.length_append, LeanPcs.length_digestBytes, Spec.keccak256,
    Spec.keccak256With, Id.run_map, LeanVM.Protocol.KeccakHash.digestBytes_length]
  simp [ascii]
  omega

/-- **The rounds after `C2`'s commitment** make a call each, and one for `C2`'s root. -/
theorem streamTail_cost (s : Setup) (c : Circuit) (w : Array UInt64) (r1 r2 : Spec.LeanPcs.Commitment)
    (front : List E) {ch : KeccakChannel} (ha : ch.absorbed = ch.cursor)
    (hs : ch.state.length = Spec.Chain.stateBytes) :
    Calls (streamTail Rpm.queryPermutation s c w r1 r2 front ch) (1 + (7 + s.layout.rows +
      s.layout.packs.tables.length + s.layout.slots + 0)) := by
  unfold streamTail
  refine cost_bind_always (cost_mono (writeRound_cost _ [] _ ha hs le_rfl) ?_) (always_writeRound _ _ _ _)
    fun ⟨_, _⟩ hr ↦ cost_bind_always (writeRounds_cost _ _ (fun _ ↦ length_honest _ _) _ _ hr.1 hr.2)
      (PcsUse.always_true _) fun ⟨_, _⟩ _ ↦ cost_pure _ 0
  simp only [LeanPcs.length_digestBytes, List.length_nil]
  decide

/-- **The verifier reading** hashes the seed and the chain program's rounds. -/
theorem claimsOf_cost {s : Setup} (hv : VerifierProg s) {iv : Bytes} (hiv : iv.length = Spec.Chain.stateBytes)
    (i : Input) (stream : Bytes) :
    Calls (claimsOf Rpm.queryPermutation s.layout iv i.toList stream)
      (1 + roundsCost Knowledge.chainLayout 0 (Knowledge.roundsOf s.layout)) := by
  rw [claimsOf_eq_of_obsEq _ (hv _ Rpm.Comp)]
  exact cost_bind_always (seed_cost hiv i) (always_seed _ _) fun _ hst ↦ (calls_map_iff _ _ _).2
    (calls_runW _ _ _ rfl hst (Knowledge.chainLayout_fits _))

/-! ## The parts of the run -/

/-- A commitment of a stack of the setup. -/
theorem commit_costE {s : Setup} {shape : Bytes} (hsz : SizesFit s shape) (hg : GameSizes s) {g : ℕ} (h3 : g < 3)
    (w : Vector K (2 ^ (stackShape s.layout g))) (e : IOut) :
    CostE (someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (stackShape s.layout g) w) e) (5 * 2 ^ 27) :=
  costE_someOr (cost_mono (PcsUse.commit_cost' _ w) (commit_le (hsz.valid g h3) (hg.stackVars g h3))) e

/-- An opening of a stack of the setup. -/
theorem prove_costE {s : Setup} {shape : Bytes} (hsz : SizesFit s shape) (hg : GameSizes s) {g : ℕ} (h3 : g < 3)
    (cm : Spec.LeanPcs.Prover.Committed (stackShape s.layout g)) (z : Vector E (stackShape s.layout g)) (e : IOut) :
    CostE (someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation cm z) e) (19 * 2 ^ 27) :=
  costE_someOr (cost_mono (PcsUse.prove_cost' (hsz.valid g h3) cm z) (open_le (hsz.valid g h3) (hg.stackVars g h3))) e

/-- The verifier reading of the setup. -/
theorem claims_costE {s : Setup} {shape : Bytes} (hsz : SizesFit s shape) (hv : VerifierProg s) {iv : Bytes}
    (hiv : iv.length = Spec.Chain.stateBytes) (i : Input) (stream : Bytes) (e : IOut) :
    CostE (someOr (three <$> claimsOf Rpm.queryPermutation s.layout iv i.toList stream) e) (2 ^ 10) :=
  costE_someOr (cost_map _ (cost_mono (claimsOf_cost hv hiv i stream)
    (by have := Knowledge.roundsCost_roundsOf s.layout hsz.bytecode hsz.rounds; omega))) e

/-- The first round writes `C1`'s root and the bytecode's point and value in at most `8` blocks. -/
theorem firstRound_cost {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
    {wit : Input → Bytes → Option (Array UInt64)} {x : Pre} (hx : P0 c bytecode shape wit x)
    (hsz : SizesFit x.s shape) (r : Spec.LeanPcs.Commitment) {seed : Bytes}
    (hseed : seed.length = Spec.Chain.stateBytes) :
    Calls (writeRound Rpm.queryPermutation (Spec.LeanPcs.digestBytes r.root) ((portsOf c x.w).drop inputPorts)
      (.wide 5) (KeccakChannel.start seed [])) 8 := by
  obtain ⟨hs, -, -⟩ := hx
  refine cost_mono (writeRound_cost _ _ _ rfl hseed le_rfl) ?_
  rw [LeanPcs.length_digestBytes, length_drop_portsOf hs]
  have := hsz.bytecode
  unfold blocks
  omega

variable {m : Protocol} {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
  {wit : Input → Bytes → Option (Array UInt64)} {a : Root → Rpm.Comp Choice}

theorem stage0_cost {Q : ℕ} (hQ : Budget a Q) (hfix : commitCost m.fixedShape ≤ 5 * 2 ^ 27) :
    CostE (stage0 m a) (5 * 2 ^ 27 + Q) := by
  unfold stage0
  refine costE_bind (costE_lift (cost_mono (PcsUse.queryCostAtMost_recorded (cost_map _ (PcsUse.commit_cost' _ _)))
    hfix)) fun ⟨co, _⟩ ↦ ?_
  rcases co with _ | root
  · exact costE_bind (b := 0) (costE_lift (hQ _)) fun _ ↦ costE_throw _ 0
  · exact costE_bind (b := 0) (costE_lift (hQ _)) fun _ ↦ costE_pure _ 0

/-- **Before `C1`'s commitment** the run makes the calls of the setup's commitment, of the adversary and of the IV. -/
theorem pre0_cost {Q : ℕ} (hQ : Budget a Q) (hfix : commitCost m.fixedShape ≤ 5 * 2 ^ 27)
    (hshape : shape.length ≤ 2 ^ 16) : CostE (pre0 m c bytecode shape wit a) (Q + 2 ^ 30) := by
  unfold pre0
  refine costE_mono (costE_bind (stage0_cost hQ hfix) fun b ↦
    costE_bind (b := 0) (costE_lift (iv_cost c hshape b.1)) fun iv ↦ ?_) (by omega)
  split
  · split
    · exact costE_pure _ 0
    · exact costE_throw _ 0
  · exact costE_throw _ 0

/-- **From `C1`'s commitment to its point** the run makes the calls of the first round, `C2`'s commitment, the rest
of the stream, `F`'s commitment and the verifier reading. -/
theorem mid0_cost {x : Pre} (hx : P0 c bytecode shape wit x) (hsz : SizesFit x.s shape) (hg : GameSizes x.s)
    (hv : VerifierProg x.s) (r1 : Spec.LeanPcs.Commitment) : CostE (mid0 c x r1) (2 ^ 31) := by
  have hr := hsz.rounds
  have ht := length_tables_le x.s.layout.packs
  unfold mid0
  exact costE_mono (costE_bind_always (costE_lift (seed_cost hx.2.1 _)) (alwaysOk_lift _ (always_seed _ _))
    fun _ hseed ↦ costE_bind_always (costE_lift (firstRound_cost hx hsz r1 hseed))
      (alwaysOk_lift _ (always_writeRound _ _ _ _)) fun _ hy ↦
    costE_bind (commit_costE hsz hg (by decide) _ _) fun _ ↦
    costE_bind (costE_lift (cost_mono (streamTail_cost _ _ _ _ _ _ hy.1 hy.2) (b := 2 ^ 6) (by omega))) fun _ ↦
    costE_bind (commit_costE hsz hg (by decide) _ _) fun _ ↦
    costE_bind (claims_costE hsz hv hx.2.1 _ _ _) fun _ ↦ costE_pure _ 0) (by omega)

/-- **Before `C2`'s commitment** the run makes the calls of `pre0`, `C1`'s commitment and the first round. -/
theorem pre1_cost {Q : ℕ} (hQ : Budget a Q) (hfix : commitCost m.fixedShape ≤ 5 * 2 ^ 27)
    (hshape : shape.length ≤ 2 ^ 16)
    (hsizes : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      SizesFit s shape)
    (hgame : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      GameSizes s) :
    CostE (pre1 m c bytecode shape wit a) (Q + 2 ^ 31) := by
  unfold pre1
  exact costE_mono (costE_bind_always (pre0_cost hQ hfix hshape) (alwaysOk_pre0 m c bytecode shape wit a) fun x hx ↦
    costE_bind (commit_costE (hsizes _ _ hx.1) (hgame _ _ hx.1) (by decide) _ _) fun first ↦
    costE_bind_always (costE_lift (seed_cost hx.2.1 _)) (alwaysOk_lift _ (always_seed _ _)) fun _ hseed ↦
    costE_bind (costE_lift (firstRound_cost hx (hsizes _ _ hx.1) first.commitment hseed)) fun _ ↦
      costE_pure _ 0) (by omega)

/-- **From `C2`'s commitment to its point** the run makes the calls of the rest of the stream, `F`'s commitment, the
verifier reading and `C1`'s opening. -/
theorem mid1_cost {b : Pre1} (hb : P1 c bytecode shape wit b) (hsz : SizesFit b.pre.s shape) (hg : GameSizes b.pre.s)
    (hv : VerifierProg b.pre.s) (r2 : Spec.LeanPcs.Commitment) : CostE (mid1 c b r2) (2 ^ 32) := by
  have hr := hsz.rounds
  have ht := length_tables_le b.pre.s.layout.packs
  unfold mid1
  exact costE_mono (costE_bind (costE_lift (cost_mono (streamTail_cost _ _ _ _ _ _ hb.2.1 hb.2.2) (b := 2 ^ 6)
    (by omega))) fun _ ↦
    costE_bind (commit_costE hsz hg (by decide) _ _) fun _ ↦
    costE_bind (claims_costE hsz hv hb.1.2.1 _ _ _) fun _ ↦
    costE_bind (prove_costE hsz hg (by decide) _ _ _) fun _ ↦ costE_pure _ 0) (by omega)

/-- **Before `F`'s commitment in the prover** the run makes the calls of `pre1`, `C2`'s commitment and the rest of the
stream. -/
theorem pre2_cost {Q : ℕ} (hQ : Budget a Q) (hfix : commitCost m.fixedShape ≤ 5 * 2 ^ 27)
    (hshape : shape.length ≤ 2 ^ 16)
    (hsizes : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      SizesFit s shape)
    (hgame : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      GameSizes s) :
    CostE (pre2 m c bytecode shape wit a) (Q + 3 * 2 ^ 30) := by
  unfold pre2
  exact costE_mono (costE_bind_always (pre1_cost hQ hfix hshape hsizes hgame)
    (alwaysOk_pre1 m c bytecode shape wit a) fun b hb ↦
    costE_bind (commit_costE (hsizes _ _ hb.1.1) (hgame _ _ hb.1.1) (by decide) _ _) fun _ ↦
    costE_bind (costE_lift (cost_mono (streamTail_cost _ _ _ _ _ _ hb.2.1 hb.2.2) (b := 2 ^ 6)
      (by have := (hsizes _ _ hb.1.1).rounds; have := length_tables_le b.pre.s.layout.packs; omega))) fun _ ↦
        costE_pure _ 0) (by omega)

/-- **From `F`'s commitment to its point** the run makes the calls of the verifier reading and of `C1`'s and `C2`'s
openings. -/
theorem mid2_cost {b : Pre2} (hb : P0 c bytecode shape wit b.pre) (hsz : SizesFit b.pre.s shape)
    (hg : GameSizes b.pre.s) (hv : VerifierProg b.pre.s) (r3 : Spec.LeanPcs.Commitment) :
    CostE (mid2 b r3) (5 * 2 ^ 30) := by
  unfold mid2
  exact costE_mono (costE_bind (claims_costE hsz hv hb.2.1 _ _ _) fun _ ↦
    costE_bind (prove_costE hsz hg (by decide) _ _ _) fun _ ↦
    costE_bind (prove_costE hsz hg (by decide) _ _ _) fun _ ↦ costE_pure _ 0) (by omega)

end Pi1.Proof.Game

end
