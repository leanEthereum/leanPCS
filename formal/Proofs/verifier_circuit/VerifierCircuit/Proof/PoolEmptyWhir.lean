module

public import VerifierCircuit.Proof.PoolEmptyLevel
public import VerifierCircuit.Proof.AsmUTraceBounds
import VerifierCircuit.Proof.FinishFrontCoverage

/-! # The close of the pool at the hints of the empty proof

The universal circuit is recorded with the proof `[]`, so each read of the transcript gives zero bytes. Each level of
the class opens a tree whose paths are labelled by the pruned reader, and each other level gives and takes dead claims
(`level_empty`). After the levels the pool holds the trees of the class (`EmptyPool`), and its close records
(`EmptyPool.records`). This holds where the ladder reads as a class of the range at the recorded hints (`HintsRead`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal (Range)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder FoldState)
open Security.Pi1 (Input)

/-- The ladder reads as the class `c` of the range at the hints of `b`, and the height hint of each level of `c` is the
height of the level. -/
structure HintsRead (ladder : Ladder) (b : Builder) (c : Config) : Prop where
  config : c ∈ ladder.configs.flatten
  reads : LadderReads (hints b) ladder c
  heights : ∀ i slot, ladder.levels[i]? = some slot → i < c.folds.length → slot.height.value = classHeight c i

/-- The empty pool holds no tree. -/
theorem EmptyPool.default (c : Config) (levels : List Universal.Whir.Level) (b : Builder) :
    EmptyPool c levels 0 {} b where
  bound := ⟨fun _ m => (nomatch m), fun _ m => (nomatch m)⟩
  gives := rfl
  takes := rfl
  trees := ⟨[], [], [], fun _ _ _ => Inhabited.default, ⟨by simp [HashPool.claimsAt], by simp [HashPool.claimsAt]⟩,
    by simp, by simp, fun _ m => nomatch m⟩

/-- The levels from `k` on keep the readiness of the builder, the cursor of the empty proof and the pool of the empty
proof. -/
private theorem levels_empty {s₀ : Builder} {opening : Universal.Opening} (shape : LadderShape opening.ladder)
    (cells : LadderBound opening.ladder s₀) (nonzero : ∀ slot ∈ opening.ladder.levels, slot.active ≠ .constant 0)
    {c : Config} (read : HintsRead opening.ladder s₀ c)
    (lanes : ∀ top, opening.ladder.top = some top → opening.ladder.lanes.value ≤ 2 ^ top.folds[0]!) :
    ∀ (n k : ℕ) {state : FoldState} {pool : Universal.Merkle.Pool} {s : Builder} {t : Transcript},
      FinishReady s → SpongeBound t.sponge s → FoldBoundU state s → PoolBound pool s → Keeps s₀ s →
      EmptyCursor s t → EmptyPool c opening.ladder.levels k pool s →
      ∀ {r : FoldState × Universal.Merkle.Pool} {u : Transcript} {b : Builder},
        (((List.range' k n).foldlM (fun (x : FoldState × Universal.Merkle.Pool) level =>
          match x with | (state, pool) => state.level Universal.Merkle.openings pool opening.ladder level)
          (state, pool)).run t).run s =
          some ((r, u), b) →
        FinishReady b ∧ SpongeBound u.sponge b ∧ FoldBoundU r.1 b ∧ PoolBound r.2 b ∧ Keeps s₀ b ∧
          EmptyPool c opening.ladder.levels (k + n) r.2 b
  | 0, k, _, _, _, _, ready, sponge, fold, bound, keeps, _, pool, _, _, _, hrun => by
    simp only [List.range'_zero] at hrun
    cases hrun
    exact ⟨ready, sponge, fold, bound, keeps, pool⟩
  | n + 1, k, state, pool, s, t, ready, sponge, fold, bound, keeps, cursor, hpool, r, u, b, hrun => by
    simp only [List.range'_succ] at hrun
    obtain ⟨next, v, d, step, rest⟩ := seqWalk hrun
    have size := keeps.size
    obtain ⟨readyD, -, spongeD, foldD, boundD⟩ := (levelU_ready poolOpeningsReady t state pool opening.ladder k
      fold bound (cells.grow size)).run ready sponge step
    obtain ⟨keepsD, -, cursorD, poolD⟩ :=
      level_empty ready.allocated cursor keeps shape cells nonzero read.config read.reads
      read.heights lanes fold.root hpool step
    have tail := levels_empty shape cells nonzero read lanes n (k + 1) readyD spongeD foldD boundD (keeps.trans keepsD)
      cursorD poolD rest
    rwa [Nat.add_right_comm, Nat.add_assoc] at tail

/-- At the empty proof the levels and the last part of WHIR leave a pool whose close records, where the ladder reads
as a class of the range at the hints of the start (`HintsRead`). -/
theorem levelsAndLast_close {s : Builder} {t : Transcript} (ready : FinishReady s) (sponge : SpongeBound t.sponge s)
    (cursor : EmptyCursor s t) {opening : Universal.Opening} (root : Bounded opening.root s)
    (target : ValBound opening.target s) (cells : LadderBound opening.ladder s) (shape : LadderShape opening.ladder)
    (nonzero : ∀ slot ∈ opening.ladder.levels, slot.active ≠ .constant 0)
    (lanes : opening.ladder.lanes.value ≤ 2 ^ LeanVM.Parameters.Whir.initialFold)
    (basis : ∀ (pt : List Val) (b : Builder), s.values.size ≤ b.values.size → ListBound pt b →
      ReadyStep b (opening.basis pt) ValBound)
    (basisKept : ∀ pt, @KeepsPorts allocatedKept _ (opening.basis pt))
      {c : Config} (read : HintsRead opening.ladder s c)
    {fold : FoldState} {pool : Universal.Merkle.Pool} {v : Transcript} {b : Builder}
    (run : ((levelsAndLast opening).run t).run s = some (((fold, pool), v), b)) :
    ∃ sizes, opening.ladder.pool = some sizes ∧ Records b (pool.close sizes) (HashPool.Closed pool sizes) := by
  obtain ⟨sizes, hsizes⟩ := Option.isSome_iff_exists.mp shape.pool
  refine ⟨sizes, hsizes, ?_⟩
  have lanes' : ∀ top, opening.ladder.top = some top → opening.ladder.lanes.value ≤ 2 ^ top.folds[0]! :=
    fun top htop => (shape.top_fold htop) ▸ lanes
  unfold levelsAndLast at run
  obtain ⟨⟨state, pool'⟩, u, d, loop, rest⟩ := seqWalk run
  obtain ⟨_, w, e, last, done⟩ := seqWalk rest
  have eq : (((state, pool'), w), e) = (((fold, pool), v), b) := Option.some.inj done
  have hpool : pool' = pool := congrArg (fun x => x.1.1.2) eq
  have hb : e = b := congrArg (fun x => x.2) eq
  rw [← hpool, ← hb]
  rw [List.range_eq_range'] at loop
  obtain ⟨readyD, spongeD, foldD, -, keepsD, poolD⟩ := levels_empty shape cells nonzero read lanes' _ 0 ready sponge
    (FoldBoundU.new opening target root) (PoolBound.empty s) (Keeps.refl s) cursor (EmptyPool.default _ _ s) loop
  have keepsLast : Keeps d e := (@KeepsPorts.eq allocatedKept _ _
    ((lastU_effect (inv := allocatedKept) (act := instPortActionsWalk (inv := allocatedKept)) state opening
      basisKept) u) _ _ _
      last).1
  have readyE := ((lastU_ready u state opening foldD (cells.grow (keepsD.size)) fun pt b' z hpt =>
    basis pt b' (keepsD.size.trans z) hpt).run readyD spongeD last).1
  exact EmptyPool.records readyE.allocated readyE.zero shape hsizes read.config
    ((Nat.zero_add _ ▸ poolD).keep keepsLast)

/-- The seed of the transcript with the proof `[]` reads and has no proof byte. -/
theorem seed_emptyCursor {iv : Digest256} {ws : Digest} {b a : Builder} {t : Transcript}
    (seed : (Transcript.new [] iv ws).run b = some (t, a)) : EmptyCursor a t := by
  change ((Sponge.new iv ws).run b).bind _ = _ at seed
  obtain ⟨⟨sponge, c⟩, -, h⟩ := Option.bind_eq_some_iff.mp seed
  cases h
  exact ⟨rfl, rfl⟩

/-- At the front recording of the empty proof the pool after the levels has its sizes and its close runs, where the
ladder reads as a class of the range at the recorded hints. -/
theorem poolClose_empty {code : List K} {r : Range} {l : LeanVM.Protocol.Verifier.Layout} (hr : r.layout code = some l)
    {f : FrontTraceU} (front : recordedFrontU l r code (Vector.replicate 32 0) [] f)
    (shape : LadderShape f.result.opening.ladder)
    (nonzero : ∀ slot ∈ f.result.opening.ladder.levels, slot.active ≠ .constant 0)
    (lanes : f.result.opening.ladder.lanes.value ≤ 2 ^ LeanVM.Parameters.Whir.initialFold)
    {c : Config} (read : HintsRead f.result.opening.ladder f.builder c)
    {fold : FoldState} {pool : Universal.Merkle.Pool} {v : Transcript} {b : Builder}
    (run : ((levelsAndLast f.result.opening).run f.transcript).run f.builder = some (((fold, pool), v), b)) :
    ∃ sizes, f.result.opening.ladder.pool = some sizes ∧
      ∃ q d, (Universal.Merkle.Pool.close pool sizes).run b = some (q, d) := by
  obtain ⟨ws, b₀, t, a, pub, seed, walk⟩ := frontU_parts front
  have seedReady := recorded_seed_ready pub seed
  have inputs : Bounded ws a := (initial_prefix pub seed rfl).2.2.1
  obtain ⟨ready, -, sponge, root, cells, target, -, -, basis⟩ :=
    (walkU_ready l r a t inputs (keccakRunsU_of_layout hr)).run seedReady.1 seedReady.2 walk
  have cursor : EmptyCursor f.builder f.transcript :=
    (@walkU_effect (preserving EmptyCursor) emptyCursorRules l r ws).run (seed_emptyCursor seed) walk
  obtain ⟨sizes, hsizes, q, d, close, -⟩ :=
    levelsAndLast_close ready sponge cursor root target cells shape nonzero lanes
    basis (fun pt => walkU_basis_ports (inv := allocatedKept) walk pt) read run
  exact ⟨sizes, hsizes, q, d, close⟩

end VerifierCircuit.Proof
