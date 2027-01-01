module

public import VerifierCircuit.Proof.WhirForward

public import VerifierCircuit.Proof.WhirLevelUForwardTail
public import VerifierCircuit.Proof.WhirQueriesUStage
public import VerifierCircuit.Proof.WalkSwitchSumcheckForward
public import VerifierCircuit.Proof.FinishWhirUPorts

/-! # One level of the loop from an accepting stock run

`levelWalk` is `FoldState.level` with its branches as `residualStep`, `nextStep` and `levelEnd` (`level_eq`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit.Universal.Whir (levelWeights)

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- `FoldState.level` with its branches named. -/
def levelWalk (state : FoldState) (pool : Universal.Merkle.Pool) (ladder : Ladder) (top : Config) (slot : Level)
    (k count : Nat) : Walk (FoldState × Universal.Merkle.Pool) := do
  let rounds ← (do
    let r ← Universal.switchedSumcheck state.claim 3 (List.replicate count (slot.active, none))
    pure (r.2, state.folds ++ r.1))
  let last ← Transcript.switched slot.last (List.replicate (4 * slot.blocks.length) (Val.constant 0), Val.constant 0)
    (residualStep slot.last slot.blocks)
  let next ← Transcript.switched slot.next
    ((state.root, List.replicate slot.ood.length (Val.constant 0)), Val.constant 0, last.2)
    (nextStep slot.next slot.ood)
  let positions ← Universal.Whir.queries next.2.2 slot
  let leafWords := 3 * 2 ^ count
  let eq ← liftM (Spec.VerifierCircuit.eqKernel (List.drop state.folds.length rounds.2))
  let lambda ← Transcript.switched slot.next (Val.constant 0) Transcript.sample
  let factors ← liftM (levelWeights k (if k = 0 then ladder.lanes else ⟨leafWords, leafWords, [.constant 1]⟩) eq)
  let opened ← Universal.Whir.rows Universal.Merkle.openings pool ⟨k, state.root, slot.height, slot.active⟩ positions
    (if k = 0 then ladder.lanes else ⟨leafWords, leafWords, [.constant 1]⟩) (rowFold k factors)
  levelEnd state slot top.logN rounds.1 rounds.2 last.1 next.1.1 next.1.2 next.2.1 lambda positions opened.1
    opened.2

theorem level_eq {state : FoldState} {pool : Universal.Merkle.Pool} {ladder : Ladder} {top : Config} {slot : Level}
    {k count : Nat} (htop : ladder.top = some top) (hslot : ladder.levels[k]? = some slot)
    (hcount : top.folds[k]? = some count) :
    FoldState.level state Universal.Merkle.openings pool ladder k = levelWalk state pool ladder top slot k count := by
  unfold FoldState.level
  simp only [htop, hslot]
  rw [liftM_some, pure_bind, liftM_some, pure_bind, hcount, liftM_some, pure_bind, foldRounds_eq]
  simp only [rows_choice]
  rfl

private theorem grindSample_then {β : Type} (sel : Val) {k : Val → Walk β} (h : ∀ x, SpongeRuns (k x) Clear Clear) :
    SpongeRuns (do Transcript.grindCheckIf sel LeanVM.Parameters.Whir.queryGrindingBits; let x ← Transcript.sample; k x)
      (·.ground = none) Clear := by
  have chain := (grindSample_clear sel LeanVM.Parameters.Whir.queryGrindingBits).bind h
  simpa only [bind_assoc] using chain

/-- The residual step clears a sponge that retains no challenge. -/
theorem residualStep_clear (sel : Val) (blocks : List Val) :
    SpongeRuns (residualStep sel blocks) (·.ground = none) Clear :=
  (SpongeRuns.mapM (fun block => switched_ground block _ (nextScalars_ground 4)) blocks).bind fun _ =>
    grindSample_then sel fun _ => SpongeRuns.pure _ _

/-- The next step clears a sponge. -/
theorem nextStep_clear (sel : Val) (ood : List Val) : SpongeRuns (nextStep sel ood) (fun _ => True) Clear :=
  (SpongeRuns.any _ _).bind fun _ => (SpongeRuns.any _ _).bind fun _ => (nextScalar_ground _).bind fun _ =>
    grindSample_then sel fun _ => SpongeRuns.pure _ _

/-- The query slots keep a clear sponge. -/
theorem queries_clear (first : Val) (slot : Level) :
    SpongeRuns (Universal.Whir.queries first slot) Clear Clear := by
  rw [queriesU_eq, sampleWindows]
  refine (SpongeRuns.forIn (fun x windows => ?_) _ _).bind fun _ => SpongeRuns.lift _ _
  obtain ⟨sel, i⟩ := x
  dsimp only
  split
  · exact (SpongeRuns.pure _ _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ => SpongeRuns.pure _ _
  · exact (switched_clear _ _ (sample_clear.imp (fun _ h => .inr h.2) fun _ h => h)).bind fun _ =>
      (SpongeRuns.lift _ _).bind fun _ => SpongeRuns.pure _ _

/-- The outputs of a level before the opening of its tree: the claim and the folds after the fold rounds, the residual
and the first query sample of the last branch, the root, the OOD samples, the OOD value and the first query sample of
the next branch, the query slots, the equality table and the batching challenge. -/
structure LevelHead where
  rounds : Val × List Val
  last : List Val × Val
  next : (Digest × List Val) × Val × Val
  positions : List Val
  eq : List Val
  lambda : Val

/-- The part of a level before the opening of its tree. -/
def levelHead (state : FoldState) (slot : Level) (count : Nat) : Walk LevelHead := do
  let rounds ← (do
    let r ← Universal.switchedSumcheck state.claim 3 (List.replicate count (slot.active, none))
    pure (r.2, state.folds ++ r.1))
  let last ← Transcript.switched slot.last (List.replicate (4 * slot.blocks.length) (Val.constant 0), Val.constant 0)
    (residualStep slot.last slot.blocks)
  let next ← Transcript.switched slot.next
    ((state.root, List.replicate slot.ood.length (Val.constant 0)), Val.constant 0, last.2)
    (nextStep slot.next slot.ood)
  let positions ← Universal.Whir.queries next.2.2 slot
  let eq ← liftM (Spec.VerifierCircuit.eqKernel (List.drop state.folds.length rounds.2))
  let lambda ← Transcript.switched slot.next (Val.constant 0) Transcript.sample
  pure ⟨rounds, last, next, positions, eq, lambda⟩

theorem levelWalk_head (state : FoldState) (pool : Universal.Merkle.Pool) (ladder : Ladder) (top : Config)
    (slot : Level) (k count : Nat) :
    levelWalk state pool ladder top slot k count = levelHead state slot count >>= fun (h : LevelHead) =>
      (liftM (levelWeights k (if k = 0 then ladder.lanes else
          ⟨3 * 2 ^ count, 3 * 2 ^ count, [.constant 1]⟩)
        h.eq) : Walk (List Val)) >>= fun factors =>
      Universal.Whir.rows Universal.Merkle.openings pool ⟨k, state.root, slot.height, slot.active⟩
        h.positions (if k = 0 then ladder.lanes else
          ⟨3 * 2 ^ count, 3 * 2 ^ count, [.constant 1]⟩)
        (rowFold k factors) >>= fun opened =>
      levelEnd state slot top.logN h.rounds.1 h.rounds.2 h.last.1 h.next.1.1 h.next.1.2 h.next.2.1 h.lambda
        h.positions opened.1 opened.2 := by
  simp only [levelWalk, levelHead, bind_assoc, pure_bind]

/-- The bounds of the outputs of a level of `count` fold rounds after `start` folds, before its opening. -/
structure HeadBound (slot : Level) (start count : Nat) (h : LevelHead) (b : Builder) : Prop where
  claim : ValBound h.rounds.1 b
  folds : ListBound h.rounds.2 b ∧ h.rounds.2.length = start + count
  residual : ListBound h.last.1 b ∧ h.last.1.length = 4 * slot.blocks.length
  root : Bounded h.next.1.1 b
  ood : ListBound h.next.1.2 b ∧ h.next.1.2.length = slot.ood.length
  value : ValBound h.next.2.1 b
  positions : ListBound h.positions b ∧ h.positions.length = slot.queries.length
  eq : ListBound h.eq b ∧ h.eq.length = 2 ^ count
  lambda : ValBound h.lambda b ∧ (slot.next = .constant 0 → h.lambda = .constant 0)

/-- A level keeps a clear sponge before its opening. -/
theorem levelHead_clear (state : FoldState) (slot : Level) (count : Nat) :
    SpongeRuns (levelHead state slot count) Clear Clear := by
  unfold levelHead
  exact ((switchedSumcheck_clear _ _ _).bind fun _ => SpongeRuns.pure _ _).bind fun _ =>
    (switched_clear _ _ ((residualStep_clear _ _).imp (fun _ h => h.2) fun _ h => h)).bind fun _ =>
    (switched_clear _ _ ((nextStep_clear _ _).imp (fun _ _ => trivial) fun _ h => h)).bind fun _ =>
    (queries_clear _ _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ =>
    (switched_clear _ _ (sample_clear.imp (fun _ h => .inr h.2) fun _ h => h)).bind fun _ => SpongeRuns.pure _ _

theorem zero_bound (v : E) (b : Builder) : ValBound (.constant v) b := fun _ h => nomatch h

/-- The selection of the residual branch of `n` blocks keeps its bounds. -/
theorem residualReplay (n : Nat) : MuxReplay (List Val × Val)
    (fun p b => (p.1.length = 4 * n ∧ ∀ x ∈ p.1, ValBound x b) ∧ ValBound p.2 b) :=
  MuxReplay.prod (A := fun (xs : List Val) b => xs.length = 4 * n ∧ ∀ x ∈ xs, ValBound x b) (B := ValBound)
    (fun h size => ⟨h.1, fun v hv => valBound_grow (h.2 v hv) size⟩) valBound_grow
    (MuxReplay.list (Bound := ValBound) valBound_grow MuxReplay.val _) MuxReplay.val

/-- The selection of the next branch of `n` OOD samples keeps its bounds. -/
theorem nextReplay (n : Nat) : MuxReplay ((Digest × List Val) × Val × Val) (fun p b => (Bounded p.1.1 b ∧
    (p.1.2.length = n ∧ ∀ x ∈ p.1.2, ValBound x b)) ∧ (ValBound p.2.1 b ∧ ValBound p.2.2 b)) :=
  MuxReplay.prod (A := fun (p : Digest × List Val) b => Bounded p.1 b ∧ (p.2.length = n ∧ ∀ x ∈ p.2, ValBound x b))
    (B := fun (p : Val × Val) b => ValBound p.1 b ∧ ValBound p.2 b)
    (fun h size => ⟨h.1.grow size, h.2.1, fun v hv => valBound_grow (h.2.2 v hv) size⟩)
    (fun h size => ⟨valBound_grow h.1 size, valBound_grow h.2 size⟩)
    (MuxReplay.prod (A := Bounded) (B := fun (xs : List Val) b => xs.length = n ∧ ∀ x ∈ xs, ValBound x b)
      (fun h size => h.grow size) (fun h size => ⟨h.1, fun v hv => valBound_grow (h.2 v hv) size⟩)
      (MuxReplay.vector 4) (MuxReplay.list (Bound := ValBound) valBound_grow MuxReplay.val _))
    (MuxReplay.prod (A := ValBound) (B := ValBound) valBound_grow valBound_grow MuxReplay.val MuxReplay.val)

/-- The fold rounds of a level whose activity bit reads one. -/
theorem levelRounds_forward {s : Builder} (t : Transcript) (clear : Clear t.sponge) {state : FoldState}
    {slot : Level} (count : Nat) {x : E} (hclaim : ValBound state.claim s) (named : NamedValue s eval state.claim x)
    (hfolds : ListBound state.folds s) (hact : ValBound slot.active s) (act1 : eval (hints s) slot.active = 1) :
    ForwardU s t (do
        let r ← Universal.switchedSumcheck state.claim 3 (List.replicate count (slot.active, none))
        pure (r.2, state.folds ++ r.1))
      (LeanVM.Protocol.Verifier.sumcheck x 3 (List.replicate count none) >>= fun y => Pure.pure y)
      (fun r b => ValBound r.1 b ∧ ListBound r.2 b ∧ r.2.length = state.folds.length + count)
      (fun _ _ _ => True) := by
  refine ((switchedSumcheck_forward t clear.1 3 hclaim named _ (fun r hr => ?_) (fun r hr => ?_)).ofStockEq
    ?_).bindRun fun r u b y run pre hr _ => ForwardU.pure _ y ⟨hr.2, fun v hv => ?_, ?_⟩ fun _ _ => trivial
  · obtain rfl := List.eq_of_mem_replicate hr
    exact ⟨hact, fun _ h => nomatch h⟩
  · obtain rfl := List.eq_of_mem_replicate hr
    exact .inr act1
  · rw [show stockRounds (hints s) (List.replicate count (slot.active, none)) =
      (List.replicate count none).map (true, ·) by simp [stockRounds, act1, List.map_replicate], switchedStock_ones]
  · rcases List.mem_append.mp hv with hv | hv
    · exact valBound_grow (hfolds v hv) pre.size
    · exact hr.1 v hv
  · simp [switchedSumcheck_length _ _ _ run]

/-- The equality table of the last `count` folds. -/
theorem levelEq_forward {s : Builder} (t : Transcript) {folds : List Val} {n count : Nat}
    (hfolds : ListBound folds s) (hlen : folds.length = n + count) :
    ForwardU s t (liftM (Spec.VerifierCircuit.eqKernel (folds.drop n))) (Pure.pure ())
      (fun eq b => ListBound eq b ∧ eq.length = 2 ^ count) (fun _ _ _ => True) := by
  refine LiftedRun.forwardU (fun hs => LiftedRun.lift ?_) fun _ _ _ _ _ => trivial
  obtain ⟨eq, b, run, hb, e, heq⟩ := eqKernel_replay hs _ fun v hv => hfolds v (List.mem_of_mem_drop hv)
  exact ⟨eq, b, run, hb, e, heq, by rw [eqKernel_length _ run, List.length_drop, hlen]; congr 1; omega⟩

/-- A level before the last level of the class `c`, up to its opening: the fold rounds, no residual, the next
commitment with its OOD samples and value, the grind, the query slots and the batching challenge. -/
theorem levelHead_step (queries : QueriesForward) {s : Builder} {t : Transcript} (clear : Clear t.sponge)
    {state : FoldState} {slot : Level} {c : Config} {k count : Nat} {x : E} (hclaim : ValBound state.claim s)
    (named : NamedValue s eval state.claim x) (hfolds : ListBound state.folds s) (hroot : Bounded state.root s)
    (cells : SlotBound slot s) (reads : ∀ w, Agrees w s → LevelReads w c k slot) (hk : k + 1 < c.folds.length)
    (heads : (∀ x ∈ slot.blocks.head?, x = .constant 1) ∧ ∀ x ∈ slot.ood.head?, x = .constant 1)
    (counts : slot.height.entries.length = slot.counts.length)
    (room : c.queries[k]! ≤ slot.queries.length ∧ sampleCount (classHeight c k) c.queries[k]! ≤ slot.samples.length ∧
      c.queries[k]! ≤ slot.counts.getD (classHeight c k - slot.height.low) 0 ∧ classMu c k ≤ slot.ood.length)
    (positive : 0 < c.queries[k]!) (deep : 0 < classHeight c k ∧ classHeight c k ≤ 64) (height row : Nat) :
    ForwardU s t (levelHead state slot count)
      (do
        let r ← LeanVM.Protocol.Verifier.sumcheck x 3 (List.replicate count none)
        let n ← stockNext height row (classMu c k)
        let xs ← sampleQueriesFrom (classHeight c k) c.queries[k]! n.2.2
        let lam ← VerifierProgram.sampleChallenge
        Pure.pure (r, n, xs, lam))
      (HeadBound slot state.folds.length count)
      (fun w h y => h.positions.map (eval w) =
          (y.2.2.1 ++ List.replicate (slot.queries.length - y.2.2.1.length) (y.2.2.1.headD 0)).map eOfNat ∧
        ∀ x ∈ y.2.2.1, x < 2 ^ classHeight c k) := by
  obtain ⟨hact, hlast, hnext, hheight, hsamples, hqueries, hood, hblocks⟩ := cells
  have at_s := reads (hints s) fun _ _ => rfl
  have act1 : eval (hints s) slot.active = 1 := by rw [at_s.active, ite_eq_left (by omega)]
  unfold levelHead
  have rounds := levelRounds_forward t clear count hclaim named hfolds hact act1
  refine ForwardU.ofStockEq (p := (LeanVM.Protocol.Verifier.sumcheck x 3 (List.replicate count none)
        >>= fun y => Pure.pure y)
      >>= fun r => Pure.pure (List.replicate (4 * slot.blocks.length) (0 : E), (0 : E)) >>= fun _ =>
      stockNext height row (classMu c k) >>= fun n =>
      sampleQueriesFrom (classHeight c k) c.queries[k]! n.2.2 >>= fun xs => Pure.pure () >>= fun _ =>
      VerifierProgram.sampleChallenge >>= fun lam => Pure.pure (r, n, xs, lam)) ?_
    (by simp only [VerifierProgram.bind_assoc']; rfl)
  refine rounds.bindRun fun r₁ u₁ b₁ _ run₁ pre₁ hr₁ _ => ?_
  have clear₁ : Clear u₁.sponge := ((switchedSumcheck_clear _ _ _).bind fun _ => SpongeRuns.pure _ _).run run₁ clear
  have at₁ := reads (hints b₁) (pre₁.agrees _ fun _ _ => rfl)
  -- The residual branch is off.
  have last0 : eval (hints b₁) slot.last = 0 := by rw [at₁.last, ite_eq_right (by omega)]
  have lastF := switchedRun_forwardU (MuxChecked.prod (MuxChecked.list MuxChecked.val (4 * slot.blocks.length))
      MuxChecked.val) (residualReplay slot.blocks.length)
      (p := Pure.pure (List.replicate (4 * slot.blocks.length) (0 : E), (0 : E))) (s := b₁) (t := u₁)
      (y₀ := (List.replicate (4 * slot.blocks.length) (0 : E), (0 : E)))
      (keep := (List.replicate (4 * slot.blocks.length) (Val.constant 0), Val.constant 0))
      (valBound_grow hlast pre₁.size) ⟨⟨by simp, fun v hv => by
        obtain rfl := List.eq_of_mem_replicate hv
        exact zero_bound _ _⟩, zero_bound _ _⟩ (fun w _ => by simp [eval_constant]) (.inl last0)
      (fun h => absurd h (by rw [last0]; exact zero_ne_one)) (fun h => absurd h (by rw [last0]; exact zero_ne_one))
      (fun _ hs ht hon => residualStep_empty hs ht hon clear₁.1 (valBound_grow hlast pre₁.size)
        (listBound_grow hblocks pre₁.size) heads.1 last0) (Appends.residualStep _ _)
  refine (lastF.ofStockEq (ite_self _)).bindRun fun l u₂ b₂ yl run₂ pre₂ hl₂ rl₂ => ?_
  -- The next branch is on.
  have clear₂ : Clear u₂.sponge :=
    (switched_clear _ _ ((residualStep_clear _ _).imp (fun _ h => h.2) fun _ h => h)).run run₂ clear₁
  have s₂ := pre₁.size.trans pre₂.size
  have at₂ := reads (hints b₂) (pre₁.agrees _ (pre₂.agrees _ fun _ _ => rfl))
  have next1 : eval (hints b₂) slot.next = 1 := by rw [at₂.next, ite_eq_left hk]
  have oodReads : slot.ood.map (eval (hints b₂)) = ones slot.ood.length (classMu c k) := by
    rw [at₂.ood, ite_eq_left hk]
  have nextF := switchedRun_forwardU (MuxChecked.prod (MuxChecked.prod (MuxChecked.vector 4).forget
      (MuxChecked.list MuxChecked.val slot.ood.length)) (MuxChecked.prod MuxChecked.val MuxChecked.val))
      (nextReplay slot.ood.length) (s := b₂) (t := u₂)
      (keep := ((state.root, List.replicate slot.ood.length (Val.constant 0)), Val.constant 0, l.2))
      (y₀ := (((), List.replicate slot.ood.length (0 : E)), (0 : E), yl.2))
      (p := stockNext height row (classMu c k) >>= fun y =>
        Pure.pure (((), y.1 ++ List.replicate (slot.ood.length - classMu c k) 0), y.2.1, y.2.2))
      (valBound_grow hnext s₂) ⟨⟨hroot.grow s₂, by simp, fun v hv => by
        obtain rfl := List.eq_of_mem_replicate hv
        exact zero_bound _ _⟩, zero_bound _ _, hl₂.2⟩
      (fun w hw => by
        have e : eval w l.2 = yl.2 := by rw [← rl₂ w hw]
        simp [eval_constant, e])
      (.inr next1) (fun _ => nextStep_forward u₂ (valBound_grow hnext s₂) (listBound_grow hood s₂) clear₂.1 clear₂.2
        heads.2 room.2.2.2 oodReads)
      (fun _ a u b run => by rw [((nextStep_clear _ _).run run trivial).1, clear₂.1])
      (fun h => absurd h (by rw [next1]; exact one_ne_zero)) (Appends.nextStep _ _)
  refine ((nextF.ofStockEq (ite_eq_left next1)).unmap_bind).bindRun fun n u₃ b₃ yn run₃ pre₃ hn₃ rn₃ => ?_
  -- The query slots.
  have clear₃ : Clear u₃.sponge :=
    (switched_clear _ _ ((nextStep_clear _ _).imp (fun _ _ => trivial) fun _ h => h)).run run₃ clear₂
  have s₃ := s₂.trans pre₃.size
  have at₃ := reads (hints b₃) (pre₁.agrees _ (pre₂.agrees _ (pre₃.agrees _ fun _ _ => rfl)))
  have first₃ : eval (hints b₃) n.2.2 = yn.2.2 := by
    have e := rn₃ (hints b₃) fun _ _ => rfl
    simp only [Prod.mk.injEq] at e
    exact e.2.2
  have qF := queries.on clear₃.1 hn₃.2.2 (slot := slot) (fun v hv => valBound_grow (hheight v hv) s₃)
    (listBound_grow hsamples s₃) (listBound_grow hqueries s₃) counts positive deep room.2.2.1 room.2.1 room.1
    (at₃.height (by omega)) (by rw [at₃.samples, ite_eq_left (by omega)]) (by rw [at₃.queries, ite_eq_left (by omega)])
  refine (qF.ofStockEq (by rw [first₃])).bindRun fun positions u₄ b₄ xs run₄ pre₄ hp₄ rp₄ => ?_
  -- The equality table.
  have clear₄ : Clear u₄.sponge := (queries_clear _ _).run run₄ clear₃
  have s₄ := pre₂.size.trans (pre₃.size.trans pre₄.size)
  have eqF := levelEq_forward u₄ (listBound_grow hr₁.2.1 s₄) hr₁.2.2
  refine eqF.bindRun fun eq u₅ b₅ _ run₅ pre₅ heq _ => ?_
  -- The batching challenge.
  have clear₅ : Clear u₅.sponge := (SpongeRuns.lift _ _).run run₅ clear₄
  have at₅ := reads (hints b₅) (pre₁.agrees _ (pre₂.agrees _ (pre₃.agrees _ (pre₄.agrees _
    (pre₅.agrees _ fun _ _ => rfl)))))
  have next₅ : eval (hints b₅) slot.next = 1 := by rw [at₅.next, ite_eq_left hk]
  have s₅ := s₃.trans (pre₄.size.trans pre₅.size)
  have lamF := switched_forwardU MuxChecked.val MuxReplay.val (s := b₅) (t := u₅) (keep := Val.constant 0)
    (y₀ := (0 : E)) (p := VerifierProgram.sampleChallenge) clear₅.1 (valBound_grow hnext s₅) (zero_bound _ _)
    (fun w _ => eval_constant w 0) (.inr next₅) (fun _ => (sample_forward b₅ u₅).toU KeepsUnits.sample)
    (fun hs ht => ⟨sample_empty hs ht, sample_empty hs ht⟩) KeepsUnits.sample.appends
  have next0 : slot.next ≠ .constant 0 := fun h0 => by
    rw [h0, eval_constant] at next₅
    exact zero_ne_one next₅
  refine (lamF.ofStockEq (ite_eq_left next₅)).bind fun lam u₆ b₆ ylam pre₆ hlam _ => ForwardU.pure _ _
    ⟨valBound_grow hr₁.1 ?_, ⟨listBound_grow hr₁.2.1 ?_, hr₁.2.2⟩, ⟨?_, hl₂.1.1⟩, hn₃.1.1.grow ?_, ⟨?_, hn₃.1.2.1⟩,
      valBound_grow hn₃.2.1 ?_, ⟨listBound_grow hp₄.1 ?_, hp₄.2⟩, ⟨listBound_grow heq.1 ?_, heq.2⟩, hlam,
      fun h0 => absurd h0 next0⟩
    fun w hw => rp₄ w (pre₅.agrees w (pre₆.agrees w hw))
  all_goals have := pre₂.size; have := pre₃.size; have := pre₄.size; have := pre₅.size; have := pre₆.size
  any_goals omega
  · exact fun v hv => valBound_grow (hl₂.1.2 v hv) (by omega)
  · exact fun v hv => valBound_grow (hn₃.1.2.2 v hv) (by omega)

section

attribute [local instance] zeroCached

/-- A level keeps the constant zero. -/
theorem level_zero (state : FoldState) (pool : Universal.Merkle.Pool) (ladder : Ladder) (k : Nat) :
    ZeroWalk (state.level Universal.Merkle.openings pool ladder k) := by
  refine levelU_effect (merkle := Universal.Merkle.openings) (fun sel => ?_) (fun sel => grindCheckIf_ports sel _)
    (fun pool tree _ _ _ hf => ?_) state pool ladder k
  · exact switched_ports sel _ (keepPorts_list _ fun _ => scalar_ports) fun a =>
      Mux.list_ports (fun x y => Mux.val_ports x sel y) a _
  · exact switched_ports tree.active _ (open_ports _ _ _ _ _ hf) fun a =>
      Mux.prod_ports (Mux.list_ports fun x y => Mux.val_ports x _ y) (fun x _ => PortActions.pure x) a _

/-- A level keeps the constant zero before its opening. -/
theorem levelHead_zero (state : FoldState) (slot : Level) (count : Nat) : ZeroWalk (levelHead state slot count) := by
  have rules : TranscriptRulesU zeroCached (instPortActionsWalk (inv := zeroCached)) := inferInstance
  have pos : 0 < LeanVM.Parameters.Whir.queryGrindingBits := by decide
  have any {P : Spec.VerifierCircuit.Sponge → Prop} {α : Type} (f : Walk α) : SpongePost P (fun _ => True) f :=
    ⟨fun _ _ => trivial⟩
  have val (sel : Val) : ∀ a b : Val, PortsKept (Mux.mux a sel b) := fun a b => Mux.val_ports a sel b
  unfold levelHead
  refine PortActions.bind (PortActions.bind ?_ fun _ => PortActions.pure _) fun _ => ?_
  · unfold Universal.switchedSumcheck
    refine PortActions.bind (keepPorts_for _ _ fun _ acc => PortActions.bind (rules.switched _ _
      (flushes_round 3 acc.1 _) (PortActions.bind (sumcheckRoundPoly_ports ..) fun _ =>
        PortActions.bind rules.sample fun _ => PortActions.bind (transcript_lift (polyEval_ports ..)) fun _ =>
          PortActions.pure _) fun a => Mux.prod_ports (val _) (val _) a _) fun _ => PortActions.pure _)
      fun _ => PortActions.pure _
  refine PortActions.bind (rules.switched _ _ ((any _).bind fun _ => (grindCheckIf_queue _ pos).bind fun _ =>
      SpongePost.bind flushes_sample fun _ => SpongePost.pure _)
    (PortActions.bind (keepPorts_list _ fun sel => switched_ports sel _ (keepPorts_list _ fun _ => scalar_ports)
      fun a => Mux.list_ports (fun x y => Mux.val_ports x sel y) a _) fun _ =>
      PortActions.bind (grindCheckIf_ports _ _) fun _ => PortActions.bind rules.sample fun _ => PortActions.pure _)
    fun a => Mux.prod_ports (Mux.list_ports (val _)) (val _) a _) fun _ => ?_
  refine PortActions.bind (rules.switched _ _ ((any _).bind fun _ => (any _).bind fun _ => (any _).bind fun _ =>
      (grindCheckIf_queue _ pos).bind fun _ => SpongePost.bind flushes_sample fun _ => SpongePost.pure _)
    (PortActions.bind rules.digest fun _ => PortActions.bind (keepPorts_list _ fun sel =>
      rules.switched sel _ flushes_sample rules.sample fun a => Mux.val_ports a sel _) fun _ =>
        PortActions.bind rules.scalar fun _ => PortActions.bind (grindCheckIf_ports _ _) fun _ =>
          PortActions.bind rules.sample fun _ => PortActions.pure _)
    fun a => Mux.prod_ports (Mux.prod_ports (fun a b => Mux.vector_ports a _ b) (Mux.list_ports (val _)))
      (Mux.prod_ports (val _) (val _)) a _) fun _ => ?_
  refine PortActions.bind (queriesU_ports _ _) fun positions => ?_
  refine PortActions.bind (transcript_lift (eqKernel_ports _)) fun eq => ?_
  exact PortActions.bind (rules.switched _ _ flushes_sample rules.sample fun a => Mux.val_ports a _ _) fun _ =>
    PortActions.pure _

/-- The fold of a row keeps the constant zero. -/
theorem rowFold_zero (k : Nat) (eq : List Val) (ws : List Word) : ZeroBuild (rowFold k eq ws) := by
  unfold rowFold
  split
  · exact PortActions.bind (PortActions.pure _) fun _ => dot_ports _ _
  · exact PortActions.bind (keepPorts_list _ fun g => by repeat port_step) fun _ => dot_ports _ _

theorem rowFold_replay {q : Builder} (hq : Allocated q) (zq : q.constants[(0 : UInt64)]? = some 0)
    (k H : Nat) {eq : List Val} (he : ListBound eq q)
    (len : if k = 0 then eq.length = H else 3 * eq.length = H)
    (ws : List Word) (hws : ∀ i ∈ ws, i < q.values.size) (hl : ws.length = H) :
    Replay q (rowFold k eq ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0 ∧
      ∀ w, Agrees w b → eval w v = LeanVM.Protocol.Verifier.dot (eq.map (eval w)) (rowLanes k (ws.map w))) := by
  obtain ⟨x, b, run, hb, e, hx, hP⟩ := rowFold_named hq k eq he ws hws (by rw [hl]; exact len)
  exact ⟨x, b, run, hb, e, hx, KeepsPorts.eq (inv := zeroCached) (rowFold_zero k eq ws) run zq, hP⟩

end

end VerifierCircuit.Proof
