module

public import VerifierCircuit.Proof.WhirLevelUForwardStep
import VerifierCircuit.Proof.WhirLevelUKeptLevel

open LeanPCS

/-! # A level after the last level of a class from an accepting stock run

Where the class does not have the level, each selector of the level reads zero and the stock reads nothing. The head of
the level replays the empty stock program (`levelHead_past`). The opening of its tree reads nothing and adds a part with
no tree to the pool, and the end of the level keeps the values and the coordinates of the slots (`levelTail_past`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier Spec.Verifier.Compile
open LeanPCS.Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- Stock sumcheck rounds that are all off pass the claim with zero challenges. -/
theorem switchedStock_allOff (claim : E) (count a : Nat) :
    switchedStock claim count (List.replicate a (false, none)) = Pure.pure (List.replicate a 0, claim) := by
  induction a with
  | zero => rfl
  | succ n ih =>
    show (do
      let (pt, y) ← switchedStock claim count (List.replicate n (false, none))
      Pure.pure ((0 : E) :: pt, y)) = _
    rw [ih]
    rfl

/-- A walk that replays a pure stock program, then a continuation that replays the empty stock program. The
continuation has the facts of the walk at the value of the pure program. -/
private theorem ForwardU.pureBind {α β γ : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {y : γ} {B : α → Builder → Prop} {C : β → Builder → Prop} {R : (Word → UInt64) → α → γ → Prop}
    {S : (Word → UInt64) → β → Unit → Prop} (hf : ForwardU s t f (Pure.pure y) B R)
    (hg : ∀ a u b, (f.run t).run s = some ((a, u), b) → ForwardPrefixU s t b u → B a b →
      (∀ w, Agrees w b → R w a y) → ForwardU b u (g a) (Pure.pure ()) C S) :
    ForwardU s t (f >>= g) (Pure.pure ()) C S := by
  constructor
  intro q q' z sync run
  obtain ⟨a, u, b, first, pre, sync', ha, names⟩ := hf.replay sync rfl
  obtain ⟨v, tr, d, last, ext, sync'', hv, good⟩ := (hg a u b first pre ha names).replay sync' run
  exact ⟨v, tr, d, (walk_bind_run first).trans last, pre.trans ext, sync'', hv, good⟩

/-- The fold rounds of a level whose activity bit reads zero. -/
theorem levelRounds_past {s : Builder} (t : Transcript) (clear : Clear t.sponge) {state : FoldState} {slot : Level}
    (count : Nat) (hclaim : ValBound state.claim s) (hfolds : ListBound state.folds s) (hact : ValBound slot.active s)
    (act0 : eval (hints s) slot.active = 0) :
    ForwardU s t (do
        let r ← Universal.switchedSumcheck state.claim 3 (List.replicate count (slot.active, none))
        pure (r.2, state.folds ++ r.1))
      (Pure.pure ()) (fun r b => ValBound r.1 b ∧ ListBound r.2 b ∧ r.2.length = state.folds.length + count)
      (fun _ _ _ => True) := by
  have stock : switchedStock (eval (hints s) state.claim) 3
      (stockRounds (hints s) (List.replicate count (slot.active, none))) =
      Pure.pure (List.replicate count 0, eval (hints s) state.claim) := by
    rw [show stockRounds (hints s) (List.replicate count (slot.active, none)) =
      List.replicate count (false, none) by simp [stockRounds, act0, List.map_replicate], switchedStock_allOff]
  refine ((switchedSumcheck_forward t clear.1 3 hclaim (fun w hw => eval_agrees hclaim hw) _ (fun r hr => ?_)
    (fun r hr => ?_)).ofStockEq stock).pureBind fun r u b run pre hr _ =>
      ForwardU.pure _ () ⟨hr.2, fun v hv => ?_, ?_⟩ fun _ _ => trivial
  · obtain rfl := List.eq_of_mem_replicate hr
    exact ⟨hact, fun _ h => nomatch h⟩
  · obtain rfl := List.eq_of_mem_replicate hr
    exact .inl act0
  · rcases List.mem_append.mp hv with hv | hv
    · exact valBound_grow (hfolds v hv) pre.size
    · exact hr.1 v hv
  · simp [switchedSumcheck_length _ _ _ run]

/-- A level after the last level of the class `c`, up to its opening. Each selector reads zero, so the walk replays the
empty stock program, and each query slot reads zero. -/
theorem levelHead_past (queries : QueriesForward) {s : Builder} {t : Transcript} (clear : Clear t.sponge)
    {state : FoldState} {slot : Level} {c : Config} {k count : Nat} (hclaim : ValBound state.claim s)
    (hfolds : ListBound state.folds s) (hroot : Bounded state.root s) (cells : SlotBound slot s)
    (reads : ∀ w, Agrees w s → LevelReads w c k slot) (hkc : c.folds.length ≤ k)
    (heads : (∀ x ∈ slot.blocks.head?, x = .constant 1) ∧ ∀ x ∈ slot.ood.head?, x = .constant 1)
    (counts : slot.height.entries.length = slot.counts.length)
    (fits : slot.height.low + slot.height.entries.length ≤ 64) (nonempty : slot.queries ≠ []) :
    ForwardU s t (levelHead state slot count) (Pure.pure ()) (HeadBound slot state.folds.length count)
      (fun w h _ => ∀ v ∈ h.positions, eval w v = 0) := by
  obtain ⟨hact, hlast, hnext, hheight, hsamples, hqueries, hood, hblocks⟩ := cells
  have at_s := reads (hints s) fun _ _ => rfl
  have act0 : eval (hints s) slot.active = 0 := by rw [at_s.active, ite_eq_right (by omega)]
  have entries : 0 < slot.height.entries.length := by
    obtain ⟨_, low, high, -⟩ := at_s.anyHeight
    omega
  unfold levelHead
  refine (levelRounds_past t clear count hclaim hfolds hact act0).pureBind fun r₁ u₁ b₁ run₁ pre₁ hr₁ _ => ?_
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
  refine (lastF.ofStockEq (ite_self _)).pureBind fun l u₂ b₂ run₂ pre₂ hl₂ rl₂ => ?_
  -- The next branch is off.
  have clear₂ : Clear u₂.sponge :=
    (switched_clear _ _ ((residualStep_clear _ _).imp (fun _ h => h.2) fun _ h => h)).run run₂ clear₁
  have s₂ := pre₁.size.trans pre₂.size
  have at₂ := reads (hints b₂) (pre₁.agrees _ (pre₂.agrees _ fun _ _ => rfl))
  have next0 : eval (hints b₂) slot.next = 0 := by rw [at₂.next, ite_eq_right (by omega)]
  have nextF := switchedRun_forwardU (MuxChecked.prod (MuxChecked.prod (MuxChecked.vector 4).forget
      (MuxChecked.list MuxChecked.val slot.ood.length)) (MuxChecked.prod MuxChecked.val MuxChecked.val))
      (nextReplay slot.ood.length) (s := b₂) (t := u₂)
      (keep := ((state.root, List.replicate slot.ood.length (Val.constant 0)), Val.constant 0, l.2))
      (y₀ := (((), List.replicate slot.ood.length (0 : E)), (0 : E), (0 : E)))
      (p := Pure.pure (((), List.replicate slot.ood.length (0 : E)), (0 : E), (0 : E)))
      (valBound_grow hnext s₂) ⟨⟨hroot.grow s₂, by simp, fun v hv => by
        obtain rfl := List.eq_of_mem_replicate hv
        exact zero_bound _ _⟩, zero_bound _ _, hl₂.2⟩
      (fun w hw => by
        have e : eval w l.2 = 0 := congrArg Prod.snd (rl₂ w hw)
        simp [eval_constant, e])
      (.inl next0) (fun h => absurd h (by rw [next0]; exact zero_ne_one))
      (fun h => absurd h (by rw [next0]; exact zero_ne_one))
      (fun _ hs ht hon => nextStep_empty hs ht hon clear₂.1 (valBound_grow hnext s₂) (listBound_grow hood s₂)
        heads.2 next0) (Appends.nextStep _ _)
  refine (nextF.ofStockEq (ite_self _)).pureBind fun n u₃ b₃ run₃ pre₃ hn₃ rn₃ => ?_
  -- The query slots read zero.
  have clear₃ : Clear u₃.sponge :=
    (switched_clear _ _ ((nextStep_clear _ _).imp (fun _ _ => trivial) fun _ h => h)).run run₃ clear₂
  have s₃ := s₂.trans pre₃.size
  have at₃ := reads (hints b₃) (pre₁.agrees _ (pre₂.agrees _ (pre₃.agrees _ fun _ _ => rfl)))
  have samples0 : ∀ sel ∈ slot.samples, eval (hints b₃) sel = 0 := by
    intro sel hsel
    have e := at₃.samples
    rw [ite_eq_right (by omega)] at e
    have mem := List.mem_map_of_mem (f := eval (hints b₃)) hsel
    rw [e, ones] at mem
    obtain ⟨j, -, hj⟩ := List.mem_map.mp mem
    simpa using hj.symm
  have qF := queries.off clear₃.1 hn₃.2.2 (slot := slot) (fun v hv => valBound_grow (hheight v hv) s₃)
    (listBound_grow hsamples s₃) (listBound_grow hqueries s₃) counts (counts ▸ entries) (fun _ => by omega)
    (List.length_pos_iff.mpr nonempty) samples0
  refine qF.pureBind fun positions u₄ b₄ run₄ pre₄ hp₄ rp₄ => ?_
  -- The equality table.
  have clear₄ : Clear u₄.sponge := (queries_clear _ _).run run₄ clear₃
  have s₄ := pre₂.size.trans (pre₃.size.trans pre₄.size)
  refine (levelEq_forward u₄ (listBound_grow hr₁.2.1 s₄) hr₁.2.2).pureBind fun eq u₅ b₅ run₅ pre₅ heq _ => ?_
  -- The batching challenge is off.
  have clear₅ : Clear u₅.sponge := (SpongeRuns.lift _ _).run run₅ clear₄
  have at₅ := reads (hints b₅) (pre₁.agrees _ (pre₂.agrees _ (pre₃.agrees _ (pre₄.agrees _
    (pre₅.agrees _ fun _ _ => rfl)))))
  have next₅ : eval (hints b₅) slot.next = 0 := by rw [at₅.next, ite_eq_right (by omega)]
  have s₅ := s₃.trans (pre₄.size.trans pre₅.size)
  have lamF : ForwardU b₅ u₅ (Transcript.switched slot.next (Val.constant 0) Transcript.sample) (Pure.pure (0 : E))
      (fun lam b => ValBound lam b ∧ (slot.next = .constant 0 → lam = .constant 0)) (fun _ _ _ => True) := by
    by_cases n0 : slot.next = .constant 0
    · rw [n0, switched_zero]
      exact ForwardU.pure _ _ ⟨zero_bound _ _, fun _ => rfl⟩ fun _ _ => trivial
    · have off := (switched_forwardU MuxChecked.val MuxReplay.val (s := b₅) (t := u₅) (keep := Val.constant 0)
        (y₀ := (0 : E)) (p := Pure.pure (0 : E)) clear₅.1 (valBound_grow hnext s₅) (zero_bound _ _)
        (fun w _ => eval_constant w 0) (.inl next₅) (fun h => absurd h (by rw [next₅]; exact zero_ne_one))
        (fun hs ht => ⟨sample_empty hs ht, sample_empty hs ht⟩) KeepsUnits.sample.appends).ofStockEq (ite_self _)
      refine ⟨fun sync run => ?_⟩
      obtain ⟨a, u, b, re, pre, sync', ha, -⟩ := off.replay sync run
      exact ⟨a, u, b, re, pre, sync', ⟨ha, fun e => absurd e n0⟩, fun _ _ => trivial⟩
  refine lamF.pureBind fun lam u₆ b₆ _ pre₆ hlam _ => ForwardU.pure _ ()
    ⟨valBound_grow hr₁.1 ?_, ⟨listBound_grow hr₁.2.1 ?_, hr₁.2.2⟩, ⟨fun v hv => valBound_grow (hl₂.1.2 v hv) ?_,
      hl₂.1.1⟩, hn₃.1.1.grow ?_, ⟨fun v hv => valBound_grow (hn₃.1.2.2 v hv) ?_, hn₃.1.2.1⟩,
      valBound_grow hn₃.2.1 ?_, ⟨listBound_grow hp₄.1 ?_, hp₄.2⟩, ⟨listBound_grow heq.1 ?_, heq.2⟩, hlam⟩
    fun w hw => ?_
  all_goals have := pre₂.size; have := pre₃.size; have := pre₄.size; have := pre₅.size; have := pre₆.size
  any_goals omega
  have agree₄ : Agrees w b₄ := pre₅.agrees w (pre₆.agrees w hw)
  have first0 : eval w n.2.2 = 0 := by
    have e := rn₃ w (pre₄.agrees w agree₄)
    simp only [Prod.mk.injEq] at e
    exact e.2.2
  exact rp₄ w agree₄ first0

/-- The opening and the end of a level after the last level of a class, after its head `h`. The activity bit and the
last bit read zero, so the opening reads nothing and adds a part with no tree to the pool, and the values and the
coordinates of the slots keep their readings. -/
theorem levelTail_past (merkle : OpenForward) {s : Builder} {t : Transcript} {q : VerifierProgramState}
    (sync : Synchronized s t q) (clear : Clear t.sponge) (zero : s.constants[(0 : UInt64)]? = some 0)
    (state : FoldState) (pool : Universal.Merkle.Pool) (slot : Level) (k count logN : Nat) (h : LevelHead)
    (head : HeadBound slot state.folds.length count h s) {rounds slots : Nat}
    (hb : FoldShapeBound logN rounds slots state s) (hresLength : 4 * slot.blocks.length ≤ 2 ^ rounds)
    (hoodLength : h.lambda ≠ .constant 0 → h.rounds.2.length + h.next.1.2.length = logN) (cells : SlotBound slot s)
    (kact : LeafClaims.InK slot.active) (kh : ∀ x ∈ slot.height.entries, LeafClaims.InK x)
    (fits : slot.height.low + slot.height.entries.length ≤ 64)
    (number : k < 2 ^ 31) (hk0 : k ≠ 0) (heightValue : slot.height.value ≤ 64) (hnot : slot.active ≠ .constant 0)
    (act : eval (hints s) slot.active = 0) (last : eval (hints s) slot.last = 0)
    (height : ∃ height, OneHotReads (hints s) slot.height height)
    (positions : ∀ v ∈ h.positions, eval (hints s) v = 0) (nonempty : slot.queries ≠ []) :
    ∃ (r : FoldState × Universal.Merkle.Pool) (u : Transcript) (b : Builder),
      ((Universal.Whir.rows Universal.Merkle.openings pool ⟨k, state.root, slot.height, slot.active⟩ h.positions
        ⟨3 * 2 ^ count, 3 * 2 ^ count, [.constant 1]⟩ (3 * 2 ^ count) (rowFold k h.eq) >>= fun opened =>
        levelEnd state slot logN h.rounds.1 h.rounds.2 h.last.1 h.next.1.1 h.next.1.2 h.next.2.1 h.lambda
          h.positions opened.1 opened.2).run t).run s = some ((r, u), b) ∧
      Synchronized b u q ∧ Clear u.sponge ∧ u.reads = t.reads ∧ PrefixU s t b u [] ∧ r.2.nodes = pool.nodes ∧
      LeafClaims.Appended pool r.2 ⟨k, state.root, slot.height, slot.active⟩
        ⟨3 * 2 ^ count, 3 * 2 ^ count, [.constant 1]⟩ h.positions h.positions.length b ∧
      ∀ w, Agrees w b → (∃ o part, r.2.openings.back? = some o ∧ LeafClaims.Adds w pool r.2 part ∧
          part.trees = [] ∧ (∀ x ∈ part.frees, x.level = HashPool.Encoding.field.dead) ∧ eval w o.tree.active = 0) ∧
        r.1.values.map (eval w) = state.values.map (eval w) ∧
        r.1.normalized.map (List.map (eval w)) = state.normalized.map (List.map (eval w)) := by
  have fold (ws : List Word) (q : Builder) (hq : Allocated q) (zq : q.constants[(0 : UInt64)]? = some 0)
      (sq : s.values.size ≤ q.values.size) (hws : ∀ i ∈ ws, i < q.values.size) (hl : ws.length = 3 * 2 ^ count) :
      Replay q (rowFold k h.eq ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0 ∧
        ∀ w, Agrees w b → eval w v = Spec.Verifier.dot (h.eq.map (eval w)) (rowLanes k (ws.map w))) := by
    obtain ⟨x, b, run, hb, e, hx, hP⟩ := rowFold_named hq k h.eq (listBound_grow head.eq.1 sq) ws hws (by
      rw [ite_eq_right hk0, head.eq.2, hl])
    have run' : (rowFold k h.eq ws).run q = some (x, b) := run
    exact ⟨x, b, run', hb, e, hx, KeepsPorts.eq (inv := zeroCached) (rowFold_zero k h.eq ws) run' zq, hP⟩
  have hlen := head.positions.2
  have ne : h.positions ≠ [] := by
    rw [← List.length_pos_iff, hlen]
    exact List.length_pos_iff.mpr nonempty
  have entries : 0 < slot.height.entries.length := by
    obtain ⟨_, low, high, -⟩ := height
    omega
  -- The opening from the empty proof.
  obtain ⟨r, b, run, hb₁, sb, kept, holds, -, app, hrb, hrl, nodes, adds⟩ := merkle.inactive
    (t := { t with cursor := { proof := [] }, reads := false }) pool ⟨k, state.root, slot.height, slot.active⟩
    h.positions ⟨3 * 2 ^ count, 3 * 2 ^ count, [.constant 1]⟩ (3 * 2 ^ count) (rowFold k h.eq)
    (fun w ws => Spec.Verifier.dot (h.eq.map (eval w)) (rowLanes k ws)) sync.allocated zero rfl
    head.positions.1 ne hb.root cells.1 cells.2.2.2.1 (fun x hx => by
      obtain rfl := List.mem_singleton.mp hx
      exact constant_bound _ _) kact kh fits entries (by simp [OneHot.high]) (by simp [OneHot.high]) number
    heightValue le_rfl height ⟨_, single_reads _ _⟩ act positions fold
  have agrees (w : Word → UInt64) (hw : Agrees w b) : Agrees w s := fun j hj => (hw j (by omega)).trans (kept j hj)
  have off : ¬ eval (hints s) slot.active = 1 := by rw [act]; exact zero_ne_one
  obtain ⟨z, v, e, zrun, hz, he, be, agrees', honest, hv, hzb, hzl, vcursor, vfront, vreads, ⟨us, hus, rus⟩,
      vpending, law⟩ := rows_run (pool := pool) (tree := ⟨k, state.root, slot.height, slot.active⟩) sync.ready
    cells.1 hnot clear.1 (.inl act) (u := { t with cursor := { proof := [] }, reads := false })
    (by rw [ite_eq_right off]; exact run) (by rw [ite_eq_right off]) hb₁ sb agrees
    (fun w hw => holds w hw (sync.honest w (agrees w hw))) (sync.ready.grow sb) hrb hrl
  rw [ite_eq_right off] at vcursor
  have se : s.values.size ≤ e.values.size := sb.trans be
  have back (w : Word → UInt64) (hw : Agrees w e) : Agrees w s := agrees w (agrees' w hw)
  have zne : z.1 ≠ [] := by
    rw [← List.length_pos_iff, hzl]
    exact List.length_pos_iff.mpr ne
  -- The end of the level.
  obtain ⟨⟨r', u'⟩, b', run', hb', ext, hu', hr'⟩ := levelEnd_lifted (t := v) he state slot logN h.next.1.1
    h.rounds.2 h.next.1.2 z.1 z.2 (valBound_grow head.claim se) (valBound_grow head.value se)
    (valBound_grow head.lambda.1 se) (valBound_grow cells.2.1 se) (listBound_grow cells.2.2.2.2.2.1 se)
    (listBound_grow head.positions.1 se) hlen (listBound_grow hb.residual.1 se) (listBound_grow hb.values.1 se)
    (fun cs hcs => listBound_grow (hb.normalized.1 cs hcs).1 se) (listBound_grow head.residual.1 se) hzb hzl zne
  dsimp only at hu' hr'
  rw [hu'] at run'
  obtain ⟨-, -, ⟨-, -, shape', -, -⟩, law'⟩ := (levelEnd_kept he hv state slot h.rounds.1 h.rounds.2 h.last.1
    h.next.1.1 h.next.1.2 h.next.2.1 h.lambda h.positions z.1 z.2 (hb.grow se) (valBound_grow head.claim se)
    (listBound_grow head.folds.1 se) (listBound_grow head.residual.1 se) (by rw [head.residual.2]; exact hresLength)
    (head.root.grow se) (listBound_grow head.ood.1 se) (by rw [head.ood.2] at hoodLength ⊢; exact hoodLength)
    (valBound_grow head.value se) (valBound_grow head.lambda.1 se) (listBound_grow head.positions.1 se) hzb
    (valBound_grow cells.2.1 se) (listBound_grow cells.2.2.2.2.2.1 se)).check run'
  obtain ⟨cells', hopen, -⟩ := app.openings
  refine ⟨r', v, b', (walk_bind_run zrun).trans run', ⟨hb', hv.lift ext, ext.honest honest,
    by rw [vcursor]; exact sync.proof, by rw [vcursor]; exact sync.live, fun w hw => ?_⟩, ⟨vpending, hv.2⟩, vreads,
    ⟨se.trans ext.size, fun w hw => back w (ext.agrees hw), vreads, [], us, by simp [vfront], hus,
      fun x hx => by simp [vfront, (rus x hx).1, (rus x hx).2], fun w _ => by simp [activeWords, frontBytes, vcursor]⟩,
    by rw [hr', hz, nodes], by rw [hr', hz]; exact app.grow (be.trans ext.size), fun w hw => ⟨?_, ?_⟩⟩
  · rw [(law w (ext.agrees hw)).1]
    exact sync.sponge w (back w (ext.agrees hw))
  · obtain ⟨part, hadds, htrees, hdead⟩ := adds w (agrees' w (ext.agrees hw)) (sync.honest w (back w (ext.agrees hw)))
    refine ⟨_, part, by rw [hr', hz, hopen, Array.back?_push], by rw [hr', hz]; exact hadds, htrees, hdead, ?_⟩
    exact (eval_agrees cells.1 (back w (ext.agrees hw))).trans act
  · obtain ⟨-, -, -, -, normalized, -, hnl, hsums⟩ := (law' w (baseWords_of_agrees hb' hw) (ext.honest honest w hw)).2
    exact sums_keep ((eval_agrees cells.2.1 (back w (ext.agrees hw))).trans last) zne (hnl.trans hzl.symm)
      (by rw [shape'.values.2, hb.values.2]) (by rw [shape'.normalized.2, hb.normalized.2])
      (by rw [hb.normalized.2, hb.values.2]) hsums

/-- A level after the last level of the class `c`. Each selector of the level reads zero, so the stock reads nothing.
The recording stays synchronized with the stock state `q` and reads no proof byte. The opening of the level appends
its records and adds a part with no tree and with dead free claims to the pool, and its activity bit reads zero. The
values and the coordinates of the slots keep their readings. -/
theorem levelPast_forward (queries : QueriesForward) (merkle : OpenForward) {s : Builder} {t : Transcript}
    {q : VerifierProgramState} (sync : Synchronized s t q) (clear : Clear t.sponge) (reads : t.reads = true)
    (zero : s.constants[(0 : UInt64)]? = some 0) {ladder : Ladder} {top : Config} (htop : ladder.top = some top)
    (shape : LadderShape ladder) (cells : LadderCells ladder s) {k : Nat} {slot : Level}
    (hslot : ladder.levels[k]? = some slot) {c : Config} (hL : ∀ w, Agrees w s → LadderReads w ladder c)
    (hcpos : 0 < c.folds.length) (hkc : c.folds.length ≤ k) (heightValue : slot.height.value ≤ 64)
    (inK : LeafClaims.InK slot.active ∧ ∀ x ∈ slot.height.entries, LeafClaims.InK x)
    (hnot : slot.active ≠ .constant 0) {state : FoldState}
    (hb : FoldShapeBound top.logN ladder.rounds.length (ladderSlots ladder) state s)
    (hfolds : state.folds.length = (top.folds.take k).sum) (pool : Universal.Merkle.Pool) :
    ∃ (r : FoldState × Universal.Merkle.Pool) (u : Transcript) (b : Builder),
      ((state.level Universal.Merkle.openings pool ladder k).run t).run s = some ((r, u), b) ∧
      Synchronized b u q ∧ Clear u.sponge ∧ u.reads = true ∧ PrefixU s t b u [] ∧ r.2.nodes = pool.nodes ∧
      (∃ (rowWords : OneHot) (positions : List Val), positions.length = slot.queries.length ∧
        LeafClaims.Appended { pool with nodes := r.2.nodes } r.2 ⟨k, state.root, slot.height, slot.active⟩ rowWords
          positions positions.length b) ∧
      ∀ w, Agrees w b → (∃ o part, r.2.openings.back? = some o ∧ LeafClaims.Adds w pool r.2 part ∧
          part.trees = [] ∧ (∀ x ∈ part.frees, x.level = HashPool.Encoding.field.dead) ∧ eval w o.tree.active = 0) ∧
        r.1.values.map (eval w) = state.values.map (eval w) ∧
        r.1.normalized.map (List.map (eval w)) = state.normalized.map (List.map (eval w)) := by
  obtain ⟨top', htop', hlen, -⟩ := shape.top
  obtain rfl : top = top' := Option.some.inj (htop.symm.trans htop')
  have hk : k < ladder.levels.length := (List.getElem?_eq_some_iff.mp hslot).1
  have hkt : k < top.folds.length := hlen ▸ hk
  have hk0 : k ≠ 0 := by omega
  have hslotMem := List.mem_of_getElem? hslot
  have cellsSlot : SlotBound slot s := cells.2.2.2.1 slot hslotMem
  have levelReads (w : Word → UInt64) (hw : Agrees w s) : LevelReads w c k slot := (hL w hw).levels k slot hslot
  rw [level_eq htop hslot (List.getElem?_eq_getElem hkt), levelWalk_head]
  simp only [hk0, ↓reduceIte]
  obtain ⟨h, u₁, b₁, run₁, pre₁, sync₁, head₁, zeros₁⟩ := (levelHead_past queries clear (count := top.folds[k])
    hb.claim hb.folds hb.root cellsSlot levelReads hkc (shape.heads slot hslotMem) (shape.counts slot hslotMem).symm
    (shape.heights slot hslotMem) (shape.slots slot hslotMem).1).replay sync rfl
  have at₁ := levelReads (hints b₁) (pre₁.agrees _ fun _ _ => rfl)
  obtain ⟨r, u, b, run₂, sync₂, clear₂, reads₂, pre₂, nodes₂, app₂, law₂⟩ := levelTail_past merkle sync₁
    ((levelHead_clear state slot _).run run₁ clear)
    (KeepsPorts.eq (inv := zeroCached) (levelHead_zero state slot _ t) run₁ zero) state pool slot k top.folds[k]
    top.logN h head₁ (hb.grow pre₁.size) (shape.slots slot hslotMem).2
    (fun hlam => by
      rw [head₁.folds.2, head₁.ood.2, hfolds]
      exact oodLength htop shape hslot hkt fun h0 => hlam (head₁.lambda.2 h0))
    (cellsSlot.grow pre₁.size) inK.1 inK.2 (shape.heights slot hslotMem) (hk.trans_le shape.numbers) hk0 heightValue
    hnot (by rw [at₁.active, ite_eq_right (by omega)]) (by rw [at₁.last, ite_eq_right (by omega)]) at₁.anyHeight
    (zeros₁ _ fun _ _ => rfl) (shape.slots slot hslotMem).1
  exact ⟨r, u, b, (walk_bind_run run₁).trans run₂, sync₂, clear₂, reads₂.trans (pre₁.reads.trans reads),
    pre₁.toPrefixU.trans pre₂, nodes₂, ⟨_, _, head₁.positions.2, by rw [nodes₂]; exact app₂⟩, law₂⟩

end VerifierCircuit.Proof
