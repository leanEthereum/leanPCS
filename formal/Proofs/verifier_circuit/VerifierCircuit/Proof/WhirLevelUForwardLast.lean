module

public import VerifierCircuit.Proof.WhirLevelUForwardStep

/-! # The last level of a class from an accepting stock run

The head of the last level (`levelHead_last`) replays the stock last level up to its query openings: the fold rounds,
the residual and the first query sample, and the query slots. The opening and the end of the level
(`levelOpen_forward`) replay the openings (`levelLast_forward`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- The last level of the class `c` up to its opening: the fold rounds, the residual with the grind and the first
query sample, no next commitment, the query slots and no batching challenge. -/
theorem levelHead_last (queries : QueriesForward) {s : Builder} {t : Transcript} (clear : Clear t.sponge)
    {state : FoldState} {slot : Level} {c : Config} {k count : Nat} {x : E} (hclaim : ValBound state.claim s)
    (named : NamedValue s eval state.claim x) (hfolds : ListBound state.folds s) (hroot : Bounded state.root s)
    (cells : SlotBound slot s) (reads : ∀ w, Agrees w s → LevelReads w c k slot) (hk : k + 1 = c.folds.length)
    (heads : (∀ x ∈ slot.blocks.head?, x = .constant 1) ∧ ∀ x ∈ slot.ood.head?, x = .constant 1)
    (counts : slot.height.entries.length = slot.counts.length)
    (room : c.queries[k]! ≤ slot.queries.length ∧ sampleCount (classHeight c k) c.queries[k]! ≤ slot.samples.length ∧
      c.queries[k]! ≤ slot.counts.getD (classHeight c k - slot.height.low) 0 ∧
      2 ^ classMu c k / 4 ≤ slot.blocks.length)
    (positive : 0 < c.queries[k]!) (deep : 0 < classHeight c k ∧ classHeight c k ≤ 64) :
    ForwardU s t (levelHead state slot count)
      (do
        let r ← LeanVM.Protocol.Verifier.sumcheck x 3 (List.replicate count none)
        let y ← stockResidual (2 ^ classMu c k / 4)
        let xs ← sampleQueriesFrom (classHeight c k) c.queries[k]! y.2
        Pure.pure (r, y, xs))
      (HeadBound slot state.folds.length count)
      (fun w h y => h.positions.map (eval w) =
          (y.2.2 ++ List.replicate (slot.queries.length - y.2.2.length) (y.2.2.headD 0)).map eOfNat ∧
        ∀ x ∈ y.2.2, x < 2 ^ classHeight c k) := by
  obtain ⟨hact, hlast, hnext, hheight, hsamples, hqueries, hood, hblocks⟩ := cells
  have at_s := reads (hints s) fun _ _ => rfl
  have act1 : eval (hints s) slot.active = 1 := by rw [at_s.active, ite_eq_left (by omega)]
  have notNext : ¬ k + 1 < c.folds.length := by omega
  unfold levelHead
  have rounds := levelRounds_forward t clear count hclaim named hfolds hact act1
  refine ForwardU.ofStockEq (p := (LeanVM.Protocol.Verifier.sumcheck x 3 (List.replicate count none) >>= fun y =>
                                                                                                              Pure.pure
                                                                                                                  y)
      >>= fun r => stockResidual (2 ^ classMu c k / 4) >>= fun yl =>
      Pure.pure (((), List.replicate slot.ood.length (0 : E)), (0 : E), yl.2) >>= fun n =>
      sampleQueriesFrom (classHeight c k) c.queries[k]! n.2.2 >>= fun xs => Pure.pure () >>= fun _ =>
      Pure.pure (0 : E) >>= fun _ => Pure.pure (r, yl, xs)) ?_
    (by simp only [VerifierProgram.bind_assoc']; rfl)
  refine rounds.bindRun fun r₁ u₁ b₁ _ run₁ pre₁ hr₁ _ => ?_
  have clear₁ : Clear u₁.sponge := ((switchedSumcheck_clear _ _ _).bind fun _ => SpongeRuns.pure _ _).run run₁ clear
  have at₁ := reads (hints b₁) (pre₁.agrees _ fun _ _ => rfl)
  -- The residual branch is on.
  have last1 : eval (hints b₁) slot.last = 1 := by rw [at₁.last, ite_eq_left hk]
  have blocksReads : slot.blocks.map (eval (hints b₁)) = ones slot.blocks.length (2 ^ classMu c k / 4) := by
    rw [at₁.blocks, ite_eq_left hk]
  have lastF := switchedRun_forwardU (MuxChecked.prod (MuxChecked.list MuxChecked.val (4 * slot.blocks.length))
      MuxChecked.val) (residualReplay slot.blocks.length) (s := b₁) (t := u₁)
      (keep := (List.replicate (4 * slot.blocks.length) (Val.constant 0), Val.constant 0))
      (y₀ := (List.replicate (4 * slot.blocks.length) (0 : E), (0 : E)))
      (p := stockResidual (2 ^ classMu c k / 4) >>= fun y =>
        Pure.pure (y.1 ++ List.replicate (4 * (slot.blocks.length - 2 ^ classMu c k / 4)) 0, y.2))
      (valBound_grow hlast pre₁.size) ⟨⟨by simp, fun v hv => by
        obtain rfl := List.eq_of_mem_replicate hv
        exact zero_bound _ _⟩, zero_bound _ _⟩ (fun w _ => by simp [eval_constant]) (.inr last1)
      (fun _ => residualStep_forward u₁ (valBound_grow hlast pre₁.size) (listBound_grow hblocks pre₁.size)
        clear₁.1 clear₁.2 heads.1 room.2.2.2 blocksReads)
      (fun _ a u b run => by rw [((residualStep_clear _ _).run run clear₁.2).1, clear₁.1])
      (fun h => absurd h (by rw [last1]; exact one_ne_zero)) (Appends.residualStep _ _)
  refine ((lastF.ofStockEq (ite_eq_left last1)).unmap_bind).bindRun fun l u₂ b₂ yl run₂ pre₂ hl₂ rl₂ => ?_
  -- The next branch is off.
  have clear₂ : Clear u₂.sponge :=
    (switched_clear _ _ ((residualStep_clear _ _).imp (fun _ h => h.2) fun _ h => h)).run run₂ clear₁
  have s₂ := pre₁.size.trans pre₂.size
  have at₂ := reads (hints b₂) (pre₁.agrees _ (pre₂.agrees _ fun _ _ => rfl))
  have next0 : eval (hints b₂) slot.next = 0 := by rw [at₂.next, ite_eq_right notNext]
  have nextF := switchedRun_forwardU (MuxChecked.prod (MuxChecked.prod (MuxChecked.vector 4).forget
      (MuxChecked.list MuxChecked.val slot.ood.length)) (MuxChecked.prod MuxChecked.val MuxChecked.val))
      (nextReplay slot.ood.length) (s := b₂) (t := u₂)
      (keep := ((state.root, List.replicate slot.ood.length (Val.constant 0)), Val.constant 0, l.2))
      (y₀ := (((), List.replicate slot.ood.length (0 : E)), (0 : E), yl.2))
      (p := Pure.pure (((), List.replicate slot.ood.length (0 : E)), (0 : E), yl.2))
      (valBound_grow hnext s₂) ⟨⟨hroot.grow s₂, by simp, fun v hv => by
        obtain rfl := List.eq_of_mem_replicate hv
        exact zero_bound _ _⟩, zero_bound _ _, hl₂.2⟩
      (fun w hw => by
        have e : eval w l.2 = yl.2 := by
          have := rl₂ w hw
          simp only [Prod.mk.injEq] at this
          exact this.2
        simp [eval_constant, e])
      (.inl next0) (fun h => absurd h (by rw [next0]; exact zero_ne_one))
      (fun h => absurd h (by rw [next0]; exact zero_ne_one))
      (fun _ hs ht hon => nextStep_empty hs ht hon clear₂.1 (valBound_grow hnext s₂) (listBound_grow hood s₂)
        heads.2 next0) (Appends.nextStep _ _)
  refine (nextF.ofStockEq (ite_eq_right (by rw [next0]; exact zero_ne_one))).bindRun
    fun n u₃ b₃ yn run₃ pre₃ hn₃ rn₃ => ?_
  -- The query slots.
  have clear₃ : Clear u₃.sponge :=
    (switched_clear _ _ ((nextStep_clear _ _).imp (fun _ _ => trivial) fun _ h => h)).run run₃ clear₂
  have s₃ := s₂.trans pre₃.size
  have at₃ := reads (hints b₃) (pre₁.agrees _ (pre₂.agrees _ (pre₃.agrees _ fun _ _ => rfl)))
  have first₃ : eval (hints b₃) n.2.2 = yn.2.2 :=
    congrArg (fun p : (Unit × List E) × E × E => p.2.2) (rn₃ (hints b₃) fun _ _ => rfl)
  have qF := queries.on clear₃.1 hn₃.2.2 (slot := slot) (fun v hv => valBound_grow (hheight v hv) s₃)
    (listBound_grow hsamples s₃) (listBound_grow hqueries s₃) counts positive deep room.2.2.1 room.2.1 room.1
    (at₃.height (by omega)) (by rw [at₃.samples, ite_eq_left (by omega)]) (by rw [at₃.queries, ite_eq_left (by omega)])
  refine (qF.ofStockEq (by rw [first₃])).bindRun fun positions u₄ b₄ xs run₄ pre₄ hp₄ rp₄ => ?_
  -- The equality table.
  have clear₄ : Clear u₄.sponge := (queries_clear _ _).run run₄ clear₃
  have s₄ := pre₂.size.trans (pre₃.size.trans pre₄.size)
  refine (levelEq_forward u₄ (listBound_grow hr₁.2.1 s₄) hr₁.2.2).bindRun fun eq u₅ b₅ _ run₅ pre₅ heq _ => ?_
  -- The batching challenge is off.
  have clear₅ : Clear u₅.sponge := (SpongeRuns.lift _ _).run run₅ clear₄
  have at₅ := reads (hints b₅) (pre₁.agrees _ (pre₂.agrees _ (pre₃.agrees _ (pre₄.agrees _
    (pre₅.agrees _ fun _ _ => rfl)))))
  have next₅ : eval (hints b₅) slot.next = 0 := by rw [at₅.next, ite_eq_right notNext]
  have s₅ := s₃.trans (pre₄.size.trans pre₅.size)
  have lamF := switched_forwardU MuxChecked.val MuxReplay.val (s := b₅) (t := u₅) (keep := Val.constant 0)
    (y₀ := (0 : E)) (p := VerifierProgram.sampleChallenge) clear₅.1 (valBound_grow hnext s₅) (zero_bound _ _)
    (fun w _ => eval_constant w 0) (.inl next₅) (fun _ => (sample_forward b₅ u₅).toU KeepsUnits.sample)
    (fun hs ht => ⟨sample_empty hs ht, sample_empty hs ht⟩) KeepsUnits.sample.appends
  refine (lamF.ofStockEq (ite_eq_right (by rw [next₅]; exact zero_ne_one))).bindRun
    fun lam u₆ b₆ ylam run₆ pre₆ hlam _ => ForwardU.pure _ _
    ⟨valBound_grow hr₁.1 ?_, ⟨listBound_grow hr₁.2.1 ?_, hr₁.2.2⟩, ⟨?_, hl₂.1.1⟩, hn₃.1.1.grow ?_,
      ⟨?_, hn₃.1.2.1⟩, valBound_grow hn₃.2.1 ?_, ⟨listBound_grow hp₄.1 ?_, hp₄.2⟩,
      ⟨listBound_grow heq.1 ?_, heq.2⟩, hlam, fun h0 => ?_⟩
    fun w hw => rp₄ w (pre₅.agrees w (pre₆.agrees w hw))
  all_goals have := pre₂.size; have := pre₃.size; have := pre₄.size; have := pre₅.size; have := pre₆.size
  any_goals omega
  · exact fun v hv => valBound_grow (hl₂.1.2 v hv) (by omega)
  · exact fun v hv => valBound_grow (hn₃.1.2.2 v hv) (by omega)
  · rw [h0, switched_zero] at run₆
    exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj run₆)).1).1.symm

/-- The last level of the class `c`, from an accepting stock last level up to its openings. The recording reads the
stock bytes of the tree of the level from the back of the proof and ends synchronized with the stock. The slots past
the queries of the level read as slot 0. -/
theorem levelLast_forward (queries : QueriesForward) (merkle : OpenForward) {s : Builder} {t : Transcript}
    {q q' : VerifierProgramState} (sync : Synchronized s t q) (clear : Clear t.sponge) (reads : t.reads = true)
    (zero : s.constants[(0 : UInt64)]? = some 0) {ladder : Ladder} {top : Config} (htop : ladder.top = some top)
    (shape : LadderShape ladder) (cells : LadderCells ladder s) {k : Nat} {slot : Level}
    (hslot : ladder.levels[k]? = some slot) {c : Config} (hc : c ∈ ladder.configs.flatten) {lanes : Nat}
    (hL : ∀ w, Agrees w s → LadderReads w ladder c) (hlanes : ∀ w, Agrees w s → OneHotReads w ladder.lanes lanes)
    (lanesValue : ladder.lanes.value = lanes)
    (lanesHigh : 0 < ladder.lanes.high ∧ ladder.lanes.high ≤ 2 ^ top.folds[0]!)
    (heightValue : slot.height.value = classHeight c k)
    (inK : LeafClaims.InK slot.active ∧ ∀ x ∈ slot.height.entries, LeafClaims.InK x)
    (hnot : slot.active ≠ .constant 0) {state : FoldState}
    (hb : FoldShapeBound top.logN ladder.rounds.length (ladderSlots ladder) state s)
    (hfolds : state.folds.length = (top.folds.take k).sum) (pool : Universal.Merkle.Pool) {ss : WhirState}
    {last : LastRead} (hm : ∀ w, Agrees w s → LevelMatchU w c lanes k state ss q.roots)
    (hk : k + 1 = c.folds.length) {l : LeanVM.Parameters.Whir.Level} (hl : c.levels[k]? = some l)
    (stock : stockRun (stockLastHead c.logN k l ss) q = some (last, q')) :
    ∃ (r : FoldState × Universal.Merkle.Pool) (u : Transcript) (b : Builder) (node : Nat → Nat → Digest256)
      (leafAt : Nat → List K), ((FoldState.level state Universal.Merkle.openings pool ladder k).run t).run s =
        some ((r, u), b) ∧ Synchronized b u q' ∧ Clear u.sponge ∧ u.reads = true ∧
      PrefixU s t b u (prunedBytes node leafAt (classHeight c k) last.queries) ∧
      last.queries.length = c.queries[k]! ∧ (∀ x ∈ last.queries, x < 2 ^ classHeight c k) ∧
      (∃ rowWords positions, rowWords.value = classRow c lanes k ∧ positions.length = slot.queries.length ∧
        LevelOpened pool r.2 ⟨k, state.root, slot.height, slot.active⟩ rowWords positions (classLeaf c k)
          ⟨k, state.root.map (hints s), classHeight c k, last.queries, leafAt⟩ node b) ∧
      ∀ w, Agrees w b → SlotCopies w r.1 last.queries.length := by
  have hkc : k < c.folds.length := by omega
  obtain ⟨hcount, countEq, takeFolds, muEq, depthEq, queriesEq, positive, mu2, deep⟩ :=
    levelNumbers htop shape hslot hc hkc hl
  have at_s := hm (hints s) fun _ _ => rfl
  have hslotMem := List.mem_of_getElem? hslot
  obtain ⟨room₁, room₂, -, -, room₃, -, room₅⟩ := shape.levels k slot hslot c hc hkc
  unfold stockLastHead at stock
  obtain ⟨⟨alphas, claim⟩, q₀, h₀, h₁⟩ := stockRun_bind_some stock
  have alphasLength : alphas.length = l.fold := by simpa using stockSumcheck_length _ _ _ h₀
  have mu : c.logN - (ss.alphas ++ alphas).length = classMu c k := by
    rw [List.length_append, at_s.alphas, List.length_map, hfolds, alphasLength, takeFolds, muEq]
  dsimp only at h₁
  rw [mu, ← depthEq, ← queriesEq, sampleQueries_first _ (queriesEq ▸ positive)] at h₁
  obtain ⟨folded, q₁, hc₁, h₁⟩ := stockRun_bind_some h₁
  obtain ⟨_, q₂, hc₂, h₁⟩ := stockRun_bind_some h₁
  obtain ⟨xs, q₃, hc₃, h₁⟩ := stockRun_bind_some h₁
  obtain ⟨first, q₂', hf, hxs⟩ := stockRun_bind_some hc₃
  obtain ⟨words, q₄, hc₄, h₁⟩ := stockRun_bind_some h₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₁)
  have four : 4 * (2 ^ classMu c k / 4) = 2 ^ classMu c k :=
    Nat.mul_div_cancel' (by simpa using Nat.pow_dvd_pow 2 mu2)
  have headRun : stockRun (do
      let r ← LeanVM.Protocol.Verifier.sumcheck ss.claim 3 (List.replicate l.fold none)
      let y ← stockResidual (2 ^ classMu c k / 4)
      let xs ← sampleQueriesFrom (classHeight c k) c.queries[k]! y.2
      Pure.pure (r, y, xs)) q = some (((alphas, claim), (folded, first), xs), q₃) := by
    have pureRun {α : Type} (x : α) (σ : VerifierProgramState) : stockRun (Pure.pure x) σ = some (x, σ) := rfl
    simp only [stockResidual, four, stockRun_bind, h₀, hc₁, hc₂, hf, hxs, pureRun, Option.bind_some]
  obtain ⟨h, u₁, b₁, run₁, pre₁, sync₁, head₁, names₁⟩ := (levelHead_last queries clear hb.claim
    (fun w hw => (hm w hw).claim.symm) hb.folds hb.root (cells.2.2.2.1 slot hslotMem)
    (fun w hw => (hL w hw).levels k slot hslot) hk (shape.heads slot hslotMem) (shape.counts slot hslotMem).symm
    ⟨room₁, room₂, room₃, (room₅ hk).2⟩ (queriesEq ▸ positive) deep).replay sync headRun
  have xsLength := sampleQueriesFrom_length deep hxs
  obtain ⟨r, u, b, node, leafAt, run, sync', clear', reads', prefix', below, opened, copies⟩ := levelOpen_forward merkle
    clear reads zero htop shape cells hslot hL hlanes lanesValue lanesHigh heightValue inK hnot hb hfolds pool hm hkc
    hcount countEq run₁ pre₁ sync₁ head₁ (stockRun_roots _ q headRun) (xs := xs) names₁
    (fun h0 => by rw [h0, List.length_nil, queriesEq] at xsLength; omega) hc₄
  refine ⟨r, u, b, node, leafAt, run, sync', clear', reads', prefix', xsLength, below, opened,
    fun w hw => copies w hw ?_⟩
  rw [((hL w (prefix'.agrees w hw)).levels k slot hslot).last, ite_eq_left hk]

end VerifierCircuit.Proof
