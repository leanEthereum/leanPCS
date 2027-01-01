module

public import VerifierCircuit.Proof.WhirLevelURecords
public import VerifierCircuit.Proof.WhirLevelURecordsLast
public import VerifierCircuit.Proof.WhirQueriesUStage
public import VerifierCircuit.Proof.WhirLevelUHints

open LeanPCS

/-! # The records of the level loop of a range

For any hints, the levels of the ladder of the largest stack log and the part after them record from a ready
transcript with no pending sponge value (`levelsAndLast_records`). Each level adds one opening to the pool, with one
given record for each query slot and one taken record. The values of each Merkle opening have offset zero
(`open_offsets`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit
open LeanPCS.Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)
open LeanPCS.Spec.Verifier.Whir (initialFold)

-- Copied from `WhirRuns` (`levelsFrom_folds`, `ladder_folds`).

private theorem levelsFrom_folds : ∀ fuel remaining prevFold prevRate reduction,
    ∀ g ∈ Spec.Verifier.Whir.levelsFrom fuel remaining prevFold prevRate reduction, 0 < g.1
  | 0, _, _, _, _ => by simp [Spec.Verifier.Whir.levelsFrom]
  | fuel + 1, remaining, prevFold, prevRate, reduction => by
    unfold Spec.Verifier.Whir.levelsFrom
    split
    · simp
    · rename_i h
      rintro g (_ | ⟨_, hg⟩)
      · simp only [Spec.Verifier.Whir.subsequentFold, Spec.Verifier.Whir.residualMaxLog] at h ⊢
        omega
      · exact levelsFrom_folds _ _ _ _ _ g hg

private theorem ladder_folds {logN rate : Nat} {levels : List Spec.Verifier.Whir.Level}
    (h : Spec.Verifier.Whir.ladder logN rate = some levels) : ∀ l ∈ levels, 0 < l.fold := by
  unfold Spec.Verifier.Whir.ladder at h
  split at h <;> [skip; cases h]
  dsimp only at h
  split at h <;> [skip; cases h]
  cases h
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  rw [List.getElem_zipWith]
  have hi' : i < (Spec.Verifier.Whir.ladderShape logN rate).length := by
    simp only [List.length_zipWith] at hi
    omega
  rcases List.mem_cons.mp (List.getElem_mem hi') with h | h
  · rw [h]
    exact Nat.zero_lt_succ _
  · exact levelsFrom_folds _ _ _ _ _ _ h

private theorem ladderCells_grow {ladder : Ladder} {b c : Builder} (h : LadderCells ladder b)
    (size : b.values.size ≤ c.values.size) : LadderCells ladder c :=
  ⟨fun x hx => valBound_grow (h.1 x hx) size, fun x hx => valBound_grow (h.2.1 x hx) size,
    fun x hx => valBound_grow (h.2.2.1 x hx) size, fun slot hs => (h.2.2.2.1 slot hs).grow size,
    listBound_grow h.2.2.2.2 size⟩

/-- The query slots of `queriesU_stage` give `QueriesRecords`. -/
theorem queries_records : QueriesRecords := by
  constructor
  intro s t hs ht empty first slot hfirst hheight hsamples hqueries heights some single hq
  obtain ⟨positions, u, b, run, hb, sb, hu, eu, ⟨hp, hl⟩, _⟩ :=
    queriesU_stage hs ht empty hfirst ⟨hheight, hsamples, hqueries⟩ heights some single hq
  exact ⟨positions, u, b, run, hb, sb, hu, eu, hp, hl⟩

private theorem free_offset (v : E) : BuildReturns (Val.free v) (fun x => x.offset = 0) := by
  unfold Val.free
  rw [← bind_pure_comp]
  exact BuildReturns.skip _ fun _ => BuildReturns.pure rfl

/-- The values of each shuffle have offset zero. -/
theorem shuffle_offsets (rows : List (Val × Val)) (dest : List Nat) :
    BuildReturns (shuffle rows dest) (fun ys => ∀ y ∈ ys, y.2.offset = 0) := by
  unfold shuffle assignShuffle
  refine BuildReturns.skip _ fun _ => (BuildReturns.mapList _ fun p _ => ?_).bind
    fun dst h => BuildReturns.skip _ fun _ => BuildReturns.pure h
  unfold freeRecord
  exact BuildReturns.skip _ fun _ => (free_offset p.2).bind fun y hy => BuildReturns.pure hy

/-- The values of each Merkle opening have offset zero, which `OpenRecords` states. -/
theorem open_offsets (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree) (queries : List Val)
    (rowWords : OneHot) (leafWords : Nat) (fold : List Word → Build Val) :
    WalkReturns (Universal.Merkle.open pool tree queries rowWords leafWords fold) (fun r => ZeroOffsets r.1) := by
  unfold Universal.Merkle.open Universal.Merkle.opening
  refine WalkReturns.skip _ fun ⟨entries, pool⟩ => BuildReturns.liftWalk ?_
  iterate 9 refine BuildReturns.skip _ fun _ => ?_
  refine (shuffle_offsets _ _).bind fun moved hm =>
    (BuildReturns.mapList (P := fun v : Val => v.offset = 0) _ fun ⟨⟨index, value⟩, query⟩ mem => ?_).bind
      fun values hv => BuildReturns.pure hv
  exact BuildReturns.skip _ fun _ => BuildReturns.pure (hm _ (List.of_mem_zip mem).1)

/-- The levels from level `m` on, with the bounds of the state and the counts of the pool before level `m`. -/
private theorem levels_from (queries : QueriesRecords) (merkle : OpenRecords) (grind : GrindRecords)
    {ladder : Ladder} {top : Config} {mu high : Nat} (htop : ladder.top = some top)
    (hlen : ladder.levels.length = top.folds.length) (positive : ∀ f ∈ top.folds, 0 < f)
    (first : ∀ slot ∈ ladder.levels.head?, slot.active = .constant 1)
    (facts : ∀ k slot, ladder.levels[k]? = some slot → SlotFacts slot k)
    (oods : ∀ k slot, ladder.levels[k]? = some slot → slot.next ≠ .constant 0 → slot.ood.length = classMu top k)
    (logN : top.logN = high)
    (fits : ∀ f ∈ top.folds.head?, 0 < ladder.lanes.high ∧ ladder.lanes.high ≤ 2 ^ f ∧ ladder.lanes.value ≤ 2 ^ f) :
    ∀ n m {s : Builder} {t : Transcript} (state : FoldState) (pool : Universal.Merkle.Pool),
      m + n = ladder.levels.length → Allocated s → Ready t s → t.sponge.pending = [] →
      s.constants[(0 : UInt64)]? = some 0 → LadderCells ladder s → StateRecords mu high state s →
      (m ≠ 0 → state.claim.offset = 0) → state.folds.length = (top.folds.take m).sum →
      PoolCounts pool s ((ladder.levels.take m).map (·.queries.length)).sum m →
      CleanStage s t ((List.range' m n).foldlM
          (fun (state, pool) level => state.level Universal.Merkle.openings pool ladder level) (state, pool))
        (fun r b => StateRecords mu high r.1 b ∧ (ladder.levels.length ≠ 0 → r.1.claim.offset = 0) ∧
          PoolCounts r.2 b (ladder.levels.map (·.queries.length)).sum ladder.levels.length)
  | 0, m, s, t, state, pool, hm, hs, ht, empty, zero, _, hstate, offset, _, hpool => by
    simp only [Nat.add_zero] at hm
    subst hm
    exact CleanStage.pure hs ht empty zero ⟨hstate, offset, by simpa using hpool⟩
  | n + 1, m, s, t, state, pool, hm, hs, ht, empty, zero, cells, hstate, offset, hfolds, hpool => by
    have hlt : m < ladder.levels.length := by omega
    have hft : m < top.folds.length := hlen ▸ hlt
    have hslot : ladder.levels[m]? = some ladder.levels[m] := List.getElem?_eq_getElem hlt
    have hcount : top.folds[m]? = some top.folds[m] := List.getElem?_eq_getElem hft
    rw [List.range'_succ, List.foldlM_cons]
    refine (levelU_records queries merkle grind hs ht empty zero htop hslot hcount
      (positive _ (List.getElem_mem hft)) (facts m _ hslot) (cells.2.2.2.1 _ (List.getElem_mem hlt)) cells.2.2.1
      (fun k0 => by subst k0; exact fits _ (by simp [List.head?_eq_getElem?, hcount])) hstate ?_ ?_ hpool).bind
      fun r u b hb sb hu eu zb ⟨hr, zr, hrl, hrp⟩ => ?_
    · by_cases m0 : m = 0
      · subst m0
        exact .inl (first _ (by simp [List.head?_eq_getElem?, hslot]))
      · exact .inr (offset m0)
    · intro ne
      rw [oods m _ hslot ne, classMu, hfolds, List.sum_take_succ _ _ hft, logN]
    have sums : ((ladder.levels.take (m + 1)).map (·.queries.length)).sum =
        ((ladder.levels.take m).map (·.queries.length)).sum + ladder.levels[m].queries.length := by
      rw [List.take_add_one, hslot]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, Nat.add_zero]
    refine levels_from queries merkle grind htop hlen positive first facts oods logN fits n (m + 1) r.1 r.2
      (by omega) hb hu eu zb (ladderCells_grow cells sb) hr (fun _ => zr)
      (by rw [hrl, hfolds, List.sum_take_succ _ _ hft]) (by rw [sums]; exact hrp)

/-- The records direction of the levels and the last part. For any hints, from a ready transcript with no pending
sponge value, the recording succeeds. The records of the pool stay bounded, the pool has no unit, and each level adds
one given record for each query slot and one taken record. -/
theorem levelsAndLast_records (merkle : OpenRecords) (grind : GrindRecords)
    {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (empty : t.sponge.pending = [])
    (zero : s.constants[(0 : UInt64)]? = some 0) (opening : Universal.Opening)
    (htarget : ValBound opening.target s) (hroot : Bounded opening.root s) (cells : LadderCells opening.ladder s)
    (shape : LadderShape opening.ladder) (nonempty : opening.ladder.levels ≠ [])
    (lanes : 0 < opening.ladder.lanes.high ∧ opening.ladder.lanes.high ≤ 2 ^ initialFold ∧
      opening.ladder.lanes.value ≤ 2 ^ initialFold)
    (active : ∀ slot ∈ opening.ladder.levels, slot.active ≠ .constant 0)
    (inK : ∀ slot ∈ opening.ladder.levels, LeafClaims.InK slot.active ∧ ∀ x ∈ slot.height.entries, LeafClaims.InK x)
    (stackHint : opening.ladder.stack.low ≤ opening.ladder.stack.value ∧
      opening.ladder.stack.value ≤ opening.ladder.stack.high)
    (rateHint : opening.ladder.rate.low ≤ opening.ladder.rate.value ∧
      opening.ladder.rate.value ≤ opening.ladder.rate.high)
    (basis : ∀ q pt, Allocated q → s.values.size ≤ q.values.size → ListBound pt q →
      pt.length = opening.ladder.stack.high → Records q (opening.basis pt) ValBound) :
    RecordingStage s t (levelsAndLast opening)
      (fun r b => (∀ g ∈ r.2.gives, PackedBound g b) ∧ (∀ g ∈ r.2.takes, PackedBound g b) ∧ r.2.units = #[] ∧
        r.2.gives.size = (opening.ladder.levels.map (·.queries.length)).sum ∧
        r.2.takes.size = opening.ladder.levels.length) := by
  obtain ⟨top, htop, hlen, hlogN, -, hoods⟩ := shape.top
  have memTop : top ∈ opening.ladder.configs.flatten := by
    obtain ⟨row, hrow, htop'⟩ := Option.bind_eq_some_iff.mp htop
    exact List.mem_flatten.mpr ⟨row, List.mem_of_getLast? hrow, List.mem_of_getLast? htop'⟩
  obtain ⟨r, -, hstock⟩ := shape.stock top memTop
  have positive : ∀ f ∈ top.folds, 0 < f := fun f hf => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
    exact ladder_folds hstock l hl
  have facts (k : Nat) (slot : Level) (hk : opening.ladder.levels[k]? = some slot) : SlotFacts slot k := by
    have mem := List.mem_of_getElem? hk
    have deep := shape.heights slot mem
    have hint := (shape.hints stackHint.1 stackHint.2 rateHint.1 rateHint.2 slot mem).2
    have klt : k < opening.ladder.levels.length := (List.getElem?_eq_some_iff.mp hk).1
    have numbers := shape.numbers
    refine ⟨(shape.heads slot mem).1, (shape.heads slot mem).2, (shape.slots slot mem).1, shape.counts slot mem,
      ?_, deep, ?_, inK slot mem, active slot mem, by omega⟩
    · intro e
      have h := shape.levels k slot hk top memTop (hlen ▸ klt)
      have low := h.2.2.1
      have below := h.2.2.2.1
      rw [e] at below
      simp at below
      omega
    · unfold OneHot.high at hint
      omega
  have fits : ∀ f ∈ top.folds.head?, 0 < opening.ladder.lanes.high ∧ opening.ladder.lanes.high ≤ 2 ^ f ∧
      opening.ladder.lanes.value ≤ 2 ^ f :=
    fun f hf => by
      have fold := shape.top_fold htop
      rw [List.head?_eq_getElem?] at hf
      rw [List.getElem!_eq_getElem?_getD, Option.mem_def.mp hf, Option.getD_some] at fold
      exact fold ▸ lanes
  have zeros (n : Nat) : ∀ x ∈ List.replicate n (Val.constant 0), ValBound x s ∧ x.offset = 0 := fun x hx => by
    rw [List.eq_of_mem_replicate hx]
    exact ⟨(fun _ e => nomatch e), rfl⟩
  have init : StateRecords opening.ladder.rounds.length opening.ladder.stack.high (FoldState.new opening) s :=
    ⟨htarget, hroot, (fun _ h => nomatch h), (fun _ h => nomatch h),
      ⟨fun x hx => (zeros _ x hx).1, by simp [FoldState.new], fun x hx => (zeros _ x hx).2⟩,
      ⟨fun x hx => (zeros _ x hx).1, fun x hx => (zeros _ x hx).2⟩, fun c hc => by
        obtain rfl := List.eq_of_mem_replicate hc
        exact ⟨fun x hx => (zeros _ x hx).1, by simp⟩⟩
  have empty₀ : PoolCounts Universal.Merkle.openings.default s 0 0 :=
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), rfl, rfl, rfl⟩
  obtain ⟨⟨st, p⟩, u, b, run, hb, sb, hu, eu, zb, hst, zst, hp⟩ := levels_from queries_records merkle grind htop hlen
    positive shape.first facts hoods hlogN fits opening.ladder.levels.length 0 (FoldState.new opening)
    Universal.Merkle.openings.default (by simp) hs ht empty zero cells init (by simp) (by simp [FoldState.new])
    (by simpa using empty₀)
  obtain ⟨⟨⟩, v, c, run₂, hc, bc, hv, -⟩ := last_records hb hu eu opening st hst
    (zst (List.length_pos_of_ne_nil nonempty).ne') (ladderCells_grow cells sb) shape.table (by simp [htop])
    fun q pt hq bq hpt hl => basis q pt hq (sb.trans bq) hpt hl
  refine ⟨(st, p), v, c, ?_, hc, sb.trans bc, hv, fun g hg => (hp.1 g hg).grow bc, fun g hg => (hp.2.1 g hg).grow bc,
    hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
  have run' : ((List.foldlM (fun (x : FoldState × Universal.Merkle.openings.Pool) (level : Nat) =>
      x.1.level Universal.Merkle.openings x.2 opening.ladder level)
      (FoldState.new opening, Universal.Merkle.openings.default)
      (List.range' 0 opening.ladder.levels.length)).run t).run s = some (((st, p), u), b) := run
  simp only [levelsAndLast, List.range_eq_range', StateT.run_bind]
  exact Option.bind_eq_some_iff.mpr ⟨_, run', Option.bind_eq_some_iff.mpr ⟨_, run₂, rfl⟩⟩

end VerifierCircuit.Proof
