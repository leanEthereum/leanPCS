module

public import VerifierCircuit.Proof.ComposePinsUSizesInput
import Mathlib.Data.List.SplitBy
import Mathlib.Data.List.ReduceOption

/-! # The runs of the stacking

`Order.layOut` cuts its sources into runs of one source and gives the blocks of each run the powers of one list. The
runs of one kappa of its blocks hold these lists in order (`layOut_runs`). `Stacking.new` gives the stacked blocks in
order to the columns with a source, and no such column has a slot of q_keccak. Thus the blocks of the stack that
`Placements.new` checks are the stacked blocks (`checkedStack_eq_stacked`). The count side has no run of one block
(`count_runs`).
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open Spec.VerifierCircuit Spec.VerifierCircuit.Universal

/-- A run of `mapM` in `Option` that succeeds maps each element to its result. -/
theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → List.Forall₂ (fun x y => f x = some y) xs ys
  | [], ys, h => by
    cases h
    exact .nil
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, hz, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .cons hy (mapM_some hz)

/-- `splitBy` of a mapped list cuts where the images are not related. -/
private theorem splitBy_map {α β : Type} (f : α → β) (r : β → β → Bool) (l : List α) :
    (l.map f).splitBy r = (l.splitBy fun a b => r (f a) (f b)).map (·.map f) := by
  refine List.splitBy_eq_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [← List.map_flatten, List.flatten_splitBy]
  · simp
  · simp only [List.mem_map]
    rintro _ ⟨m, hm, rfl⟩
    exact (List.isChain_map f).mpr (List.isChain_of_mem_splitBy hm)
  · refine (List.isChain_map _).mpr ((List.isChain_getLast_head_splitBy _ l).imp fun a b ⟨ha, hb, e⟩ => ?_)
    exact ⟨by simpa using ha, by simpa using hb, by simpa [List.getLast_map, List.head_map] using e⟩

/-- The runs of equal sources have the lengths of the lists. -/
private theorem runs_lengths {runs : List (List Source)} {groups : List (Source × Nat)} {Ps : List (List Val)}
    (hgroups : List.Forall₂ (fun group x => (do let k ← group.head?; pure (k, group.length)) = some x) runs groups)
    (lengths : List.Forall₂ (fun x P => P.length = x.2) groups Ps) :
    runs.map List.length = Ps.map List.length := by
  induction hgroups generalizing Ps with
  | nil => cases lengths; rfl
  | cons hx _ ih =>
    cases lengths with
    | cons hP rest =>
      obtain ⟨k, _, e⟩ := Option.bind_eq_some_iff.mp hx
      cases e
      rw [List.map_cons, List.map_cons, ih rest, hP]

/-- The blocks of `Order.layOut` that take the powers of the lists `Ps`, list `g` for group `g`, have these lists as
the powers of their runs of one kappa. -/
private theorem layOut_runs {kappas : List Source} {groups : List (Source × Nat)}
    (hgroups : List.Forall₂ (fun group x => (do let k ← group.head?; pure (k, group.length)) = some x)
      (kappas.splitBy (· == ·)) groups)
    {Ps : List (List Val)} (lengths : List.Forall₂ (fun x P => P.length = x.2) groups Ps) {indices : List Nat}
    (hi : kappas.length ≤ indices.length) :
    ((((kappas.zip Ps.flatten).zip indices).map fun ((kappa, power), index) => (⟨kappa, power, index⟩ : Block)).splitBy
      fun a b => a.kappa == b.kappa).map (·.map Block.power) = Ps := by
  have runLengths := runs_lengths hgroups lengths
  have length : kappas.length = Ps.flatten.length := by
    rw [← List.flatten_splitBy (· == ·) kappas, List.length_flatten, List.length_flatten, runLengths]
  generalize hblocks : (((kappas.zip Ps.flatten).zip indices).map
    fun ((kappa, power), index) => (⟨kappa, power, index⟩ : Block)) = blocks
  have kappa : blocks.map Block.kappa = kappas := by
    rw [← hblocks, List.map_map, show (Block.kappa ∘ fun x : (Source × Val) × Nat =>
      ({ kappa := x.1.1, power := x.1.2, index := x.2 } : Block)) = Prod.fst ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip (by simp; omega), List.map_fst_zip (by omega)]
  have power : blocks.map Block.power = Ps.flatten := by
    rw [← hblocks, List.map_map, show (Block.power ∘ fun x : (Source × Val) × Nat =>
      ({ kappa := x.1.1, power := x.1.2, index := x.2 } : Block)) = Prod.snd ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip (by simp; omega), List.map_snd_zip (by omega)]
  have kappaRuns := splitBy_map Block.kappa (· == ·) blocks
  rw [kappa] at kappaRuns
  rw [List.eq_iff_flatten_eq, ← List.map_flatten, List.flatten_splitBy, power, ← runLengths, kappaRuns,
    List.map_map, List.map_map]
  simp [Function.comp_def]

/-- `layOut_runs` with the groups as `Order.layOut` reads them. -/
theorem layOut_runs_of_mapM {kappas : List Source} {groups : List (Source × Nat)}
    (hgroups : (kappas.splitBy (· == ·)).mapM (fun group => do let k ← group.head?; pure (k, group.length)) =
      some groups)
    {Ps : List (List Val)} (lengths : List.Forall₂ (fun x P => P.length = x.2) groups Ps) {indices : List Nat}
    (hi : kappas.length ≤ indices.length) :
    ((((kappas.zip Ps.flatten).zip indices).map fun ((kappa, power), index) => (⟨kappa, power, index⟩ : Block)).splitBy
      fun a b => a.kappa == b.kappa).map (·.map Block.power) = Ps :=
  layOut_runs (mapM_some hgroups) lengths hi

/-- The sum over the runs of equal sources, each as its count times the value of its source, is the sum over the
sources. -/
private theorem groups_sum (f : Source → Nat) {kappas : List Source} {groups : List (Source × Nat)}
    (hgroups : List.Forall₂ (fun group x => (do let k ← group.head?; pure (k, group.length)) = some x)
      (kappas.splitBy (· == ·)) groups) :
    (groups.map fun x => x.2 * f x.1).sum = (kappas.map f).sum := by
  have run : ∀ run ∈ kappas.splitBy (· == ·), ∀ k ∈ run.head?, run = List.replicate run.length k := fun _ h =>
    List.isChain_eq_iff_eq_replicate.mp ((List.isChain_of_mem_splitBy h).imp fun _ _ e => by simpa using e)
  conv_rhs => rw [← List.flatten_splitBy (· == ·) kappas]
  rw [List.map_flatten, List.sum_flatten]
  generalize kappas.splitBy (· == ·) = runs at hgroups run
  induction hgroups with
  | nil => rfl
  | @cons group x _ _ hx _ ih =>
    obtain ⟨k, hk, e⟩ := Option.bind_eq_some_iff.mp hx
    cases e
    rw [List.map_cons, List.sum_cons, List.map_cons, List.map_cons, List.sum_cons,
      ih fun r hr => run r (List.mem_cons_of_mem _ hr), run group List.mem_cons_self k hk]
    simp

/-- `groups_sum` with the groups as `Order.layOut` reads them. -/
theorem groups_sum_of_mapM (f : Source → Nat) {kappas : List Source} {groups : List (Source × Nat)}
    (hgroups : (kappas.splitBy (· == ·)).mapM (fun group => do let k ← group.head?; pure (k, group.length)) =
      some groups) :
    (groups.map fun x => x.2 * f x.1).sum = (kappas.map f).sum :=
  groups_sum f (mapM_some hgroups)

/-- The run of `next` over the sources pops one block for each column with a source. Where no such column has a slot of
q_keccak, the blocks that `Placements.new` checks are the popped blocks in order. -/
private theorem checked_pops {next : StateT (List Block) Option Block}
    (spec : ∀ bs, next.run bs = match bs with | b :: rest => some (b, rest) | [] => none) :
    ∀ (sources : List (Option Source)) (n : Nat) (bs : List Block) (byColumn : List (Option Block))
      (rest : List Block) (columns : List (Option Block)),
      (∀ x ∈ sources.zipIdx n, x.1.isSome → LeanVM.Protocol.Verifier.keccakSlot x.2 = none) →
      (sources.mapM fun (source : Option Source) => source.mapM fun _ => next).run bs = some (byColumn, rest) →
      List.Forall₂ (fun x column => column = x.1 ∨ (LeanVM.Protocol.Verifier.keccakSlot x.2).isSome) (byColumn.zipIdx n)
        columns →
      (((columns.zipIdx n).filterMap fun (block, column) => block.map (column, ·)).partition
        fun (column, _) => (LeanVM.Protocol.Verifier.keccakSlot column).isSome).2.map Prod.snd ++ rest = bs ∧
      rest.length + sources.reduceOption.length = bs.length
  | [], n, bs, byColumn, rest, columns, _, pops, hcolumns => by
    simp at pops
    obtain ⟨rfl, rfl⟩ := pops
    cases hcolumns
    simp [List.reduceOption]
  | source :: sources, n, bs, byColumn, rest, columns, hsources, pops, hcolumns => by
    have tail := fun x hx => hsources x (List.mem_cons_of_mem _ hx)
    simp only [List.mapM_cons, StateT.run_bind] at pops
    cases source with
    | none =>
      simp at pops
      obtain ⟨⟨popped, rest'⟩, run, e⟩ := Option.bind_eq_some_iff.mp pops
      cases e
      rw [List.zipIdx_cons] at hcolumns
      cases hcolumns with
      | @cons _ c _ cs hc hcolumns =>
        have ih := checked_pops spec sources (n + 1) bs popped rest' cs tail run hcolumns
        rcases hc with rfl | hk
        · simpa [List.reduceOption_cons_of_none] using ih
        · cases c <;> simpa [hk, List.reduceOption_cons_of_none] using ih
    | some source =>
      cases bs with
      | nil => simp [spec] at pops
      | cons b bs =>
        simp [spec] at pops
        obtain ⟨⟨popped, rest'⟩, run, e⟩ := Option.bind_eq_some_iff.mp pops
        cases e
        rw [List.zipIdx_cons] at hcolumns
        cases hcolumns with
        | @cons _ c _ cs hc hcolumns =>
          have ih := checked_pops spec sources (n + 1) bs popped rest' cs tail run hcolumns
          have hk : LeanVM.Protocol.Verifier.keccakSlot n = none := hsources _ List.mem_cons_self rfl
          obtain rfl : c = some b := by simpa [hk] using hc
          simpa [hk, List.reduceOption_cons_of_some, ← Nat.add_assoc] using ih

/-- A column with a source has no slot of q_keccak. -/
theorem columnKappaSources_slot (L : Nat) :
    ∀ x ∈ (columnKappaSources L).zipIdx, x.1.isSome → LeanVM.Protocol.Verifier.keccakSlot x.2 = none := by
  rintro ⟨source, column⟩ hx hs
  obtain ⟨_, e⟩ := List.mem_zipIdx' hx
  simp only [e, columnKappaSources, List.getElem_map, List.getElem_zipIdx] at hs
  split at hs
  · simp at hs
  · rename_i h
    exact (by simpa using h : _ ∧ _).1

/-- The blocks of the stack that `Placements.new` checks are the stacked blocks of `Stacking.new`. There, `next` pops
the stacked blocks one by one for the columns with a source, and a column without a block of its own has none or lies
in a slot of q_keccak. -/
theorem checkedStack_eq_stacked {next : StateT (List Block) Option Block}
    (spec : ∀ bs, next.run bs = match bs with | b :: rest => some (b, rest) | [] => none) {L : Nat}
    {stacked : List Block} (length : stacked.length = (columnKappaSources L).reduceOption.length)
    {byColumn : List (Option Block)}
    (pops : ((columnKappaSources L).mapM fun (source : Option Source) => source.mapM fun _ => next).run' stacked =
      some byColumn)
    {st : Stacking}
    (columns : List.Forall₂ (fun x column => column = x.1 ∨ (LeanVM.Protocol.Verifier.keccakSlot x.2).isSome)
                                              byColumn.zipIdx
      st.columns) :
    checkedStack st = stacked := by
  simp only [StateT.run'_eq, Option.map_eq_map] at pops
  obtain ⟨⟨_, rest⟩, run, rfl⟩ := Option.map_eq_some_iff.mp pops
  obtain ⟨e, lengths⟩ := checked_pops spec _ 0 _ _ _ _ (columnKappaSources_slot L) run columns
  obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [List.append_nil] at e
  exact e

/-- Where the push side and the pull side of `Stacking.new` have the same sources, the runs of one source of the count
side have at least two blocks each. -/
theorem count_runs (L a b : Nat)
    (h : ((blockKappaSources L).splitAt (4 + a)).1 = ((((blockKappaSources L).splitAt (4 + a)).2).splitAt (4 + b)).1) :
    ∀ r ∈ ((((blockKappaSources L).splitAt (4 + a)).2).splitAt (4 + b)).2.splitBy (· == ·), 2 ≤ r.length := by
  have pulled : (LeanVM.Protocol.Verifier.tables.flatMap fun t =>
      List.replicate t.flushes.pull.length ((2 + t.opcode, 0) : Source)) =
      LeanVM.Protocol.Verifier.tables.flatMap fun t => List.replicate t.flushes.push.length (2 + t.opcode, 0) := by
    decide +kernel
  have pushed : (LeanVM.Protocol.Verifier.tables.flatMap fun t =>
      List.replicate t.flushes.push.length ((2 + t.opcode, 0) : Source)) =
      List.replicate 5 (2, 0) ++ List.replicate 5 (3, 0) ++ List.replicate 3 (4, 0) ++ List.replicate 5 (5, 0) ++
        List.replicate 6 (6, 0) ++ List.replicate 32 (7, 0) := by
    decide +kernel
  have counted : (LeanVM.Protocol.Verifier.tables.flatMap fun t =>
      List.replicate t.countColumns.length ((2 + t.opcode, 0) : Source)) =
      List.replicate 4 (2, 0) ++ List.replicate 4 (3, 0) ++ List.replicate 2 (4, 0) ++ List.replicate 4 (5, 0) ++
        List.replicate 4 (6, 0) ++ List.replicate 31 (7, 0) := by
    have sizes : LeanVM.Protocol.Verifier.keccakOutputWords = 36 ∧ LeanVM.Protocol.Verifier.keccakInputWords = 27 ∧
        LeanVM.Protocol.Verifier.keccakCounts = 30 := by decide +kernel
    simp [LeanVM.Protocol.Verifier.tables, LeanVM.Protocol.Verifier.Table.countColumns,
      LeanVM.Protocol.Verifier.arithColumns, LeanVM.Protocol.Verifier.setColumns,
      LeanVM.Protocol.Verifier.derefColumns, LeanVM.Protocol.Verifier.jumpColumns,
      LeanVM.Protocol.Verifier.keccakColumns, LeanVM.Protocol.Verifier.keccakHead, LeanVM.Protocol.Verifier.laneNames,
      LeanVM.Protocol.Verifier.decimalNumeral, sizes, List.range_succ, LeanVM.Protocol.Verifier.opXor,
      LeanVM.Protocol.Verifier.opMul, LeanVM.Protocol.Verifier.opSet, LeanVM.Protocol.Verifier.opDeref,
      LeanVM.Protocol.Verifier.opJump, LeanVM.Protocol.Verifier.opKeccak]
  simp only [blockKappaSources, pulled, pushed, counted, List.splitAt_eq] at h ⊢
  have lengths := congrArg List.length h
  simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate] at lengths
  obtain ⟨rfl, small⟩ : a = b ∧ b < 81 := by omega
  -- Source 1 lies only at positions 2 and 62, so the pull side starts at 60.
  have firsts := congrArg (List.map Prod.fst) h
  simp only [List.map_take, List.map_drop, List.map_append, List.map_cons, List.map_nil, List.map_replicate] at firsts
  obtain rfl : a = 56 := by
    clear h lengths
    revert a
    decide +kernel
  rw [List.drop_drop, List.drop_left' (by simp)]
  decide +kernel

end VerifierCircuit.Proof.Pins.Front
