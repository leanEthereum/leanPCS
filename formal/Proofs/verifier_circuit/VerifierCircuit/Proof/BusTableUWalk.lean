module

public import VerifierCircuit.Proof.BusTableUCells
public import VerifierCircuit.Proof.WalkSwitchAt
public import VerifierCircuit.Proof.WalkSwitchSumcheck
import Batteries.Control.Lemmas

/-! # The table sumcheck at heights that are data, against the stock table sumcheck of the class

The table sumcheck of a range runs a round for each coordinate below the largest height of the range, the rounds past
the largest height of the class first and inactive (`groupedTableU`). A satisfying assignment whose one-hots read as the
heights of a class reads it as the stock table sumcheck of the class (`tableSumcheckU_at`). The active rounds are the
stock rounds, the weights are the stock weights, and each table's point is the stock point continued by zeros up to
the largest height of the table.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Table tables)
open Spec.VerifierCircuit.Universal (Counts switchedSumcheck Bus.masked)

/-- Reads each table's row evaluations, at the point masked by the table's height. -/
def readRowsU (point : List Val) (ts : List (Table × List Val)) : Walk (List TableEvaluations) :=
  ts.mapM fun (table, mask) => do
    let point ← Bus.masked point mask
    return (point, ← Transcript.nextScalars table.width)

/-- The table sumcheck of a range after its sumcheck, which computes the weights, reads the rows and checks the
terminal. -/
def tableTailU (below : List (List Val)) (busForms : FormGrid) (fp equalityPoint active challenges : List Val)
    (claim : Val) : Walk (List TableEvaluations) := do
  let weights ← liftM (tableWeightCellsU below tables.length equalityPoint challenges.reverse active)
  let rows ← readRowsU challenges.reverse (tables.zip below)
  let terminal ← liftM (tableTerminalCells busForms weights fp rows)
  terminal.assertEq claim
  return rows

/-- The table sumcheck of a range in its phases, which are the selectors, the switched sumcheck and the rest. -/
def groupedTableU (counts : Counts) (busForms : FormGrid) (fp equalityPoint : List Val) (target : Val) :
    Walk (List TableEvaluations) := do
  let (below, active) ← liftM (tableSelectors counts.heights tables.length
    ((counts.heights.map OneHot.high).foldl max 0))
  let (challenges, claim) ← switchedSumcheck target 4 (active.reverse.map (·, none))
  tableTailU below busForms fp equalityPoint active challenges claim

/-- A continuation of `mapM` that agrees on results of the length of the input gives the same program. -/
private theorem mapM_bind_congr {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type} (f : α → m β)
    (xs : List α) {k k' : List β → m γ} (h : ∀ ys, ys.length = xs.length → k ys = k' ys) :
    xs.mapM f >>= k = xs.mapM f >>= k' := by
  induction xs generalizing k k' with
  | nil => simp only [List.mapM_nil, pure_bind]; exact h [] rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, bind_assoc, pure_bind]
    exact bind_congr fun y => ih fun ys len => h (y :: ys) (by simp [len])

/-- A lifted `foldlM` is the `for` loop that lifts each step. -/
private theorem lift_foldlM {α β : Type} (f : β → α → Build β) (xs : List α) (c : β) :
    (liftM (xs.foldlM f c) : Walk β) = forIn xs c (fun x a => do let v ← liftM (f a x); pure (.yield v)) := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih => simp only [List.foldlM_cons, List.forIn_cons, liftM_bind, bind_assoc, pure_bind, ih]

/-- The terminal over the rows of at most one row per table is the loop over the indexed rows. -/
private theorem tableTerminalCells_forIn (busForms : FormGrid) (weights : Array Val) (fp : List Val)
    (rows : List TableEvaluations) (len : rows.length ≤ tables.length) :
    (liftM (tableTerminalCells busForms weights fp rows) : Walk Val) =
      forIn rows.zipIdx (Val.constant 0) (fun x a => do
        let v ← liftM (tableTermCells fp busForms[x.2]! weights[x.2]! x.1.2 a)
        pure (.yield v)) := by
  have indexed : (tables.zip rows).zipIdx.map (fun x => (x.1.2, x.2)) = rows.zipIdx := by
    apply List.ext_getElem (by simp [Nat.min_eq_right len])
    intro i _ _
    simp
  unfold tableTerminalCells
  rw [← lift_foldlM, ← indexed, List.foldlM_map]

theorem tableSumcheckU_grouped (counts : Counts) (busForms : FormGrid) (fp equalityPoint : List Val)
    (target : Val) :
    Universal.tableSumcheck tables counts busForms fp equalityPoint target =
      groupedTableU counts busForms fp equalityPoint target := by
  unfold Universal.tableSumcheck groupedTableU tableTailU tableSelectors activeCell tableWeightCellsU weightRowU
    readRowsU
  simp only [liftM_bind, liftM_pure, bind_assoc, pure_bind, lift_forIn, bind_pure]
  refine bind_congr fun below => bind_congr fun active => bind_congr fun sums => bind_congr fun weights => ?_
  refine mapM_bind_congr _ _ fun rows len => ?_
  rw [tableTerminalCells_forIn busForms weights fp rows (by simp at len; omega)]
  simp only [tableTermCells, liftM_bind, bind_assoc]

/-- The stock rows of the circuit's rows at the heights `hs`, with each point cut at its table's height. -/
def rowsAt (w : Word → UInt64) (hs : List Nat) (rs : List TableEvaluations) : StockRows :=
  List.zipWith (fun r h => ((r.1.map (eval w)).take h, r.2.map (eval w))) rs hs

/-- Each point of `rs` has the largest height of its table and reads as zero past the height of the class. -/
def PaddedRows (w : Word → UInt64) (os : List OneHot) (hs : List Nat) (rs : List TableEvaluations) : Prop :=
  List.Forall₂ (fun r (oh : OneHot × Nat) => r.1.length = oh.1.high ∧
    (r.1.drop oh.2).map (eval w) = List.replicate (oh.1.high - oh.2) 0) rs (os.zip hs)

/-- A first step with no stock read. -/
private theorem checked_first {α β δ : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} {f : Walk α}
    {g : α → Walk β} {q : VerifierProgram δ} {out : β → δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {pre : Prop} {mid : α → Prop} {post : β → Prop} (hf : CheckedAtU w s t f (Pure.pure ()) (fun _ => ()) B pre mid)
    (hg : ∀ a u b, Allocated b → s.values.size ≤ b.values.size → Ready u b → B a b →
      CheckedAtU w b u (g a) q out C (pre ∧ mid a) post) :
    CheckedAtU w s t (f >>= g) q out C pre post :=
  hf.bind (k := fun _ => q) hg

/-- A checked walk whose condition fails holds for any stock program. -/
private theorem checked_vacuous {α β γ : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} {f : Walk α}
    {p : VerifierProgram β} {q : VerifierProgram γ} {v : α → β} {v' : α → γ} {B : α → Builder → Prop}
    {pre pre' : Prop} {post post' : α → Prop} (h : CheckedAtU w s t f p v B pre post) (no : ¬pre') :
    CheckedAtU w s t f q v' B pre' post' := by
  constructor
  intro a u b run
  obtain ⟨hb, sb, hu, ha, law⟩ := h.check run
  exact ⟨hb, sb, hu, ha, fun sat => ⟨(law sat).1, fun ok => absurd ok no⟩⟩

/-- A Build step read at one assignment, its result with a property under the condition. -/
private theorem checked_lift {α β : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} {f : Build α}
    {B : α → Builder → Prop} {pre : Prop} {post : α → Prop} {v : α → β} {b : β} (ht : Ready t s)
    (hf : PartialReplay s f B) (raw : RawAction w f) (read : pre → Reads w f (fun a => post a ∧ v a = b)) :
    CheckedAtU w s t (liftM f) (Pure.pure b) v B pre post :=
  (CheckedAt.lift ht hf raw read).toU (KeepsUnits.lift f)

/-- The stock table sumcheck after its sumcheck, at the challenges `cs` and the claim. -/
def stockTableTail (hs : List Nat) (gs : StockGrid) (fp bp cs : List E) (claim : E) : VerifierProgram StockRows :=
  do
  let pt := cs.reverse
  let rows ← stockTableRows pt (tables.zip hs)
  let final := stockTerminal fp (tables.zip (hs.zip (gs.zip (LeanVM.Protocol.Verifier.tableWeights hs bp pt)))) rows
                0
  VerifierProgram.require (final = claim)
  pure rows

theorem stock_table_tail (hs : List Nat) (gs : StockGrid) (fp bp : List E) (target : E)
    (hh : hs.length = tables.length) (hg : gs.length = tables.length) :
    LeanVM.Protocol.Verifier.tableSumcheck hs gs fp bp target =
      LeanVM.Protocol.Verifier.sumcheck target 4 (List.replicate (hs.foldl max 0) none) >>=
        fun r => stockTableTail hs gs fp bp r.1 r.2 := by
  rw [stock_table_rows _ _ _ _ _ hh hg]
  congr 1

/-- The terminal of the stock table sumcheck reads only the evaluations of each row. -/
theorem stockTerminal_values (fp : List E) (ts : List TableTerm) (rows rows' : StockRows) (acc : E)
    (same : rows.map Prod.snd = rows'.map Prod.snd) :
    stockTerminal fp ts rows acc = stockTerminal fp ts rows' acc := by
  induction ts generalizing rows rows' acc with
  | nil => cases rows <;> cases rows' <;> rfl
  | cons d ts ih =>
    rcases d with ⟨t, k, forms, weight⟩
    cases rows with
    | nil => cases rows' with
      | nil => rfl
      | cons _ _ => simp at same
    | cons r rows =>
      cases rows' with
      | nil => simp at same
      | cons r' rows' =>
        simp only [List.map_cons, List.cons.injEq] at same
        simp only [stockTerminal, same.1]
        exact ih rows rows' _ same.2

/-- With the inactive rounds first, the stock program runs the other rounds and gives the challenge zero at each
inactive round. -/
theorem switchedStock_off (claim : E) (count a : Nat) (rounds : List (Bool × Option E)) (σ : VerifierProgramState) :
    stockRun (switchedStock claim count (List.replicate a (false, none) ++ rounds)) σ =
      (stockRun (switchedStock claim count rounds) σ).map fun r => ((List.replicate a 0 ++ r.1.1, r.1.2), r.2) := by
  induction a with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    cases stockRun (switchedStock claim count rounds) σ <;> rfl
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [switchedStock, Bool.false_eq_true, ↓reduceIte]
    change stockRun (switchedStock claim count (List.replicate a (false, none) ++ rounds) >>=
      fun y => Pure.pure (0 :: y.1, y.2)) σ = _
    rw [stockRun_bind, ih]
    cases stockRun (switchedStock claim count rounds) σ <;> rfl

/-- The switched sumcheck in plain mode over selectors that read as `a` zeros then `k` ones runs the stock sumcheck of
`k` rounds, and its challenges at the inactive rounds read as zero. -/
theorem suffixSumcheck_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {w : Word → UInt64}
    (base : BaseWords w) (claim : Val) (hc : ValBound claim s) (count : Nat) (sels : List Val) (hsel : ListBound sels s)
    (a k : Nat) :
    CheckedAtU w s t (switchedSumcheck claim count (sels.map (·, none)))
      (LeanVM.Protocol.Verifier.sumcheck (eval w claim) count (List.replicate k none))
      (fun r => ((r.1.map (eval w)).drop a, eval w r.2))
      (fun r b => ListBound r.1 b ∧ ValBound r.2 b ∧ r.1.length = sels.length)
      (sels.map (eval w) = List.replicate a 0 ++ List.replicate k 1)
      (fun r => (r.1.map (eval w)).take a = List.replicate a 0) := by
  have bounds : ∀ r ∈ sels.map fun x => (x, (none : Option Val)), ValBound r.1 s ∧ ∀ x ∈ r.2, ValBound x s := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact ⟨hsel x hx, by simp⟩
  have h := switchedSumcheck_at hs ht base claim hc count _ bounds
  constructor
  intro r u b run
  obtain ⟨hb, sb, hu, hr, law⟩ := h.check run
  refine ⟨hb, sb, hu, ⟨hr.1, hr.2, by simpa using switchedSumcheck_length claim count _ run⟩,
    fun sat => ⟨(law sat).1, fun ok => ?_⟩⟩
  have bools : ∀ x ∈ sels.map fun x => (x, (none : Option Val)), eval w x.1 = 0 ∨ eval w x.1 = 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have mem : eval w y ∈ List.replicate a 0 ++ List.replicate k 1 := ok ▸ List.mem_map_of_mem hy
    rcases List.mem_append.mp mem with m | m
    · exact .inl (List.eq_of_mem_replicate m)
    · exact .inr (List.eq_of_mem_replicate m)
  obtain ⟨_, cells, units, scalars, front, us, inside, stock⟩ := (law sat).2 bools
  have rounds : stockRounds w (sels.map fun x => (x, (none : Option Val))) =
      List.replicate a (false, none) ++ (List.replicate k (none : Option E)).map (true, ·) := by
    have e : stockRounds w (sels.map fun x => (x, (none : Option Val))) =
        (sels.map (eval w)).map fun e => (decide (e = 1), (none : Option E)) := by
      simp [stockRounds, List.map_map, Function.comp_def]
    rw [e, ok]
    simp [List.map_replicate, zero_ne_one]
  have back (rest : Bytes) (roots : Roots) (log : Read) :
      stockRun (LeanVM.Protocol.Verifier.sumcheck (eval w claim) count (List.replicate k none))
        (stockState w t (frontBytes w (activeWords w units t.front.size cells) ++ rest) roots log) =
        some (((r.1.map (eval w)).drop a, eval w r.2),
          stockState w u rest roots {log with scalars := log.scalars ++ scalars}) ∧
      (r.1.map (eval w)).take a = List.replicate a 0 := by
    have run := stock rest roots log
    rw [rounds, switchedStock_off, switchedStock_ones] at run
    obtain ⟨⟨⟨xs, y⟩, σ⟩, hx, e⟩ := Option.map_eq_some_iff.mp run
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨e₁, rfl⟩, rfl⟩ := e
    rw [← e₁, List.drop_left' (by simp), List.take_left' (by simp)]
    exact ⟨hx, rfl⟩
  exact ⟨(back [] [] {}).2, cells, units, scalars, front, us, inside, fun rest roots log => (back rest roots log).1⟩

/-- The masked point of a one-hot that reads as the height `h`, at a point that reads as the class point `pt` continued
by zeros, reads as the first `h` coordinates of `pt` continued by zeros up to the top height. -/
private theorem masked_class (w : Word → UInt64) (point : List Val) (pt : List E) (n : Nat)
    (vals : point.map (eval w) = pt ++ List.replicate n 0) (m mp : List Val) (o : OneHot) (h : Nat)
    (height : OneHotAt w o h) (fit : h ≤ pt.length) (long : o.high ≤ point.length)
    (hm : m.map (eval w) = maskValues o.high h)
    (hmp : mp.map (eval w) = List.zipWith (· * ·) (point.map (eval w)) (m.map (eval w))) :
    mp.map (eval w) = pt.take h ++ List.replicate (o.high - h) 0 := by
  rw [hmp, hm, masked_values _ _ _ height.high (by simpa using long), vals, List.take_append_of_le_length fit]

/-- At masks of one-hots that read as the heights of the class, and at a point that reads as the class point `pt`
continued by zeros, the rows read as the stock rows of the class, each point continued by zeros. -/
theorem readRowsU_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (w : Word → UInt64)
    (base : BaseWords w) (point : List Val) (pt : List E) (n : Nat) (hp : ListBound point s)
    (tabs : List Table) (below : List (List Val))
    (os : List OneHot) (heights : List Nat) (lb : below.length = tabs.length) (lo : os.length = tabs.length)
    (lh : heights.length = tabs.length) (hb : ∀ m ∈ below, ListBound m s) (ho : ∀ o ∈ os, o.high ≤ point.length) :
    CheckedAtU w s t (readRowsU point (tabs.zip below)) (stockTableRows pt (tabs.zip heights)) (rowsAt w heights)
      (fun rs b => RowsBound rs b ∧ rs.length = tabs.length)
      (List.Forall₂ (OneHotAt w) os heights ∧ (∀ h ∈ heights, h ≤ pt.length) ∧
        below.map (List.map (eval w)) = List.zipWith (fun o k => maskValues o.high k) os heights ∧
        point.map (eval w) = pt ++ List.replicate n 0)
      (PaddedRows w os heights) := by
  induction tabs generalizing s t below os heights with
  | nil =>
    obtain rfl : below = [] := List.eq_nil_of_length_eq_zero lb
    obtain rfl : os = [] := List.eq_nil_of_length_eq_zero lo
    obtain rfl : heights = [] := List.eq_nil_of_length_eq_zero lh
    exact CheckedAtU.pure hs ht ⟨(fun _ h => nomatch h), rfl⟩ fun _ => ⟨.nil, rfl⟩
  | cons tab tabs ih =>
    obtain ⟨m, below, rfl⟩ := List.exists_cons_of_length_eq_add_one lb
    obtain ⟨o, os, rfl⟩ := List.exists_cons_of_length_eq_add_one lo
    obtain ⟨h, heights, rfl⟩ := List.exists_cons_of_length_eq_add_one lh
    simp only [readRowsU, List.zip_cons_cons, List.mapM_cons, bind_assoc, pure_bind, stockTableRows] at ih ⊢
    have hm : ListBound m s := hb m List.mem_cons_self
    refine checked_first (mid := fun mp => mp.map (eval w) = pt.take h ++ List.replicate (o.high - h) 0)
      (checked_lift ht (masked_replay hs point m hp hm).partial (masked_reads w base point m).raw
        fun ⟨hh, fits, masks, vals⟩ =>
        (masked_reads w base point m).imp fun mp e => ⟨?_, rfl⟩) fun mp u b hb' sb hu ⟨_, hmp⟩ => ?_
    · simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq] at masks
      exact masked_class w point pt n vals m mp o h (List.forall₂_cons.mp hh).1 (fits h List.mem_cons_self)
        (ho o List.mem_cons_self) masks.1 e
    refine CheckedAtU.bind ((CheckedWalk.ofStage (nextScalars_stage hb' hu tab.width)
      (fun w h => nextScalars_stock w h tab.width)).atU (KeepsUnits.nextScalars _) w base _)
      fun vs v d hd bd hv hvs => ?_
    have sd := sb.trans bd
    refine CheckedAtU.bind ((ih hd hv (listBound_grow hp sd) below os heights (by simpa using lb) (by simpa using lo)
      (by simpa using lh) (fun m' hm' => listBound_grow (hb m' (List.mem_cons_of_mem _ hm')) sd)
      fun o' ho' => ho o' (List.mem_cons_of_mem _ ho')).weaken fun ⟨⟨⟨hh, fits, masks, vals⟩, _⟩, _⟩ =>
        ⟨(List.forall₂_cons.mp hh).2, fun h' hh' => fits h' (List.mem_cons_of_mem _ hh'),
          (List.cons.inj (by simpa only [List.map_cons, List.zipWith_cons_cons] using masks)).2, vals⟩)
      fun rs y e he de hy ⟨hr, lr⟩ => ?_
    refine CheckedAtU.pure he hy ⟨fun r hit => ?_, by simp [lr]⟩ fun ⟨⟨⟨⟨hh, fits, _⟩, hmp'⟩, _⟩, padded⟩ => ?_
    · rcases List.mem_cons.mp hit with rfl | hit
      · exact ⟨listBound_grow hmp (bd.trans de), listBound_grow hvs de⟩
      · exact hr r hit
    · have fit : h ≤ pt.length := fits h List.mem_cons_self
      have high : h ≤ o.high := (List.forall₂_cons.mp hh).1.high
      have take : (mp.map (eval w)).take h = pt.take h := by
        rw [hmp', List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]
      refine ⟨.cons ⟨?_, ?_⟩ padded, by simp only [rowsAt, List.zipWith_cons_cons, take]⟩
      · simpa [fit, high] using congrArg List.length hmp'
      · rw [List.map_drop, hmp', List.drop_append_of_le_length (by simp; omega)]
        simp

theorem foldl_max_le {hs : List Nat} {n : Nat} (h : ∀ x ∈ hs, x ≤ n) : hs.foldl max 0 ≤ n := by
  by_contra lt
  obtain ⟨x, hx, gt⟩ := ((lt_foldl_max hs n 0).mp (Nat.lt_of_not_le lt)).resolve_left (Nat.not_lt_zero n)
  exact absurd (h x hx) (Nat.not_le_of_lt gt)

theorem le_foldl_max {hs : List Nat} {x : Nat} (hx : x ∈ hs) : x ≤ hs.foldl max 0 :=
  Nat.le_of_not_lt fun lt => Nat.lt_irrefl _ ((lt_foldl_max hs _ 0).mpr (.inr ⟨x, hx, lt⟩))

theorem rowsAt_values (w : Word → UInt64) (hs : List Nat) (rs : List TableEvaluations)
    (len : rs.length = hs.length) : (rowsAt w hs rs).map Prod.snd = (rs.map (rowValues w)).map Prod.snd := by
  induction rs generalizing hs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨h, hs, rfl⟩ := List.exists_cons_of_length_eq_add_one len.symm
    simp only [rowsAt, List.zipWith_cons_cons, List.map_cons, rowValues] at ih ⊢
    rw [ih hs (by simpa using len)]

/-- After the switched sumcheck, at selectors that read as `[k < H]` and challenges that read as zero at the inactive
rounds, the weights, the rows and the terminal check read as the stock table sumcheck of the class after its
sumcheck. -/
theorem tableTailU_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (w : Word → UInt64)
    (base : BaseWords w) (os : List OneHot) (below : List (List Val)) (busForms : FormGrid)
    (fp equalityPoint active challenges : List Val) (claim : Val) (heights : List Nat) (gs : StockGrid)
    (matchGrid : GridMatches w busForms gs) (lo : os.length = tables.length) (nh : heights.length = tables.length)
    (ng : gs.length = tables.length) (lb : below.length = tables.length) (len : challenges.length = active.length)
    (tops : ∀ o ∈ os, o.high ≤ active.length) (hb : ∀ m ∈ below, ListBound m s) (gridBound : GridBound busForms s)
    (he : ListBound equalityPoint s) (hf : ListBound fp s) (ha : ListBound active s)
    (hch : ListBound challenges s) (hclaim : ValBound claim s) :
    CheckedAtU w s t (tableTailU below busForms fp equalityPoint active challenges claim)
      (stockTableTail heights gs (fp.map (eval w)) (equalityPoint.map (eval w))
        ((challenges.map (eval w)).drop (active.length - heights.foldl max 0)) (eval w claim))
      (rowsAt w heights) RowsBound
      (List.Forall₂ (OneHotAt w) os heights ∧
        below.map (List.map (eval w)) = List.zipWith (fun o k => maskValues o.high k) os heights ∧
        active.map (eval w) = maskValues active.length (heights.foldl max 0) ∧
        (challenges.map (eval w)).take (active.length - heights.foldl max 0) =
          List.replicate (active.length - heights.foldl max 0) 0)
      (PaddedRows w os heights) := by
  let H := heights.foldl max 0
  let a := active.length - H
  let pt := ((challenges.map (eval w)).drop a).reverse
  have facts (ok : List.Forall₂ (OneHotAt w) os heights ∧
      below.map (List.map (eval w)) = List.zipWith (fun o k => maskValues o.high k) os heights ∧
      active.map (eval w) = maskValues active.length H ∧ (challenges.map (eval w)).take a = List.replicate a 0) :
      pt.length = H ∧ (∀ h ∈ heights, h ≤ pt.length) ∧
      challenges.reverse.map (eval w) = pt ++ List.replicate a 0 ∧
      active.map (eval w) = List.replicate pt.length 1 ++ List.replicate a 0 := by
    obtain ⟨hh, _, hact, zeros⟩ := ok
    have under : H ≤ active.length := foldl_max_le fun h hm => by
      obtain ⟨o, ho, oh⟩ : ∃ o ∈ os, OneHotAt w o h := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
        have li : i < os.length := hh.length_eq ▸ hi
        exact ⟨os[i], List.getElem_mem li, by simpa using (List.forall₂_iff_get.mp hh).2 i li hi⟩
      exact oh.high.trans (tops o ho)
    have lp : pt.length = H := by simp [pt, a, len]; omega
    refine ⟨lp, fun h hm => lp ▸ le_foldl_max hm, ?_, ?_⟩
    · rw [List.map_reverse, ← List.take_append_drop a (challenges.map (eval w)), List.reverse_append, zeros,
        List.reverse_replicate]
    · rw [hact, maskValues_split _ _ under, lp]
  have hrev : ListBound challenges.reverse s := fun v hv => hch v (List.mem_reverse.mp hv)
  unfold tableTailU stockTableTail
  refine CheckedAtU.letValue (fun ws => do
      let rows ← stockTableRows pt (tables.zip heights)
      let final := stockTerminal (fp.map (eval w)) (tables.zip (heights.zip (gs.zip ws))) rows
        0
      VerifierProgram.require (final = eval w claim)
      pure rows)
    (checked_lift (v := arrayValues w) ht (tableWeightCellsU_replay hs below tables.length equalityPoint
      challenges.reverse active hb he hrev ha).partial
      (tableWeightCellsU_raw w base below tables.length equalityPoint challenges.reverse active)
      fun ok => ?_) fun weights u b hb' sb hu ⟨hw, nw⟩ => ?_
  · have r := tableWeightCellsU_stock w base ok.1 ok.2.1 equalityPoint challenges.reverse active pt a (facts ok).2.1
      (facts ok).2.2.1 (facts ok).2.2.2
    rw [lo] at r
    exact r.imp fun _ e => ⟨trivial, e⟩
  refine CheckedAtU.bind ((readRowsU_at hb' hu w base challenges.reverse pt a (listBound_grow hrev sb) tables below
    os heights lb lo nh (fun m hm => listBound_grow (hb m hm) sb) fun o ho => by simpa [len] using tops o ho).weaken
      fun ok => ⟨ok.1, (facts ok).2.1, ok.2.1, (facts ok).2.2.1⟩) fun rows u' b' hb'' sb' hu' ⟨hr, nr⟩ => ?_
  have se := sb.trans sb'
  have cells := tableTerminal_stock w base busForms gs weights heights fp rows matchGrid (nr.trans rfl) nh ng nw
  refine CheckedAtU.letValue (fun term => do
      VerifierProgram.require (term = eval w claim)
      pure (rowsAt w heights rows))
    (checked_lift (v := eval w) hu' (tableTerminal_partial hb'' busForms weights fp rows
      (fun row hm f mem p hit => valBound_grow (gridBound row hm f mem p hit) se) (listBound_grow hw sb')
      (listBound_grow hf se) fun r h => (hr r h).2) cells.raw
      fun _ => cells.imp fun _ e => ⟨trivial, e.trans (stockTerminal_values _ _ _ _ _ (rowsAt_values w heights rows
        (nr.trans nh.symm)).symm)⟩) fun term z g hg bg hz hterm => ?_
  refine CheckedAtU.bind ((assertEq_stock hg hz term claim hterm (valBound_grow hclaim (se.trans bg))).atU
    (KeepsUnits.lift _) w base _) fun _ v d hd gd hv _ => ?_
  exact CheckedAtU.pure hd hv (fun r hit => ⟨listBound_grow (hr r hit).1 (bg.trans gd),
    listBound_grow (hr r hit).2 (bg.trans gd)⟩) fun ⟨⟨_, padded⟩, _⟩ => ⟨padded, rfl⟩

private theorem tableSumcheckU_sized {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (w : Word → UInt64) (base : BaseWords w) (counts : Counts) (busForms : FormGrid) (fp equalityPoint : List Val)
    (target : Val) (heights : List Nat) (gs : StockGrid) (matchGrid : GridMatches w busForms gs)
    (count : counts.heights.length = tables.length) (nh : heights.length = tables.length)
    (forms : busForms.size = tables.length) (entries : ∀ o ∈ counts.heights, ∀ x ∈ o.entries, ValBound x s)
    (gridBound : GridBound busForms s) (he : ListBound equalityPoint s) (hf : ListBound fp s)
    (hv : ValBound target s) :
    CheckedAtU w s t (Universal.tableSumcheck tables counts busForms fp equalityPoint target)
      (LeanVM.Protocol.Verifier.tableSumcheck heights gs (fp.map (eval w)) (equalityPoint.map (eval
                                                                                                                  w))
        (eval w target))
      (rowsAt w heights) RowsBound (List.Forall₂ (OneHotAt w) counts.heights heights)
      (PaddedRows w counts.heights heights) := by
  have ng : gs.length = tables.length := by
    simpa only [← matchGrid.length_eq, Array.length_toList] using forms
  rw [tableSumcheckU_grouped, stock_table_tail _ _ _ _ _ nh ng]
  unfold groupedTableU
  let N := (counts.heights.map OneHot.high).foldl max 0
  let H := heights.foldl max 0
  refine checked_first (mid := fun r : List (List Val) × List Val =>
      r.1.map (List.map (eval w)) = List.zipWith (fun o k => maskValues o.high k) counts.heights heights ∧
      r.2.map (eval w) = maskValues N H)
    (checked_lift (v := fun _ => ()) ht (tableSelectors_replay hs counts.heights entries tables.length N).partial
      (tableSelectors_raw w base counts.heights tables.length N) fun ok => ?_)
    fun r u b hb sb hu ⟨lb, hbm, la, ha⟩ => ?_
  · have sel := tableSelectors_reads w base ok N
    rw [count] at sel
    exact sel.imp fun _ e => ⟨e, rfl⟩
  obtain ⟨below, active⟩ := r
  have tops (o : OneHot) (ho : o ∈ counts.heights) : o.high ≤ N := le_foldl_max (List.mem_map_of_mem ho)
  have hrev : ListBound active.reverse b := fun v hv => ha v (List.mem_reverse.mp hv)
  refine CheckedAtU.bind
    ((suffixSumcheck_at hb hu base target (valBound_grow hv sb) 4 active.reverse hrev (N - H) H).weaken
    fun ⟨ok, _, act⟩ => ?_) fun r u' b' hb' sb' hu' ⟨hr₁, hr₂, lr⟩ => ?_
  · have under : H ≤ N := foldl_max_le fun h hm => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
      have li : i < counts.heights.length := ok.length_eq ▸ hi
      exact (by simpa using (List.forall₂_iff_get.mp ok).2 i li hi : OneHotAt w _ _).high.trans
        (tops _ (List.getElem_mem li))
    rw [List.map_reverse, act, maskValues_split _ _ under, List.reverse_append, List.reverse_replicate,
      List.reverse_replicate]
  obtain ⟨challenges, claim⟩ := r
  have sd := sb.trans sb'
  have tail := tableTailU_at hb' hu' w base counts.heights below busForms fp equalityPoint active challenges claim
    heights gs matchGrid count nh ng (lb.trans count) (by simpa using lr) (fun o ho => la ▸ tops o ho)
    (fun m hm => listBound_grow (hbm m hm) sb')
    (fun row hm f mem p hit => valBound_grow (gridBound row hm f mem p hit) sd)
    (listBound_grow he sd) (listBound_grow hf sd) (listBound_grow ha sb') hr₁ hr₂
  rw [la] at tail
  exact tail.weaken fun ⟨⟨ok, masks, act⟩, zeros⟩ => ⟨ok, masks, act, zeros⟩

/-- A satisfying assignment whose one-hots read as the heights of a class reads the table sumcheck of a range as the
stock table sumcheck of the class. Each table's point is the stock point continued by zeros up to the largest height
of the table. -/
theorem tableSumcheckU_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (w : Word → UInt64)
    (base : BaseWords w) (counts : Counts) (busForms : FormGrid) (fp equalityPoint : List Val) (target : Val)
    (heights : List Nat) (gs : StockGrid) (matchGrid : GridMatches w busForms gs)
    (count : counts.heights.length = tables.length) (forms : busForms.size = tables.length)
    (entries : ∀ o ∈ counts.heights, ∀ x ∈ o.entries, ValBound x s) (gridBound : GridBound busForms s)
    (he : ListBound equalityPoint s) (hf : ListBound fp s) (hv : ValBound target s) :
    CheckedAtU w s t (Universal.tableSumcheck tables counts busForms fp equalityPoint target)
      (LeanVM.Protocol.Verifier.tableSumcheck heights gs (fp.map (eval w)) (equalityPoint.map (eval
                                                                                                                  w))
        (eval w target))
      (rowsAt w heights) RowsBound (List.Forall₂ (OneHotAt w) counts.heights heights)
      (PaddedRows w counts.heights heights) := by
  by_cases nh : heights.length = tables.length
  · exact tableSumcheckU_sized hs ht w base counts busForms fp equalityPoint target heights gs matchGrid count nh
      forms entries gridBound he hf hv
  · exact checked_vacuous (tableSumcheckU_sized hs ht w base counts busForms fp equalityPoint target
      (List.replicate tables.length 0) gs matchGrid count (by simp) forms entries gridBound he hf hv)
      fun ok => nh (ok.length_eq.symm.trans count)

end VerifierCircuit.Proof
