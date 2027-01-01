module

public import VerifierCircuit.Proof.BusTableUWalk
public import VerifierCircuit.Proof.BusRecordTerminal
public import VerifierCircuit.Proof.WalkForwardAssert
public import VerifierCircuit.Proof.WalkSwitchSumcheckForward

/-! # The table sumcheck at heights that are data, from an accepting stock run

From a sponge with no pending value, the table sumcheck of a range replays the stock table sumcheck of the class whose
heights the one-hots name (`tableSumcheckU_forward`). The inactive rounds come first and read the challenge zero, so
the switched sumcheck replays the stock sumcheck of the class. The weights, the rows and the terminal check then replay
the rest of the stock table sumcheck (`tableTailU_forward`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (Table tables)
open LeanPCS.Spec.VerifierCircuit.Universal (Counts switchedSumcheck Bus.masked)

/-- At masks of one-hots that read as the heights of the class, and at a point that reads as the class point `pt`
continued by zeros, the rows replay the stock rows of the class, each point continued by zeros. -/
theorem readRowsU_forward {s : Builder} (t : Transcript) (point : List Val) (pt : List E) (n : Nat)
    (hp : ListBound point s) (tabs : List Table) (below : List (List Val)) (os : List OneHot) (heights : List Nat)
    (lb : below.length = tabs.length) (lo : os.length = tabs.length) (lh : heights.length = tabs.length)
    (hb : ∀ m ∈ below, ListBound m s) (ho : ∀ o ∈ os, o.high ≤ point.length) (fits : ∀ h ∈ heights, h ≤ pt.length)
    (facts : ∀ w, Agrees w s → List.Forall₂ (OneHotAt w) os heights ∧
      below.map (List.map (eval w)) = List.zipWith (fun o k => maskValues o.high k) os heights ∧
      point.map (eval w) = pt ++ List.replicate n 0) :
    Forward s t (readRowsU point (tabs.zip below)) (stockTableRows pt (tabs.zip heights))
      (fun rs b => RowsBound rs b ∧ rs.length = tabs.length)
      (fun w rs z => rowsAt w heights rs = z ∧ PaddedRows w os heights rs) := by
  induction tabs generalizing s t below os heights with
  | nil =>
    obtain rfl : below = [] := List.eq_nil_of_length_eq_zero lb
    obtain rfl : os = [] := List.eq_nil_of_length_eq_zero lo
    obtain rfl : heights = [] := List.eq_nil_of_length_eq_zero lh
    exact Forward.pure [] [] ⟨(fun _ h => nomatch h), rfl⟩ fun _ _ => ⟨rfl, .nil⟩
  | cons tab tabs ih =>
    obtain ⟨m, below, rfl⟩ := List.exists_cons_of_length_eq_add_one lb
    obtain ⟨o, os, rfl⟩ := List.exists_cons_of_length_eq_add_one lo
    obtain ⟨h, heights, rfl⟩ := List.exists_cons_of_length_eq_add_one lh
    simp only [readRowsU, List.zip_cons_cons, List.mapM_cons, bind_assoc, pure_bind, stockTableRows] at ih ⊢
    have fit : h ≤ pt.length := fits h List.mem_cons_self
    have masked : Forward s t (liftM (Bus.masked point m)) (Pure.pure (pt.take h ++ List.replicate (o.high - h) 0))
        (fun ys b => ys.length = min point.length m.length ∧ ListBound ys b) (fun w ys z => ys.map (eval w) = z) :=
      Forward.lift _ _ (fun hs => masked_replay hs point m hp (hb m List.mem_cons_self)) fun w base hw =>
        (masked_reads w base point m).imp fun mp e => by
          obtain ⟨hh, masks, vals⟩ := facts w hw
          simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq] at masks
          have long : o.high ≤ (pt ++ List.replicate n 0).length := by
            rw [← vals, List.length_map]
            exact ho o List.mem_cons_self
          rw [e, masks.1, vals, masked_values _ _ _ (List.forall₂_cons.mp hh).1.high long,
            List.take_append_of_le_length fit]
    refine masked.recordValue fun mp v d sd ⟨_, hmp⟩ vmp => ?_
    refine (nextScalars_forward d v tab.width).bind fun vs u b ys db hvs vvs => ?_
    have sb := sd.trans db
    refine (ih u (listBound_grow hp sb.size) below os heights (by simpa using lb) (by simpa using lo)
      (by simpa using lh) (fun m' hm' => listBound_grow (hb m' (List.mem_cons_of_mem _ hm')) sb.size)
      (fun o' ho' => ho o' (List.mem_cons_of_mem _ ho')) (fun h' hh' => fits h' (List.mem_cons_of_mem _ hh'))
      fun w hw => ?_).bind fun rs u' b' zs bb ⟨hr, lr⟩ vrs => ?_
    · obtain ⟨hh, masks, vals⟩ := facts w (sb.agrees w hw)
      exact ⟨(List.forall₂_cons.mp hh).2,
        (List.cons.inj (by simpa only [List.map_cons, List.zipWith_cons_cons] using masks)).2, vals⟩
    refine Forward.pure _ _ ⟨fun r hit => ?_, by simp [lr]⟩ fun w hw => ?_
    · rcases List.mem_cons.mp hit with rfl | hit
      · exact ⟨listBound_grow hmp (db.trans bb).size, listBound_grow hvs bb.size⟩
      · exact hr r hit
    · have high : h ≤ o.high := (List.forall₂_cons.mp (facts w ((sb.trans bb).agrees w hw)).1).1.high
      have value : mp.map (eval w) = pt.take h ++ List.replicate (o.high - h) 0 := vmp w ((db.trans bb).agrees w hw)
      obtain ⟨rows, padded⟩ := vrs w hw
      refine ⟨?_, .cons ⟨?_, ?_⟩ padded⟩
      · simp only [rowsAt, List.zipWith_cons_cons, vvs w (bb.agrees w hw), ← rows]
        rw [value, List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_self]
      · simpa [fit, high] using congrArg List.length value
      · rw [List.map_drop, value, List.drop_append_of_le_length (by rw [List.length_take]; omega)]
        simp

/-- After the switched sumcheck, at selectors that read as `[k < H]` and challenges that read as `a` zeros then the
stock challenges `cs`, the weights, the rows and the terminal check replay the stock table sumcheck after its
sumcheck. -/
theorem tableTailU_forward {s : Builder} (t : Transcript) (os : List OneHot) (below : List (List Val))
    (busForms : FormGrid) (cp fp equalityPoint active challenges : List Val) (claim : Val) (heights : List Nat)
    (gs : StockGrid) (cp' fp' bp' cs : List E) (y : E) (a : Nat)
    (matchGrid : ∀ w, Agrees w s → GridMatches w busForms gs) (lo : os.length = tables.length)
    (nh : heights.length = tables.length) (ng : gs.length = tables.length) (lb : below.length = tables.length)
    (widths : busForms.toList.map Array.size = List.replicate tables.length fp.length)
    (capacity : (tables.map Table.nConstraints).sum ≤ cp.length)
    (tops : ∀ o ∈ os, o.high ≤ challenges.length) (fits : ∀ h ∈ heights, h ≤ cs.length)
    (hb : ∀ m ∈ below, ListBound m s) (gridBound : GridBound busForms s) (he : ListBound equalityPoint s)
    (hc : ListBound cp s) (hf : ListBound fp s) (ha : ListBound active s) (hch : ListBound challenges s)
    (hclaim : ValBound claim s)
    (vc : NamedValue s (fun w => List.map (eval w)) cp cp') (vf : NamedValue s (fun w => List.map (eval w)) fp fp')
    (vp : NamedValue s (fun w => List.map (eval w)) equalityPoint bp')
    (facts : ∀ w, Agrees w s → List.Forall₂ (OneHotAt w) os heights ∧
      below.map (List.map (eval w)) = List.zipWith (fun o k => maskValues o.high k) os heights ∧
      active.map (eval w) = List.replicate cs.length 1 ++ List.replicate a 0 ∧
      challenges.map (eval w) = List.replicate a 0 ++ cs ∧ eval w claim = y) :
    Forward s t (tableTailU below busForms cp fp equalityPoint active challenges claim)
      (stockTableTail heights gs cp' fp' bp' cs y) RowsBound
      (fun w rs z => rowsAt w heights rs = z ∧ PaddedRows w os heights rs) := by
  have hrev : ListBound challenges.reverse s := fun v hv => hch v (List.mem_reverse.mp hv)
  have point (w : Word → UInt64) (hw : Agrees w s) :
      challenges.reverse.map (eval w) = cs.reverse ++ List.replicate a 0 := by
    rw [List.map_reverse, (facts w hw).2.2.2.1, List.reverse_append, List.reverse_replicate]
  let ws := Spec.Verifier.tableWeights heights bp' cs.reverse
  have weights : Forward s t (liftM (tableWeightCellsU below tables.length equalityPoint challenges.reverse active))
      (Pure.pure ws) (SizedWeights tables.length) (fun w a z => arrayValues w a = z) := by
    refine Forward.lift _ _ (fun hs => tableWeightCellsU_replay hs below tables.length equalityPoint
      challenges.reverse active hb he hrev ha) fun w base hw => ?_
    obtain ⟨hh, masks, act, -, -⟩ := facts w hw
    have r := tableWeightCellsU_stock w base hh masks equalityPoint challenges.reverse active cs.reverse a
      (by simpa using fits) (point w hw) (by simpa using act)
    have ep : equalityPoint.map (eval w) = bp' := vp w hw
    rw [lo, ep] at r
    exact r
  unfold tableTailU stockTableTail
  refine weights.recordValue fun weight v d sd ⟨boundW, lenW⟩ valueW => ?_
  refine (readRowsU_forward v challenges.reverse cs.reverse a (listBound_grow hrev sd.size) tables below os heights
    lb lo nh (fun m hm => listBound_grow (hb m hm) sd.size) (by simpa using tops) (by simpa using fits)
    fun w hw => ⟨(facts w (sd.agrees w hw)).1, (facts w (sd.agrees w hw)).2.1, point w (sd.agrees w hw)⟩).bind
    fun rows tr e stockRows de ⟨hr, nr⟩ rowEq => ?_
  have se := sd.trans de
  let terminal := stockTerminal cp' fp' (tables.zip (heights.zip (gs.zip ws))) stockRows (0, 0)
  have cells : Forward e tr (liftM (tableTerminalCells busForms weight cp fp rows)) (Pure.pure terminal)
      (fun a b => ValBound a.2 b) (fun w a z => (a.1, eval w a.2) = z) := by
    refine Forward.lift _ _ (fun he => tableTerminal_replay he _ _ _ _ _ (gridBound.grow se.size)
      (listBound_grow boundW de.size) (listBound_grow hc se.size) (listBound_grow hf se.size) (fun r h => (hr r h).2)
      nr widths capacity) fun w base hw => ?_
    have r := tableTerminal_stock w base busForms gs weight heights cp fp rows (matchGrid w (se.agrees w hw)) nr nh ng
      lenW
    have ec : cp.map (eval w) = cp' := vc w (se.agrees w hw)
    have ef : fp.map (eval w) = fp' := vf w (se.agrees w hw)
    have ew : arrayValues w weight = ws := valueW w (de.agrees w hw)
    rw [ec, ef, ew,
      stockTerminal_values _ _ _ _ _ _ (rowsAt_values w heights rows (nr.trans nh.symm)).symm, (rowEq w hw).1] at r
    exact r
  refine cells.recordValue fun term z j ej bt valueT => ?_
  refine (assertEq_forward z bt (valBound_grow hclaim (se.trans ej).size) (fun w h => congrArg Prod.snd (valueT w h))
    fun w h => (facts w ((se.trans ej).agrees w h)).2.2.2.2).bind fun _ last f _ jf _ _ => ?_
  exact Forward.pure (B := RowsBound) rows stockRows (fun r hit => ⟨listBound_grow (hr r hit).1 (ej.size.trans jf.size),
    listBound_grow (hr r hit).2 (ej.size.trans jf.size)⟩) fun w h => rowEq w ((ej.trans jf).agrees w h)

/-- The walk after the switched sumcheck keeps the units and the reads flag. -/
private theorem tableTailU_keeps (below : List (List Val)) (busForms : FormGrid)
    (cp fp equalityPoint active challenges : List Val) (claim : Val) :
    KeepsUnits (tableTailU below busForms cp fp equalityPoint active challenges claim) := by
  unfold tableTailU readRowsU
  exact (KeepsUnits.lift _).bind fun _ => (KeepsUnits.mapM (fun _ => (KeepsUnits.lift _).bind fun _ =>
    (KeepsUnits.nextScalars _).bind fun _ => KeepsUnits.pure _) _).bind fun _ => (KeepsUnits.lift _).bind fun _ =>
    (KeepsUnits.lift _).bind fun _ => KeepsUnits.pure _

/-- With the inactive rounds first, the stock program runs the other rounds and gives the challenge zero at each
inactive round. -/
private theorem switchedStock_front {γ : Type} (claim : E) (count a : Nat) (rounds : List (Bool × Option E))
    (k : List E × E → VerifierProgram γ) :
    switchedStock claim count (List.replicate a (false, none) ++ rounds) >>= k =
      switchedStock claim count rounds >>= fun r => k (List.replicate a 0 ++ r.1, r.2) := by
  induction a generalizing k with
  | zero => rfl
  | succ a ih =>
    refine Eq.trans ?_ (ih fun r => k (0 :: r.1, r.2))
    rw [List.replicate_succ, List.cons_append]
    simp only [switchedStock, Bool.false_eq_true, ↓reduceIte]
    exact program_bind_assoc (switchedStock claim count (List.replicate a (false, none) ++ rounds))
      (fun r => Pure.pure (0 :: r.1, r.2)) k

/-- A replay against `p` is a replay against each program `q` whose runs are those of `p` before the map `g`. -/
private theorem forwardU_comap {α β γ : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {q : VerifierProgram γ} (g : γ → β) {B : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop}
    (h : ForwardU s t f p B R) (same : p >>= Pure.pure = q >>= fun y => Pure.pure (g y)) :
    ForwardU s t f q B (fun w a y => R w a (g y)) := by
  constructor
  intro σ σ' y sync run
  have stock : stockRun (p >>= Pure.pure) σ = some (g y, σ') := by
    rw [same, stockRun_bind, run]
    rfl
  rw [stockRun_bind] at stock
  obtain ⟨⟨z, σ₁⟩, left, right⟩ := Option.bind_eq_some_iff.mp stock
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj right)
  exact h.replay sync left

/-- A lifted recorder step first, its continuation from the same transcript. -/
private theorem liftFirst_forwardU {α β γ δ : Type} {s : Builder} {t : Transcript} {f : Build α} {g : α → Walk β}
    {z : γ} {p : VerifierProgram δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {value : (Word → UInt64) → α → γ} {R : (Word → UInt64) → β → δ → Prop}
    (hf : ForwardU s t (liftM f) (Pure.pure z) B (fun w a y => value w a = y))
    (hg : ∀ a b, ForwardPrefixU s t b t → B a b → NamedValue b value a z → ForwardU b t (g a) p C R) :
    ForwardU s t (liftM f >>= g) p C R := by
  constructor
  intro q q' y sync run
  obtain ⟨a, u, b, step, pre, mid, bound, names⟩ := hf.replay (q' := q) sync rfl
  obtain rfl : t = u := by
    obtain ⟨_, -, same⟩ := Option.bind_eq_some_iff.mp step
    cases same
    rfl
  obtain ⟨v, tr, d, rest, pref, out, bv, val⟩ := (hg a b pre bound names).replay mid run
  refine ⟨v, tr, d, ?_, pre.trans pref, out, bv, val⟩
  change ((((liftM f : Walk α).run t).run s).bind _) = _
  rw [step]
  exact rest

/-- From a sponge with no pending value, the table sumcheck of a range replays the stock table sumcheck of the class
whose heights the one-hots name. Each table's point is the stock point continued by zeros up to the largest height of
the table. -/
theorem tableSumcheckU_forward {s : Builder} (t : Transcript) (empty : t.sponge.pending = []) (counts : Counts)
    (busForms : FormGrid) (cp fp equalityPoint : List Val) (target : Val) (heights : List Nat) (gs : StockGrid)
    (cp' fp' bp' : List E) (target' : E)
    (classHeights : ∀ w, Agrees w s → List.Forall₂ (OneHotAt w) counts.heights heights)
    (matchGrid : ∀ w, Agrees w s → GridMatches w busForms gs) (count : counts.heights.length = tables.length)
    (widths : busForms.toList.map Array.size = List.replicate tables.length fp.length)
    (capacity : (tables.map Table.nConstraints).sum ≤ cp.length)
    (entries : ∀ o ∈ counts.heights, ∀ x ∈ o.entries, ValBound x s) (gridBound : GridBound busForms s)
    (he : ListBound equalityPoint s) (hc : ListBound cp s) (hf : ListBound fp s) (hv : ValBound target s)
    (vc : NamedValue s (fun w => List.map (eval w)) cp cp') (vf : NamedValue s (fun w => List.map (eval w)) fp fp')
    (vp : NamedValue s (fun w => List.map (eval w)) equalityPoint bp') (vt : NamedValue s eval target target') :
    ForwardU s t (Universal.tableSumcheck tables counts busForms cp fp equalityPoint target)
      (Spec.Verifier.tableSumcheck heights gs cp' fp' bp' target') RowsBound
      (fun w rs z => rowsAt w heights rs = z ∧ PaddedRows w counts.heights heights rs) := by
  have classes := classHeights (hints s) fun _ _ => rfl
  have nh : heights.length = tables.length := classes.length_eq.symm.trans count
  have forms : busForms.size = tables.length := by simpa using congrArg List.length widths
  have ng : gs.length = tables.length := by
    simpa only [← (matchGrid (hints s) fun _ _ => rfl).length_eq, Array.length_toList] using forms
  rw [tableSumcheckU_grouped, stock_table_tail _ _ _ _ _ _ nh ng]
  unfold groupedTableU
  let N := (counts.heights.map OneHot.high).foldl max 0
  let H := heights.foldl max 0
  have tops (o : OneHot) (ho : o ∈ counts.heights) : o.high ≤ N := le_foldl_max (List.mem_map_of_mem ho)
  have under : H ≤ N := foldl_max_le fun h hm => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    have li : i < counts.heights.length := classes.length_eq ▸ hi
    exact (by simpa using (List.forall₂_iff_get.mp classes).2 i li hi : OneHotAt _ _ _).high.trans
      (tops _ (List.getElem_mem li))
  have selectors : ForwardU s t (liftM (tableSelectors counts.heights tables.length N))
      (Pure.pure (List.zipWith (fun o k => maskValues o.high k) counts.heights heights, maskValues N H))
      (fun r b => r.1.length = counts.heights.length ∧ (∀ m ∈ r.1, ListBound m b) ∧ r.2.length = N ∧
        ListBound r.2 b)
      (fun w r z => (r.1.map (List.map (eval w)), r.2.map (eval w)) = z) := by
    refine ForwardU.lift _ _ (fun hs => tableSelectors_replay hs counts.heights entries tables.length N)
      fun w base hw => ?_
    have sel := tableSelectors_reads w base (classHeights w hw) N
    rw [count] at sel
    exact sel.imp fun _ ⟨e₁, e₂⟩ => Prod.ext e₁ e₂
  refine liftFirst_forwardU selectors fun ⟨below, active⟩ b sb ⟨lb, hbm, la, ha⟩ names => ?_
  have masks (w : Word → UInt64) (hw : Agrees w b) :
      below.map (List.map (eval w)) = List.zipWith (fun o k => maskValues o.high k) counts.heights heights ∧
        active.map (eval w) = List.replicate H 1 ++ List.replicate (N - H) 0 := by
    have e : (below.map (List.map (eval w)), active.map (eval w)) =
        (List.zipWith (fun o k => maskValues o.high k) counts.heights heights, maskValues N H) := names w hw
    rw [← maskValues_split _ _ under]
    exact Prod.mk.inj e
  let rounds := active.reverse.map fun x => (x, (none : Option Val))
  have reversed : active.reverse.map (eval (hints b)) = List.replicate (N - H) 0 ++ List.replicate H 1 := by
    rw [List.map_reverse, (masks (hints b) fun _ _ => rfl).2, List.reverse_append, List.reverse_replicate,
      List.reverse_replicate]
  have bounds : ∀ r ∈ rounds, ValBound r.1 b ∧ ∀ y ∈ r.2, ValBound y b := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact ⟨ha x (List.mem_reverse.mp hx), by simp⟩
  have bools : ∀ r ∈ rounds, eval (hints b) r.1 = 0 ∨ eval (hints b) r.1 = 1 := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have mem : eval (hints b) x ∈ List.replicate (N - H) 0 ++ List.replicate H 1 := reversed ▸ List.mem_map_of_mem hx
    rcases List.mem_append.mp mem with m | m
    · exact .inl (List.eq_of_mem_replicate m)
    · exact .inr (List.eq_of_mem_replicate m)
  have stock : stockRounds (hints b) rounds =
      List.replicate (N - H) (false, none) ++ (List.replicate H (none : Option E)).map (true, ·) := by
    have e : stockRounds (hints b) rounds =
        (active.reverse.map (eval (hints b))).map fun e => (decide (e = 1), (none : Option E)) := by
      simp [rounds, stockRounds, List.map_map, Function.comp_def]
    rw [e, reversed]
    simp [List.map_replicate, zero_ne_one]
  have sum := switchedSumcheck_forward t empty 4 (valBound_grow hv sb.size) (fun w hw => vt w (sb.agrees w hw)) rounds
    bounds bools
  rw [stock] at sum
  refine (forwardU_comap (fun r => (List.replicate (N - H) 0 ++ r.1, r.2)) sum
    (q := Spec.Verifier.sumcheck target' 4 (List.replicate H none))
    (by rw [switchedStock_front, switchedStock_ones])).bindRun
    fun ⟨challenges, claim⟩ u b' ⟨cs, y⟩ run pre ⟨hch, hclaim⟩ named => ?_
  have point (w : Word → UInt64) (hw : Agrees w b') :
      challenges.map (eval w) = List.replicate (N - H) 0 ++ cs ∧ eval w claim = y :=
    Prod.mk.inj (named w hw)
  have lr : challenges.length = N := by
    simpa [rounds, la] using switchedSumcheck_length target 4 rounds run
  have lcs : cs.length = H := by
    have e := congrArg List.length (point (hints b') fun _ _ => rfl).1
    simp only [List.length_map, List.length_append, List.length_replicate, lr] at e
    omega
  have back (w : Word → UInt64) (hw : Agrees w b') : Agrees w s := sb.agrees w (pre.agrees w hw)
  have sd : s.values.size ≤ b'.values.size := sb.size.trans pre.size
  refine (tableTailU_forward u counts.heights below busForms cp fp equalityPoint active challenges claim heights gs
    cp' fp' bp' cs y (N - H) (fun w hw => matchGrid w (back w hw)) count nh ng (lb.trans count) widths capacity
    (fun o ho => lr ▸ tops o ho) (fun h hm => lcs ▸ le_foldl_max hm) (fun m hm => listBound_grow (hbm m hm) pre.size)
    (gridBound.grow sd) (listBound_grow he sd) (listBound_grow hc sd) (listBound_grow hf sd)
    (listBound_grow ha pre.size) hch hclaim (fun w hw => vc w (back w hw)) (fun w hw => vf w (back w hw))
    (fun w hw => vp w (back w hw)) fun w hw => ?_).toU (tableTailU_keeps _ _ _ _ _ _ _ _)
  exact ⟨classHeights w (back w hw), (masks w (pre.agrees w hw)).1, lcs ▸ (masks w (pre.agrees w hw)).2,
    (point w hw).1, (point w hw).2⟩

end VerifierCircuit.Proof
