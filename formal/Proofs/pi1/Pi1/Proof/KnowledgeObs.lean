module

public import Pi1.Proof.KnowledgeObsCheck
public import Pi1.Proof.Bus
public import Pi1.Proof.Combine
public import Pi1.Proof.Pi1Tail
public import Pi1.Proof.KnowledgeObsRows

/-!
# π1's verifier is its chain program

On `E` in every lawful monad, π1's verifier is observationally equal to its chain program `prog` laid out by
`chainLayout` (**`verify_obsEq`**). The proof reads both programs round by round (`Outs.obsEq_bind`). The verifier's
loops are their reads and then folds of them, and the chain program's blocks of rounds are their reads and then the
transcript. After the last read the verifier requires its last target zero and the chain program requires the tail's
check, and the two agree on the transcript (`doneOf`). The stack weights need the combined form's reads to fit the
point (`readsFit_combine`).
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open LeanVM.Parameters Spec.Pi1 Pi1.Statement Pi1.Proof.FiatShamir Pi1.Flock
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Pi1 (ChannelM Channel)

section Steps

variable {m : Type → Type} [Monad m] [LawfulMonad m]

theorem extend_eq (v : E) (tail : List E) :
    (extend v tail : ChannelM m E) = pure (tail.foldl (fun a x ↦ a * (1 + x)) v) := by
  simp only [extend, one_eq, add_eq, mul_eq, pure_bind]
  exact foldlM_pure' (m := m) _ _ _

end Steps

/-- `Bus.combine` adds the bytecode's read at its point, and its form reads the pairs' reads and the new one. -/
theorem combine_terms (b : Bus E) (rb a : List E) (rho : E) (bc : Column) (point : List E)
    (h : ∀ p ∈ b.pairs.toList, ∀ jk ∈ p.1.terms ++ p.2.terms, jk.1 < b.reads.size) :
    ∃ form : Aff E, (Bus.combine b rb a rho bc point : ChannelM Id (Aff E × Bus E)) =
      pure (form, ⟨b.points.push (.eq point), b.reads.push ⟨bc, b.points.size⟩, b.pairs⟩) ∧
        ∀ jk ∈ form.terms, jk.1 ≤ b.reads.size := by
  simp only [Bus.combine, eqKernel_eq, zero_eq, mul_eq, square_eq, affAdd_eq, ite_pure, pure_bind, foldlM_pure',
    Aff.ofConstant, Array.size_push, Nat.add_sub_cancel]
  refine ⟨_, rfl, fun jk hjk ↦ ?_⟩
  rcases mem_insertOrdered hjk with rfl | hjk
  · exact le_rfl
  · refine (bounded_foldl _ _ _ (bounded_const 0) (fun f p hp hf ↦ ?_) jk hjk).le
    have hx : Bounded b.reads.size p.1.1 := fun e he ↦
      h p.1 (List.fst_mem_of_mem_zipIdx hp) e (List.mem_append_left _ he)
    have hy : Bounded b.reads.size p.1.2 := fun e he ↦
      h p.1 (List.fst_mem_of_mem_zipIdx hp) e (List.mem_append_right _ he)
    split_ifs <;> exact bounded_affAdd (bounded_affAdd hf hx _) hy _

/-- **The combined form's reads fit the point of the joint sumcheck** and lie in their stacks, if the columns are
aligned to their sizes and the bus's points have one coordinate for each variable of their columns. -/
theorem readsFit_combine {s : Setup} (hfits : SetupFits s) (hp : s.layout.packs.overflow → 3 ≤ s.layout.packs.log)
    (halign : ∀ c ∈ allColumns s.layout, 2 ^ c.vars ∣ c.offset)
    (hpoints : ∀ (ports : List E) (draws : Draws E) (b : Bus E),
      (bus s.layout ports draws : ChannelM Id (Bus E)) = pure b →
      ∀ r ∈ b.reads.toList, ∀ p, b.points.getD r.point .sum = .eq p → p.length = r.column.vars)
    {ports : List E} {draws : Draws E} {b : Bus E} (hb : (bus s.layout ports draws : ChannelM Id (Bus E)) = pure b)
    {rb a : List E} {rho : E} {point : List E} (hpoint : point.length = s.layout.bytecode.vars)
    {r : Aff E × Bus E} (hr : (Bus.combine b rb a rho s.layout.bytecode point : ChannelM Id (Aff E × Bus E)) = pure r)
    {q : List E} (hq : q.length = s.layout.rows + s.layout.slots) :
    ReadsFit r.2 r.1 q ∧ ∀ jk ∈ r.1.terms, Pi1.Proof.Fits s.layout r.2.reads[jk.1]!.column := by
  obtain ⟨b', hb', -, hterms, hshape⟩ := bus_shape (m := Id) s.layout ports draws
  obtain rfl : b' = b := Option.some.inj (congrArg runPure (hb'.symm.trans hb))
  obtain ⟨form, hc, hkeys⟩ := combine_terms b' rb a rho s.layout.bytecode point hterms
  obtain rfl := Option.some.inj (congrArg runPure (hr.symm.trans hc))
  have hbc : s.layout.bytecode ∈ allColumns s.layout := by
    simp only [allColumns, List.append_assoc, List.cons_append, List.mem_append, List.mem_cons, true_or, or_true]
  have hcase (jk : ℕ × E) (hjk : jk ∈ form.terms) :
      (jk.1 < b'.reads.size ∧ b'.reads[jk.1]! ∈ b'.reads.toList) ∨ jk.1 = b'.reads.size := by
    rcases Nat.lt_or_ge jk.1 b'.reads.size with hlt | hge
    · exact .inl ⟨hlt, by rw [getElem!_pos b'.reads jk.1 hlt]; exact Array.getElem_mem_toList hlt⟩
    · exact .inr (le_antisymm (hkeys jk hjk) hge)
  have hstk (c : Column) (hc : c ∈ allColumns s.layout ∨ c = default) :
      c.stack < 3 ∧ 2 ^ c.vars ∣ c.offset ∧ c.offset + 2 ^ c.vars ≤ 2 ^ q.length := by
    obtain ⟨h3, hle⟩ := fits_of_mem hfits hc
    have hv := (tailOf_valid s ports hfits hp (fun _ _ ↦ 0) []).vars c.stack h3
    refine ⟨h3, hc.elim (halign c) fun h ↦ by rw [h]; exact dvd_zero _,
      hle.trans (Nat.pow_le_pow_right (by norm_num) (hq ▸ hv))⟩
  refine ⟨fun jk hjk ↦ ?_, fun jk hjk ↦ ?_⟩ <;> simp only [Array.size_push, getElem!_push_read]
  · rcases hcase jk hjk with ⟨hlt, hmem⟩ | hj
    · obtain ⟨hpt, hcol⟩ := hshape _ hmem
      obtain ⟨h3, hal, hfit⟩ := hstk _ hcol
      simp only [hlt, ↓reduceIte]
      refine ⟨by omega, by omega, h3, hal, hfit, fun p hp ↦ hpoints _ _ _ hb' _ hmem p ?_⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hpt] at hp
      rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpt]
    · obtain ⟨h3, hal, hfit⟩ := hstk _ (.inl hbc)
      simp only [hj, lt_self_iff_false, ↓reduceIte]
      refine ⟨by omega, by omega, h3, hal, hfit, fun p hp ↦ ?_⟩
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some, Point.eq.injEq] at hp
      rw [← hp, hpoint]
  · rcases hcase jk hjk with ⟨hlt, hmem⟩ | hj
    · simp only [hlt, ↓reduceIte]
      exact fits_of_mem hfits (hshape _ hmem).2
    · simp only [hj, lt_self_iff_false, ↓reduceIte]
      exact fits_of_mem hfits (.inl hbc)

/-- **π1's verifier is its chain program**, observationally. -/
theorem verify_obsEq {m : Type → Type} [Monad m] [LawfulMonad m] {s : Setup} (hfits : SetupFits s)
    (hbus : ∀ (ports : List E) (draws : Draws E), ∃ b : Bus E,
      (bus s.layout ports draws : Spec.Transcript.ChannelM Id (Bus E)) = pure b ∧
        (bus s.layout ports draws : Spec.Transcript.ChannelM m (Bus E)) = pure b)
    (hcombine : ∀ (b : Bus E) (rb a : List E) (rho : E) (bytecode : Column) (point : List E), ∃ r : Aff E × Bus E,
      (Bus.combine b rb a rho bytecode point : Spec.Transcript.ChannelM Id (Aff E × Bus E)) = pure r ∧
        (Bus.combine b rb a rho bytecode point : Spec.Transcript.ChannelM m (Aff E × Bus E)) = pure r)
    (halign : ∀ c ∈ allColumns s.layout, 2 ^ c.vars ∣ c.offset)
    (hpoints : ∀ (ports : List E) (draws : Draws E) (b : Bus E),
      (bus s.layout ports draws : Spec.Transcript.ChannelM Id (Bus E)) = pure b →
      ∀ r ∈ b.reads.toList, ∀ p, b.points.getD r.point .sum = .eq p → p.length = r.column.vars)
    (hp : s.layout.packs.overflow → 3 ≤ s.layout.packs.log) (pw : List E) (hpw : pw.length = inputPorts) :
    ObsEq (m := m) (Spec.Pi1.verify s.layout pw) (runW (prog s pw) chainLayout) := by
  choose B hB using hbus
  choose C hC using hcombine
  have hBm : ∀ ports draws, (bus s.layout ports draws : ChannelM m (Bus E)) = pure (B ports draws) :=
    fun _ _ ↦ (hB _ _).2
  have hCm : ∀ b rb a rho bytecode point, (Bus.combine b rb a rho bytecode point : ChannelM m (Aff E × Bus E)) =
      pure (C b rb a rho bytecode point) := fun _ _ _ _ _ _ ↦ (hC _ _ _ _ _ _).2
  have hz : ∀ d msg, (prog s pw).zeros d msg = [] := fun _ _ ↦ rfl
  unfold Spec.Pi1.verify runW
  simp only [hBm, hCm, Generic.roundConstants_eq, zero_eq, pure_bind, add_eq, mul_eq, square_eq, Generic.psi_eq,
    Pi1.Sound.Code.polyEval_eq, show (prog s pw).rounds = roundsOf s.layout from rfl, roundsOf_eq,
    runRoundsW_cons, readRound_root, bind_assoc, hz, requireZeros_nil, List.length_nil]
  refine Outs.obsEq_bind (outs_true _) fun first _ ↦ ?_
  rw [nextScalars_snoc]
  refine Outs.obsEq_bind (outs_nextScalars _) fun bp hbp ↦ ?_
  refine Outs.obsEq_bind (outs_true _) fun bv _ ↦ ?_
  simp only [show chainLayout.draw 0 = .wide 5 from rfl, Draw.run]
  refine Outs.obsEq_bind (outs_sampleWide 5) fun drawn hdrawn ↦ ?_
  refine Outs.obsEq_bind (outs_true _) fun second _ ↦ ?_
  simp only [show Spec.Scalar.nextScalars (S := E) (M := ChannelM m) 0 = pure [] from rfl, pure_bind,
    List.nil_append, List.length_singleton, show chainLayout.draw 1 = .wide 2 from rfl]
  refine Outs.obsEq_bind (outs_sampleWide 2) fun drawn_1 _ ↦ ?_
  -- The bus rounds.
  have hbusP := runRoundsW_replicate (m := m) (prog s pw) hz 3 1 (.wide 2) Keccak.folds
    [((some first, bp ++ [bv]), drawn), ((some second, []), drawn_1)] fun j h1 h2 ↦ by
      simp only [List.length_cons, List.length_nil, show Keccak.folds.length = 6 from rfl] at h1 h2
      simp only [chainLayout, show j ≠ 0 by omega, show j < 8 by omega, ↓reduceIte]
  rw [show Keccak.folds.length = 6 from rfl] at hbusP
  rw [Pi1.Sound.Code.foldlM_reads _ (roundRead 3 (.wide 2)) busStep, bind_map_left]
  rotate_left
  · intro x n
    simp only [roundRead, Draw.run, map_bind, map_pure]
    rfl
  simp only [List.singleton_append, runRoundsW_append, bind_assoc, hbusP, bind_map_left]
  refine Outs.obsEq_bind (outs_mapM _ (fun _ ↦ outs_roundRead 3 (.wide 2)) _) fun busRs hbusRs ↦ ?_
  set bf := (Keccak.folds.zip busRs).foldl (fun s ar ↦ busStep s ar.1 ar.2)
    (Keccak.roundConstants s.layout.packs drawn[3]! drawn[4]!, 0, [], []) with hbf
  -- `a` and `ρ`.
  have hlen6 : busRs.length = 6 := hbusRs.1
  simp only [runRoundsW_cons, readRound_noRoot, List.length_append, List.length_cons, List.length_nil,
    List.length_map, hlen6, bind_map_left, hz, requireZeros_nil, pure_bind, Nat.reduceAdd,
    show chainLayout.draw 8 = .plain from rfl, Draw.run, bind_assoc]
  refine Outs.obsEq_bind (outs_nextScalars (m := m) 2) fun a _ ↦ ?_
  refine Outs.obsEq_bind (outs_true (m := m) _) fun rho _ ↦ ?_
  -- The row rounds and the covers.
  set CC := C (B (pw ++ bp ++ [bv]) ⟨drawn[0]!, drawn[1]!, drawn[2]!, drawn_1[0]!, drawn_1[1]!⟩) bf.2.2.1 a rho
    s.layout.bytecode bp with hCC
  set t0 := bf.1 + rho * a[0]! + rho * rho * a[1]! + rho * rho * rho * bf.2.1 + rho * rho * (rho * rho) * bv +
    CC.1.constant with ht0
  rw [Generic.factors_eq, pure_bind]
  let R : JointSum := ⟨s.layout.packs, s.layout.rows + s.layout.slots, fun _ ↦ 0, drawn[3]!, drawn[4]!, bf.2.2.2,
    ⟨s.layout.rows + s.layout.slots, 0, fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩⟩
  have hR : R.Fits := ⟨hp, by
    show s.layout.packs.rowVars + 3 ≤ s.layout.packs.rowVars + max _ slotVars
    have := le_max_right (s.layout.stacks.foldl max 0 - s.layout.rows) slotVars
    simp only [slotVars] at this ⊢
    omega, rfl⟩
  have hrowAt : R.packs.rowAt s.layout.rows - 8 = s.layout.rows + s.layout.packs.tables.length := by
    have := rowAt_rowVars hR.packs
    simp only [R, Layout.rows] at this ⊢
    omega
  rw [foldlM_rows hR _ ?step s.layout.rows le_rfl, hrowAt, bind_map_left]
  case step =>
    intro i hi rs
    have hW0 : i < cut s.layout.packs → (rowsAt R t0 i rs).2.2 = [] := (R.rowState_slots _ _ t0 hR i hi.le).1
    have hW1 : cut s.layout.packs ≤ i → (rowsAt R t0 i rs).2.2.length = 2 ^ (s.layout.rows + s.layout.slots - i) :=
      (R.rowState_slots _ _ t0 hR i hi.le).2
    have hr : (rowsAt R t0 i rs).2.1.length = i := rowPoint_length _ _ _
    generalize rowsAt R t0 i rs = st at hW0 hW1 hr ⊢
    obtain ⟨target, r, W⟩ := st
    dsimp only at hW0 hW1 hr ⊢
    rw [round_read, bind_map_left]
    simp only [readsAt, rowRead, R, show List.foldl min s.layout.rows
      (List.map (fun x ↦ x.rowVars) s.layout.packs.tables) =
      cut s.layout.packs from rfl]
    have hvars : s.layout.rows + s.layout.slots - i = s.layout.rows + s.layout.slots - (i + 1) + 1 := by
      have := le_max_right (s.layout.stacks.foldl max 0 - s.layout.rows) slotVars
      have hi' : i < s.layout.packs.rowVars := hi
      simp only [Layout.rows, slotVars] at this ⊢
      show _ = _ - (i + 1) + 1
      omega
    have hy (y : E) : (r ++ [y])[i]! = y := by
      rw [Generic.getElem!_eq_getD, List.getD_append_right _ _ _ _ hr.le, hr, Nat.sub_self]
      rfl
    have hW (y : E) : cut s.layout.packs ≤ i →
        (List.range (2 ^ (s.layout.rows + s.layout.slots - (i + 1)))).map
          (fun k ↦ W[2 * k]! + (r ++ [y])[i]! * (W[2 * k]! + W[2 * k + 1]!)) = fold W y := fun hc ↦ by
      rw [hy, map_fold W y ((hW1 hc).trans (by rw [hvars]))]
    cases hf : s.layout.packs.tables.find? (fun x ↦ x.rowVars == i + 1) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        show (List.range 1).mapM (fun _ ↦ plainRead (m := m) 3) = (fun p ↦ [p]) <$> plainRead 3 by
          simp [map_eq_bind_pure_comp], Functor.map_map]
      rw [map_eq_bind_pure_comp]
      refine bind_congr fun p ↦ ?_
      split_ifs with hc
      · simp only [List.mapM_pure, pure_bind, hW p.2 hc]
        rfl
      · simp only [hW0 (by omega), Function.comp_apply, JointSum.roundStep, JointSum.fold_nil, List.getD_cons_zero]
    | some tb =>
      have htb : tb ∈ s.layout.packs.tables := List.mem_of_find?_eq_some hf
      have hrv : tb.rowVars = i + 1 := by simpa using List.find?_some hf
      have hcut := (mem_tables hp htb).1
      simp only [Option.isSome_some, ↓reduceIte, show (List.range 2).mapM (fun _ ↦ plainRead (m := m) 3) =
        (do let p ← plainRead 3; let q ← plainRead 3; pure [p, q]) by simp [List.range_succ], map_bind, map_pure]
      refine bind_congr fun p ↦ ?_
      have hread {β : Type} (K : List E → E → ChannelM m β) : (Spec.Scalar.nextScalars 3 >>= fun even ↦
          Channel.sample >>= fun xi ↦ K even xi) = plainRead 3 >>= fun q ↦ K q.1 q.2 := by
        simp [plainRead]
      have hr1 : (r ++ [p.2]).length = i + 1 := by simp [hr]
      have hterm := Generic.terminal_eq (m := m) tb drawn[3]! drawn[4]! (Keccak.factors bf.2.2.2) (r ++ [p.2])
        (by have := pageLog_le _ tb htb; rw [hr1, ← hrv, Keccak.Table.rowVars]; omega) (factors_ne_nil _)
      have hraw := Generic.rawTerminal_eq (m := m) s.layout.packs drawn[3]! drawn[4]! (Keccak.factors bf.2.2.2)
        (r ++ [p.2])
      split_ifs with hc hc'
      · omega
      · have hne : (fold W p.2).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff_exists_mem]
          refine ⟨(fold W p.2).getD 0 0, List.getD_mem ?_⟩
          rw [fold_length, hW1 hc, hvars, pow_succ, Nat.mul_div_cancel _ two_pos]
          exact Nat.two_pow_pos _
        simp only [List.mapM_pure, pure_bind, hW p.2 hc, hterm, Generic.cover_eq, foldlM_pure']
        rw [hread]
        refine bind_congr fun q ↦ ?_
        simp only [List.getD_cons_zero, List.getD_cons_succ, JointSum.coverStep, JointSum.startSlots,
          JointSum.roundStep, hne, Bool.false_eq_true, ↓reduceIte, Generic.getElem!_eq_getD, List.length_map,
          List.length_range]
        rw [cover_slots]
        simp only [JointSum.f, Keccak.cover]
      · have hraw' := hraw (by have := (bWords_fits hp).2.2; simp only [Keccak.Packs.callVars] at this; omega)
        simp only [hraw', hterm, pure_bind, List.mapM_pure, Generic.cover_eq, foldlM_pure']
        rw [hread]
        refine bind_congr fun q ↦ ?_
        simp only [hW0 (by omega), List.getD_cons_zero, List.getD_cons_succ, JointSum.coverStep, JointSum.startSlots,
          JointSum.roundStep, JointSum.fold_nil, List.isEmpty_nil, ↓reduceIte, Generic.getElem!_eq_getD,
          List.length_map, List.length_range]
        rw [cover_slots]
        simp only [JointSum.f, Keccak.cover]
      · omega
  -- The chain's row rounds and covers.
  have hrowP := runRoundsW_plain (m := m) (prog s pw) hz 3 (List.range (s.layout.rows + s.layout.packs.tables.length))
    ([((some first, bp ++ [bv]), drawn), ((some second, []), drawn_1)] ++
      busRs.map (fun p ↦ (((none, p.1) : UMsg), p.2)) ++ [((none, a), [rho])]) fun j h1 h2 ↦ by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, hlen6] at h1
      exact chainLayout_draw_plain (by omega)
  rw [List.length_range] at hrowP
  simp only [runRoundsW_append, bind_assoc, hrowP, bind_map_left]
  refine Outs.obsEq_bind (outs_mapM _ (fun _ ↦ outs_plainRead 3) _) fun rowRs hrowRs ↦ ?_
  have hrows : rowRs.length = s.layout.rows + s.layout.packs.tables.length := hrowRs.1.trans List.length_range
  set st := rowsAt R t0 s.layout.rows rowRs with hst
  -- The slot rounds.
  have hslotP := runRoundsW_plain (m := m) (prog s pw) hz 2 (List.range s.layout.slots)
    ([((some first, bp ++ [bv]), drawn), ((some second, []), drawn_1)] ++
      busRs.map (fun p ↦ (((none, p.1) : UMsg), p.2)) ++ [((none, a), [rho])] ++
      rowRs.map (fun p ↦ (((none, p.1) : UMsg), [p.2]))) fun j h1 h2 ↦ by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, hlen6] at h1
      exact chainLayout_draw_plain (by omega)
  rw [List.length_range] at hslotP
  rw [foldlM_reads' _ (plainRead 2) (fun x p ↦ (roundVal x.1 p.1 p.2, x.2 ++ [p.2]))
    (fun x _ ↦ round_eq_read x.1 2 x.2), bind_map_left]
  simp only [hslotP, bind_map_left]
  refine Outs.obsEq_bind (outs_mapM _ (fun _ ↦ outs_plainRead 2) _) fun slotRs hslotRs ↦ ?_
  have hslots : slotRs.length = s.layout.slots := hslotRs.1.trans (List.length_range)
  simp only [foldl_round]
  set rr := st.2.1 ++ slotRs.map (·.2) with hrr
  have hrrlen : rr.length = s.layout.rows + s.layout.slots := by
    simp only [hrr, hst, rowsAt, List.length_append, rowPoint_length, List.length_map, hslots]
  -- The values at the point.
  simp only [show (prog s pw).tail = 3 from rfl]
  refine Outs.obsEq_bind (outs_nextScalars (m := m) 3) fun values _ ↦ ?_
  have hfit := readsFit_combine hfits hp halign hpoints
    (hB (pw ++ bp ++ [bv]) ⟨drawn[0]!, drawn[1]!, drawn[2]!, drawn_1[0]!, drawn_1[1]!⟩).1 hbp
    (hC _ bf.2.2.1 a rho s.layout.bytecode bp).1 hrrlen
  have hdrop : (rr.drop s.layout.rows).length = s.layout.slots := by
    rw [List.length_drop, hrrlen]; omega
  have hWlen : st.2.2.length = 2 ^ s.layout.slots := by
    obtain ⟨tb, htb, hcut⟩ := exists_cut hR.packs
    have := (R.rowState_slots (readsX rowRs) (readsSent rowRs) t0 hR s.layout.rows le_rfl).2
      (hcut ▸ (mem_tables hR.packs htb).2.1)
    simp only [hst, rowsAt, this]
    congr 1
    show s.layout.rows + s.layout.slots - s.layout.rows = _
    omega
  rw [weightsEq CC.2 CC.1 rr hfit.1, pure_bind, eqKernel_eq, pure_bind, Generic.eqKernel_toList _ hdrop,
    Generic.eq_map_getD st.2.2, hWlen, Generic.dot_range _ _ _ _ fun _ _ ↦ rfl, pure_bind]
  simp only [extend_eq, pure_bind, sumMap_pure, const_eq,
    show ∀ d tl, (prog s pw).tailZeros d tl = [if check s pw d tl then 0 else 1] from fun _ _ ↦ rfl,
    show ∀ d tl, (prog s pw).out d tl = claimsOf s pw d tl from fun _ _ ↦ rfl]
  have hD : [((some first, bp ++ [bv]), drawn), ((some second, []), drawn_1)] ++
      busRs.map (fun p ↦ (((none, p.1) : UMsg), p.2)) ++ [((none, a), [rho])] ++
      rowRs.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) ++ slotRs.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) =
        doneOf first second (bp ++ [bv]) drawn drawn_1 busRs a rho rowRs slotRs := rfl
  rw [hD]
  set D := doneOf first second (bp ++ [bv]) drawn drawn_1 busRs a rho rowRs slotRs with hDdef
  have hb2 : ∀ p ∈ busRs, p.2.length = 2 := fun p hp ↦ (hbusRs.2 p hp).2
  have hch : tailChalsOf D = busRs.flatMap (·.2) ++ rho :: (rowRs.map (·.2) ++ slotRs.map (·.2)) :=
    tailChalsOf_doneOf
  have hmodel : modelOf s pw D = tailOf s (pw ++ bp ++ [bv]) (fun _ _ ↦ 0) (drawn ++ drawn_1) := by
    rw [modelOf, portsOf, hDdef, doneOf_eq, List.append_assoc]
    rfl
  have hx : ∀ i < 5, (drawn ++ drawn_1).getD i 0 = drawn[i]! := fun i hi ↦ by
    rw [List.getD_append _ _ _ _ (by omega), Generic.getElem!_eq_getD]
  have hy : ∀ j, (drawn ++ drawn_1).getD (5 + j) 0 = drawn_1[j]! := fun j ↦ by
    rw [← hdrawn, getD_append_length, Generic.getElem!_eq_getD]
  set t := modelOf s pw D with htdef
  have ht_u : t.u = drawn[3]! := by rw [hmodel]; exact hx 3 (by norm_num)
  have ht_v : t.v = drawn[4]! := by rw [hmodel]; exact hx 4 (by norm_num)
  have ht_bv : t.bytecodeValue = bv := by rw [hmodel]; simp [tailOf]
  have hdr : (⟨(drawn ++ drawn_1).getD 0 0, (drawn ++ drawn_1).getD 1 0, (drawn ++ drawn_1).getD 2 0,
      (drawn ++ drawn_1).getD 5 0, (drawn ++ drawn_1).getD 6 0⟩ : Draws E) =
      ⟨drawn[0]!, drawn[1]!, drawn[2]!, drawn_1[0]!, drawn_1[1]!⟩ := by
    rw [hx 0 (by norm_num), hx 1 (by norm_num), hx 2 (by norm_num),
      show (drawn ++ drawn_1).getD 5 0 = drawn_1[0]! from hy 0,
      show (drawn ++ drawn_1).getD 6 0 = drawn_1[1]! from hy 1]
  have hbId : runPure (bus s.layout (pw ++ bp ++ [bv]) ⟨drawn[0]!, drawn[1]!, drawn[2]!, drawn_1[0]!, drawn_1[1]!⟩) =
      some (B (pw ++ bp ++ [bv]) ⟨drawn[0]!, drawn[1]!, drawn[2]!, drawn_1[0]!, drawn_1[1]!⟩) := by
    rw [(hB _ _).1]; rfl
  have hpoint : ((pw ++ bp ++ [bv]).drop inputPorts).dropLast = bp := by
    rw [← hpw, List.append_assoc, List.drop_left, List.dropLast_concat]
  have hcId : runPure (Bus.combine (B (pw ++ bp ++ [bv]) ⟨drawn[0]!, drawn[1]!, drawn[2]!, drawn_1[0]!, drawn_1[1]!⟩)
      bf.2.2.1 a rho s.layout.bytecode bp) = some CC := by
    rw [(hC _ _ _ _ _ _).1]; rfl
  have ht_form : t.form bf.2.2.1 a rho = (CC.1.constant, formWeight CC.2 CC.1) := by
    rw [hmodel]
    simp only [tailOf, hdr, hbId, Option.getD_some, hpoint, hcId]
  have hbf_eq : bf = (Tail.nuTarget t (tailChalsOf D) (msgOf D) 6, Tail.busTarget (tailChalsOf D) (msgOf D) 6,
      Tail.chal (tailChalsOf D) (2 * ·) 6, Tail.chal (tailChalsOf D) (2 * · + 1) 6) := by
    have h := busFold_eq t (msgOf D) (tailChalsOf D) busRs hlen6 (fun n hn ↦ msg_bus hlen6 hb2 hn)
      (fun n hn j hj ↦ by rw [hch]; exact chals_bus hlen6 hb2 hn hj)
    rw [ht_u, ht_v] at h
    exact h
  have hrb : Tail.chal (tailChalsOf D) (2 * ·) 6 = bf.2.2.1 := by rw [hbf_eq]
  have hlam : Tail.chal (tailChalsOf D) (2 * · + 1) 6 = bf.2.2.2 := by rw [hbf_eq]
  have hrho : (tailChalsOf D).getD 12 0 = rho := by rw [hch]; exact chals_rho hlen6 hb2
  have hformAt : Tail.formAt t (tailChalsOf D) (msgOf D) = (CC.1.constant, formWeight CC.2 CC.1) := by
    rw [Tail.formAt, msg_a hlen6 hb2, hrho, hrb, ht_form]
  -- The tail's rows are the verifier's.
  have hrowX (c : ℕ) (h8 : 8 ≤ c) (hc : c < 8 + rowRs.length) :
      ((tailChalsOf D).drop 5).getD c 0 = (readsX rowRs).getD c 0 := by
    rw [Tail.getD_drop, hch, show 5 + c = 13 + (c - 8) by omega, chals_row hlen6 hb2 (by omega), readsX,
      List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate]
  have hrowSent (c : ℕ) (h8 : 8 ≤ c) (hc : c < 8 + rowRs.length) : msgOf D (5 + c) = readsSent rowRs c := by
    rw [show 5 + c = 13 + (c - 8) by omega, msg_row hlen6 hb2 (by omega), readsSent,
      List.getD_eq_getElem _ _ (by omega)]
  have hrowAt' : R.packs.rowAt s.layout.rows = 8 + rowRs.length := by
    show s.layout.packs.rowAt s.layout.packs.rowVars = _
    rw [rowAt_rowVars hp, hrows, Layout.rows]
    omega
  have hslotAt (k : ℕ) : t.slotAt k = 13 + rowRs.length + k := by
    rw [hrows]
    show 13 + s.layout.packs.rowVars + s.layout.packs.tables.length + k = 13 + (s.layout.packs.rowVars + _) + k
    omega
  have hstart : Tail.startTarget t (tailChalsOf D) (msgOf D) = t0 := by
    rw [Tail.startTarget, hformAt, msg_a hlen6 hb2, hrho, ht_bv, ht0, hbf_eq]
    simp only [Generic.getElem!_eq_getD]
    ring
  have hEnd : Tail.rowsEnd t (tailChalsOf D) (msgOf D) = (st.1, st.2.2) := by
    rw [Tail.rowsEnd, hstart]
    show List.foldl (Keccak.rowStep t.packs (t.packs.rowVars + t.slots) t.u t.v
      (Keccak.factors (Tail.chal (tailChalsOf D)
      (2 * · + 1) 6)) (fun c ↦ msgOf D (5 + c)) ((tailChalsOf D).drop 5)) (t0, []) (List.range t.packs.rowVars) = _
    rw [ht_u, ht_v, hlam]
    exact R.rowState_congr_rows _ _ t0 hR s.layout.rows le_rfl (fun c h8 hc ↦ hrowX c h8 (hrowAt' ▸ hc))
      fun c h8 hc ↦ hrowSent c h8 (hrowAt' ▸ hc)
  have hslotpt : Tail.chal (tailChalsOf D) t.slotAt t.slots = slotRs.map (·.2) := by
    rw [Tail.chal, List.map_congr_left fun k _ ↦ by
      rw [hch, hslotAt, chals_slot hlen6 hb2]]
    exact pad_of_length (by rw [List.length_map, hslots]; rfl)
  have hpt : t.point (tailChalsOf D) = rr := by
    rw [Tail.point_eq, hslotpt, hrr, hst]
    refine congrArg (· ++ _) (List.map_congr_left fun k hk ↦ hrowX _ ?_ ?_)
    · have := rowAt_zero (packs := R.packs) ▸ rowAt_le hR.packs (Nat.zero_le k)
      show 8 ≤ R.packs.rowAt k
      omega
    · have := rowAt_lt hR.packs (show k < s.layout.rows from List.mem_range.mp hk)
      show R.packs.rowAt k < 8 + rowRs.length
      omega
  refine obsEq_requireZero_pure ?_ ?_
  · rw [show ∀ c : Bool, ((if c = true then (0 : E) else 1) = 0 ↔ c = true) from fun c ↦ by cases c <;> simp,
      check, ← htdef, Tail.verify_eq, beq_iff_eq,
      show (fun i ↦ tailMsg D ((tailChalsOf D).take i).length) = msgOf D from rfl]
    refine Iff.of_eq (congrArg (· = 0) ?_)
    have hSlot : Tail.slotTarget t (tailChalsOf D) (msgOf D) t.slots =
        slotRs.foldl (fun t p ↦ roundVal t p.1 p.2) st.1 := by
      rw [Tail.slotTarget, hEnd, show t.slots = slotRs.length from hslots.symm]
      refine foldl_range_eq _ _ slotRs (fun k hk b ↦ ?_) _
      rw [hslotAt, msg_slot hlen6 hb2 hk, hch,
        chals_slot hlen6 hb2, getD_map_lt _ _ _ hk, roundVal_eq _ (hslotRs.2 _ (List.getElem_mem hk))]
    rw [hSlot, hpt, hEnd, add_right_inj]
    have hW : ∀ g, rowValue (fun i ↦ if i < 2 ^ s.layout.stacks.getD g 0 then formWeight CC.2 CC.1 g i else 0) rr =
        rowValue (formWeight CC.2 CC.1 g) rr := fun g ↦
      rowValue_mask _ _ _ fun i hi ↦ formWeight_eq_zero _ _ _ hfit.2 g i hi
    have hstk : ∀ g, s.layout.stacks[g]! = s.layout.stacks.getD g 0 := fun g ↦ by
      rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
    rw [show t.slots = s.layout.slots from rfl, show t.packs.rowVars = s.layout.rows from rfl,
      show t.vars = fun g ↦ s.layout.stacks.getD g 0 from rfl, hformAt]
    simp only [hW, esum_eq_sum, show List.range 3 = [0, 1, 2] from rfl, Finset.sum_range_succ,
      Finset.sum_range_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, show c1 = 0 from rfl,
      List.set_cons_zero, Generic.getElem!_eq_getD, hstk, foldl_drop, List.getD_cons_zero, List.getD_cons_succ,
      ↓reduceIte, Nat.reduceEqDiff]
    ring
  · simp only [claimsOf, ← htdef, hpt]
    rfl

end Pi1.Proof.Knowledge

end
