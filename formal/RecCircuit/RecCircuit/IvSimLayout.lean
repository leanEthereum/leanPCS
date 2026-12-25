-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCircuit.IvSimFinish
import RecCircuit.IvQSort

/-!
# Relational IV simulation of `RecCircuit.finish`

Shows that when `Inv Z s1`, `StRel Z s1 s2`, `KLive s1`, and `finish` succeeds on `s1` with
`(C1, V1)` and final state `s1'`:
1. `finish` succeeds on `s2` with `(C2, V1)` and final state `s2'` such that `Inv Z s1'`,
   `StRel Z s1' s2'`, `KLive s1'`, `ProducedMono s1 s1'`,
   `∀ p < s1'.rowRegion.size * 16, s1'.kappa.getD p 0 ≠ 0 → s1'.produced.getD p 0 ≠ NONE`,
   and `C2 = { C1 with kappa := buildKappa rows 16 fpos s2'.kappa }`.
2. When `fpos` is injective on `{ p | p < rows * 16 ∧ s1'.produced.getD p 0 ≠ NONE }` and
   every `z ∈ Z` satisfies `z < rows * 16 ∧ s1'.produced.getD z 0 ≠ NONE`,
   `C2.kappa = C1.kappa.filter fun e => !(Z.map fpos).contains e.1`.
-/

namespace RecCircuit

open Primitives PcsCircuit.Builder

namespace IvSim

/-- Pure version of the `κ` construction and sort in `Layout.lean:469-473`. -/
def buildKappaRaw (rows w : ℕ) (fpos : ℕ → ℕ) (kap : Array K) : Array (ℕ × K) :=
  Id.run (forIn [0:rows * w] (#[] : Array (ℕ × K)) fun p kappa =>
    let k := kap.getD p 0
    if k != 0 then pure (ForInStep.yield (kappa.push (fpos p, k))) else pure (ForInStep.yield kappa))

def buildKappa (rows w : ℕ) (fpos : ℕ → ℕ) (kap : Array K) : Array (ℕ × K) :=
  (buildKappaRaw rows w fpos kap).qsort fun a b => a.1 < b.1

private theorem forIn_list_bm_pure {α β : Type} (xs : List α) (init : β) (f : α → β → β) (s : St) :
    (forIn (m := BM) xs init fun x a => pure (ForInStep.yield (f x a))).run s =
      .ok (Id.run (forIn xs init fun x a => pure (ForInStep.yield (f x a))), s) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, StateT.run_bind, bm_run_pure, except_bind_ok, Id.run_bind]
    exact ih (f x init)

private theorem forIn_range_bm_pure {β : Type} (r : Std.Legacy.Range) (init : β) (f : ℕ → β → β) (s : St) :
    (forIn (m := BM) r init fun x a => pure (ForInStep.yield (f x a))).run s =
      .ok (Id.run (forIn r init fun x a => pure (ForInStep.yield (f x a))), s) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_list_bm_pure]
  congr 1; simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range']

/-! ## Port-check loop and junk loop -/

private theorem portCheckLoop_spec (rows w : ℕ) (s1 s2 : St) (hsk : s1.skel = s2.skel)
    {s1' : St} {u : Unit}
    (h1 : (forIn (m := BM) [0:rows * w] () fun p _ => do
      let f := (s1.regions.getD (s1.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward
      if f.isPort then
        need (s1.portSrc.any (·.1 == p)) s!"port at {p} has no source"
      pure (ForInStep.yield ())).run s1 = .ok (u, s1')) :
    s1' = s1 ∧
    (forIn (m := BM) [0:rows * w] () fun p _ => do
      let f := (s2.regions.getD (s2.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward
      if f.isPort then
        need (s2.portSrc.any (·.1 == p)) s!"port at {p} has no source"
      pure (ForInStep.yield ())).run s2 = .ok ((), s2) := by
  have hAux : ∀ (xs : List ℕ) {sa sb : St} {u0 : Unit},
      (forIn (m := BM) xs () fun p _ => do
        let f := (s1.regions.getD (s1.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward
        if f.isPort then
          need (s1.portSrc.any (·.1 == p)) s!"port at {p} has no source"
        pure (ForInStep.yield ())).run sa = .ok (u0, sb) →
      sb = sa ∧
      (forIn (m := BM) xs () fun p _ => do
        let f := (s2.regions.getD (s2.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward
        if f.isPort then
          need (s2.portSrc.any (·.1 == p)) s!"port at {p} has no source"
        pure (ForInStep.yield ())).run s2 = .ok ((), s2) := by
    intro xs; induction xs with
    | nil =>
      intro sa sb u0 h; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
    | cons p xs ih =>
      intro sa sb u0 h
      rw [List.forIn_cons, StateT.run_bind] at h
      have hreg : s2.regions = s1.regions := (skel_regions hsk).symm
      have hrr : s2.rowRegion = s1.rowRegion := (skel_rowRegion hsk).symm
      have hps : s2.portSrc = s1.portSrc := (skel_portSrc hsk).symm
      by_cases hp : ((s1.regions.getD (s1.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward).isPort = true
      · simp only [hp, ↓reduceIte, bm_run_bind, bm_run_need, bm_run_pure] at h
        cases hany : s1.portSrc.any (·.1 == p)
        · simp only [hany, Bool.false_eq_true, ↓reduceIte, except_bind_error] at h; cases h
        · simp only [hany, ↓reduceIte, except_bind_ok] at h
          obtain ⟨hsb, h2⟩ := ih h
          refine ⟨hsb, ?_⟩
          have hp2 : ((s2.regions.getD (s2.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward).isPort = true := by
            rw [hreg, hrr]; exact hp
          have hany2 : s2.portSrc.any (·.1 == p) = true := by rw [hps]; exact hany
          rw [List.forIn_cons, StateT.run_bind]
          simp only [hp2, hany2, ↓reduceIte, bm_run_bind, bm_run_need, bm_run_pure, except_bind_ok]
          exact h2
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, bm_run_pure, except_bind_ok] at h
        obtain ⟨hsb, h2⟩ := ih h
        refine ⟨hsb, ?_⟩
        have hp2 : ((s2.regions.getD (s2.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward).isPort = false := by
          rw [hreg, hrr]; exact Bool.eq_false_iff.mpr hp
        rw [List.forIn_cons, StateT.run_bind]
        simp only [hp2, Bool.false_eq_true, ↓reduceIte, bm_run_pure, except_bind_ok]
        exact h2
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1 ⊢
  exact hAux _ h1

private theorem junkStep_spec (p : ℕ) :
    let step : BM (ForInStep Unit) := do
      let s : St ← get
      if Builder.isExpr ((s.regions.getD (s.rowRegion.getD (p / 16) 0) default).roles.getD (p % 16) .forward) &&
          s.produced.getD p 0 == NONE && s.cell.getD p 0 != NONE then
        let v ← Builder.newValue p
        modify fun s => { s with produced := s.produced.set! p v }
      pure (ForInStep.yield ())
    (∀ {s s' : St} {r}, step.run s = .ok (r, s') → ProducedMono s s') ∧
    (∀ {Z : List ℕ} {s1 s2 s1' : St} {r},
      Inv Z s1 → StRel Z s1 s2 → KLive s1 →
      step.run s1 = .ok (r, s1') → s1'.producer.size < NONE →
      ∃ s2', step.run s2 = .ok (r, s2') ∧ Inv Z s1' ∧ StRel Z s1' s2' ∧ KLive s1' ∧
        s1'.rowRegion = s1.rowRegion ∧ s1'.regions = s1.regions ∧ s1'.cell = s1.cell ∧
        (∀ v < s1.producer.size, s1'.producer.getD v NONE = s1.producer.getD v NONE) ∧
        (p < s1.produced.size → Builder.isExpr (s1'.formulaAtRaw p) = true → s1'.cell.getD p 0 ≠ NONE →
          s1'.produced.getD p 0 ≠ NONE)) := by
  intro step
  constructor
  · intro s s' r h
    dsimp only [step] at h
    rw [bm_run_bind, bm_run_get] at h; dsimp only at h
    by_cases hc : (Builder.isExpr ((s.regions.getD (s.rowRegion.getD (p / 16) 0) default).roles.getD (p % 16) .forward) &&
        s.produced.getD p 0 == NONE && s.cell.getD p 0 != NONE) = true
    · simp only [hc, ↓reduceIte, Builder.newValue, bm_run_bind, bm_run_get, bm_run_modify, bm_run_pure,
        Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      refine ⟨by simp, fun q hq hne => ?_⟩
      dsimp only at hq hne ⊢
      by_cases hqp : q = p
      · subst hqp
        have hplt : q < s.produced.size := by simpa using hq
        rw [array_getD_set!_eq _ _ _ _ hplt]
        exact Or.inr (Nat.le_refl _)
      · rw [array_getD_set!_ne _ _ _ _ _ hqp]
        exact Or.inl ⟨by simpa using hq, rfl⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact producedMono_refl _
  · intro Z s1 s2 s1' r hI hR hK h hlt
    dsimp only [step] at h ⊢
    rw [bm_run_bind, bm_run_get] at h ⊢; dsimp only at h ⊢
    have hreg : s2.regions = s1.regions := (skel_regions hR.skel).symm
    have hrr : s2.rowRegion = s1.rowRegion := (skel_rowRegion hR.skel).symm
    have hprd : s2.produced = s1.produced := (skel_produced hR.skel).symm
    have hcell : s2.cell = s1.cell := (skel_cell hR.skel).symm
    by_cases hc : (Builder.isExpr ((s1.regions.getD (s1.rowRegion.getD (p / 16) 0) default).roles.getD (p % 16) .forward) &&
        s1.produced.getD p 0 == NONE && s1.cell.getD p 0 != NONE) = true
    · simp only [hc, ↓reduceIte, Builder.newValue, bm_run_bind, bm_run_get, bm_run_modify, bm_run_pure,
        Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [hreg, hrr, hprd, hcell, hc, ↓reduceIte, Builder.newValue, bm_run_bind, bm_run_get, bm_run_modify, bm_run_pure]
      have hnone : s1.produced.getD p 0 = NONE := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2
      have hv_ne : s1.producer.size ≠ NONE := by dsimp only at hlt; simp at hlt; omega
      refine ⟨_, rfl, ?_, ?_, ?_, trivial, trivial, trivial, fun _ hv => array_getD_push_lt _ _ _ _ hv, fun hplt _ _ => ?_⟩
      · refine { hI with pSize := by simp [hI.pSize], zProt := ?_, spareKappaZero := ?_ }
        · intro q hq
          obtain ⟨a1, a2, a3⟩ := hI.zProt q hq
          have hqp : q ≠ p := fun heq => by subst heq; exact a2 hnone
          exact ⟨a1, by rw [array_getD_set!_ne _ _ _ _ _ hqp]; exact a2, a3⟩
        · intro q hqnone hqfm
          dsimp only at hqnone hqfm ⊢
          by_cases hqp : q = p
          · subst hqp; exact hI.spareKappaZero q hnone hqfm
          · rw [array_getD_set!_ne _ _ _ _ _ hqp] at hqnone
            exact hI.spareKappaZero q hqnone hqfm
      · refine ⟨?_, hR.klen, hR.kval, hR.slen, hR.sval⟩
        have hs := hR.skel; cases s1; cases s2
        simp only [St.skel, St.mk.injEq] at hs ⊢
        simp [hs]
      · refine ⟨fun q hq hkne => ?_, fun q hq hne => ?_⟩
        · obtain ⟨hex, hor⟩ := hK.kLive q hq hkne
          refine ⟨hex, ?_⟩
          dsimp only
          by_cases hqp : q = p
          · subst hqp
            have hqlt : q < s1.produced.size := by rw [hI.pSize, ← hI.kSize]; exact hq
            left; rw [array_getD_set!_eq _ _ _ _ hqlt]; exact hv_ne
          · rw [array_getD_set!_ne _ _ _ _ _ hqp]; exact hor
        · dsimp only at hq hne ⊢
          have hq1 : q < s1.produced.size := by simpa using hq
          by_cases hqp : q = p
          · subst hqp
            rw [array_getD_set!_eq _ _ _ _ hq1]
            exact ⟨by simp, by rw [array_getD_push_eq]⟩
          · rw [array_getD_set!_ne _ _ _ _ _ hqp] at hne ⊢
            obtain ⟨b1, b2⟩ := hK.prodBi q hq1 hne
            exact ⟨by rw [Array.size_push]; exact Nat.lt_succ_of_lt b1, by rw [array_getD_push_lt _ _ _ _ b1]; exact b2⟩
      · rw [array_getD_set!_eq _ _ _ _ hplt]; exact hv_ne
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [hreg, hrr, hprd, hcell, hc, Bool.false_eq_true, ↓reduceIte, bm_run_pure]
      refine ⟨s2, rfl, hI, hR, hK, trivial, trivial, trivial, fun _ _ => trivial, fun _ hex hcel => ?_⟩
      intro hnone
      apply hc
      have hw16 : 2 ^ s1.logWidth = 16 := by rw [hI.logW]; decide
      rw [St.formulaAtRaw, hw16] at hex
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
      exact ⟨⟨hex, hnone⟩, hcel⟩

private theorem junkLoop_spec (rows : ℕ) {Z : List ℕ} {s1 s2 s1' : St} {u : Unit}
    (hI : Inv Z s1) (hR : StRel Z s1 s2) (hK : KLive s1)
    (h1 : (forIn (m := BM) [0:rows * 16] () fun p _ => do
      let s : St ← get
      if Builder.isExpr ((s.regions.getD (s.rowRegion.getD (p / 16) 0) default).roles.getD (p % 16) .forward) &&
          s.produced.getD p 0 == NONE && s.cell.getD p 0 != NONE then
        let v ← Builder.newValue p
        modify fun s => { s with produced := s.produced.set! p v }
      pure (ForInStep.yield ())).run s1 = .ok (u, s1'))
    (hlt : s1'.producer.size < NONE) :
    ∃ s2', (forIn (m := BM) [0:rows * 16] () fun p _ => do
      let s : St ← get
      if Builder.isExpr ((s.regions.getD (s.rowRegion.getD (p / 16) 0) default).roles.getD (p % 16) .forward) &&
          s.produced.getD p 0 == NONE && s.cell.getD p 0 != NONE then
        let v ← Builder.newValue p
        modify fun s => { s with produced := s.produced.set! p v }
      pure (ForInStep.yield ())).run s2 = .ok ((), s2') ∧
      Inv Z s1' ∧ StRel Z s1' s2' ∧ KLive s1' ∧ ProducedMono s1 s1' ∧
      s1'.rowRegion = s1.rowRegion ∧ s1'.regions = s1.regions ∧ s1'.cell = s1.cell ∧
      (∀ v < s1.producer.size, s1'.producer.getD v NONE = s1.producer.getD v NONE) ∧
      (∀ p < rows * 16, p < s1'.produced.size → Builder.isExpr (s1'.formulaAtRaw p) = true →
        s1'.cell.getD p 0 ≠ NONE → s1'.produced.getD p 0 ≠ NONE) := by
  have hAux : ∀ (xs : List ℕ) {sa1 sa2 sb1 : St} {u0 : Unit},
      Inv Z sa1 → StRel Z sa1 sa2 → KLive sa1 →
      (forIn (m := BM) xs () fun p _ => do
        let s : St ← get
        if Builder.isExpr ((s.regions.getD (s.rowRegion.getD (p / 16) 0) default).roles.getD (p % 16) .forward) &&
            s.produced.getD p 0 == NONE && s.cell.getD p 0 != NONE then
          let v ← Builder.newValue p
          modify fun s => { s with produced := s.produced.set! p v }
        pure (ForInStep.yield ())).run sa1 = .ok (u0, sb1) →
      sb1.producer.size < NONE →
      ∃ sb2, (forIn (m := BM) xs () fun p _ => do
        let s : St ← get
        if Builder.isExpr ((s.regions.getD (s.rowRegion.getD (p / 16) 0) default).roles.getD (p % 16) .forward) &&
            s.produced.getD p 0 == NONE && s.cell.getD p 0 != NONE then
          let v ← Builder.newValue p
          modify fun s => { s with produced := s.produced.set! p v }
        pure (ForInStep.yield ())).run sa2 = .ok ((), sb2) ∧
        Inv Z sb1 ∧ StRel Z sb1 sb2 ∧ KLive sb1 ∧ ProducedMono sa1 sb1 ∧
        sb1.rowRegion = sa1.rowRegion ∧ sb1.regions = sa1.regions ∧ sb1.cell = sa1.cell ∧
        (∀ v < sa1.producer.size, sb1.producer.getD v NONE = sa1.producer.getD v NONE) ∧
        (∀ p ∈ xs, p < sb1.produced.size → Builder.isExpr (sb1.formulaAtRaw p) = true →
          sb1.cell.getD p 0 ≠ NONE → sb1.produced.getD p 0 ≠ NONE) := by
    intro xs; induction xs with
    | nil =>
      intro sa1 sa2 sb1 u0 hIa hRa hKa h _
      simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact ⟨sa2, rfl, hIa, hRa, hKa, producedMono_refl _, rfl, rfl, rfl, fun _ _ => rfl, fun _ hm => by cases hm⟩
    | cons p xs ih =>
      intro sa1 sa2 sb1 u0 hIa hRa hKa h hltb
      rw [List.forIn_cons, StateT.run_bind] at h
      cases hs1 : (do
        let s : St ← get
        if Builder.isExpr ((s.regions.getD (s.rowRegion.getD (p / 16) 0) default).roles.getD (p % 16) .forward) &&
            s.produced.getD p 0 == NONE && s.cell.getD p 0 != NONE then
          let v ← Builder.newValue p
          modify fun (s : St) => { s with produced := s.produced.set! p v }
        pure (ForInStep.yield ())).run sa1 with
      | error _ => rw [hs1, except_bind_error] at h; cases h
      | ok ps1 =>
        rw [hs1, except_bind_ok] at h; dsimp only at h
        have hpm1 := (junkStep_spec p).1 hs1
        have hle_rest : ps1.2.producer.size ≤ sb1.producer.size := by
          cases hp : ps1.1 with
          | done _ => rw [hp, bm_run_pure] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
          | yield _ =>
            rw [hp] at h
            exact (pmono_forIn_list xs () _ (fun q _ => (junkStep_spec q).1) h).1
        have hlt1 : ps1.2.producer.size < NONE := Nat.lt_of_le_of_lt hle_rest hltb
        obtain ⟨sm2, hs2, hI1, hR1, hK1, hrr1, hreg1, hcel1, hpr1, hp1⟩ := (junkStep_spec p).2 hIa hRa hKa hs1 hlt1
        cases hp : ps1.1 with
        | done _ =>
          rw [hp, bm_run_pure] at h; rcases h with ⟨_, rfl⟩
          rw [List.forIn_cons, StateT.run_bind, hs2, except_bind_ok, hp]
          refine ⟨sm2, rfl, hI1, hR1, hK1, hpm1, hrr1, hreg1, hcel1, hpr1, ?_⟩
          -- `ps1.1` is always `yield ()`, so `done` is impossible!
          exfalso; have : ps1.1 = .yield () := by
            rw [bm_run_bind, bm_run_get] at hs1; dsimp only at hs1
            by_cases hc : (Builder.isExpr ((sa1.regions.getD (sa1.rowRegion.getD (p / 16) 0) default).roles.getD (p % 16) .forward) &&
                sa1.produced.getD p 0 == NONE && sa1.cell.getD p 0 != NONE) = true
            · simp only [hc, ↓reduceIte, Builder.newValue, bm_run_bind, bm_run_get, bm_run_modify, bm_run_pure, Except.ok.injEq] at hs1
              exact (congrArg Prod.fst hs1).symm
            · simp only [hc, Bool.false_eq_true, ↓reduceIte, bm_run_pure, Except.ok.injEq] at hs1
              exact (congrArg Prod.fst hs1).symm
          rw [this] at hp; cases hp
        | yield _ =>
          rw [hp] at h
          obtain ⟨sb2, h2, hIb, hRb, hKb, hpm2, hrr2, hreg2, hcel2, hpr2, hxs⟩ := ih hI1 hR1 hK1 h hltb
          rw [List.forIn_cons, StateT.run_bind, hs2, except_bind_ok, hp]
          refine ⟨sb2, h2, hIb, hRb, hKb, producedMono_trans hpm1 hpm2, hrr2.trans hrr1, hreg2.trans hreg1, hcel2.trans hcel1,
            fun v hv => (hpr2 v (Nat.lt_of_lt_of_le hv hpm1.1)).trans (hpr1 v hv), ?_⟩
          intro q hq hqlt hqex hqcel
          rcases List.mem_cons.mp hq with rfl | hqxs
          · have hqlt1 : q < ps1.2.produced.size := by rw [hI1.pSize, ← hrr2, ← hIb.pSize]; exact hqlt
            have hqlt0 : q < sa1.produced.size := by rw [hIa.pSize, ← hrr1, ← hI1.pSize]; exact hqlt1
            have hfm_eq : sb1.formulaAtRaw q = ps1.2.formulaAtRaw q := by
              simp only [St.formulaAtRaw, hrr2, hreg2, hIb.logW, hI1.logW]
            have hne1 : ps1.2.produced.getD q 0 ≠ NONE := hp1 hqlt0 (hfm_eq ▸ hqex) (hcel2 ▸ hqcel)
            have hmono_q : sb1.produced.getD q 0 = ps1.2.produced.getD q 0 := by
              -- `junkLoop` only writes `produced` where it was `NONE`!
              have hKeep : ∀ (ys : List ℕ) {sc sd : St} {u' : Unit},
                  (forIn (m := BM) ys () fun p' _ => do
                    let s : St ← get
                    if Builder.isExpr ((s.regions.getD (s.rowRegion.getD (p' / 16) 0) default).roles.getD (p' % 16) .forward) &&
                        s.produced.getD p' 0 == NONE && s.cell.getD p' 0 != NONE then
                      let v ← Builder.newValue p'
                      modify fun s => { s with produced := s.produced.set! p' v }
                    pure (ForInStep.yield ())).run sc = .ok (u', sd) →
                  sc.produced.getD q 0 ≠ NONE → sd.produced.getD q 0 = sc.produced.getD q 0 := by
                intro ys; induction ys with
                | nil => intro sc sd _ h' _; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨_, rfl⟩; rfl
                | cons y ys ihy =>
                  intro sc sd _ h' hne'; rw [List.forIn_cons, StateT.run_bind, bm_run_bind, bm_run_get] at h'; dsimp only at h'
                  by_cases hc : (Builder.isExpr ((sc.regions.getD (sc.rowRegion.getD (y / 16) 0) default).roles.getD (y % 16) .forward) &&
                      sc.produced.getD y 0 == NONE && sc.cell.getD y 0 != NONE) = true
                  · simp only [hc, ↓reduceIte, Builder.newValue, bm_run_bind, bm_run_get, bm_run_modify, bm_run_pure, except_bind_ok] at h'
                    have hyne : q ≠ y := fun heq => by
                      subst heq; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hne' hc.1.2
                    have hne'' : ({ sc with producer := sc.producer.push y, produced := sc.produced.set! y sc.producer.size }).produced.getD q 0 = sc.produced.getD q 0 := by
                      dsimp only; rw [array_getD_set!_ne _ _ _ _ _ hyne]
                    exact (ihy h' (hne'' ▸ hne')).trans hne''
                  · simp only [hc, Bool.false_eq_true, ↓reduceIte, bm_run_pure, except_bind_ok] at h'
                    exact ihy h' hne'
              exact hKeep xs h hne1
            rw [hmono_q]; exact hne1
          · exact hxs q hqxs hqlt hqex hqcel
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1 ⊢
  obtain ⟨s2', h2, hI', hR', hK', hpm', hrr', hreg', hcel', hpr', hall⟩ := hAux _ hI hR hK h1 hlt
  refine ⟨s2', h2, hI', hR', hK', hpm', hrr', hreg', hcel', hpr', fun p hp => hall p ?_⟩
  have hmem : p ∈ List.range' ([0:rows * 16] : Std.Legacy.Range).start ([0:rows * 16] : Std.Legacy.Range).size ([0:rows * 16] : Std.Legacy.Range).step := by
    rw [List.mem_range']; refine ⟨p, ?_, ?_⟩
    · simp; omega
    · simp
  exact hmem

/-! ## Pure `finish` tail (lines 386-489 of `Layout.lean`) -/

/-- Exact post-junk tail of `RecCircuit.finish`, parameterized by `kap : Array K` so `s.kappa` is
only read in `buildKappa`. -/
private def finishTailK (w rows : ℕ) (s : St) (kap : Array K) : BM (Circuit × View) := do
  let formulaOf := fun (s : St) (p : ℕ) =>
    (s.regions.getD (s.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward
  let values := s.producer.size
  let mut slotEnd : Array ℕ := Array.replicate values NONE
  let mut fwds : Array (Array ℕ) := Array.replicate values #[]
  for p in [0:rows * w] do
    let v := s.cell.getD p 0
    if v != NONE then
      match formulaOf s p with
      | .forward => fwds := fwds.modify v (·.push p)
      | .expr _ =>
        need (s.producer.getD v 0 != NONE) s!"free value {v} placed at slot {p}"
        need (slotEnd.getD v 0 == NONE) s!"value {v} placed at two slots"
        slotEnd := slotEnd.set! v p
      | .port _ => throw s!"a value placed at port {p}"
      need ((s.readByRow.getD (s.rowRegion.getD (p / w) 0) #[]).getD (p % w) false)
        s!"value {v} placed at {p}, which no formula of the row reads"
  for p in [0:rows * w] do
    let f := formulaOf s p
    let live := match f with
      | .forward => false
      | .expr _ => s.produced.getD p 0 != NONE
      | .port _ => true
    if live then
      for c in f.reads do
        need (s.cell.getD ((p / w) * w + c) 0 != NONE) s!"position {p} reads cell {c}, which holds nothing"
  let mut count : Array ℕ := Array.replicate s.regions.size 0
  for r in s.rowRegion do count := count.modify r (· + 1)
  let padded ← finish.liftExcept (padCounts count s.regions)
  let mut wanted : Array (ℕ × ℕ) := #[]
  for r in [0:padded.size] do
    let c := padded.getD r 0
    for bit in [0:64] do
      if c >>> bit &&& 1 == 1 then wanted := wanted.push (bit, r)
  wanted := wanted.qsort fun a b => a.1 > b.1 || (a.1 == b.1 && a.2 < b.2)
  let mut blocks : Array Block := #[]
  let mut nextRow := 0
  let mut regionStarts : Array (Array (ℕ × ℕ)) := Array.replicate s.regions.size #[]
  for (bit, r) in wanted do
    blocks := blocks.push ⟨nextRow, bit, r⟩
    regionStarts := regionStarts.modify r (·.push (nextRow, 2 ^ bit))
    nextRow := nextRow + 2 ^ bit
  let totalRows := nextRow
  let logRows := Nat.log2 (nextPow2 (max totalRows 1))
  let logN := logRows + s.logWidth
  let n := 2 ^ logN
  let mut rowMap : Array ℕ := Array.replicate rows 0
  let mut cursor : Array (ℕ × ℕ) := Array.replicate s.regions.size (0, 0)
  for row in [0:rows] do
    let r := s.rowRegion.getD row 0
    let (b, off) := cursor.getD r (0, 0)
    let (start, len) := (regionStarts.getD r #[]).getD b (0, 0)
    rowMap := rowMap.set! row (start + off)
    cursor := cursor.set! r (if off + 1 == len then (b + 1, 0) else (b, off + 1))
  let fpos := fun (p : ℕ) => rowMap.getD (p / w) 0 * w + p % w
  let ports : Array Port := (s.portSrc.map fun (p, source) => (⟨fpos p, source⟩ : Port)).qsort
    fun a b => a.position < b.position
  let mut sigma : Array ℕ := (List.range n).toArray
  for j in [0:ports.size] do
    sigma := sigma.set! (ports.getD j default).position (n + j)
  let mut freeEnds : Array ℕ := #[]
  for p in [0:rows * w] do
    if Builder.isExpr (formulaOf s p) && s.cell.getD p 0 == NONE && s.produced.getD p 0 != NONE then
      freeEnds := freeEnds.push p
  let mut endOf := slotEnd
  let mut next := 0
  for v in [0:values] do
    if s.producer.getD v 0 != NONE && endOf.getD v 0 == NONE then
      need (next < freeEnds.size) "as many free ends as values without an end"
      endOf := endOf.set! v (freeEnds.getD next 0)
      next := next + 1
  need (next == freeEnds.size) "as many free ends as values without an end"
  let mut chains : Array (Array ℕ) := Array.replicate values #[]
  for v in [0:values] do
    let chain := fwds.getD v #[]
    if s.producer.getD v 0 == NONE then
      for k in [0:chain.size] do
        sigma := sigma.set! (fpos (chain.getD k 0)) (fpos (chain.getD ((k + 1) % chain.size) 0))
      chains := chains.set! v (chain.map fpos)
    else
      let mut at_ := s.producer.getD v 0
      for f in chain do
        sigma := sigma.set! (fpos at_) (fpos f)
        at_ := f
      sigma := sigma.set! (fpos at_) (fpos (endOf.getD v 0))
      chains := chains.set! v ((#[s.producer.getD v 0] ++ chain ++ #[endOf.getD v 0]).map fpos)
  let mut kappa : Array (ℕ × K) := #[]
  for p in [0:rows * w] do
    let k := kap.getD p 0
    if k != 0 then kappa := kappa.push (fpos p, k)
  kappa := kappa.qsort fun a b => a.1 < b.1
  let producerF := s.producer.map fun p => if p == NONE then NONE else fpos p
  let mut cellF : Array ℕ := Array.replicate n NONE
  for p in [0:rows * w] do
    cellF := cellF.set! (fpos p) (s.cell.getD p 0)
  let mut idxF : Array ℕ := Array.replicate n 0
  for v in [0:values] do
    let ch := chains.getD v #[]
    let first := if s.producer.getD v 0 == NONE then 0 else 1
    for k in [first:ch.size] do
      idxF := idxF.set! (ch.getD k 0) k
  let circuit : Circuit := ⟨logN, s.logWidth, s.regions, blocks, sigma, kappa, ports, s.calls, s.hashed, s.narrow⟩
  return (circuit, ⟨rowMap, producerF, cellF, chains, idxF⟩)

/-- Any `BM` action built only from `pure`, `throw`, `need`, `forIn` never mutates or reads the `St`. -/
private def StateIndep {α : Type} (m : BM α) : Prop :=
  ∃ res : Except String α, ∀ s : St, m.run s = res.map (·, s)

private theorem stateIndep_pure {α : Type} (a : α) : StateIndep (pure a) :=
  ⟨.ok a, fun _ => rfl⟩

private theorem stateIndep_throw {α : Type} (e : String) : StateIndep (throw e : BM α) :=
  ⟨.error e, fun _ => rfl⟩

private theorem stateIndep_need (b : Bool) (e : String) : StateIndep (need b e) := by
  cases b
  · exact ⟨.error e, fun _ => by simp [need, Except.map]⟩
  · exact ⟨.ok (), fun _ => by simp [need, Except.map]⟩

private theorem stateIndep_liftExcept {α : Type} (e : Except String α) : StateIndep (finish.liftExcept e) := by
  cases e with
  | error m => exact stateIndep_throw m
  | ok a => exact stateIndep_pure a

private theorem stateIndep_bind {α β : Type} {m : BM α} {f : α → BM β}
    (hm : StateIndep m) (hf : ∀ a, StateIndep (f a)) : StateIndep (m >>= f) := by
  obtain ⟨rm, hrm⟩ := hm
  cases rm with
  | error e => exact ⟨.error e, fun s => by rw [StateT.run_bind, hrm s]; rfl⟩
  | ok a =>
    obtain ⟨rf, hrf⟩ := hf a
    exact ⟨rf, fun s => by rw [StateT.run_bind, hrm s]; exact hrf s⟩

private theorem stateIndep_forIn_list {α β : Type} (xs : List α) (init : β) (f : α → β → BM (ForInStep β))
    (hf : ∀ x b, StateIndep (f x b)) : StateIndep (forIn (m := BM) xs init f) := by
  induction xs generalizing init with
  | nil => exact stateIndep_pure init
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact stateIndep_bind (hf x init) fun r => by
      cases r with
      | done b => exact stateIndep_pure b
      | yield b => exact ih b

private theorem stateIndep_forIn_range {β : Type} (r : Std.Legacy.Range) (init : β) (f : ℕ → β → BM (ForInStep β))
    (hf : ∀ x b, StateIndep (f x b)) : StateIndep (forIn (m := BM) r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact stateIndep_forIn_list _ init f hf

private theorem stateIndep_forIn_array {α β : Type} (xs : Array α) (init : β) (f : α → β → BM (ForInStep β))
    (hf : ∀ x b, StateIndep (f x b)) : StateIndep (forIn (m := BM) xs init f) := by
  rw [← Array.forIn_toList]
  exact stateIndep_forIn_list xs.toList init f hf

/-- Helper: if at most one position `p0` in `xs` (with `xs.Nodup`) places `v` at a `.forward` role,
then loop 1 of `finishTailK` pushes onto `fwds[v]` at most once. -/
private theorem fwds_size_le_one (w : ℕ) (s : St) (v p0 : ℕ) (hv : v < s.producer.size)
    (xs : List ℕ) (hnd : xs.Nodup) (init : Array ℕ × Array (Array ℕ)) (hsz : init.2.size = s.producer.size)
    (huniq : ∀ p ∈ xs, s.cell.getD p 0 = v →
      (s.regions.getD (s.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward = .forward → p = p0)
    {st st' : St} {res : Array ℕ × Array (Array ℕ)}
    (hrun : (forIn (m := BM) xs init fun p st => do
      let v' := s.cell.getD p 0
      let mut slotEnd := st.1; let mut fwds := st.2
      if v' != NONE then
        match (s.regions.getD (s.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward with
        | .forward => fwds := fwds.modify v' (·.push p)
        | .expr _ =>
          need (s.producer.getD v' 0 != NONE) s!"free value {v'} placed at slot {p}"
          need (slotEnd.getD v' 0 == NONE) s!"value {v'} placed at two slots"
          slotEnd := slotEnd.set! v' p
        | .port _ => throw s!"a value placed at port {p}"
        need ((s.readByRow.getD (s.rowRegion.getD (p / w) 0) #[]).getD (p % w) false)
          s!"value {v'} placed at {p}, which no formula of the row reads"
      pure (ForInStep.yield (slotEnd, fwds))).run st = .ok (res, st')) :
    (res.2.getD v #[]).size ≤ (init.2.getD v #[]).size + (if p0 ∈ xs then 1 else 0) := by
  induction xs generalizing init st with
  | nil =>
    simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩; simp
  | cons p xs ih =>
    rw [List.forIn_cons, StateT.run_bind] at hrun
    rw [List.nodup_cons] at hnd
    have huniq_xs : ∀ q ∈ xs, s.cell.getD q 0 = v →
        (s.regions.getD (s.rowRegion.getD (q / w) 0) default).roles.getD (q % w) .forward = .forward → q = p0 :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    by_cases hne : (s.cell.getD p 0 != NONE) = true
    · simp only [hne, ↓reduceIte] at hrun
      cases hf : (s.regions.getD (s.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward with
      | port _ =>
        simp only [hf, bm_run_bind, bm_run_throw, except_bind_error] at hrun; cases hrun
      | expr _ =>
        simp only [hf, bm_run_bind, bm_run_need] at hrun
        cases h1 : (s.producer.getD (s.cell.getD p 0) 0 != NONE) <;> simp only [h1, Bool.false_eq_true, ↓reduceIte, except_bind_error] at hrun
        · cases hrun
        · cases h2 : (init.1.getD (s.cell.getD p 0) 0 == NONE) <;> simp only [h2, Bool.false_eq_true, ↓reduceIte, except_bind_error] at hrun
          · cases hrun
          · cases h3 : ((s.readByRow.getD (s.rowRegion.getD (p / w) 0) #[]).getD (p % w) false) <;> simp only [h3, Bool.false_eq_true, ↓reduceIte, except_bind_error] at hrun
            · cases hrun
            · simp only [bm_run_pure, except_bind_ok] at hrun
              have hle := ih hnd.2 (init.1.set! (s.cell.getD p 0) p, init.2) hsz huniq_xs hrun
              by_cases hmem : p0 ∈ xs
              · have hmem' : p0 ∈ p :: xs := List.mem_cons_of_mem _ hmem
                simp only [hmem, hmem', ↓reduceIte] at hle ⊢; exact hle
              · simp only [hmem, ↓reduceIte] at hle; split_ifs <;> omega
      | forward =>
        simp only [hf, bm_run_bind, bm_run_need] at hrun
        cases h3 : ((s.readByRow.getD (s.rowRegion.getD (p / w) 0) #[]).getD (p % w) false) <;> simp only [h3, Bool.false_eq_true, ↓reduceIte, except_bind_error] at hrun
        · cases hrun
        · simp only [bm_run_pure, except_bind_ok] at hrun
          set fwds' := init.2.modify (s.cell.getD p 0) (·.push p)
          have hsz' : fwds'.size = s.producer.size := by simp [fwds', hsz]
          have hle := ih hnd.2 (init.1, fwds') hsz' huniq_xs hrun
          by_cases hcv : s.cell.getD p 0 = v
          · have hp0 : p = p0 := huniq p List.mem_cons_self hcv hf
            subst hp0
            have hnot : p ∉ xs := hnd.1
            have hmem' : p ∈ p :: xs := List.mem_cons_self
            have hget : fwds'.getD v #[] = (init.2.getD v #[]).push p := by
              dsimp only [fwds']; rw [hcv]
              have hv' : v < init.2.size := hsz ▸ hv
              simp [Array.getD, Array.modify, Array.modifyM, hv']
            simp only [hnot, hmem', ↓reduceIte] at hle ⊢
            rw [hget, Array.size_push] at hle; exact hle
          · have hget : fwds'.getD v #[] = init.2.getD v #[] := by
              dsimp only [fwds']
              rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
              simp [Array.getElem?_modify, ← Array.getD_eq_getD_getElem?, hcv]
            dsimp only at hle; rw [hget] at hle
            by_cases hmem : p0 ∈ xs
            · have hmem' : p0 ∈ p :: xs := List.mem_cons_of_mem _ hmem
              simp only [hmem, hmem', ↓reduceIte] at hle ⊢; exact hle
            · simp only [hmem, ↓reduceIte] at hle; split_ifs <;> omega
    · simp only [hne, Bool.false_eq_true, ↓reduceIte, bm_run_pure, except_bind_ok] at hrun
      have hle := ih hnd.2 init hsz huniq_xs hrun
      by_cases hmem : p0 ∈ xs
      · have hmem' : p0 ∈ p :: xs := List.mem_cons_of_mem _ hmem
        simp only [hmem, hmem', ↓reduceIte] at hle ⊢; exact hle
      · simp only [hmem, ↓reduceIte] at hle; split_ifs <;> omega

/-- Helper: loop 12 of `finishTailK` sets `chains[v]` to `#[producer[v]] ++ fwds[v] ++ #[endOf[v]]` mapped by `fpos`. -/
private theorem chains_size_of_fwds (s : St) (fwds : Array (Array ℕ)) (endOf : Array ℕ) (fpos : ℕ → ℕ)
    (v : ℕ) (hv : v < s.producer.size) (hne : s.producer.getD v 0 ≠ NONE)
    (xs : List ℕ) (hnd : xs.Nodup) (init : Array ℕ × Array (Array ℕ)) (hsz : init.2.size = s.producer.size)
    {st st' : St} {res : Array ℕ × Array (Array ℕ)}
    (hrun : (forIn (m := BM) xs init fun v' st =>
      let chain := fwds.getD v' #[]
      if s.producer.getD v' 0 == NONE then do
        let sigma ← forIn (m := BM) [0:chain.size] st.1 fun k sig =>
          pure (ForInStep.yield (sig.set! (fpos (chain.getD k 0)) (fpos (chain.getD ((k + 1) % chain.size) 0))))
        pure (ForInStep.yield (sigma, st.2.set! v' (chain.map fpos)))
      else do
        let (sig, at_) ← forIn (m := BM) chain (st.1, s.producer.getD v' 0) fun f st' =>
          pure (ForInStep.yield (st'.1.set! (fpos st'.2) (fpos f), f))
        pure (ForInStep.yield (sig.set! (fpos at_) (fpos (endOf.getD v' 0)),
          st.2.set! v' ((#[s.producer.getD v' 0] ++ chain ++ #[endOf.getD v' 0]).map fpos)))).run st = .ok (res, st')) :
    v ∈ xs → (res.2.getD v #[]).size = (fwds.getD v #[]).size + 2 := by
  have hKeep : ∀ (ys : List ℕ) (acc : Array ℕ × Array (Array ℕ)) {sa sb : St} {r : Array ℕ × Array (Array ℕ)},
      v ∉ ys →
      (forIn (m := BM) ys acc fun v' st =>
        let chain := fwds.getD v' #[]
        if s.producer.getD v' 0 == NONE then do
          let sigma ← forIn (m := BM) [0:chain.size] st.1 fun k sig =>
            pure (ForInStep.yield (sig.set! (fpos (chain.getD k 0)) (fpos (chain.getD ((k + 1) % chain.size) 0))))
          pure (ForInStep.yield (sigma, st.2.set! v' (chain.map fpos)))
        else do
          let (sig, at_) ← forIn (m := BM) chain (st.1, s.producer.getD v' 0) fun f st' =>
            pure (ForInStep.yield (st'.1.set! (fpos st'.2) (fpos f), f))
          pure (ForInStep.yield (sig.set! (fpos at_) (fpos (endOf.getD v' 0)),
            st.2.set! v' ((#[s.producer.getD v' 0] ++ chain ++ #[endOf.getD v' 0]).map fpos)))).run sa = .ok (r, sb) →
      r.2.getD v #[] = acc.2.getD v #[] := by
    intro ys; induction ys with
    | nil =>
      intro acc sa sb r _ hr; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, _⟩; rfl
    | cons y ys ihy =>
      intro acc sa sb r hnot hr
      rw [List.mem_cons, not_or] at hnot
      rw [List.forIn_cons, StateT.run_bind] at hr
      by_cases hy : (s.producer.getD y 0 == NONE) = true
      · simp only [hy, ↓reduceIte, StateT.run_bind, forIn_range_bm_pure, except_bind_ok, bm_run_pure] at hr
        have h1 := ihy _ hnot.2 hr
        rw [h1]; dsimp only; exact array_getD_set!_ne _ _ _ _ _ hnot.1
      · simp only [hy, Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at hr
        have hfor : (forIn (m := BM) (fwds.getD y #[]) (acc.1, s.producer.getD y 0) fun f st' =>
            pure (ForInStep.yield (st'.1.set! (fpos st'.2) (fpos f), f))).run sa =
          .ok (Id.run (forIn (fwds.getD y #[]) (acc.1, s.producer.getD y 0) fun f st' =>
            pure (ForInStep.yield (st'.1.set! (fpos st'.2) (fpos f), f))), sa) := by
          rw [← Array.forIn_toList, forIn_list_bm_pure]; congr 1
          simp only [Id.run, Array.forIn_toList]
        rw [hfor, except_bind_ok, bm_run_pure, except_bind_ok] at hr
        have h1 := ihy _ hnot.2 hr
        rw [h1]; dsimp only; exact array_getD_set!_ne _ _ _ _ _ hnot.1
  induction xs generalizing init st with
  | nil => intro hm; cases hm
  | cons y xs ih =>
    intro hmem
    rw [List.nodup_cons] at hnd
    rw [List.forIn_cons, StateT.run_bind] at hrun
    rcases List.mem_cons.mp hmem with rfl | hxs
    · have hne' : (s.producer.getD v 0 == NONE) = false := beq_false_of_ne hne
      simp only [hne', Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at hrun
      have hfor : (forIn (m := BM) (fwds.getD v #[]) (init.1, s.producer.getD v 0) fun f st' =>
          pure (ForInStep.yield (st'.1.set! (fpos st'.2) (fpos f), f))).run st =
        .ok (Id.run (forIn (fwds.getD v #[]) (init.1, s.producer.getD v 0) fun f st' =>
          pure (ForInStep.yield (st'.1.set! (fpos st'.2) (fpos f), f))), st) := by
        rw [← Array.forIn_toList, forIn_list_bm_pure]; congr 1
        simp only [Id.run, Array.forIn_toList]
      rw [hfor, except_bind_ok, bm_run_pure, except_bind_ok] at hrun
      have h1 := hKeep xs _ hnd.1 hrun
      rw [h1]; dsimp only
      rw [array_getD_set!_eq _ _ _ _ (hsz ▸ hv)]
      simp; omega
    · by_cases hy : (s.producer.getD y 0 == NONE) = true
      · simp only [hy, ↓reduceIte, StateT.run_bind, forIn_range_bm_pure, except_bind_ok, bm_run_pure] at hrun
        exact ih hnd.2 _ (by simp [hsz]) hrun hxs
      · simp only [hy, Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at hrun
        have hfor : (forIn (m := BM) (fwds.getD y #[]) (init.1, s.producer.getD y 0) fun f st' =>
            pure (ForInStep.yield (st'.1.set! (fpos st'.2) (fpos f), f))).run st =
          .ok (Id.run (forIn (fwds.getD y #[]) (init.1, s.producer.getD y 0) fun f st' =>
            pure (ForInStep.yield (st'.1.set! (fpos st'.2) (fpos f), f))), st) := by
          rw [← Array.forIn_toList, forIn_list_bm_pure]; congr 1
          simp only [Id.run, Array.forIn_toList]
        rw [hfor, except_bind_ok, bm_run_pure, except_bind_ok] at hrun
        exact ih hnd.2 _ (by simp [hsz]) hrun hxs

private theorem range'_zero_one_eq_range (n : ℕ) : List.range' 0 n 1 = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

/-- `finishTailK` is state-independent on the prefix and depends on `kap` ONLY via `buildKappa`. -/
private theorem finishTailK_spec (w rows : ℕ) (s : St) (kap1 kap2 : Array K)
    {st1 st2 st1' : St} {C1 : Circuit} {V1 : View}
    (h1 : (finishTailK w rows s kap1).run st1 = .ok ((C1, V1), st1')) :
    st1' = st1 ∧
    C1.regions = s.regions ∧
    V1.producerF = s.producer.map (fun p => if p == NONE then NONE else V1.rowMap.getD (p / w) 0 * w + p % w) ∧
    (∀ v < s.producer.size, s.producer.getD v 0 ≠ NONE →
      (∃ p0, ∀ p < rows * w, s.cell.getD p 0 = v →
        (s.regions.getD (s.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward = .forward → p = p0) →
      (V1.chains.getD v #[]).size ≤ 3) ∧
    C1.kappa = buildKappa rows w (fun p => V1.rowMap.getD (p / w) 0 * w + p % w) kap1 ∧
    (finishTailK w rows s kap2).run st2 =
      .ok (({ C1 with kappa := buildKappa rows w (fun p => V1.rowMap.getD (p / w) 0 * w + p % w) kap2 }, V1), st2) := by
  unfold finishTailK at h1 ⊢
  have hStepIndep1 : StateIndep (forIn (m := BM) [0:rows * w] (Array.replicate s.producer.size NONE, Array.replicate s.producer.size #[]) fun p st => do
      let v := s.cell.getD p 0
      let mut slotEnd := st.1; let mut fwds := st.2
      if v != NONE then
        match (s.regions.getD (s.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward with
        | .forward => fwds := fwds.modify v (·.push p)
        | .expr _ =>
          need (s.producer.getD v 0 != NONE) s!"free value {v} placed at slot {p}"
          need (slotEnd.getD v 0 == NONE) s!"value {v} placed at two slots"
          slotEnd := slotEnd.set! v p
        | .port _ => throw s!"a value placed at port {p}"
        need ((s.readByRow.getD (s.rowRegion.getD (p / w) 0) #[]).getD (p % w) false)
          s!"value {v} placed at {p}, which no formula of the row reads"
      pure (ForInStep.yield (slotEnd, fwds))) :=
    stateIndep_forIn_range _ _ _ fun p st => by
      dsimp only
      by_cases hv : (s.cell.getD p 0 != NONE) = true
      · simp only [hv, ↓reduceIte]
        cases ((s.regions.getD (s.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward) with
        | forward => exact stateIndep_bind (stateIndep_need _ _) fun _ => stateIndep_pure _
        | expr _ => exact stateIndep_bind (stateIndep_need _ _) fun _ => stateIndep_bind (stateIndep_need _ _) fun _ => stateIndep_bind (stateIndep_need _ _) fun _ => stateIndep_pure _
        | port _ => exact stateIndep_bind (stateIndep_throw _) fun _ => stateIndep_bind (stateIndep_need _ _) fun _ => stateIndep_pure _
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]; exact stateIndep_pure _
  have hStepIndep2 : StateIndep (forIn (m := BM) [0:rows * w] () fun p _ => do
      let f := (s.regions.getD (s.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward
      let live := match f with
        | .forward => false
        | .expr _ => s.produced.getD p 0 != NONE
        | .port _ => true
      if live then
        for c in f.reads do
          need (s.cell.getD ((p / w) * w + c) 0 != NONE) s!"position {p} reads cell {c}, which holds nothing"
      pure (ForInStep.yield ())) :=
    stateIndep_forIn_range _ _ _ fun p _ => by
      dsimp only
      by_cases hl : (match (s.regions.getD (s.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward with
        | .forward => false | .expr _ => s.produced.getD p 0 != NONE | .port _ => true) = true
      · simp only [hl, ↓reduceIte]
        exact stateIndep_bind (stateIndep_forIn_list _ _ _ fun _ _ => stateIndep_bind (stateIndep_need _ _) fun _ => stateIndep_pure _) fun _ => stateIndep_pure _
      · simp only [hl, Bool.false_eq_true, ↓reduceIte]; exact stateIndep_pure _
  obtain ⟨r1, hr1⟩ := hStepIndep1
  rw [StateT.run_bind, hr1 st1] at h1; rw [StateT.run_bind, hr1 st2]
  cases r1 with | error _ => cases h1 | ok p1 =>
  simp only [Except.map, except_bind_ok] at h1 ⊢
  obtain ⟨r2, hr2⟩ := hStepIndep2
  rw [StateT.run_bind, hr2 st1] at h1; rw [StateT.run_bind, hr2 st2]
  cases r2 with | error _ => cases h1 | ok p2 =>
  simp only [Except.map, except_bind_ok] at h1 ⊢
  have hS3 : StateIndep (forIn (m := BM) s.rowRegion (Array.replicate s.regions.size 0) fun r c => pure (ForInStep.yield (c.modify r (· + 1)))) :=
    stateIndep_forIn_array _ _ _ fun _ _ => stateIndep_pure _
  obtain ⟨r3, hr3⟩ := hS3
  rw [StateT.run_bind, hr3 st1] at h1; rw [StateT.run_bind, hr3 st2]
  cases r3 with | error _ => cases h1 | ok count =>
  simp only [Except.map, except_bind_ok] at h1 ⊢
  obtain ⟨r4, hr4⟩ := stateIndep_liftExcept (padCounts count s.regions)
  rw [StateT.run_bind, hr4 st1] at h1; rw [StateT.run_bind, hr4 st2]
  cases r4 with | error _ => cases h1 | ok padded =>
  simp only [Except.map, except_bind_ok] at h1 ⊢
  have hS5 : StateIndep (forIn (m := BM) [0:padded.size] (#[] : Array (ℕ × ℕ)) fun r wanted => do
      let c := padded.getD r 0
      let wanted ← forIn (m := BM) [0:64] wanted fun bit wanted =>
        if c >>> bit &&& 1 == 1 then pure (ForInStep.yield (wanted.push (bit, r))) else pure (ForInStep.yield wanted)
      pure (ForInStep.yield wanted)) :=
    stateIndep_forIn_range _ _ _ fun r w' => stateIndep_bind (stateIndep_forIn_range _ _ _ fun bit w'' => by
      split <;> exact stateIndep_pure _) fun _ => stateIndep_pure _
  obtain ⟨r5, hr5⟩ := hS5
  rw [StateT.run_bind, hr5 st1] at h1; rw [StateT.run_bind, hr5 st2]
  cases r5 with | error _ => cases h1 | ok wanted0 =>
  simp only [Except.map, except_bind_ok] at h1 ⊢
  set wanted := wanted0.qsort fun a b => a.1 > b.1 || (a.1 == b.1 && a.2 < b.2)
  have hS6 : StateIndep (forIn (m := BM) wanted ((#[] : Array Block), 0, Array.replicate s.regions.size #[]) fun p st =>
      pure (ForInStep.yield (st.1.push ⟨st.2.1, p.1, p.2⟩, st.2.1 + 2 ^ p.1, st.2.2.modify p.2 (·.push (st.2.1, 2 ^ p.1))))) :=
    stateIndep_forIn_array _ _ _ fun _ _ => stateIndep_pure _
  obtain ⟨r6, hr6⟩ := hS6
  rw [StateT.run_bind, hr6 st1] at h1; rw [StateT.run_bind, hr6 st2]
  cases r6 with | error _ => cases h1 | ok p6 =>
  simp only [Except.map, except_bind_ok] at h1 ⊢
  have hS7 : StateIndep (forIn (m := BM) [0:rows] (Array.replicate rows 0, Array.replicate s.regions.size (0, 0)) fun row st =>
      let r := s.rowRegion.getD row 0
      let (b, off) := st.2.getD r (0, 0)
      let (start, len) := (p6.2.2.getD r #[]).getD b (0, 0)
      pure (ForInStep.yield (st.1.set! row (start + off), st.2.set! r (if off + 1 == len then (b + 1, 0) else (b, off + 1))))) :=
    stateIndep_forIn_range _ _ _ fun _ _ => stateIndep_pure _
  obtain ⟨r7, hr7⟩ := hS7
  rw [StateT.run_bind, hr7 st1] at h1; rw [StateT.run_bind, hr7 st2]
  cases r7 with | error _ => cases h1 | ok p7 =>
  simp only [Except.map, except_bind_ok] at h1 ⊢
  set logN := Nat.log2 (nextPow2 (max p6.2.1 1)) + s.logWidth
  set n := 2 ^ logN
  set fpos := fun (p : ℕ) => p7.1.getD (p / w) 0 * w + p % w
  set ports : Array Port := (s.portSrc.map fun (p, source) => (⟨fpos p, source⟩ : Port)).qsort fun a b => a.position < b.position
  have hS8 : StateIndep (forIn (m := BM) [0:ports.size] (List.range n).toArray fun j sigma =>
      pure (ForInStep.yield (sigma.set! (ports.getD j default).position (n + j)))) :=
    stateIndep_forIn_range _ _ _ fun _ _ => stateIndep_pure _
  obtain ⟨r8, hr8⟩ := hS8
  rw [StateT.run_bind, hr8 st1] at h1; rw [StateT.run_bind, hr8 st2]
  cases r8 with | error _ => cases h1 | ok sigma0 =>
  simp only [Except.map, except_bind_ok] at h1 ⊢
  have hS9 : StateIndep (forIn (m := BM) [0:rows * w] (#[] : Array ℕ) fun p freeEnds =>
      if Builder.isExpr ((s.regions.getD (s.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward) &&
          s.cell.getD p 0 == NONE && s.produced.getD p 0 != NONE then
        pure (ForInStep.yield (freeEnds.push p))
      else pure (ForInStep.yield freeEnds)) :=
    stateIndep_forIn_range _ _ _ fun p fe => by
      split <;> exact stateIndep_pure _
  obtain ⟨r9, hr9⟩ := hS9
  rw [StateT.run_bind, hr9 st1] at h1; rw [StateT.run_bind, hr9 st2]
  cases r9 with | error _ => cases h1 | ok freeEnds =>
  simp only [Except.map, except_bind_ok] at h1 ⊢
  have hS10 : StateIndep (forIn (m := BM) [0:s.producer.size] (p1.1, 0) fun v st =>
      if s.producer.getD v 0 != NONE && st.1.getD v 0 == NONE then do
        need (st.2 < freeEnds.size) "as many free ends as values without an end"
        pure (ForInStep.yield (st.1.set! v (freeEnds.getD st.2 0), st.2 + 1))
      else pure (ForInStep.yield st)) :=
    stateIndep_forIn_range _ _ _ fun v st => by
      by_cases hc : (s.producer.getD v 0 != NONE && st.1.getD v 0 == NONE) = true
      · simp only [hc, ↓reduceIte]; exact stateIndep_bind (stateIndep_need _ _) fun _ => stateIndep_pure _
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact stateIndep_pure _
  obtain ⟨r10, hr10⟩ := hS10
  rw [StateT.run_bind, hr10 st1] at h1; rw [StateT.run_bind, hr10 st2]
  cases r10 with | error _ => cases h1 | ok p10 =>
  simp only [Except.map, except_bind_ok] at h1 ⊢
  obtain ⟨r11, hr11⟩ := stateIndep_need (p10.2 == freeEnds.size) "as many free ends as values without an end"
  rw [StateT.run_bind, hr11 st1] at h1; rw [StateT.run_bind, hr11 st2]
  cases r11 with | error _ => cases h1 | ok _ =>
  simp only [Except.map, except_bind_ok] at h1 ⊢
  have hS12 : StateIndep (forIn (m := BM) [0:s.producer.size] (sigma0, Array.replicate s.producer.size #[]) fun v st =>
      let chain := p1.2.getD v #[]
      if s.producer.getD v 0 == NONE then do
        let sigma ← forIn (m := BM) [0:chain.size] st.1 fun k sig =>
          pure (ForInStep.yield (sig.set! (fpos (chain.getD k 0)) (fpos (chain.getD ((k + 1) % chain.size) 0))))
        pure (ForInStep.yield (sigma, st.2.set! v (chain.map fpos)))
      else do
        let (sig, at_) ← forIn (m := BM) chain (st.1, s.producer.getD v 0) fun f st' =>
          pure (ForInStep.yield (st'.1.set! (fpos st'.2) (fpos f), f))
        pure (ForInStep.yield (sig.set! (fpos at_) (fpos (p10.1.getD v 0)),
          st.2.set! v ((#[s.producer.getD v 0] ++ chain ++ #[p10.1.getD v 0]).map fpos)))) :=
    stateIndep_forIn_range _ _ _ fun v st => by
      dsimp only
      by_cases hc : (s.producer.getD v 0 == NONE) = true
      · simp only [hc, ↓reduceIte]
        exact stateIndep_bind (stateIndep_forIn_range _ _ _ fun _ _ => stateIndep_pure _) fun _ => stateIndep_pure _
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact stateIndep_bind (stateIndep_forIn_array _ _ _ fun _ _ => stateIndep_pure _) fun _ => stateIndep_pure _
  obtain ⟨r12, hr12⟩ := hS12
  rw [StateT.run_bind, hr12 st1] at h1; rw [StateT.run_bind, hr12 st2]
  cases r12 with | error _ => cases h1 | ok p12 =>
  simp only [Except.map, except_bind_ok] at h1 ⊢
  -- Now evaluate the final 3 pure loops (`kappa`, `cellF`, `idxF`) cleanly!
  have hEval : ∀ (kap : Array K) (st : St),
      (do
        let mut kappa : Array (ℕ × K) := #[]
        for p in [0:rows * w] do
          let k := kap.getD p 0
          if k != 0 then kappa := kappa.push (fpos p, k)
        kappa := kappa.qsort fun a b => a.1 < b.1
        let producerF := s.producer.map fun p => if p == NONE then NONE else fpos p
        let mut cellF : Array ℕ := Array.replicate n NONE
        for p in [0:rows * w] do
          cellF := cellF.set! (fpos p) (s.cell.getD p 0)
        let mut idxF : Array ℕ := Array.replicate n 0
        for v in [0:s.producer.size] do
          let ch := p12.2.getD v #[]
          let first := if s.producer.getD v 0 == NONE then 0 else 1
          for k in [first:ch.size] do
            idxF := idxF.set! (ch.getD k 0) k
        let circuit : Circuit := ⟨logN, s.logWidth, s.regions, p6.1, p12.1, kappa, ports, s.calls, s.hashed, s.narrow⟩
        return (circuit, (⟨p7.1, producerF, cellF, p12.2, idxF⟩ : View)) : BM (Circuit × View)).run st =
      Except.ok (
        ((⟨logN, s.logWidth, s.regions, p6.1, p12.1, buildKappa rows w fpos kap, ports, s.calls, s.hashed, s.narrow⟩ : Circuit),
         (⟨p7.1,
          s.producer.map fun p => if p == NONE then NONE else fpos p,
          Id.run (forIn [0:rows * w] (Array.replicate n NONE) fun p a => pure (ForInStep.yield (a.set! (fpos p) (s.cell.getD p 0)))),
          p12.2,
          Id.run (forIn [0:s.producer.size] (Array.replicate n 0) fun v a =>
            let ch := p12.2.getD v #[]
            let first := if s.producer.getD v 0 == NONE then 0 else 1
            pure (ForInStep.yield (Id.run (forIn [first:ch.size] a fun k a => pure (ForInStep.yield (a.set! (ch.getD k 0) k))))))⟩ : View)),
        st) := by
    intro kap st
    rw [StateT.run_bind]
    have hkap : (forIn (m := BM) [0:rows * w] (#[] : Array (ℕ × K)) fun p kappa =>
        let k := kap.getD p 0
        if (k != 0) = true then pure (ForInStep.yield (kappa.push (fpos p, k)))
        else pure (ForInStep.yield kappa)).run st = .ok (buildKappaRaw rows w fpos kap, st) := by
      have h1_fn : (fun p (kappa : Array (ℕ × K)) =>
          let k := kap.getD p 0
          if (k != 0) = true then (pure (ForInStep.yield (kappa.push (fpos p, k))) : BM _)
          else pure (ForInStep.yield kappa)) =
        (fun p (kappa : Array (ℕ × K)) =>
          (pure (ForInStep.yield (if kap.getD p 0 != 0 then kappa.push (fpos p, kap.getD p 0) else kappa)) : BM _)) := by
        funext p kappa; dsimp only; cases (kap.getD p 0 != 0) <;> rfl
      have h2_fn : (fun p (kappa : Array (ℕ × K)) =>
          let k := kap.getD p 0
          if (k != 0) = true then (pure (ForInStep.yield (kappa.push (fpos p, k))) : Id _)
          else pure (ForInStep.yield kappa)) =
        (fun p (kappa : Array (ℕ × K)) =>
          (pure (ForInStep.yield (if kap.getD p 0 != 0 then kappa.push (fpos p, kap.getD p 0) else kappa)) : Id _)) := by
        funext p kappa; dsimp only; cases (kap.getD p 0 != 0) <;> rfl
      rw [h1_fn, forIn_range_bm_pure]
      congr 2; unfold buildKappaRaw; rw [h2_fn]
    rw [hkap, except_bind_ok]; dsimp only
    rw [StateT.run_bind, forIn_range_bm_pure, except_bind_ok]; dsimp only
    rw [StateT.run_bind]
    have hidx : (forIn (m := BM) [0:s.producer.size] (Array.replicate n 0) fun v idxF => do
        let ch := p12.2.getD v #[]
        let first := if s.producer.getD v 0 == NONE then 0 else 1
        let idxF ← forIn (m := BM) [first:ch.size] idxF fun k a => pure (ForInStep.yield (a.set! (ch.getD k 0) k))
        pure (ForInStep.yield idxF)).run st =
      .ok (Id.run (forIn [0:s.producer.size] (Array.replicate n 0) fun v a =>
        let ch := p12.2.getD v #[]
        let first := if s.producer.getD v 0 == NONE then 0 else 1
        pure (ForInStep.yield (Id.run (forIn [first:ch.size] a fun k a => pure (ForInStep.yield (a.set! (ch.getD k 0) k)))))), st) := by
      have hAuxI : ∀ (xs : List ℕ) (init : Array ℕ),
          (forIn (m := BM) xs init fun v idxF => do
            let ch := p12.2.getD v #[]
            let first := if s.producer.getD v 0 == NONE then 0 else 1
            let idxF ← forIn (m := BM) [first:ch.size] idxF fun k a => pure (ForInStep.yield (a.set! (ch.getD k 0) k))
            pure (ForInStep.yield idxF)).run st =
          .ok (Id.run (forIn xs init fun v a =>
            let ch := p12.2.getD v #[]
            let first := if s.producer.getD v 0 == NONE then 0 else 1
            pure (ForInStep.yield (Id.run (forIn [first:ch.size] a fun k a => pure (ForInStep.yield (a.set! (ch.getD k 0) k)))))), st) := by
        intro xs; induction xs with
        | nil => intro init; rfl
        | cons v xs ih =>
          intro init
          simp only [List.forIn_cons, StateT.run_bind, forIn_range_bm_pure, except_bind_ok, bm_run_pure, Id.run_bind]
          exact ih _
      rw [Std.Legacy.Range.forIn_eq_forIn_range', hAuxI]
      congr 1; simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range']
    rw [hidx, except_bind_ok, bm_run_pure]; rfl
  rw [hEval kap1 st1] at h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h1
  rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
  rw [hEval kap2 st2]
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  intro v hv hne ⟨p0, huniq⟩
  have hrg1 : List.range' ([0:rows * w] : Std.Legacy.Range).start ([0:rows * w] : Std.Legacy.Range).size ([0:rows * w] : Std.Legacy.Range).step = List.range (rows * w) := by
    simpa [Std.Legacy.Range.size] using range'_zero_one_eq_range (rows * w)
  have hr1_run := hr1 st1
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg1] at hr1_run
  have hfw := fwds_size_le_one w s v p0 hv (List.range (rows * w)) List.nodup_range _ (by simp)
    (fun p hp => huniq p (List.mem_range.mp hp)) hr1_run
  have hinit0 : ((Array.replicate s.producer.size NONE, Array.replicate s.producer.size (#[] : Array ℕ)).2.getD v #[]).size = 0 := by
    simp [Array.getD, hv]
  have hfw1 : (p1.2.getD v #[]).size ≤ 1 := by
    rw [hinit0] at hfw; split_ifs at hfw <;> omega
  have hrg12 : List.range' ([0:s.producer.size] : Std.Legacy.Range).start ([0:s.producer.size] : Std.Legacy.Range).size ([0:s.producer.size] : Std.Legacy.Range).step = List.range s.producer.size := by
    simpa [Std.Legacy.Range.size] using range'_zero_one_eq_range s.producer.size
  have hr12_run := hr12 st1
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg12] at hr12_run
  have hch := chains_size_of_fwds s p1.2 p10.1 fpos v hv hne (List.range s.producer.size) List.nodup_range _ (by simp)
    hr12_run (List.mem_range.mpr hv)
  dsimp only
  omega

private theorem finishTail_eq_of_skel {w rows : ℕ} {s1 s2 st1' : St} {C1 : Circuit} {V1 : View}
    (hsk : s1.skel = s2.skel)
    (h1 : (finishTailK w rows s1 s1.kappa).run s1 = .ok ((C1, V1), st1')) :
    st1' = s1 ∧
    C1.regions = s1.regions ∧
    V1.producerF = s1.producer.map (fun p => if p == NONE then NONE else V1.rowMap.getD (p / w) 0 * w + p % w) ∧
    (∀ v < s1.producer.size, s1.producer.getD v 0 ≠ NONE →
      (∃ p0, ∀ p < rows * w, s1.cell.getD p 0 = v →
        (s1.regions.getD (s1.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward = .forward → p = p0) →
      (V1.chains.getD v #[]).size ≤ 3) ∧
    C1.kappa = buildKappa rows w (fun p => V1.rowMap.getD (p / w) 0 * w + p % w) s1.kappa ∧
    (finishTailK w rows s2 s2.kappa).run s2 =
      .ok (({ C1 with kappa := buildKappa rows w (fun p => V1.rowMap.getD (p / w) 0 * w + p % w) s2.kappa }, V1), s2) := by
  have heq : finishTailK w rows s2 s2.kappa = finishTailK w rows s1 s2.kappa := by
    cases s1; cases s2; simp only [St.skel, St.mk.injEq, true_and] at hsk
    rcases hsk with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  rw [heq]
  exact finishTailK_spec w rows s1 s1.kappa s2.kappa h1

/-! ## Raw simulation of `RecCircuit.finish` -/

/-- Relational simulation of `RecCircuit.finish` before applying `fpos` injectivity. -/
theorem sim_finish_raw {Z : List ℕ} {s1 s2 s1' : St} {C1 : Circuit} {V1 : View}
    (hI : Inv Z s1) (hR : StRel Z s1 s2) (hK : KLive s1)
    (h1 : finish.run s1 = .ok ((C1, V1), s1')) (hlt : s1'.producer.size < NONE) :
    let fpos := fun p => V1.rowMap.getD (p / 16) 0 * 16 + p % 16
    ∃ s2', finish.run s2 = .ok (({ C1 with kappa := buildKappa s1'.rowRegion.size 16 fpos s2'.kappa }, V1), s2') ∧
      Inv Z s1' ∧ StRel Z s1' s2' ∧ KLive s1' ∧ ProducedMono s1 s1' ∧
      (∀ p < s1'.rowRegion.size * 16, s1'.kappa.getD p 0 ≠ 0 → s1'.produced.getD p 0 ≠ NONE) ∧
      C1.kappa = buildKappa s1'.rowRegion.size 16 fpos s1'.kappa ∧
      s1'.rowRegion = s1.rowRegion ∧ s1'.regions = s1.regions ∧ s1'.cell = s1.cell ∧
      (∀ v < s1.producer.size, s1'.producer.getD v NONE = s1.producer.getD v NONE) ∧
      C1.regions = s1'.regions ∧
      V1.producerF = s1'.producer.map (fun p => if p == NONE then NONE else fpos p) ∧
      (∀ v < s1'.producer.size, s1'.producer.getD v 0 ≠ NONE →
        (∃ p0, ∀ p < s1'.rowRegion.size * 16, s1'.cell.getD p 0 = v → s1'.formulaAtRaw p = .forward → p = p0) →
        (V1.chains.getD v #[]).size ≤ 3) := by
  unfold finish finish.width' at h1
  rw [bm_run_bind, bm_run_bind, bm_run_get] at h1; dsimp only at h1
  rw [bm_run_pure] at h1; dsimp only at h1
  rw [bm_run_bind, bm_run_get] at h1; dsimp only at h1
  have hw1 : 2 ^ s1.logWidth = 16 := by rw [hI.logW]; decide
  have hw2 : 2 ^ s2.logWidth = 16 := by rw [← skel_logWidth hR.skel, hI.logW]; decide
  rw [hw1] at h1
  rw [StateT.run_bind] at h1
  cases hp : (forIn (m := BM) [0:s1.rowRegion.size * 16] () fun p _ => do
      let f := (s1.regions.getD (s1.rowRegion.getD (p / 16) 0) default).roles.getD (p % 16) .forward
      if f.isPort then need (s1.portSrc.any (·.1 == p)) s!"port at {p} has no source"
      pure (ForInStep.yield ())).run s1 with
  | error _ => rw [hp, except_bind_error] at h1; cases h1
  | ok pp =>
    rw [hp, except_bind_ok] at h1
    obtain ⟨hpp_eq, hp2⟩ := portCheckLoop_spec s1.rowRegion.size 16 s1 s2 hR.skel hp
    rw [hpp_eq] at h1
    rw [StateT.run_bind] at h1
    cases hj : (forIn (m := BM) [0:s1.rowRegion.size * 16] () fun p _ => do
        let s : St ← get
        if Builder.isExpr ((s.regions.getD (s.rowRegion.getD (p / 16) 0) default).roles.getD (p % 16) .forward) &&
            s.produced.getD p 0 == NONE && s.cell.getD p 0 != NONE then
          let v ← Builder.newValue p
          modify fun s => { s with produced := s.produced.set! p v }
        pure (ForInStep.yield ())).run s1 with
    | error _ => rw [hj, except_bind_error] at h1; cases h1
    | ok pj =>
      rcases pj with ⟨_, sj⟩
      rw [hj, except_bind_ok] at h1
      rw [StateT.run_bind, bm_run_get, except_bind_ok] at h1; dsimp only at h1
      have hTail1 : (finishTailK 16 s1.rowRegion.size sj sj.kappa).run sj = .ok ((C1, V1), s1') := h1
      have hs1'_eq : s1' = sj := (finishTailK_spec 16 s1.rowRegion.size sj sj.kappa sj.kappa (st2 := sj) hTail1).1
      subst hs1'_eq
      obtain ⟨s2j, hj2, hIj, hRj, hKj, hpmj, hrr_eq, hreg_eq, hcel_eq, hpr_eq, hjunk⟩ := junkLoop_spec s1.rowRegion.size hI hR hK hj hlt
      obtain ⟨_, hC1reg, hV1pf, hCh3, hC1kap, hTail2⟩ := finishTail_eq_of_skel hRj.skel hTail1
      have hrr_sz : s1'.rowRegion.size = s1.rowRegion.size := by rw [hrr_eq]
      have hKL : ∀ p < s1'.rowRegion.size * 16, s1'.kappa.getD p 0 ≠ 0 → s1'.produced.getD p 0 ≠ NONE := by
        intro p hp hkne
        have hpk : p < s1'.kappa.size := by rw [hIj.kSize]; exact hp
        obtain ⟨hex, hor⟩ := hKj.kLive p hpk hkne
        rcases hor with hne | hcel
        · exact hne
        · exact hjunk p (hrr_sz ▸ hp) (hIj.pSize ▸ hp) hex hcel
      refine ⟨s2j, ?_, hIj, hRj, hKj, hpmj, hKL, by rw [hrr_sz]; exact hC1kap, hrr_eq, hreg_eq, hcel_eq, hpr_eq, hC1reg, hV1pf, ?_⟩
      · unfold finish finish.width'
        rw [bm_run_bind, bm_run_bind, bm_run_get]; dsimp only
        rw [bm_run_pure]; dsimp only
        rw [bm_run_bind, bm_run_get]; dsimp only
        have hrr2 : s2.rowRegion.size = s1.rowRegion.size := by rw [skel_rowRegion hR.skel]
        rw [hw2, hrr2]
        rw [StateT.run_bind, hp2, except_bind_ok]
        rw [StateT.run_bind, hj2, except_bind_ok]
        rw [StateT.run_bind, bm_run_get, except_bind_ok]; dsimp only
        rw [hrr_sz]; exact hTail2
      · intro v hv hne ⟨p0, huniq⟩
        refine hCh3 v hv hne ⟨p0, fun p hp hcel hfm => ?_⟩
        have hw1' : 2 ^ s1'.logWidth = 16 := by rw [hIj.logW]; decide
        exact huniq p (hrr_sz.symm ▸ hp) hcel (by rw [St.formulaAtRaw, hw1']; exact hfm)

/-! ## `buildKappa` filtering under `fpos` injectivity -/

/-- When `fpos` is injective on `{ p < rows * 16 | s1.produced[p] ≠ NONE }` and every `z ∈ Z`
lies in that set, `buildKappa` on `s2.kappa` equals `(buildKappa on s1.kappa).filter (!Zf.contains ·.1)`. -/
theorem buildKappa_filter {Z : List ℕ} {s1 s2 : St} {fpos : ℕ → ℕ}
    (hR : StRel Z s1 s2)
    (hKL : ∀ p < s1.rowRegion.size * 16, s1.kappa.getD p 0 ≠ 0 → s1.produced.getD p 0 ≠ NONE)
    (hZin : ∀ z ∈ Z, z < s1.rowRegion.size * 16 ∧ s1.produced.getD z 0 ≠ NONE)
    (hInj : ∀ p1 p2, p1 < s1.rowRegion.size * 16 → p2 < s1.rowRegion.size * 16 →
      s1.produced.getD p1 0 ≠ NONE → s1.produced.getD p2 0 ≠ NONE → fpos p1 = fpos p2 → p1 = p2) :
    buildKappa s1.rowRegion.size 16 fpos s2.kappa =
      (buildKappa s1.rowRegion.size 16 fpos s1.kappa).filter fun e => !(Z.map fpos).contains e.1 := by
  set rows := s1.rowRegion.size
  set Zf := Z.map fpos
  have hRaw : ∀ (xs : List ℕ) (acc1 acc2 : Array (ℕ × K)),
      (∀ p ∈ xs, p < rows * 16) →
      xs.Nodup →
      acc2 = acc1.filter (fun e => !Zf.contains e.1) →
      (acc1.toList.map Prod.fst).Nodup →
      (∀ e ∈ acc1.toList, ∃ p < rows * 16, p ∉ xs ∧ s1.produced.getD p 0 ≠ NONE ∧ e.1 = fpos p) →
      let r1 := Id.run (forIn xs acc1 fun p kap =>
        let k := s1.kappa.getD p 0
        if k != 0 then pure (ForInStep.yield (kap.push (fpos p, k))) else pure (ForInStep.yield kap))
      let r2 := Id.run (forIn xs acc2 fun p kap =>
        let k := s2.kappa.getD p 0
        if k != 0 then pure (ForInStep.yield (kap.push (fpos p, k))) else pure (ForInStep.yield kap))
      r2 = r1.filter (fun e => !Zf.contains e.1) ∧ (r1.toList.map Prod.fst).Nodup := by
    intro xs; induction xs with
    | nil =>
      intro acc1 acc2 _ _ heq hnd _
      exact ⟨heq, hnd⟩
    | cons p xs ih =>
      intro acc1 acc2 hlt hnd_xs heq hnd_a hmem
      simp only [List.forIn_cons, Id.run_bind]
      have hp_lt : p < rows * 16 := hlt p List.mem_cons_self
      have hxs_lt : ∀ q ∈ xs, q < rows * 16 := fun q hq => hlt q (List.mem_cons_of_mem _ hq)
      rw [List.nodup_cons] at hnd_xs
      have hkv := hR.kval p
      by_cases hZ : Z.contains p = true
      · simp only [hZ, ↓reduceIte] at hkv
        have hZf_mem : fpos p ∈ Zf := List.mem_map.mpr ⟨p, List.contains_iff_mem.mp hZ, rfl⟩
        have hk2 : (s2.kappa.getD p 0 != 0) = false := by simp [hkv]
        simp only [hk2, Bool.false_eq_true, ↓reduceIte]
        by_cases hk1 : (s1.kappa.getD p 0 != 0) = true
        · simp only [hk1, ↓reduceIte]
          have hne1 : s1.kappa.getD p 0 ≠ 0 := by simpa [bne_iff_ne] using hk1
          have hprod_p : s1.produced.getD p 0 ≠ NONE := hKL p hp_lt hne1
          have hfp_not : fpos p ∉ acc1.toList.map Prod.fst := by
            intro hin
            obtain ⟨e, he, hfe⟩ := List.mem_map.mp hin
            obtain ⟨q, hqlt, hqnot, hqprod, hqeq⟩ := hmem e he
            have hpq : q = p := hInj q p hqlt hp_lt hqprod hprod_p (hqeq.symm.trans hfe)
            exact hqnot (hpq ▸ List.mem_cons_self)
          refine ih (acc1.push (fpos p, s1.kappa.getD p 0)) acc2 hxs_lt hnd_xs.2 ?_ ?_ ?_
          · rw [heq, Array.filter_push]; simp [hZf_mem]
          · simp only [Array.toList_push, List.map_append, List.map_singleton, List.nodup_append, List.nodup_singleton,
              List.mem_singleton, forall_eq]
            exact ⟨hnd_a, trivial, fun a ha heq' => hfp_not (heq' ▸ ha)⟩
          · intro e he
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · obtain ⟨q, hq1, hq2, hq3, hq4⟩ := hmem e he
              exact ⟨q, hq1, fun hqx => hq2 (List.mem_cons_of_mem _ hqx), hq3, hq4⟩
            · exact ⟨p, hp_lt, hnd_xs.1, hprod_p, rfl⟩
        · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
          exact ih acc1 acc2 hxs_lt hnd_xs.2 heq hnd_a fun e he => by
            obtain ⟨q, hq1, hq2, hq3, hq4⟩ := hmem e he
            exact ⟨q, hq1, fun hqx => hq2 (List.mem_cons_of_mem _ hqx), hq3, hq4⟩
      · have hZ' : Z.contains p = false := Bool.eq_false_iff.mpr hZ
        simp only [hZ', Bool.false_eq_true, ↓reduceIte] at hkv
        by_cases hk1 : (s1.kappa.getD p 0 != 0) = true
        · simp only [hk1, ↓reduceIte, hkv]
          have hne1 : s1.kappa.getD p 0 ≠ 0 := by simpa [bne_iff_ne] using hk1
          have hprod_p : s1.produced.getD p 0 ≠ NONE := hKL p hp_lt hne1
          have hZf_notmem : fpos p ∉ Zf := by
            intro hin
            obtain ⟨z, hz, hfz⟩ := List.mem_map.mp hin
            obtain ⟨hzlt, hzprod⟩ := hZin z hz
            have hzp : z = p := hInj z p hzlt hp_lt hzprod hprod_p hfz
            exact hZ (List.contains_iff_mem.mpr (hzp ▸ hz))
          have hfp_not : fpos p ∉ acc1.toList.map Prod.fst := by
            intro hin
            obtain ⟨e, he, hfe⟩ := List.mem_map.mp hin
            obtain ⟨q, hqlt, hqnot, hqprod, hqeq⟩ := hmem e he
            have hpq : q = p := hInj q p hqlt hp_lt hqprod hprod_p (hqeq.symm.trans hfe)
            exact hqnot (hpq ▸ List.mem_cons_self)
          refine ih (acc1.push (fpos p, s1.kappa.getD p 0)) (acc2.push (fpos p, s1.kappa.getD p 0)) hxs_lt hnd_xs.2 ?_ ?_ ?_
          · rw [heq, Array.filter_push]; simp [hZf_notmem]
          · simp only [Array.toList_push, List.map_append, List.map_singleton, List.nodup_append, List.nodup_singleton,
              List.mem_singleton, forall_eq]
            exact ⟨hnd_a, trivial, fun a ha heq' => hfp_not (heq' ▸ ha)⟩
          · intro e he
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · obtain ⟨q, hq1, hq2, hq3, hq4⟩ := hmem e he
              exact ⟨q, hq1, fun hqx => hq2 (List.mem_cons_of_mem _ hqx), hq3, hq4⟩
            · exact ⟨p, hp_lt, hnd_xs.1, hprod_p, rfl⟩
        · have hk2 : (s2.kappa.getD p 0 != 0) = false := by rw [hkv]; exact Bool.eq_false_iff.mpr hk1
          simp only [hk1, hk2, Bool.false_eq_true, ↓reduceIte]
          exact ih acc1 acc2 hxs_lt hnd_xs.2 heq hnd_a fun e he => by
            obtain ⟨q, hq1, hq2, hq3, hq4⟩ := hmem e he
            exact ⟨q, hq1, fun hqx => hq2 (List.mem_cons_of_mem _ hqx), hq3, hq4⟩
  have hrg : List.range' ([0:rows * 16] : Std.Legacy.Range).start ([0:rows * 16] : Std.Legacy.Range).size ([0:rows * 16] : Std.Legacy.Range).step = List.range (rows * 16) := by
    simpa [Std.Legacy.Range.size] using range'_zero_one_eq_range (rows * 16)
  have h12 := hRaw (List.range (rows * 16)) #[] #[] (fun _ hp => List.mem_range.mp hp) List.nodup_range rfl List.nodup_nil (fun _ h => by cases h)
  have hRawEq : buildKappaRaw rows 16 fpos s2.kappa = (buildKappaRaw rows 16 fpos s1.kappa).filter (fun e => !Zf.contains e.1) := by
    simpa only [buildKappaRaw, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', hrg] using h12.1
  have hRawNd : ((buildKappaRaw rows 16 fpos s1.kappa).toList.map Prod.fst).Nodup := by
    simpa only [buildKappaRaw, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', hrg] using h12.2
  unfold buildKappa
  rw [hRawEq]
  exact qsort_filter_of_nodup Prod.fst (buildKappaRaw rows 16 fpos s1.kappa) (fun x => !Zf.contains x) hRawNd

/-- End-to-end relational theorem for `RecCircuit.finish` with `fpos` injectivity. -/
theorem sim_finish {Z : List ℕ} {s1 s2 s1' : St} {C1 : Circuit} {V1 : View}
    (hI : Inv Z s1) (hR : StRel Z s1 s2) (hK : KLive s1)
    (h1 : finish.run s1 = .ok ((C1, V1), s1')) (hlt : s1'.producer.size < NONE)
    (hZin : ∀ z ∈ Z, z < s1'.rowRegion.size * 16 ∧ s1'.produced.getD z 0 ≠ NONE)
    (hInj : ∀ p1 p2, p1 < s1'.rowRegion.size * 16 → p2 < s1'.rowRegion.size * 16 →
      s1'.produced.getD p1 0 ≠ NONE → s1'.produced.getD p2 0 ≠ NONE →
      V1.rowMap.getD (p1 / 16) 0 * 16 + p1 % 16 = V1.rowMap.getD (p2 / 16) 0 * 16 + p2 % 16 → p1 = p2) :
    let fpos := fun p => V1.rowMap.getD (p / 16) 0 * 16 + p % 16
    ∃ s2', finish.run s2 =
      .ok (({ C1 with kappa := C1.kappa.filter fun e => !(Z.map fpos).contains e.1 }, V1), s2') ∧
      Inv Z s1' ∧ StRel Z s1' s2' ∧ KLive s1' ∧ ProducedMono s1 s1' ∧
      s1'.rowRegion = s1.rowRegion ∧ s1'.regions = s1.regions ∧ s1'.cell = s1.cell ∧
      (∀ v < s1.producer.size, s1'.producer.getD v NONE = s1.producer.getD v NONE) ∧
      C1.regions = s1'.regions ∧
      V1.producerF = s1'.producer.map (fun p => if p == NONE then NONE else fpos p) ∧
      (∀ v < s1'.producer.size, s1'.producer.getD v 0 ≠ NONE →
        (∃ p0, ∀ p < s1'.rowRegion.size * 16, s1'.cell.getD p 0 = v → s1'.formulaAtRaw p = .forward → p = p0) →
        (V1.chains.getD v #[]).size ≤ 3) := by
  obtain ⟨s2', h2, hI', hR', hK', hpm', hKL, hC1k, hrr, hreg, hcel, hpr, hC1reg, hV1pf, hCh3⟩ := sim_finish_raw hI hR hK h1 hlt
  have hflt := buildKappa_filter hR' hKL hZin hInj
  rw [← hC1k] at hflt
  rw [hflt] at h2
  exact ⟨s2', h2, hI', hR', hK', hpm', hrr, hreg, hcel, hpr, hC1reg, hV1pf, hCh3⟩

end IvSim

end RecCircuit
