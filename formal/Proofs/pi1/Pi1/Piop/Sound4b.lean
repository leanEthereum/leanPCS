-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Piop.Sound4a

@[expose] public section

/-!
# π1-rec4's PIOP is round-by-round sound

**`uniPiopK4 hT I BR hzb hpolys n0 : RbrPiop (rec4Rounds n0 κ I.nV np) St Stk`**: the states `uniSK4`, `uniPreK4`,
`uniErrK4`, round by round: round `0` the bus's error and Flock's first round's; Flock's rounds and the batch's
π1-rec3's; `C2`'s the identities' Schwartz–Zippel at `t` (`degSum + degBad`) and the bad sets of `f_0 … f_3`
(`4 · 15`); the values' the two combinations (`nRel − 1 + 2`) and the bad sets of `f_4, f_5` (`2 · 15`), the
challenges of a wide draw independent (`Pi1.Rounds.Draws`). The identity model's merge polynomial and identities are
read off Flock's front only (`hzb`, `hpolys`).
-/

namespace Pi1.Piop

open LeanVM.Parameters Pi1.Rounds Pi1.Flock Finset LeanPcs.Field
open Pi1.Flock.Keccak (stateOfK kBad3 HitInK HitRoundK dBound3K)
open scoped ENNReal
open Pi1.Rounds (prEvent_draws_take prEvent_draws_drop prEvent_draws_fubini)

section States

variable {F : KeccakVm.KeccakFlockSpec} {St : Type} {rel : St → Stk → Prop} {κ : ℕ} (hT : Keccak.TerminalSpecK F)
  {np : ℕ}
  (I : UniIdsK3 F rel (kFlockRbr3 F hT κ) np) (BR : PairBatch np)

section Sound

variable (hzb : ∀ (fd : Done) (x y : UMsg × List E), fd.length = flockEnd κ → I.zb (fd ++ [x]) = I.zb (fd ++ [y]))
  (hpolys : ∀ (s : St) (c1 : Stk) (ch : List E) (fd : Done) (x y : UMsg × List E) (c2 : Stk),
    fd.length = flockEnd κ → I.polys s c1 ch (fd ++ [x]) c2 = I.polys s c1 ch (fd ++ [y]) c2)

/-- **The identities' and the merge polynomial's Schwartz–Zippel at `t`**: some of them nonzero and vanishing at the
first draw has probability at most `(degSum + degBad) / |E|`. -/
theorem c2_root_le (s : St) (c1 : Stk) (ch : List E) (vf : Done) (sl : List E) (c2 : Stk) :
    Pr{let c ← Pi1.Rounds.draws E (4 + 1)}[∃ P ∈ I.polys s c1 ch (vf ++ [((none, sl), [])]) c2 ++
      [I.zb (vf ++ [((none, sl), [])])], P ≠ 0 ∧ P.eval ((c.take 1).headD 0) = 0] ≤
      ((I.degSum + I.degBad : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
  rw [show (4 + 1 : ℕ) = 1 + 4 from rfl, prEvent_draws_take 1 4 (fun x => ∃ P ∈ I.polys s c1 ch
    (vf ++ [((none, sl), [])]) c2 ++ [I.zb (vf ++ [((none, sl), [])])], P ≠ 0 ∧ P.eval (x.headD 0) = 0)]
  refine (prEvent_root_le _).trans (ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _)
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  exact Nat.add_le_add (I.deg_le s c1 ch _ c2) (I.zb_deg _)

/-- **The ring map's first four bad sets** are hit with probability at most `60 / |E|`, after Flock's front `vf`. -/
theorem c2_hit_le (c1 : Stk) {vf : Done} (hvf : vf.length = flockEnd κ) (sl : List E) :
    Pr{let c ← Pi1.Rounds.draws E (4 + 1)}[∃ i < (c.drop 1).length, (c.drop 1).getD i 0 ∈
      kBad3 F κ (I.qf c1) vf (none, sl) ((c.drop 1).take i)] ≤ ((60 : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
  rw [show (4 + 1 : ℕ) = 1 + 4 from rfl, prEvent_draws_drop 1 4 (fun y => ∃ i < y.length, y.getD i 0 ∈
    kBad3 F κ (I.qf c1) vf (none, sl) (y.take i))]
  have h := Pi1.Flock.Uni.prob_hit_le 3 (kBad3 F κ (I.qf c1) vf (none, sl)) (fun _ => 15) fun pre =>
    (Keccak.card_kBad3 F κ _ _ _ pre).trans (by rw [hvf]; exact dBound3K_le_15 _ _ (by omega))
  have h60 : (∑ _i ∈ range (3 + 1), (15 : ℕ)) = 60 := by simp
  rw [h60] at h
  exact h

include hzb hpolys in
/-- **`C2`'s round, `t` and `f_0 … f_3`**: the identities' Schwartz–Zippel and the merge polynomial at `t`, the
ring map's first four bad sets. -/
theorem uniSoundK4_c2 (s : St) (p : Op Stk) (hp : p.length = flockEnd κ) (m : Option Stk × List E) :
    Pr{let c ← Pi1.Rounds.draws E (4 + 1)}[¬ uniPreK4 hT I BR s p m ∧ uniPostK4 hT I BR s p m c] ≤
      ((I.degSum + I.degBad : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) + ((60 : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
  have hpre : uniPreK4 hT I BR s p m ↔ ∃ c1 c2, (rd p 0).1.1 = some c1 ∧ m.1 = some c2 ∧
      (∀ P ∈ I.polys s c1 ((rd p 0).2.take 3) (vFrontO κ p ++ [((none, m.2.take 64), [])]) c2, P = 0) ∧
      stateOfK F (kBad3 F κ) (I.qf c1) (vFrontO κ p) ∧
        DoneFits (Keccak.kRoundsPre κ Keccak.r0Rec3) (vFrontO κ p) ∧
      (m.2.take 64).length = 64 ∧ Keccak.kTerm κ (Keccak.sampRec3 κ) (vFrontO κ p) (m.2.take 64) = 0 := by
    unfold uniPreK4
    rw [ite_eq_right (by omega), ite_eq_left hp]
  have e0 : ∀ c : List E, rd (p ++ [(m, c)]) 0 = rd p 0 := fun c => rd_append_lt _ _ 0 (by omega)
  have e2 : ∀ c : List E, rd (p ++ [(m, c)]) (flockEnd κ) = (m, c) := fun c => by rw [← hp, rd_append_self]
  have ev : ∀ c : List E, vFrontO κ (p ++ [(m, c)]) = vFrontO κ p := fun c => vFrontO_append p _ (by omega)
  have hpost : ∀ c : List E, uniPostK4 hT I BR s p m c ↔ c2St hT I s (p ++ [(m, c)]) := fun c => by
    unfold uniPostK4 uniSK4
    rw [ite_eq_left (by simp; omega)]
  have hvf : (vFrontO κ p).length = flockEnd κ := length_vFrontO p (by omega)
  rcases h0 : (rd p 0).1.1 with _ | c1
  · refine prEvent_le_of_forall_not _ _ _ fun c ⟨_, hq⟩ => ?_
    obtain ⟨c1, h1, -⟩ := (hpost c).mp hq
    rw [e0, h0] at h1
    cases h1
  rcases hm : m.1 with _ | c2
  · refine prEvent_le_of_forall_not _ _ _ fun c ⟨_, hq⟩ => ?_
    obtain ⟨c1, -, c2, h2, -⟩ := (hpost c).mp hq
    rw [e2, hm] at h2
    cases h2
  generalize hvfd : vFrontO κ p = vf at hpre ev hvf
  generalize hchd : (rd p 0).2.take 3 = ch at hpre
  -- The bad event: a root of the identities or of the merge polynomial at `t`, or a hit of the first four bad sets.
  refine le_trans (prEvent_mono _ _ _ fun c ⟨hn, hq⟩ => ?_) ((prEvent_or_le _ _ _).trans
    (add_le_add (c2_root_le hT I s c1 ch vf (m.2.take 64) c2) (c2_hit_le hT I c1 hvf (m.2.take 64))))
  obtain ⟨c1', h1, c2', h2, hFD, hSL, hFZ, hrest⟩ := (hpost c).mp hq
  rw [e0, h0] at h1
  cases h1
  rw [e2, hm] at h2
  cases h2
  rw [e2, ev, e0, hchd] at hrest
  rw [ev] at hFD hFZ
  rw [e2] at hSL hFZ
  have ht : (c.take 1).headD 0 = c.headD 0 := by cases c <;> rfl
  rcases hrest with hz | ⟨hS, vals, g, hD⟩
  · left
    refine ⟨I.zb (vf ++ [((none, m.2.take 64), [])]), List.mem_append_right _ (List.mem_singleton_self _),
      I.zb_ne _, ?_⟩
    rw [ht, ← hzb vf _ _ hvf]
    exact hz
  · have hev := I.diffs_eval _ _ _ _ _ _ _ hD
    rw [hpolys s c1 ch vf _ ((none, m.2.take 64), []) c2 hvf] at hev
    by_cases hall : ∀ P ∈ I.polys s c1 ch (vf ++ [((none, m.2.take 64), [])]) c2, P = 0
    · right
      have hS0 : ¬ stateOfK F (kBad3 F κ) (I.qf c1) vf := fun hS0 =>
        hn ((hpre).mpr ⟨c1, c2, h0, hm, hall, hS0, hFD, hSL, hFZ⟩)
      have hS0' : ¬ stateOfK F (kBad3 F κ) (I.qf c1) (vf ++ [((none, m.2.take 64), [])]) := fun h =>
        hS0 (state_of_empty (kBad3 F κ) (I.qf c1) h)
      have hS' : stateOfK F (kBad3 F κ) (I.qf c1) (vf ++ [((none, m.2.take 64), [] ++ c.drop 1)]) := by
        rw [List.nil_append]
        exact hS
      obtain ⟨i, hi, hm'⟩ := state_extend (kBad3 F κ) (I.qf c1) (fs := []) hS0' hS'
      rw [List.nil_append] at hm'
      exact ⟨i, hi, hm'⟩
    · left
      push Not at hall
      obtain ⟨P, hP, hP0⟩ := hall
      exact ⟨P, List.mem_append_left _ hP, hP0, by rw [ht]; exact hev P hP⟩

/-- **The post-state at the values' round**, read: `C1`'s and `C2`'s roots, Flock done with its zeros on the front
and `C2`'s round completed by the ring map's last two draws, and the merge polynomial vanishing at `t` or the batch
started with `ρ, λ`. -/
theorem uniPostK4_vals_iff (s : St) (p : Op Stk) (hp : p.length = 29 + κ) (m : Option Stk × List E) (c : List E) :
    uniPostK4 hT I BR s p m c ↔ ∃ c1, (rd p 0).1.1 = some c1 ∧
      ∃ c2, (rd p (flockEnd κ)).1.1 = some c2 ∧
      FlockDoneK3 (kFlockRbr3 F hT κ)
        (vFrontO κ p ++ [((none, (rd p (flockEnd κ)).1.2.take 64), (rd p (flockEnd κ)).2.drop 1 ++ c.drop 2)]) ∧
      (kFlockRbr3 F hT κ).prog.ZerosVanish
        (vFrontO κ p ++ [((none, (rd p (flockEnd κ)).1.2.take 64), (rd p (flockEnd κ)).2.drop 1 ++ c.drop 2)]) [] ∧
      ((I.zb
          (vFrontO κ p ++ [((none, (rd p (flockEnd κ)).1.2.take 64), (rd p (flockEnd κ)).2.drop 1 ++ c.drop 2)])).eval
          (((rd p (flockEnd κ)).2.take 1).headD 0) = 0 ∨
        BR.St (I.prod s c1 ((rd p 0).2.take 3)
            (vFrontO κ p ++ [((none, (rd p (flockEnd κ)).1.2.take 64), (rd p (flockEnd κ)).2.drop 1 ++ c.drop 2)]) c2
            (((rd p (flockEnd κ)).2.take 1).headD 0) m.2 ((c.take 2).headD 0) ((c.take 2).getD 1 0))
          (I.target s c1 ((rd p 0).2.take 3)
            (vFrontO κ p ++ [((none, (rd p (flockEnd κ)).1.2.take 64), (rd p (flockEnd κ)).2.drop 1 ++ c.drop 2)]) c2
            (((rd p (flockEnd κ)).2.take 1).headD 0) m.2 ((c.take 2).headD 0) ((c.take 2).getD 1 0)) []) := by
  have hq30 : 30 + κ ≤ (p ++ [(m, c)]).length := by simp; omega
  have eA : rd (p ++ [(m, c)]) 0 = rd p 0 := rd_append_lt _ _ 0 (by omega)
  have eC : rd (p ++ [(m, c)]) (flockEnd κ) = rd p (flockEnd κ) := rd_append_lt _ _ _ (by omega)
  have eV : rd (p ++ [(m, c)]) (29 + κ) = (m, c) := by rw [← hp, rd_append_self]
  have ev : vFrontO κ (p ++ [(m, c)]) = vFrontO κ p := vFrontO_append p _ (by omega)
  unfold uniPostK4
  rw [uniSK4_ne hT I BR s _ (by simp; omega), uniSK3_ge hT I BR s _ (by rw [length_opT_ge _ hq30]; simp; omega),
    rd_opT_zero, rd_opT_c2 _ hq30, rd_opT_v _ hq30, fdOf_opT_ge _ hq30, brOf_opT _ hq30,
    brOf_of_length _ _ (by simp; omega)]
  simp only [r0Op, lastOp, eA, eC, eV, ev]

/-- **Flock's front, from its completed transcript**: when Flock is done on the front `vf` and `C2`'s round, its
zeros vanishing, `vf` fits the rounds before `C2`'s, the slices are `64` and Flock's terminal check vanishes. -/
theorem front_of_flockDone {vf : Done} (hvf : vf.length = flockEnd κ) {sl g : List E}
    (hFD : FlockDoneK3 (kFlockRbr3 F hT κ) (vf ++ [((none, sl), g)]))
    (hZV : (kFlockRbr3 F hT κ).prog.ZerosVanish (vf ++ [((none, sl), g)]) []) :
    DoneFits (Keccak.kRoundsPre κ Keccak.r0Rec3) vf ∧ sl.length = 64 ∧
      Keccak.kTerm κ (Keccak.sampRec3 κ) vf sl = 0 := by
  have hFD' : DoneFits (Keccak.kRounds κ Keccak.r0Rec3) (vf ++ [((none, sl), g)]) := hFD
  refine ⟨?_, (doneFits_last _ _ _ _ hFD').1.2, ?_⟩
  · have h := doneFits_append_take _ _ _ hFD'
    rwa [Keccak.length_kRoundsPre, ← hvf, List.take_left' rfl] at h
  · have hz := hZV.1 (flockEnd κ) (by simp; omega)
    have htk : (vf ++ [((none, sl), g)]).take (flockEnd κ) = vf := List.take_left' hvf
    rw [htk, show (kFlockRbr3 F hT κ).prog = Keccak.kProgWith κ Keccak.r0Rec3 (Keccak.sampRec3 κ) from rfl,
      Keccak.kProgWith_zeros _ _ _ _ hvf] at hz
    have hz' := hz _ (List.mem_singleton_self _)
    rw [List.getElem_append_right (by omega)] at hz'
    simpa [hvf] using hz'

/-- **The ring map's last two bad sets** are hit with probability at most `30 / |E|`, after Flock's front `vf` and
`C2`'s round. -/
theorem vals_hit_le (c1 : Stk) {vf : Done} (hvf : vf.length = flockEnd κ) (sl fs : List E) :
    Pr{let c ← Pi1.Rounds.draws E (3 + 1)}[∃ i < (c.drop 2).length, (c.drop 2).getD i 0 ∈
      kBad3 F κ (I.qf c1) vf (none, sl) (fs ++ (c.drop 2).take i)] ≤
      ((30 : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
  rw [show (3 + 1 : ℕ) = 2 + 2 from rfl, prEvent_draws_drop 2 2 (fun y => ∃ i < y.length, y.getD i 0 ∈
    kBad3 F κ (I.qf c1) vf (none, sl) (fs ++ y.take i))]
  have h := Pi1.Flock.Uni.prob_hit_le 1 (fun pre => kBad3 F κ (I.qf c1) vf (none, sl) (fs ++ pre))
    (fun _ => 15) fun pre =>
      (Keccak.card_kBad3 F κ _ _ _ _).trans (by rw [hvf]; exact dBound3K_le_15 _ _ (by omega))
  have h30 : (∑ _i ∈ range (1 + 1), (15 : ℕ)) = 30 := by simp
  rw [h30] at h
  exact h

/-- **The two combinations' Schwartz–Zippel**: some difference nonzero and its combination by `ρ, λ` zero has
probability at most `(nRel - 1 + 2) / |E|`. -/
theorem vals_comb_le (s : St) (c1 : Stk) (ch : List E) (vf : Done) (sl fs : List E) (c2 : Stk) (t : E)
    (vals : List E) :
    Pr{let c ← Pi1.Rounds.draws E (3 + 1)}[
      (∃ d ∈ I.diffs s c1 ch (vf ++ [((none, sl), fs ++ c.drop 2)]) c2 t vals, ∃ x ∈ d, x ≠ 0) ∧
        powComb ((I.diffs s c1 ch (vf ++ [((none, sl), fs ++ c.drop 2)]) c2 t vals).map
          fun d => powComb d ((c.take 2).headD 0)) ((c.take 2).getD 1 0) = 0] ≤
      ((I.nRel - 1 + (3 - 1) : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
  rw [show (3 + 1 : ℕ) = 2 + 2 from rfl]
  refine prEvent_draws_fubini 2 2 (fun x y =>
    (∃ d ∈ I.diffs s c1 ch (vf ++ [((none, sl), fs ++ y)]) c2 t vals, ∃ z ∈ d, z ≠ 0) ∧
      powComb ((I.diffs s c1 ch (vf ++ [((none, sl), fs ++ y)]) c2 t vals).map
        fun d => powComb d (x.headD 0)) (x.getD 1 0) = 0) _ fun y => ?_
  by_cases hnz : ∃ d ∈ I.diffs s c1 ch (vf ++ [((none, sl), fs ++ y)]) c2 t vals, ∃ z ∈ d, z ≠ 0
  · refine (prEvent_mono _ _ _ fun x hx => hx.2).trans ?_
    exact prEvent_twoLevel_le _ I.nRel 3 (I.diffs_len _ _ _ _ _ _ _) (I.diffs_count _ _ _ _ _ _ _) hnz
  · exact prEvent_le_of_forall_not _ _ _ fun x hx => hnz hx.1

include hzb in
/-- **The values' round's bad event**: when `C2`'s state before was not reached (Flock's front, its zero, and the
merge polynomial at `t` or Flock's state with the differences zero) but the post-state holds, the ring map's last two
draws hit a bad set, or `ρ, λ` combine nonzero differences to zero. -/
theorem vals_incl (s : St) (c1 c2 : Stk) (ch : List E) {vf : Done} (hvf : vf.length = flockEnd κ) (sl fs : List E)
    (t : E) (vals c : List E)
    (hn : ¬ (DoneFits (Keccak.kRoundsPre κ Keccak.r0Rec3) vf ∧ sl.length = 64 ∧
      Keccak.kTerm κ (Keccak.sampRec3 κ) vf sl = 0 ∧
      ((I.zb (vf ++ [((none, sl), fs)])).eval t = 0 ∨
        (stateOfK F (kBad3 F κ) (I.qf c1) (vf ++ [((none, sl), fs)]) ∧
          ∃ vals g, ∀ d ∈ I.diffs s c1 ch (vf ++ [((none, sl), fs ++ g)]) c2 t vals, ∀ x ∈ d, x = 0))))
    (hFD : FlockDoneK3 (kFlockRbr3 F hT κ) (vf ++ [((none, sl), fs ++ c.drop 2)]))
    (hZV : (kFlockRbr3 F hT κ).prog.ZerosVanish (vf ++ [((none, sl), fs ++ c.drop 2)]) [])
    (hrest : (I.zb (vf ++ [((none, sl), fs ++ c.drop 2)])).eval t = 0 ∨
      BR.St (I.prod s c1 ch (vf ++ [((none, sl), fs ++ c.drop 2)]) c2 t vals ((c.take 2).headD 0)
          ((c.take 2).getD 1 0))
        (I.target s c1 ch (vf ++ [((none, sl), fs ++ c.drop 2)]) c2 t vals ((c.take 2).headD 0)
          ((c.take 2).getD 1 0)) []) :
    (∃ i < (c.drop 2).length, (c.drop 2).getD i 0 ∈ kBad3 F κ (I.qf c1) vf (none, sl) (fs ++ (c.drop 2).take i)) ∨
      ((∃ d ∈ I.diffs s c1 ch (vf ++ [((none, sl), fs ++ c.drop 2)]) c2 t vals, ∃ x ∈ d, x ≠ 0) ∧
        powComb ((I.diffs s c1 ch (vf ++ [((none, sl), fs ++ c.drop 2)]) c2 t vals).map
          fun d => powComb d ((c.take 2).headD 0)) ((c.take 2).getD 1 0) = 0) := by
  obtain ⟨hFront, hSL, hFZ⟩ := front_of_flockDone hT hvf hFD hZV
  -- Not the merge polynomial: else the state before held.
  rcases hrest with hz | hSt
  · exfalso
    refine hn ⟨hFront, hSL, hFZ, Or.inl ?_⟩
    rw [hzb vf _ _ hvf]
    exact hz
  -- The batch's start: the combination vanishes.
  rw [BR.St_nil] at hSt
  have hb := I.batch_start s c1 ch _ c2 t vals ((c.take 2).headD 0) ((c.take 2).getD 1 0) hZV
  have hcomb : powComb ((I.diffs s c1 ch (vf ++ [((none, sl), fs ++ c.drop 2)]) c2 t vals).map
      fun d => powComb d ((c.take 2).headD 0)) ((c.take 2).getD 1 0) = 0 := by
    rw [← hb, ← hSt]
    exact CharTwo.add_self_eq_zero _
  by_cases hnz : ∃ d ∈ I.diffs s c1 ch (vf ++ [((none, sl), fs ++ c.drop 2)]) c2 t vals, ∃ x ∈ d, x ≠ 0
  · exact Or.inr ⟨hnz, hcomb⟩
  · left
    push Not at hnz
    have hS := (kFlockRbr3 F hT κ).finish _ _ hFD hZV (I.diffs_flock _ _ _ _ _ _ _ hnz)
    have hS0 : ¬ stateOfK F (kBad3 F κ) (I.qf c1) (vf ++ [((none, sl), fs)]) := fun hS0 =>
      hn ⟨hFront, hSL, hFZ, Or.inr ⟨hS0, vals, c.drop 2, hnz⟩⟩
    exact state_extend (kBad3 F κ) (I.qf c1) hS0 hS

include hzb in
/-- **The values' round, `ρ, λ, f_4, f_5`**: the ring map's last two bad sets, then the two combinations. -/
theorem uniSoundK4_vals (s : St) (p : Op Stk) (hp : p.length = 29 + κ) (m : Option Stk × List E) :
    Pr{let c ← Pi1.Rounds.draws E (3 + 1)}[¬ uniPreK4 hT I BR s p m ∧ uniPostK4 hT I BR s p m c] ≤
      ((I.nRel - 1 + (3 - 1) : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) +
        ((30 : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
  have hpre : uniPreK4 hT I BR s p m = c2St hT I s p := by
    rw [uniPreK4_ne hT I BR s p m (by omega) (by omega)]
    unfold uniSK4
    rw [ite_eq_left hp]
  have hvf : (vFrontO κ p).length = flockEnd κ := length_vFrontO p (by omega)
  have hpost' := uniPostK4_vals_iff hT I BR s p hp m
  -- No root: no post-state.
  rcases h0 : (rd p 0).1.1 with _ | c1
  · refine prEvent_le_of_forall_not _ _ _ fun c ⟨_, hq⟩ => ?_
    obtain ⟨c1, h1, -⟩ := (hpost' c).mp hq
    rw [h0] at h1
    cases h1
  rcases h2 : (rd p (flockEnd κ)).1.1 with _ | c2
  · refine prEvent_le_of_forall_not _ _ _ fun c ⟨_, hq⟩ => ?_
    obtain ⟨c1, -, c2, h2', -⟩ := (hpost' c).mp hq
    rw [h2] at h2'
    cases h2'
  have ht : ((rd p (flockEnd κ)).2.take 1).headD 0 = (rd p (flockEnd κ)).2.headD 0 := by
    cases (rd p (flockEnd κ)).2 <;> rfl
  rw [hpre]
  simp only [ht] at hpost'
  unfold c2St
  rw [h0, h2]
  generalize hvfd : vFrontO κ p = vf at hpost' hvf ⊢
  generalize hsld : (rd p (flockEnd κ)).1.2.take 64 = sl at hpost' ⊢
  generalize hfsd : (rd p (flockEnd κ)).2.drop 1 = fs at hpost' ⊢
  generalize hchd : (rd p 0).2.take 3 = ch at hpost' ⊢
  generalize htd : (rd p (flockEnd κ)).2.headD 0 = t at hpost' ⊢
  -- The bad event: a hit of the last two bad sets, or the combinations' Schwartz–Zippel.
  refine le_trans (prEvent_mono _ _ _ fun c ⟨hn, hq⟩ => ?_) (((prEvent_or_le _ _ _).trans
    (add_le_add (vals_hit_le hT I c1 hvf sl fs) (vals_comb_le hT I s c1 ch vf sl fs c2 t m.2))).trans_eq
      (add_comm _ _))
  obtain ⟨c1', h1, c2', h2', hFD, hZV, hrest⟩ := (hpost' c).mp hq
  rw [h0] at h1
  cases h1
  rw [h2] at h2'
  cases h2'
  exact vals_incl hT I BR hzb s c1 c2 ch hvf sl fs t m.2 c (fun h ↦ hn ⟨c1, rfl, c2, rfl, h⟩) hFD hZV hrest

theorem uniPreK4_pre_post (s : St) (p : Op Stk) (m : Option Stk × List E) (c : List E)
    (m' : Option Stk × List E) (h : uniPreK4 hT I BR s (p ++ [(m, c)]) m') : uniPostK4 hT I BR s p m c := by
  unfold uniPostK4
  by_cases hq : (p ++ [(m, c)]).length = flockEnd κ
  · unfold uniPreK4 at h
    rw [ite_eq_right (by simp), ite_eq_left hq] at h
    obtain ⟨c1, c2, h1, -, hP, hS, hFD, -, -⟩ := h
    rw [uniSK4_ne hT I BR s _ (by omega),
      uniSK3_le hT I BR s _ (by rw [length_opT_le _ (by simp) (by omega)]; omega)]
    refine ⟨c1, by rw [rd_opT_zero]; exact h1, by rw [rd_opT_zero]; exact I.main_of_polys _ _ _ _ _ hP, ?_, ?_⟩
    · rw [length_opT_le _ (by simp) (by omega), fdOf_opT_le _ (by simp) (by omega), hq,
        show flockEnd κ + 1 - 1 = flockEnd κ by omega]
      have ht : (kFlockRbr3 F hT κ).prog.rounds.take (flockEnd κ) = Keccak.kRoundsPre κ Keccak.r0Rec3 :=
        List.take_left' (Keccak.length_kRoundsPre κ _)
      rw [ht]
      exact hFD
    · rw [fdOf_opT_le _ (by simp) (by omega)]
      exact hS
  · unfold uniPreK4 at h
    rw [ite_eq_right (by simp), ite_eq_right hq] at h
    exact h

/-! ## The rounds -/

theorem rec4_eq (n0 nV : ℕ) : rec4Rounds n0 κ nV np = ⟨true, n0, 3⟩ :: (kRoundsMid κ ++
    (⟨true, 64, 4⟩ :: ⟨false, nV, 3⟩ :: (List.replicate np ⟨false, 8, 0⟩ ++ [⟨false, 2, 0⟩]))) := by
  simp [rec4Rounds]

theorem rec4_getD_mid (n0 nV j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 27 + κ) :
    (rec4Rounds n0 κ nV np).getD j ⟨false, 0, 0⟩ =
      (Keccak.kRounds κ Keccak.r0Rec3)[j]'(by rw [Keccak.length_kRounds]; omega) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi : i < (kRoundsMid κ).length := by rw [length_kRoundsMid]; omega
  rw [rec4_eq, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_append_left hi]
  simp only [Keccak.kRounds, kRoundsPre_eq, List.cons_append, List.getElem_cons_succ,
    List.getElem_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]

theorem rec4_getD_c2 (n0 nV : ℕ) :
    (rec4Rounds n0 κ nV np).getD (flockEnd κ) ⟨false, 0, 0⟩ = ⟨true, 64, 4⟩ := by
  rw [rec4_eq, show flockEnd κ = (27 + κ) + 1 by omega, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_append_right (by rw [length_kRoundsMid]), length_kRoundsMid, Nat.sub_self]
  rfl

theorem rec4_getD_v (n0 nV : ℕ) : (rec4Rounds n0 κ nV np).getD (29 + κ) ⟨false, 0, 0⟩ = ⟨false, nV, 3⟩ := by
  rw [rec4_eq, show 29 + κ = (flockEnd κ) + 1 by omega, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_append_right (by rw [length_kRoundsMid]; omega), length_kRoundsMid,
    show flockEnd κ - (27 + κ) = 1 by omega]
  rfl

theorem rec4_getD_batch (n0 nV j : ℕ) (h1 : 30 + κ ≤ j) (h2 : j ≤ 30 + κ + np) :
    ((rec4Rounds n0 κ nV np).getD j ⟨false, 0, 0⟩).ns = 0 := by
  rw [rec4_eq, List.getD_eq_getElem?_getD]
  obtain ⟨i, rfl⟩ : ∃ i, j = (30 + κ + i) := ⟨j - (30 + κ), by omega⟩
  rw [show 30 + κ + i = (29 + κ + i) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by rw [length_kRoundsMid]; omega), length_kRoundsMid,
    show 29 + κ + i - (27 + κ) = i + 2 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ]
  by_cases hi : i < np
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp [hi]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    rw [show i - np = 0 by omega]
    rfl

/-! ## The protocol -/

/-- **π1-rec4's PIOP, round by round**, for Flock on the Keccak-f block, the identity model `I` (its merge polynomial
and identities read off Flock's front: `hzb`, `hpolys`) and the batch `BR`. -/
noncomputable def uniPiopK4 (n0 : ℕ) : RbrPiop (rec4Rounds n0 κ I.nV np) St Stk where
  pre := uniPreK4 hT I BR
  post := uniPostK4 hT I BR
  pre_post := uniPreK4_pre_post hT I BR
  err := uniErrK4 hT I BR
  sound j s p m hj hp := by
    rw [length_rec4Rounds] at hj
    unfold uniErrK4
    by_cases h0 : j = 0
    · subst h0
      rw [ite_eq_left rfl]
      obtain rfl : p = [] := List.length_eq_zero_iff.mp hp
      exact uniSoundK4_zero hT I BR s m
    rw [ite_eq_right h0]
    by_cases h1 : j ≤ 27 + κ
    · rw [ite_eq_left h1, rec4_getD_mid n0 I.nV j (by omega) h1]
      exact uniSoundK4_mid hT I BR j (by omega) h1 s p hp m
    rw [ite_eq_right h1]
    by_cases h2 : j = flockEnd κ
    · subst h2
      rw [ite_eq_left rfl, rec4_getD_c2]
      exact uniSoundK4_c2 hT I BR hzb hpolys s p hp m
    rw [ite_eq_right h2]
    by_cases h3 : j = 29 + κ
    · subst h3
      rw [ite_eq_left rfl, rec4_getD_v]
      exact uniSoundK4_vals hT I BR hzb s p hp m
    rw [ite_eq_right h3, rec4_getD_batch n0 I.nV j (by omega) (by omega)]
    exact uniSoundK4_batch hT I BR j (by omega) (by omega) s p hp m

end Sound

end States

end Pi1.Piop

end
