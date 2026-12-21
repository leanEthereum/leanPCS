-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: level 1's top call left untracked).
import PlainZkTable.CoinsAltDrop2

/-!
# The cost of `coinsC1`, from any start state

**`badB_coinsC1`**: from any start state `s₀` and at most `Lb` edges in all, `coinsC1`'s cost is level 0's top call's
(`top0Cost`, its expected local cost after the leaves and lower levels run for real from `s₀`), plus the middle's
(`εmid`), plus the hit of level 1's tree on the last lane answer's capacity (`(6 + K1 n) δI Lb`,
`prEvent_capHit_le`), plus the tail's (`Lb 2^-1600 + εrest`): the first sponge call after level 1's commitment is
fresh because its input carries the last lane answer's capacity, which nothing level 1's tree asked carries.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open E2ECompleteness.Pcs.Cost (OWordsLE oWordsLE_afterSend oWordsLE_afterSample)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

variable {A α β : Type}

/-! ## The tail after its first call -/

/-- The tail's cost after its first call. -/
def εrest (n Lb : ℕ) : ℝ≥0∞ :=
  ((n - 7 : ℕ) : ℝ≥0∞) * δq Lb + (2 ^ 17 * ((Lb + 1) * pcap + Lb * nInv) +
    ((Lb + 1) * pcap + (Lb * nInv + q0 n * δq Lb)))

/-- **The tail's cost**: its first call's local cost, then `εrest`. -/
theorem badB_tailC_pt (n Lb : ℕ) (hn : 7 ≤ n) (sp : Sponge) (S : Option (Script Unit)) (zo : List E) (lam : E)
    (α : List E) (s : Edges × A) (hL : s.1.length + (n - 6) + 3 + nonceFuel + q0 n ≤ Lb) :
    badB (tailC (A := A) n sp S zo lam α).erase s ≤ εq s (duplexInput sp) + εrest n Lb := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 7 := ⟨n - 7, by omega⟩
  have hj : j + 7 - 6 = j + 1 := by omega
  unfold tailC
  simp only [hj, samplesC, sampleC, qAt, Bool.false_eq_true, ite_false, CProg.bind, CProg.erase]
  rw [badB_q]
  refine add_le_add le_rfl ?_
  refine (badB_samplesC Lb _ (2 ^ 17 * ((Lb + 1) * pcap + Lb * nInv) +
    ((Lb + 1) * pcap + (Lb * nInv + q0 (j + 7) * δq Lb))) j (duplexInput sp) s
    (fun st ↦ Script.afterSample (challengeOf st) S) (by omega) fun x' s' Sf' hs' ↦ ?_).trans (le_of_eq ?_)
  · exact badB_afterSamples (j + 7) Lb (s.1.length + j + 2 + nonceFuel) zo lam α x' s' Sf'
      (by omega) (by omega)
  · unfold εrest
    rw [Nat.add_sub_cancel]

open Classical in
/-- **`postC`'s cost**: the hit indicator, the used fraction, `εrest`. -/
theorem badB_postC_pt (n Lb : ℕ) (hn : 7 ≤ n) (m : Mid0Out) (hm : m.2.2.2.1.pending.length = 2)
    (r : (List (Array Digest) × Array Digest) × KeccakState) (s : Edges × A)
    (hL : s.1.length + (n - 6) + 3 + nonceFuel + q0 n ≤ Lb) :
    badB (postC (A := A) n (m.1, m.2.1, m.2.2, r.1) r.2).erase s ≤
      (if ∃ e ∈ s.1, CapEq 16 m.2.2.2.1.state e.1 then 1 else 0) + (Lb * nInv + εrest n Lb) := by
  rw [postC_eq n _ _ hm]
  refine (badB_tailC_pt n Lb hn _ _ _ _ _ s hL).trans ?_
  rw [← add_assoc]
  refine add_le_add ((εq_le _ _).trans (add_le_add ?_ ?_)) le_rfl
  · split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h1
      exact h2 ⟨_, mem_of_forwardLookup hz, fun j hj ↦ (duplexInput_cap _ _ j.val hj j.isLt).symm⟩
    · exact zero_le
    · exact le_rfl
  · gcongr; exact_mod_cast (by omega : s.1.length ≤ Lb)

/-! ## The middle's prefix and the middle -/

theorem hI_pfxC (n : ℕ) (t : Array K) (point : List E) (r0 : List (Array Digest) × Array Digest) (yT : KeccakState) :
    HI (pfxC (A := A) n t point r0 yT) (n + ((82 + 24 * point.length) / 136 + 2) + 3) fun a ↦ OWordsLE 48 a.2.2.2 := by
  have hIs : ∀ S : Option (Script Unit), OWordsLE 48 S → OWordsLE 48 (Script.afterSend S) :=
    fun _ h ↦ oWordsLE_afterSend h
  have hIc : ∀ c (S : Option (Script Unit)), OWordsLE 48 S → OWordsLE 48 (Script.afterSample c S) :=
    fun c _ h ↦ oWordsLE_afterSample c h
  have key : HI (pfxC (A := A) n t point r0 yT)
      ((List.range n).length + (((82 + 24 * point.length) / 136 + 2) + ((1 + (0 + 0)) + 1 + 1)))
      fun a ↦ OWordsLE 48 a.2.2.2 := by
    unfold pfxC
    refine hI_bind (hI_oodC n _ (List.range n)) fun zo _ ↦ ?_
    refine hI_bind (hI_ofF_spongeF _ _ |>.mono (by rw [pcsClaimBytes_len]; simp [rate])
      fun _ h ↦ h) fun sp _ ↦ ?_
    refine hI_absorbC fun sp ↦ hI_absorbC fun sp ↦ ?_
    refine hI_bind (a := 1) (b := 0) (hI_sampleC true sp _) fun r1 hr1 ↦ ?_
    refine hI_bind (a := 0) (b := 0) (hI_readsC (OWordsLE 48) hIs 2 r1.2.1 r1.2.2
      (by rw [hr1.2]; exact hIc _ _ (wordsLE48_pcsOpeningScript _ _ _ _ _)) (by rw [hr1.1]; norm_num))
      fun r2 hr2 ↦ ?_
    exact hI_ret (Q := fun a : PfxOut ↦ OWordsLE 48 a.2.2.2) hr2.2
  refine key.mono ?_ fun _ h ↦ h
  simp only [List.length_range]
  omega

theorem hI_midC0 (n : ℕ) (t : Array K) (point : List E) (r0 : List (Array Digest) × Array Digest) (yT : KeccakState) :
    HI (midC0 (A := A) n t point r0 yT) (n + ((82 + 24 * point.length) / 136 + 2) + 3 + 6)
      fun m ↦ m.2.2.2.1.pending.length = 2 ∧ OWordsLE 48 m.2.2.2.2 := by
  unfold midC0
  refine (hI_bind (hI_pfxC n t point r0 yT) fun a ha ↦ hI_bind
    (hI_laneRoundsC (OWordsLE 48) (fun _ h ↦ oWordsLE_afterSend h) (fun c _ h ↦ oWordsLE_afterSample c h) 5
      a.2.2.1 a.2.2.2 ha) fun r3 hr3 ↦
        hI_ret (Q := fun m : Mid0Out ↦ m.2.2.2.1.pending.length = 2 ∧ OWordsLE 48 m.2.2.2.2) hr3).mono
    (by omega) fun _ h ↦ h

/-- **`midC0` costs what `midC` does**: level 1's leaves and lower levels are black-box steps. -/
theorem badB_midC0 (n : ℕ) (t : Array K) (point : List E) (r0 : List (Array Digest) × Array Digest)
    (yT : KeccakState) (s : Edges × A) :
    badB (midC0 (A := A) n t point r0 yT).erase s = badB (midC (A := A) n t point r0 yT).erase s := by
  rw [midC_eq, CProg.erase_bind, Zk5FS.OpeningAlt.badB_bind]
  have h0 : ∀ m : Mid0Out × (Edges × A), badB (CProg.step (leafDigestsM edgePerm (n - 7 + 1)
      (Script.wordOf m.1.2.2.2.2)) fun l ↦ CProg.step (Coins.lowM edgePerm (n - 7) l) fun r₁ ↦
        CProg.ret (A := A) (m.1.1, m.1.2.1, m.1.2.2, r₁)).erase m.2 = 0 := fun m ↦ badB_steps_ret _ _ _ _
  simp only [h0, mul_zero, tsum_zero, add_zero]

/-! ## The hit -/

theorem tsum_run_bind {σ γ δ : Type} (X : StateT σ ProbComp γ) (F : γ → StateT σ ProbComp δ) (s : σ)
    (g : δ × σ → ℝ≥0∞) :
    ∑' p, Pr{let y ← (X >>= F).run s}[y = p] * g p =
      ∑' q, Pr{let y ← X.run s}[y = q] * ∑' p, Pr{let y ← (F q.1).run q.2}[y = p] * g p := by
  rw [StateT.run_bind]
  exact tsum_bind_mul _ _ _

theorem tsum_run_map {σ γ δ : Type} (X : StateT σ ProbComp γ) (f : γ → δ) (s : σ) (g : δ × σ → ℝ≥0∞) :
    ∑' p, Pr{let y ← (f <$> X).run s}[y = p] * g p = ∑' q, Pr{let y ← X.run s}[y = q] * g (f q.1, q.2) := by
  rw [StateT.run_map]
  exact tsum_map _ _ _

open Classical in
/-- **The hit after a prefix and the six lane rounds**. -/
theorem hit_le_of_pfx (n Lb : ℕ) (hN : 2 * Lb ≤ Fintype.card KeccakState) (P : CProg A PfxOut) (c : ℕ)
    (hP : HI P c fun a ↦ OWordsLE 48 a.2.2.2) (s : Edges × A) (hs : s.1.length + c + 6 + K1 n ≤ Lb) :
    ∑' m, Pr{let y ← (interpI (P.bind fun a ↦ (laneRoundsC (A := A) 6 a.2.2.1 a.2.2.2).bind fun r3 ↦
        CProg.ret (a.1, a.2.1, r3)).erase).run s}[y = m] *
      ∑' r, Pr{let y ← (step1 n (Script.wordOf m.1.2.2.2.2)).run m.2}[y = r] *
        (if ∃ e ∈ r.2.1, CapEq 16 m.1.2.2.2.1.state e.1 then 1 else 0) ≤ ((6 + K1 n : ℕ) : ℝ≥0∞) * δI Lb := by
  have e1 : interpI (P.bind fun a ↦ (laneRoundsC (A := A) 6 a.2.2.1 a.2.2.2).bind fun r3 ↦
        CProg.ret (a.1, a.2.1, r3)).erase =
      interpI P.erase >>= fun a ↦
        (fun r3 ↦ (a.1, a.2.1, r3)) <$> interpI (laneRoundsC (A := A) 6 a.2.2.1 a.2.2.2).erase := by
    rw [CProg.erase_bind]
    show FProg.interpWith idealPerm _ = _
    rw [FProg.interpWith_bind]
    exact bind_congr fun a ↦ interpI_map_ret _ _
  rw [e1, tsum_run_bind]
  refine wavg_le _ _ _ fun a ha ↦ ?_
  obtain ⟨hlen, hS⟩ := hP s a ha
  rw [tsum_run_map]
  refine le_trans (le_of_eq ?_) (prEvent_capHit_le (A := A) n Lb hN a.1.2.2.1 a.1.2.2.2 hS a.2 (by omega))
  unfold lanesStep1
  rw [StateT.run_bind, prEvent_bind_eq_tsum]
  refine tsum_congr fun q ↦ ?_
  congr 1
  rw [StateT.run_map, prEvent_map, ← tsum_ind]

open Classical in
/-- **The hit after the middle**: level 1's tree asks an input carrying the last lane answer's capacity with
probability at most `(6 + K1 n) δI Lb`. -/
theorem hit_midC0_le (n Lb : ℕ) (hN : 2 * Lb ≤ Fintype.card KeccakState) (t : Array K) (point : List E)
    (r0 : List (Array Digest) × Array Digest) (yT : KeccakState) (s : Edges × A)
    (hs : s.1.length + (n + ((82 + 24 * point.length) / 136 + 2) + 3) + 6 + K1 n ≤ Lb) :
    ∑' m, Pr{let y ← (interpI (midC0 (A := A) n t point r0 yT).erase).run s}[y = m] *
      ∑' r, Pr{let y ← (step1 n (Script.wordOf m.1.2.2.2.2)).run m.2}[y = r] *
        (if ∃ e ∈ r.2.1, CapEq 16 m.1.2.2.2.1.state e.1 then 1 else 0) ≤ ((6 + K1 n : ℕ) : ℝ≥0∞) * δI Lb :=
  hit_le_of_pfx n Lb hN _ _ (hI_pfxC n t point r0 yT) s hs

/-! ## The cost -/

/-- **Level 0's top call's expected cost** after the leaves and lower levels run for real from `s₀`. -/
def top0Cost (L : Layout) (t : Table L.n) (s₀ : Edges × A) : ℝ≥0∞ :=
  ∑' p₁, Pr{let x ← (Coins.leafDigs (m := StateT (Edges × A) ProbComp) edgePerm L.n t).run s₀}[x = p₁] *
    ∑' q, Pr{let x ← (Coins.lowM edgePerm (L.n - 6) p₁.1).run p₁.2}[x = q] * εq q.2 (topIn q.1.2)

/-- The bound after level 0's top call. -/
def εpost (n Lb : ℕ) : ℝ≥0∞ := εmid n Lb + ((6 + K1 n : ℕ) * δI Lb + (Lb * nInv + εrest n Lb))

open Classical in
/-- **After level 0's top call**: the middle, the hit, the tail. -/
theorem badB_afterTop0 (n Lb : ℕ) (hn : 7 ≤ n) (hn28 : n ≤ 28) (hN : 2 * Lb ≤ Fintype.card KeccakState)
    (hq0 : q0 n ≤ 256) (t : Array K) (point : List E) (hpt : point.length = n)
    (r0 : List (Array Digest) × Array Digest) (hr0 : r0.1.length = n - 6) (x : KeccakState) (s : Edges × A)
    (hs : s.1.length + 1 + 2 ^ 26 + 2 ^ 25 + 2 ^ 8 ≤ Lb) :
    ∑' yT, Pr{let z ← uState}[z = yT] *
      badB ((midC0 (A := A) n t point r0 yT).bind fun m ↦ CProg.step (step1 n (Script.wordOf m.2.2.2.2)) fun r ↦
        postC n (m.1, m.2.1, m.2.2, r.1) r.2).erase ((x, yT) :: s.1, s.2) ≤ εpost n Lb := by
  have hK1 : K1 n ≤ 2 ^ 24 + 1 := by
    unfold K1
    have : 2 ^ (n - 7 + 1) ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hc : (82 + 24 * point.length) / 136 ≤ 6 := by rw [hpt]; omega
  have hnf : nonceFuel = 2 ^ 25 := rfl
  simp only [CProg.erase_bind, Zk5FS.OpeningAlt.badB_bind, badB_midC0]
  rw [tsum_add_le]
  unfold εpost
  refine add_le_add ?_ ?_
  · -- the middle
    refine (badB_midC n Lb (by omega) t point (by omega) r0 hr0 x s
      (by rw [hpt]; simp only [rate]; omega)).trans ?_
    unfold εmid
    have hle : ((s.1.length : ℝ≥0∞) + 1) ≤ Lb := by exact_mod_cast (by omega : s.1.length + 1 ≤ Lb)
    rw [hpt]
    gcongr
  · -- the hit and the tail
    refine wavg_le _ _ _ fun yT _ ↦ ?_
    calc ∑' m, Pr{let y ← (interpI (midC0 (A := A) n t point r0 yT).erase).run ((x, yT) :: s.1, s.2)}[y = m] *
          badB (CProg.step (step1 n (Script.wordOf m.1.2.2.2.2)) fun r ↦
            postC (A := A) n (m.1.1, m.1.2.1, m.1.2.2, r.1) r.2).erase m.2
        ≤ ∑' m, Pr{let y ← (interpI (midC0 (A := A) n t point r0 yT).erase).run ((x, yT) :: s.1, s.2)}[y = m] *
            (∑' r, Pr{let y ← (step1 n (Script.wordOf m.1.2.2.2.2)).run m.2}[y = r] *
              (if ∃ e ∈ r.2.1, CapEq 16 m.1.2.2.2.1.state e.1 then 1 else 0) + (Lb * nInv + εrest n Lb)) := by
          refine tsum_le_of_support _ _ _ fun m hm ↦ ?_
          obtain ⟨hlm, hpend, hw48⟩ := hI_midC0 (A := A) n t point r0 yT _ m hm
          have hw : ∀ i, (Script.wordOf m.1.2.2.2.2 i).length ≤ 48 := fun i ↦
            E2ECompleteness.Pcs.Cost.length_wordOf_le hw48 i
          simp only [CProg.erase, badB]
          rw [← tsum_add_const]
          refine tsum_le_of_support _ _ _ fun r hr ↦ ?_
          have hadd := (nci_step1 (A := A) (B := []) (N := Lb) hN n _ hw).1 m.2 r hr
          refine badB_postC_pt n Lb hn m.1 hpend r.1 r.2 ?_
          simp only [List.length_cons] at hlm
          rw [hpt] at hlm
          unfold K1 at hadd hK1
          omega
      _ ≤ _ := by
          rw [tsum_add_le, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
          refine add_le_add (hit_midC0_le n Lb hN t point r0 yT _ ?_) le_rfl
          simp only [List.length_cons]
          rw [hpt] at *
          omega

end

end V5zCore.PlainZkTable.CoinsAlt
