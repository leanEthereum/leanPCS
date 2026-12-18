-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `PreLam`'s last piece): `RestGrind` (`SimCoinsGrind.lean`), the grinding of `λ` after the
-- simulated commitment, from the potential of `λ`'s shape (`SimCoinsGood`), its drift (`SimCoinsDrift`), the
-- claim's chain (`SimCoinsDet`) and the opening's calls before `λ` (`SimCoinsP1`).
import ZK5End.SimCoinsP1
import ZK5End.IdealPre

/-!
# `RestGrind`: the grinding of `λ` after the commitment

From edges `Eg` in which the root is fresh, `mid` (at most `Q` calls) then the opening up to `λ`:

* **the opening** (`open_le`): at edges `E'` above `Eg`, `E[h(y_λ)] ≤ potF Eg root h E' + E[h] + εopen`: on good
  edges `λ`'s input is no old input and no input of the opening's calls before it (`det_lam`, `p1_supp`), so its
  answer is a new edge of `mid` with `λ`'s shape (counted in `phiRel`) or fresh (`expect_uA_le`); the opening's
  calls break the invariant with probability at most `kP1 n · εstep` (`drift`);
* **`mid`** raises the potential by at most `Q (E[h] + εstep)` (`drift_liftSim`, `step_pot`);
* `E[h] = avgL g z` (`λ` the challenge of a uniform state).

**`restGrind`**: `RestGrind L (εrest L)`, `εrest L Q M = (Q + kP1 L.n) εstep Mt + 3 Mt / 2^1600`,
`Mt = M + Q + kP1 L.n`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open PcsQuotient PcsQuotient5 V5zCore PcsQuotient.EndToEnd
open V5zCore.PlainZkTable.CoinsAlt (capZ CapEq)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### Small facts -/

/-- `p1`'s calls for a claim of at most `n` coordinates. -/
def kP1 (n : ℕ) : ℕ := (82 + 24 * n) / 136 + 2 + n

theorem qcr_call (x : KeccakState) : QCR (queryPermutation x) 1 := by
  show QueryCostAtMost _ permutationCallCost 1
  rw [show queryPermutation x = (liftM (RandomPermutationOracles.query (.inr (.forward x))) >>= pure :
    OracleComp RandomPermutationOracles KeccakState) from (bind_pure _).symm, Common.isWeightBound_query_bind_iff]
  exact ⟨le_rfl, fun _ ↦ qcr_pure _ _⟩

theorem qcr_p1 (c : Commitment) (claim : Claim) (n : ℕ) (hn : claim.point.length ≤ n) :
    QCR (p1 queryPermutation c claim) (kP1 n) := by
  unfold p1
  have hk := queryCost_keccak256 (pcsClaimBytes c claim)
  rw [V5zCore.PlainZkTable.CoinsAlt.pcsClaimBytes_length] at hk
  refine hk.bind_le (b := 1 + n) (fun _ ↦ (qcr_call _).bind_le (b := n) (fun _ ↦
    (show QCR _ n from (GlueW.queryCost_oodPointWith _ _).mono hn).bind_le (b := 0) (fun _ ↦ qcr_pure _ _) (by omega))
    (by omega)) ?_
  unfold kP1
  have : (82 + 24 * claim.point.length) / 136 ≤ (82 + 24 * n) / 136 := Nat.div_le_div_right (by omega)
  omega

theorem lz_len {α : Type} (X : OracleComp RandomPermutationOracles α) (Q : ℕ) (hQ : QCR X Q) (E : Edges)
    (z : α × Edges) (hz : z ∈ support (lz X E)) : z.2.length ≤ E.length + Q := by
  have hz' : (z.1, (z.2, ([] : PermutationEdges KeccakState))) ∈ support ((liftSim X).run (E, [])) := by
    rw [liftSim, simulateQ_progOracle_nil, support_map]
    exact ⟨z, hz, rfl⟩
  exact (GlueW.liftSim_len X Q hQ (E, []) _ hz').1

theorem forwardLookup_append_of_not : ∀ (A B : Edges) (x : KeccakState), (∀ e ∈ A, e.1 ≠ x) →
    forwardLookup (A ++ B) x = forwardLookup B x
  | [], _, _, _ => rfl
  | (a, b) :: A, B, x, h => by
    simp only [List.cons_append, forwardLookup]
    rw [if_neg (h _ List.mem_cons_self)]
    exact forwardLookup_append_of_not A B x fun e he ↦ h e (List.mem_cons_of_mem _ he)

theorem mem_of_forwardLookup {E : Edges} {x y : KeccakState} (h : forwardLookup E x = some y) : (x, y) ∈ E := by
  obtain ⟨i, hi, he, -⟩ := forwardLookup_idx h
  rw [← he]
  exact List.getElem_mem _

theorem εstep_mono {a b : ℕ} (h : a ≤ b) : εstep a ≤ εstep b := by
  have h' : (a : ℝ≥0∞) ≤ b := by exact_mod_cast h
  unfold εstep δY
  gcongr

theorem phiRel_zero (B : Edges) (root : Digest) (E : Edges) : phiRel B (phiShape root fun _ ↦ 0) E = 0 := by
  unfold phiRel
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
  unfold phiShape
  split_ifs <;> rfl

theorem potF_base (B : Edges) (root : Digest) (h : KeccakState → ℝ≥0∞) : potF B root h B = 0 := by
  classical
  unfold potF phiRel
  simp [invG_base]

theorem potF_zero (B : Edges) (root : Digest) (E : Edges) :
    potF B root (fun _ ↦ 0) E = by classical exact if InvG B E then 0 else 1 := by
  classical
  unfold potF
  rw [phiRel_zero, zero_add]

theorem le_potF (B : Edges) (root : Digest) (h : KeccakState → ℝ≥0∞) (E : Edges) (hI : ¬ InvG B E) :
    1 ≤ potF B root h E := by
  classical
  unfold potF
  rw [if_neg hI]
  exact le_add_self

theorem phiRel_le_potF (B : Edges) (root : Digest) (h : KeccakState → ℝ≥0∞) (E : Edges) :
    phiRel B (phiShape root h) E ≤ potF B root h E := by
  classical
  unfold potF
  exact le_self_add

/-- **`λ` is the challenge of a uniform state**: `E[G (challengeOf y)] = avg G`. -/
theorem expect_uState_chal (G : E → ℝ≥0∞) :
    expect uState (fun y ↦ G (challengeOf y)) = (∑ e, G e) / Fintype.card E := by
  have e1 : expect uState (fun y ↦ G (challengeOf y)) = expect (challengeOf <$> uState) G := by
    rw [expect_map]; rfl
  rw [e1, expect_def, tsum_fintype]
  have hp : ∀ e, Pr{let y ← challengeOf <$> uState}[y = e] = (Fintype.card E : ℝ≥0∞)⁻¹ := by
    intro e
    rw [prEvent_map]
    have h := Zk5FS.OpeningAlt.prEvent_challengeOf e
    rw [h, pmax_eq]
    have hc : Fintype.card E = 2 ^ 192 := by convert LeanVM.Protocol.card_E
    rw [hc, Nat.cast_pow, Nat.cast_ofNat]
  simp only [hp]
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]

/-! ### The opening -/

theorem expect_bind_pure' {α β : Type} (X : ProbComp α) (f : α → β) (F : β → ℝ≥0∞) :
    expect (X >>= fun a ↦ pure (f a)) F = expect X (fun a ↦ F (f a)) := by
  rw [expect_bind]
  simp only [expect_pure]
  rfl

/-- The opening's error at `M` edges, for claims of at most `n` coordinates. -/
def εopen (n M : ℕ) : ℝ≥0∞ := M * nInv + kP1 n * εstep M

set_option maxHeartbeats 1000000 in
/-- **The opening up to `λ`** from edges `E'` above `Eg`, the root fresh in `Eg`: the value of `λ` is at most the
potential plus `E[h] + εopen n M`. -/
theorem open_le (Eg E' : Edges) (root : Digest) (hR : RootFresh Eg root) (G : E → ℝ≥0∞) (hG : ∀ e, G e ≤ 1)
    (c : Commitment) (claim : Claim) (hc : c.root = root) (n : ℕ) (hn : claim.point.length ≤ n) (M : ℕ)
    (hM : E'.length + kP1 n ≤ M) (hMN : 2 * M ≤ Fintype.card KeccakState) :
    expect (lz (lamPre queryPermutation root c claim) E') (fun p ↦ G p.1.2.1) ≤
      potF Eg root (fun y ↦ G (challengeOf y)) E' + expect uState (fun y ↦ G (challengeOf y)) + εopen n M := by
  classical
  set h : KeccakState → ℝ≥0∞ := fun y ↦ G (challengeOf y) with hdef
  have hh : ∀ y, h y ≤ 1 := fun y ↦ hG _
  have hv1 : ∀ (X : ProbComp ((List E × E × Sponge) × Edges)), expect X (fun p ↦ G p.1.2.1) ≤ 1 :=
    fun X ↦ expect_le_one _ _ fun p ↦ hG _
  by_cases hI : InvG Eg E'
  swap
  · exact (hv1 _).trans ((le_potF Eg root h E' hI).trans (le_add_right le_self_add))
  rw [lamPre_eq, lz_bind]
  set φ := phiShape root h
  refine (expect_bind_le_fun _ _ _ (fun p ↦ (phiRel Eg φ E' + expect uState h + M * nInv) +
      (if InvG Eg p.2 then 0 else 1)) fun p hp ↦ ?_).trans ?_
  · by_cases hI'' : InvG Eg p.2
    swap
    · rw [if_neg hI'']
      exact (hv1 _).trans le_add_self
    rw [if_pos hI'', add_zero]
    obtain ⟨tr, htr, hrec, hseed, hg⟩ := p1_supp c claim E' p hp
    have hlen := lz_len _ _ (qcr_p1 c claim n hn) E' p hp
    obtain ⟨hEg, htrx, hsx, hcz⟩ := det_lam hI'' root hR c claim hc tr htr hrec p.1.1 hseed
    set xl := duplexInput ⟨p.1.1, rootPend root⟩
    have hcall : lz (lamCall queryPermutation root p.1) p.2 = lz (queryPermutation xl) p.2 >>= fun q ↦
        pure ((p.1.2, challengeOf q.1, (⟨q.1, []⟩ : Sponge)), q.2) := by
      simp only [lamCall, lz_bind, lz_pure]
      rfl
    rw [hcall, expect_bind_pure', lz_call]
    cases hx : forwardLookup p.2 xl with
    | some y =>
      -- A new edge of `mid` with `λ`'s shape.
      simp only [lazyRandomPermutation, StateT.run, StateT.mk, hx]
      rw [expect_pure]
      obtain ⟨⟨N1, hN1, hP1⟩, -⟩ := hg
      have hN1x : ∀ e ∈ N1, e.1 ≠ xl := by
        intro e he hex
        rcases hP1 e he with ⟨e', he', he'x⟩ | hs | hz
        · exact htrx e' he' (he'x.trans hex)
        · exact hsx (hs.symm.trans hex)
        · exact hcz (hex ▸ hz)
      rw [hN1, forwardLookup_append_of_not _ _ _ hN1x] at hx
      obtain ⟨Nm, hNm, -⟩ := hI
      have hmem := mem_of_forwardLookup hx
      rw [hNm] at hmem
      have hmemN : (xl, y) ∈ Nm := by
        rcases List.mem_append.1 hmem with h1 | h1
        · exact h1
        · exact ((hEg _ h1) (rfl : (xl, y).1 = xl)).elim
      have hs : Shape root (xl, y).1 := ⟨p.1.1, rfl⟩
      have hshape : φ (xl, y) = h y := by
        show phiShape root h (xl, y) = h y
        unfold phiShape
        exact if_pos hs
      have hle : h y ≤ phiRel Eg φ E' := by
        rw [← hshape]
        unfold phiRel
        rw [hNm, List.length_append, Nat.add_sub_cancel, List.take_left' rfl]
        exact List.le_sum_of_mem (List.mem_map_of_mem hmemN)
      exact le_trans hle (by rw [add_assoc]; exact le_self_add)
    | none =>
      -- A fresh answer.
      simp only [lazyRandomPermutation, StateT.run, StateT.mk, hx]
      rw [expect_map]
      have hf := expect_uA_le p.2 xl hx h hh
      have hl : (p.2.length : ℝ≥0∞) * nInv ≤ M * nInv := by
        gcongr
        exact_mod_cast (show p.2.length ≤ M by omega)
      calc expect (uniformAvoiding (p.2.map Prod.snd)) ((fun a ↦ G (challengeOf a.1)) ∘ fun y ↦ (y, (xl, y) :: p.2))
          = expect (uniformAvoiding (p.2.map Prod.snd)) h := rfl
        _ ≤ expect uState h + p.2.length * nInv := hf
        _ ≤ phiRel Eg φ E' + expect uState h + M * nInv := by
          rw [add_assoc]; exact le_add_left (add_le_add le_rfl hl)
  · -- The invariant along `p1`.
    rw [expect_add, expect_const]
    have hd := drift (potF Eg root fun _ ↦ 0) (expect uState (fun _ ↦ (0 : ℝ≥0∞)) + εstep M) M
      (fun t E hE ↦ (step_pot Eg root (fun _ ↦ 0) (fun _ ↦ zero_le) t E (by omega)).trans
        (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl (εstep_mono (by omega))))))
      _ _ (qcr_p1 c claim n hn) E' hM
    simp only [potF_zero, if_pos hI, zero_add, expect_const] at hd
    have hd' : expect (lz (p1 queryPermutation c claim) E') (fun p ↦ if InvG Eg p.2 then 0 else 1) ≤
        kP1 n * εstep M := by
      convert hd using 2
    calc phiRel Eg φ E' + expect uState h + M * nInv +
          expect (lz (p1 queryPermutation c claim) E') (fun p ↦ if InvG Eg p.2 then 0 else 1)
        ≤ phiRel Eg φ E' + expect uState h + M * nInv + kP1 n * εstep M := add_le_add le_rfl hd'
      _ ≤ potF Eg root h E' + expect uState h + (M * nInv + kP1 n * εstep M) := by
        rw [add_assoc (phiRel Eg φ E' + expect uState h)]
        exact add_le_add (add_le_add (phiRel_le_potF _ _ _ _) le_rfl) le_rfl

/-! ### `RestGrind` -/

/-- **`RestGrind`'s error**: `(Q + kP1 n) εstep Mt + 3 Mt / 2^1600`, `Mt = M + Q + kP1 n`. -/
def εrest (n Q M : ℕ) : ℝ≥0∞ :=
  ((Q : ℝ≥0∞) + kP1 n) * εstep (M + Q + kP1 n) + 3 * ((M + Q + kP1 n : ℕ) : ℝ≥0∞) * nInv

theorem one_le_of_big {Mt : ℕ} (h : ¬ 2 * Mt ≤ Fintype.card KeccakState) : 1 ≤ 3 * (Mt : ℝ≥0∞) * nInv := by
  have hN : (Fintype.card KeccakState : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  have hNt : (Fintype.card KeccakState : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h2 : (Fintype.card KeccakState : ℝ≥0∞) ≤ 3 * Mt := by
    have : Fintype.card KeccakState ≤ 3 * Mt := by omega
    exact_mod_cast this
  calc (1 : ℝ≥0∞) = Fintype.card KeccakState * nInv := (ENNReal.mul_inv_cancel hN hNt).symm
    _ ≤ 3 * Mt * nInv := by gcongr

set_option maxHeartbeats 1000000 in
/-- **The grinding of `λ` after the commitment.** -/
theorem restGrind (L : V5zCore.Layout) : RestGrind L (εrest L.n) := by
  classical
  intro σ mid Q M Eg w o g hg hEg hR hQ
  set Mt := M + Q + kP1 L.n with hMt
  have hv : expect ((lamRest L w o mid).run' (Eg, [])) (lamVal g) ≤ 1 :=
    expect_le_one _ _ (lamVal_le_one g hg)
  by_cases hbig : 2 * Mt ≤ Fintype.card KeccakState
  swap
  · refine hv.trans ((one_le_of_big hbig).trans ?_)
    unfold εrest
    exact le_add_left (le_add_left le_rfl)
  set G : E → ℝ≥0∞ := g (zf w.z) with hGdef
  set h : KeccakState → ℝ≥0∞ := fun y ↦ G (challengeOf y) with hhdef
  have hh : ∀ y, h y ≤ 1 := fun y ↦ hg _ _
  unfold lamRest
  rw [run'_bind_eq]
  refine (expect_bind_le_fun _ _ _ (fun p ↦ potF Eg w.root h p.2.1 + (expect uState h + εopen L.n Mt))
    fun p hp ↦ ?_).trans ?_
  · obtain ⟨hlen, h2⟩ := GlueW.liftSim_len _ Q (hQ _) (Eg, []) p hp
    have hs : p.2 = (p.2.1, []) := Prod.ext rfl h2
    rcases p with ⟨_ | ⟨st, c, claim⟩, s'⟩
    · simp only [StateT.run'_eq, StateT.run_pure, map_pure, expect_pure, lamVal]
      exact zero_le
    · simp only
      split_ifs with hcond
      · have hs' : s' = (s'.1, []) := Prod.ext rfl (by simpa using h2)
        rw [hs', run'_map_eq, expect_map, lamPre_lift, StateT.run'_eq, liftSim, simulateQ_progOracle_nil,
          Functor.map_map, expect_map]
        have := open_le Eg s'.1 w.root hR G (fun e ↦ hg _ _) c claim hcond.1 L.n hcond.2 Mt
          (by simp at hlen; omega) hbig
        exact this.trans_eq (add_assoc _ _ _)
      · simp only [StateT.run'_eq, StateT.run_pure, map_pure, expect_pure, lamVal]
        exact zero_le
  · rw [expect_add, expect_const]
    have hd := drift_liftSim (potF Eg w.root h) (expect uState h + εstep Mt) Mt
      (fun t E hE ↦ (step_pot Eg w.root h hh t E (by omega)).trans
        (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl (εstep_mono (by omega))))))
      (mid ⟨w.root, o w.z⟩) Q (hQ _) Eg (by omega)
    rw [potF_base, zero_add] at hd
    have havg : expect uState h = avgL g w.z := by
      rw [hhdef, expect_uState_chal]
      rfl
    rw [havg] at hd ⊢
    calc expect ((liftSim (mid ⟨w.root, o w.z⟩)).run (Eg, [])) (fun p ↦ potF Eg w.root h p.2.1) +
          (avgL g w.z + εopen L.n Mt)
        ≤ Q * (avgL g w.z + εstep Mt) + (avgL g w.z + εopen L.n Mt) := add_le_add hd le_rfl
      _ = (Q + 1) * avgL g w.z + (Q * εstep Mt + εopen L.n Mt) := by ring
      _ ≤ (Q + 1) * avgL g w.z + εrest L.n Q M := by
        gcongr
        unfold εopen εrest
        rw [← hMt]
        calc (Q : ℝ≥0∞) * εstep Mt + ((Mt : ℕ) * nInv + kP1 L.n * εstep Mt)
            = (Q + kP1 L.n) * εstep Mt + 1 * (Mt : ℝ≥0∞) * nInv := by ring
          _ ≤ (Q + kP1 L.n) * εstep Mt + 3 * (Mt : ℝ≥0∞) * nInv := by gcongr; norm_num

/-! ### Closed forms -/

theorem inv_pow_le_pdig {k : ℕ} (hk : 256 ≤ k) : ((2 : ℝ≥0∞) ^ k)⁻¹ ≤ pdig :=
  ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) hk)

/-- **One call's error, closed**: `εstep m ≤ 8 (m + 2) 2^-256`. -/
theorem εstep_le (m : ℕ) : εstep m ≤ ((m : ℝ≥0∞) + 2) * 8 * pdig := by
  have hN : nInv ≤ pdig := by rw [nInv_eq]; exact inv_pow_le_pdig (by norm_num)
  have hA : ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ pdig := inv_pow_le_pdig (by norm_num)
  have hB : ((2 : ℝ≥0∞) ^ 1024)⁻¹ ≤ pdig := inv_pow_le_pdig (by norm_num)
  have hm : (m : ℝ≥0∞) ≤ m + 2 := le_self_add
  have h2 : (2 : ℝ≥0∞) ≤ m + 2 := le_add_self
  unfold εstep δY
  calc (m : ℝ≥0∞) * nInv + 2 * ((2 : ℝ≥0∞) ^ 1024)⁻¹ +
        2 * (((m : ℝ≥0∞) + 2) * (((2 : ℝ≥0∞) ^ 512)⁻¹ + pdig) + m * nInv)
      ≤ (m + 2) * pdig + (m + 2) * pdig + 2 * ((m + 2) * (pdig + pdig) + (m + 2) * pdig) := by
        gcongr
    _ = ((m : ℝ≥0∞) + 2) * 8 * pdig := by ring

/-- **`RestGrind`'s error, closed**: `εrest n Q M ≤ 8 (Q + kP1 n + 3) (M + Q + kP1 n + 2) 2^-256`. -/
theorem εrest_le (n Q M : ℕ) :
    εrest n Q M ≤ ((Q : ℝ≥0∞) + kP1 n + 3) * (((M + Q + kP1 n : ℕ) : ℝ≥0∞) + 2) * 8 * pdig := by
  have hN : nInv ≤ pdig := by rw [nInv_eq]; exact inv_pow_le_pdig (by norm_num)
  set x : ℝ≥0∞ := ((M + Q + kP1 n : ℕ) : ℝ≥0∞)
  unfold εrest
  rw [mul_assoc 3 x nInv]
  calc ((Q : ℝ≥0∞) + kP1 n) * εstep (M + Q + kP1 n) + 3 * (x * nInv)
      ≤ ((Q : ℝ≥0∞) + kP1 n) * ((x + 2) * 8 * pdig) + 3 * ((x + 2) * 8 * pdig) := by
        have hx : x * nInv ≤ (x + 2) * 8 * pdig :=
          calc x * nInv ≤ (x + 2) * pdig := mul_le_mul' le_self_add hN
            _ ≤ (x + 2) * 8 * pdig := by
              rw [mul_assoc (x + 2)]
              exact mul_le_mul' le_rfl (le_mul_of_one_le_left' (by norm_num))
        exact add_le_add (mul_le_mul' le_rfl (εstep_le _)) (mul_le_mul' le_rfl hx)
    _ = ((Q : ℝ≥0∞) + kP1 n + 3) * (x + 2) * 8 * pdig := by ring

/-! ### `PreLam` at any layout -/

/-- **`PreLam`, closed**: `εpre Q Qpre = εz L.n Qpre + εrootPre L.n Qpre + εrest L.n Q (Qpre + 2^height L.n + L.n)`. -/
theorem preLam (L : V5zCore.Layout) (hh : 1 ≤ height L.n) (hn : L.n ≤ 256) (nq : ℕ) (good : List E → Prop) :
    PreLam L nq good (fun Q Qpre ↦ εz L.n Qpre + εrootPre L.n Qpre +
      εrest L.n Q (Qpre + 2 ^ height L.n + L.n)) :=
  preLam_of_core L (coreGrind_of_rest L hh hn (restGrind L)) nq good

/-- **`PreLam` at `W`.** -/
theorem preLam_W (nq : ℕ) (good : List E → Prop) :
    PreLam wLayout nq good (fun Q Qpre ↦ εz wLayout.n Qpre + εrootPre wLayout.n Qpre +
      εrest wLayout.n Q (Qpre + 2 ^ height wLayout.n + wLayout.n)) :=
  preLam wLayout (by rw [show wLayout.n = 26 from rfl, height_26]; omega) (by rw [show wLayout.n = 26 from rfl]; omega)
    nq good

/-- **`PreLam` at `T`.** -/
theorem preLam_T (nq : ℕ) (good : List E → Prop) :
    PreLam tLayout nq good (fun Q Qpre ↦ εz tLayout.n Qpre + εrootPre tLayout.n Qpre +
      εrest tLayout.n Q (Qpre + 2 ^ height tLayout.n + tLayout.n)) :=
  preLam tLayout (by rw [show tLayout.n = 28 from rfl, height_28]; omega) (by rw [show tLayout.n = 28 from rfl]; omega)
    nq good

end

end V5z.StepWT

/-- info: 'V5z.StepWT.restGrind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.restGrind

/-- info: 'V5z.StepWT.preLam_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.preLam_W

/-- info: 'V5z.StepWT.preLam_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.preLam_T
