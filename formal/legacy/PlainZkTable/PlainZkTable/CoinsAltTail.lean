-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsCore`, the tail's cost).
import PlainZkTable.CoinsAltCore

/-!
# The cost of the tail (`badB_tailC`)

The tail of the opening's coins (`tailC`): level 1's out-of-domain samples, three reads, the proof of work, the
query squeezes. After a tracked answer `y` whose sponge `spf y` has a full queue (its first sample's input of mass at
most `2^-192` in `y`), every later sponge call's input carries the previous answer's capacity (lanes `16 … 24`,
mass `2^-576`): the samples chain (`badB_chain`), the reads are pure, the trials carry the last sample's capacity
(`badB_searchF_chain'`, the queue a function of the answer), and the query squeezes chain from the accepted trial's
answer, its capacity uniform given the test (`prEvent_ok_cap`).

**`badB_tailC`**: `(n − 6 + q0 n) δq L + 2^17 ((L + 1) 2^-576 + L 2^-1600) + ((L + 1) 2^-576 + L 2^-1600)`.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open FProg CProg
open scoped ENNReal

set_option autoImplicit false

noncomputable section

variable {A α β : Type}

/-! ## Masses -/

theorem tail_pcap_le_pmax : pcap ≤ pmax := by
  rw [pcap, pmax_eq]
  exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- A duplex input carries the sponge state's capacity. -/
theorem tail_duplexInput_cap (sp : Sponge) (j : ℕ) (hj : 16 ≤ j) (hj' : j < 25) :
    (duplexInput sp)[j] = sp.state[j] := by
  unfold duplexInput
  rw [Vector.getElem_ofFn, ite_eq_right (show ¬ j < 16 by omega)]
  exact lane_eq' sp.state j hj'

/-- **A duplex input's mass in the state**: `2^-576`, whatever the queue (a function of the state). -/
theorem tail_prEvent_duplexInput (pend : KeccakState → List (E × ℕ)) (z : KeccakState) :
    Pr{let y ← uState}[duplexInput ⟨y, pend y⟩ = z] ≤ pcap := by
  rw [← prEvent_cap z]
  refine prEvent_mono _ _ (fun y ↦ ∀ j : Fin 25, 16 ≤ j.val → y[j] = z[j]) fun y h j hj ↦ ?_
  subst h
  rw [Fin.getElem_fin, Fin.getElem_fin]
  exact (tail_duplexInput_cap ⟨y, pend y⟩ j.val hj j.isLt).symm

theorem prEvent_duplexInput_pmax (pend : KeccakState → List (E × ℕ)) (z : KeccakState) :
    Pr{let y ← uState}[duplexInput ⟨y, pend y⟩ = z] ≤ pmax :=
  (tail_prEvent_duplexInput pend z).trans tail_pcap_le_pmax

/-- **A trial passes and the next input is given**: at most `2^-17 · 2^-576`. -/
theorem prEvent_ok_duplex (nonce : E) (pend : KeccakState → List (E × ℕ)) (z : KeccakState) :
    Pr{let y ← uState}[powOk 17 nonce (challengeOf y) = true ∧ duplexInput ⟨y, pend y⟩ = z] ≤
      qOk 17 * pcap := by
  rw [← prEvent_ok_cap (by norm_num) (by norm_num) nonce z]
  refine prEvent_mono _ _ _ fun y h ↦ ⟨h.1, fun j hj ↦ ?_⟩
  rw [← h.2, Fin.getElem_fin, Fin.getElem_fin]
  exact (tail_duplexInput_cap ⟨y, pend y⟩ j.val hj j.isLt).symm

/-- The joint event over the edges' inputs. -/
theorem prEvent_ok_inDom (nonce : E) (pend : KeccakState → List (E × ℕ)) (s : Edges × A) :
    Pr{let y ← uState}[powOk 17 nonce (challengeOf y) = true ∧ inDom s (duplexInput ⟨y, pend y⟩)] ≤
      s.1.length * (qOk 17 * pcap) := by
  classical
  have h : ∀ l : List KeccakState, Pr{let y ← uState}[powOk 17 nonce (challengeOf y) = true ∧
      duplexInput ⟨y, pend y⟩ ∈ l] ≤ l.length * (qOk 17 * pcap) := by
    intro l
    induction l with
    | nil => rw [(prEvent_eq_zero_iff _ _).2 fun _ _ h ↦ List.not_mem_nil h.2]; exact zero_le
    | cons a l ih =>
      calc Pr{let y ← uState}[powOk 17 nonce (challengeOf y) = true ∧ duplexInput ⟨y, pend y⟩ ∈ a :: l]
          ≤ Pr{let y ← uState}[powOk 17 nonce (challengeOf y) = true ∧ duplexInput ⟨y, pend y⟩ = a] +
            Pr{let y ← uState}[powOk 17 nonce (challengeOf y) = true ∧ duplexInput ⟨y, pend y⟩ ∈ l] :=
            (prEvent_mono _ _ (fun y ↦ (powOk 17 nonce (challengeOf y) = true ∧ duplexInput ⟨y, pend y⟩ = a) ∨
              (powOk 17 nonce (challengeOf y) = true ∧ duplexInput ⟨y, pend y⟩ ∈ l)) fun y hy ↦ by
                rcases List.mem_cons.1 hy.2 with h | h
                · exact Or.inl ⟨hy.1, h⟩
                · exact Or.inr ⟨hy.1, h⟩).trans (prEvent_or_le _ _ _)
        _ ≤ qOk 17 * pcap + l.length * (qOk 17 * pcap) := add_le_add (prEvent_ok_duplex nonce pend a) ih
        _ = (a :: l).length * (qOk 17 * pcap) := by rw [List.length_cons, Nat.cast_succ]; ring
  calc Pr{let y ← uState}[powOk 17 nonce (challengeOf y) = true ∧ inDom s (duplexInput ⟨y, pend y⟩)]
      ≤ Pr{let y ← uState}[powOk 17 nonce (challengeOf y) = true ∧
          duplexInput ⟨y, pend y⟩ ∈ s.1.map Prod.fst] :=
        prEvent_mono _ _ (fun y ↦ powOk 17 nonce (challengeOf y) = true ∧
          duplexInput ⟨y, pend y⟩ ∈ s.1.map Prod.fst) fun y hy ↦ ⟨hy.1, mem_of_inDom hy.2⟩
    _ ≤ _ := (h _).trans (by simp)

/-! ## The search, its queue a function of the answer -/

open Classical in
/-- `badB_searchF_chain` with the queue a function of the previous answer. -/
theorem badB_searchF_chain' {bits : ℕ} (hb : bits ≠ 0) (hb' : bits ≤ 64) (pend : KeccakState → List (E × ℕ))
    (hpend : ∀ y, (pend y).length ≤ 3) (x₀ : KeccakState) (s : Edges × A) (c L : ℕ) (hc : c ≤ 2 ^ 64)
    (hL : s.1.length + 1 + c ≤ L)
    (Kn : KeccakState → FProg A α) (Ks : KeccakState → E → KeccakState → FProg A α) (B : ℝ≥0∞)
    (hKn : ∀ y s', badB (Kn y) s' ≤ B)
    (hKs : ∀ y j (s' : Edges × A), s'.1.length ≤ L →
      ∑' y', Pr{let z ← uState}[z = y'] * (if powOk bits (LeanVM.Prover.nonceOf j) (challengeOf y') = true then
        badB (Ks y (LeanVM.Prover.nonceOf j) y') ((trialIn ⟨y, pend y⟩ j, y') :: s'.1, s'.2) else 0) ≤
          qOk bits * B) :
    ∑' y, Pr{let z ← uState}[z = y] * badB (searchF bits ⟨y, pend y⟩ (Kn y) (Ks y) 0 c) ((x₀, y) :: s.1, s.2) ≤
      2 ^ bits * ((s.1.length + 1) * pcap + L * nInv) + B := by
  set r := 1 - qOk bits
  set δ : ℝ≥0∞ := (s.1.length + 1) * pcap + L * nInv
  have hq1 : qOk bits ≤ 1 := ENNReal.inv_le_one.2 (one_le_pow₀ (by norm_num))
  have hpt : ∀ y, badB (searchF bits ⟨y, pend y⟩ (Kn y) (Ks y) 0 c) ((x₀, y) :: s.1, s.2) ≤
      geomSum r (fun j ↦ (if inDom ((x₀, y) :: s.1, s.2) (trialIn ⟨y, pend y⟩ j) then 1 else 0) + L * nInv) 0 c +
        B :=
    fun y ↦ by
      have := badB_searchF hb hb' ⟨y, pend y⟩ (2 ^ 64) L
        (fun j j' hj hj' h ↦ trialIn_inj ⟨y, pend y⟩ (hpend y) hj hj' h) (Kn y) (Ks y) B (hKn y)
        (fun j s' hs' ↦ hKs y j s' hs') c 0 [] ((x₀, y) :: s.1, s.2) (by simp) (by omega)
        (by simp only [List.length_nil, List.length_cons]; omega)
      simpa using this
  have hterm : ∀ j, ∑' y, Pr{let z ← uState}[z = y] *
      ((if inDom ((x₀, y) :: s.1, s.2) (trialIn ⟨y, pend y⟩ j) then 1 else 0) + L * nInv) ≤ δ := fun j ↦ by
    rw [tsum_add_const, tsum_ind]
    refine add_le_add ?_ le_rfl
    calc Pr{let y ← uState}[inDom ((x₀, y) :: s.1, s.2) (trialIn ⟨y, pend y⟩ j)]
        ≤ Pr{let y ← uState}[trialIn ⟨y, pend y⟩ j ∈ x₀ :: s.1.map Prod.fst] := by
          refine prEvent_mono _ _ _ fun y h ↦ ?_
          have := mem_of_inDom h
          simpa using this
      _ ≤ ((x₀ :: s.1.map Prod.fst).length : ℝ≥0∞) * pcap :=
          prEvent_mem_le _ (fun y ↦ trialIn ⟨y, pend y⟩ j) pcap
            (fun z ↦ tail_prEvent_duplexInput (fun y ↦ pend y ++ [(LeanVM.Prover.nonceOf j, dsPowNonce)]) z) _
      _ = (s.1.length + 1) * pcap := by simp [add_comm]
  calc ∑' y, Pr{let z ← uState}[z = y] * badB (searchF bits ⟨y, pend y⟩ (Kn y) (Ks y) 0 c) ((x₀, y) :: s.1, s.2)
      ≤ ∑' y, Pr{let z ← uState}[z = y] *
          (geomSum r (fun j ↦ (if inDom ((x₀, y) :: s.1, s.2) (trialIn ⟨y, pend y⟩ j) then 1 else 0) + L * nInv)
            0 c + B) := ENNReal.tsum_le_tsum fun y ↦ by gcongr; exact hpt y
    _ = ∑ i ∈ Finset.range c, r ^ i * ∑' y, Pr{let z ← uState}[z = y] *
          ((if inDom ((x₀, y) :: s.1, s.2) (trialIn ⟨y, pend y⟩ i) then 1 else 0) + L * nInv) + B := by
        rw [tsum_add_const]
        congr 1
        unfold geomSum
        simp_rw [Finset.mul_sum, zero_add]
        rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun y ↦ by ring
    _ ≤ ∑ i ∈ Finset.range c, r ^ i * δ + B := by
        gcongr with i hi
        exact hterm i
    _ ≤ 2 ^ bits * δ + B := by
        gcongr
        rw [← Finset.sum_mul]
        gcongr
        calc ∑ i ∈ Finset.range c, r ^ i ≤ ∑' i, r ^ i := ENNReal.sum_le_tsum _
          _ = (1 - r)⁻¹ := ENNReal.tsum_geometric r
          _ = 2 ^ bits := by rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hq1, qOk, inv_inv]

/-! ## The pieces -/

/-- **The query squeezes**, after a tracked answer: each chained by capacity. -/
theorem badB_queriesC (d L : ℕ) : ∀ (fuel rem : ℕ) (x : KeccakState) (s : Edges × A)
    (Kf : KeccakState → List ℕ → CProg A β) (B : ℝ≥0∞), s.1.length + 1 + fuel ≤ L →
    (∀ y l s', badB (Kf y l).erase s' ≤ B) →
    ∑' y, Pr{let z ← uState}[z = y] * badB ((queriesC d fuel rem ⟨y, []⟩).bind (Kf y)).erase ((x, y) :: s.1, s.2) ≤
      fuel * δq L + B
  | 0, rem, x, s, Kf, B, _, hK => by
    simp only [queriesC, CProg.bind, CharP.cast_eq_zero, zero_mul, zero_add]
    exact wavg_le _ _ _ fun y _ ↦ hK y [] _
  | fuel + 1, rem, x, s, Kf, B, hs, hK => by
    by_cases hr : rem = 0
    · simp only [queriesC, hr, ite_true, CProg.bind]
      exact wavg_le _ _ _ fun y _ ↦ (hK y [] _).trans le_add_self
    · simp only [queriesC, hr, ite_false, CProg.bind, cbind_assoc, erase]
      refine (badB_chain L x (fun y ↦ duplexInput ⟨y, []⟩) (prEvent_duplexInput_pmax (fun _ ↦ [])) _ s
        (by omega) (fuel * δq L + B) fun y ↦ ?_).trans (le_of_eq (by push_cast; ring))
      exact badB_queriesC d L fuel _ (duplexInput ⟨y, []⟩) ((x, y) :: s.1, s.2) _ B
        (by simp only [List.length_cons]; omega) fun st l s' ↦ hK y _ s'

/-- **The samples**, after a tracked answer: each chained by capacity, then a continuation averaged over the last
answer. -/
theorem badB_samplesC (L : ℕ) (K : Sponge × Option (Script Unit) → CProg A β) (B : ℝ≥0∞) :
    ∀ (k : ℕ) (x : KeccakState) (s : Edges × A) (Sf : KeccakState → Option (Script Unit)),
    s.1.length + 1 + k ≤ L →
    (∀ x' (s' : Edges × A) (Sf' : KeccakState → Option (Script Unit)), s'.1.length ≤ s.1.length + k →
      ∑' y, Pr{let z ← uState}[z = y] * badB (K (⟨y, []⟩, Sf' y)).erase ((x', y) :: s'.1, s'.2) ≤ B) →
    ∑' y, Pr{let z ← uState}[z = y] * badB ((samplesC k ⟨y, []⟩ (Sf y)).bind K).erase ((x, y) :: s.1, s.2) ≤
      k * δq L + B
  | 0, x, s, Sf, _, hK => by
    simp only [samplesC, CProg.bind, CharP.cast_eq_zero, zero_mul, zero_add]
    exact hK x s Sf (Nat.le_add_right _ _)
  | k + 1, x, s, Sf, hs, hK => by
    simp only [samplesC, sampleC, qAt, Bool.false_eq_true, ite_false, CProg.bind, erase]
    refine (badB_chain L x (fun y ↦ duplexInput ⟨y, []⟩) (prEvent_duplexInput_pmax (fun _ ↦ [])) _ s
      (by omega) (k * δq L + B) fun y ↦ ?_).trans (le_of_eq (by push_cast; ring))
    exact badB_samplesC L K B k (duplexInput ⟨y, []⟩) ((x, y) :: s.1, s.2)
      (fun st ↦ Script.afterSample (challengeOf st) (Sf y)) (by simp only [List.length_cons]; omega)
      fun x' s' Sf' hs' ↦ hK x' s' Sf' (by simp only [List.length_cons] at hs'; omega)

/-- Three reads after a sample: pure. -/
theorem readsC_three (y : KeccakState) (S : Option (Script Unit)) (f : Sponge × Option (Script Unit) → CProg A β) :
    (readsC 3 ⟨y, []⟩ S).bind f = f (⟨y, [(Script.msgOf S, dsObserve),
      (Script.msgOf (Script.afterSend S), dsObserve),
      (Script.msgOf (Script.afterSend (Script.afterSend S)), dsObserve)]⟩,
      Script.afterSend (Script.afterSend (Script.afterSend S))) := by
  simp [readsC, absorbC, CProg.bind, rateScalars]

open Classical in
/-- **The query squeezes after the accepted trial**, pointwise: the first squeeze's own cost, then the chain. -/
theorem badB_queries_after (n L : ℕ) (zo : List E) (lam : E) (α : List E) (t y' : KeccakState) (s' : Edges × A)
    (hs : s'.1.length + 2 + q0 n ≤ L) :
    badB ((queriesC (A := A) (n - 5) (q0 n) (q0 n) ⟨y', []⟩).bind fun qs ↦
        CProg.ret (zo, (⟨lam, α, some qs⟩ : Coins.CoinTail))).erase ((t, y') :: s'.1, s'.2) ≤
      (if inDom ((t, y') :: s'.1, s'.2) (duplexInput ⟨y', []⟩) then 1 else 0) + L * nInv + q0 n * δq L := by
  generalize hq : q0 n = q at hs ⊢
  rcases q with _ | f
  · simp [queriesC, CProg.bind, erase, badB]
  · simp only [queriesC, Nat.succ_ne_zero, ite_false, CProg.bind, cbind_assoc, erase]
    rw [badB_q]
    have h1 : εq ((t, y') :: s'.1, s'.2) (duplexInput ⟨y', []⟩) ≤
        (if inDom ((t, y') :: s'.1, s'.2) (duplexInput ⟨y', []⟩) then 1 else 0) + L * nInv :=
      (εq_le _ _).trans (add_le_add le_rfl (by
        gcongr; simp only [List.length_cons]; exact_mod_cast (by omega : s'.1.length + 1 ≤ L)))
    refine (add_le_add h1 (le_trans (badB_queriesC (A := A) (n - 5) L f _ _ _ _ 0 ?_ ?_) (by rw [add_zero]))).trans
      ?_
    · simp only [List.length_cons]; omega
    · intro _ _ _; simp [erase, badB]
    · push_cast
      rw [add_mul, one_mul, add_assoc, add_assoc]
      gcongr
      exact le_self_add

open Classical in
/-- **The search's success continuation**: the query squeezes, jointly with the test. -/
theorem badB_success (n L : ℕ) (zo : List E) (lam : E) (α : List E) (nonce : E) (t : KeccakState)
    (s' : Edges × A) (hs : s'.1.length + 2 + q0 n ≤ L) :
    ∑' y', Pr{let z ← uState}[z = y'] * (if powOk 17 nonce (challengeOf y') = true then
      badB ((queriesC (A := A) (n - 5) (q0 n) (q0 n) ⟨y', []⟩).bind fun qs ↦
        CProg.ret (zo, (⟨lam, α, some qs⟩ : Coins.CoinTail))).erase ((t, y') :: s'.1, s'.2) else 0) ≤
      qOk 17 * ((L + 1) * pcap + (L * nInv + q0 n * δq L)) := by
  set c : ℝ≥0∞ := L * nInv + q0 n * δq L
  have hpt : ∀ y', (if powOk 17 nonce (challengeOf y') = true then
      badB ((queriesC (A := A) (n - 5) (q0 n) (q0 n) ⟨y', []⟩).bind fun qs ↦
        CProg.ret (zo, (⟨lam, α, some qs⟩ : Coins.CoinTail))).erase ((t, y') :: s'.1, s'.2) else 0) ≤
      (if powOk 17 nonce (challengeOf y') = true ∧ inDom ((t, y') :: s'.1, s'.2) (duplexInput ⟨y', []⟩) then 1
        else 0) + (if powOk 17 nonce (challengeOf y') = true then 1 else 0) * c := fun y' ↦ by
    by_cases hok : powOk 17 nonce (challengeOf y') = true
    · rw [ite_eq_left hok, ite_eq_left hok, one_mul]
      refine (badB_queries_after n L zo lam α t y' s' hs).trans ?_
      rw [add_assoc]
      gcongr
      split_ifs <;> simp_all
    · simp [hok]
  calc _ ≤ ∑' y', Pr{let z ← uState}[z = y'] *
        ((if powOk 17 nonce (challengeOf y') = true ∧ inDom ((t, y') :: s'.1, s'.2) (duplexInput ⟨y', []⟩) then 1
          else 0) + (if powOk 17 nonce (challengeOf y') = true then 1 else 0) * c) :=
        ENNReal.tsum_le_tsum fun y' ↦ by gcongr; exact hpt y'
    _ = Pr{let y' ← uState}[powOk 17 nonce (challengeOf y') = true ∧
          inDom ((t, y') :: s'.1, s'.2) (duplexInput ⟨y', []⟩)] +
        Pr{let y' ← uState}[powOk 17 nonce (challengeOf y') = true] * c := by
        rw [tsum_add_le, tsum_ind]
        congr 1
        simp_rw [← mul_assoc]
        rw [ENNReal.tsum_mul_right, tsum_ind]
    _ ≤ (qOk 17 * pcap + s'.1.length * (qOk 17 * pcap)) + qOk 17 * c := by
        rw [prEvent_ok (by norm_num) (by norm_num)]
        gcongr
        calc Pr{let y' ← uState}[powOk 17 nonce (challengeOf y') = true ∧
              inDom ((t, y') :: s'.1, s'.2) (duplexInput ⟨y', []⟩)]
            ≤ Pr{let y' ← uState}[(powOk 17 nonce (challengeOf y') = true ∧ duplexInput ⟨y', []⟩ = t) ∨
                (powOk 17 nonce (challengeOf y') = true ∧ inDom s' (duplexInput ⟨y', []⟩))] := by
              refine prEvent_mono _ _ _ fun y' h ↦ ?_
              rcases (inDom_cons _ _ _ _ _).1 h.2 with h' | h'
              · exact Or.inl ⟨h.1, h'.symm⟩
              · exact Or.inr ⟨h.1, h'⟩
          _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add (prEvent_ok_duplex nonce (fun _ ↦ []) t)
              (prEvent_ok_inDom nonce (fun _ ↦ []) s'))
    _ ≤ qOk 17 * ((L + 1) * pcap + c) := by
        have : (s'.1.length : ℝ≥0∞) ≤ L := by exact_mod_cast (by omega : s'.1.length ≤ L)
        calc qOk 17 * pcap + s'.1.length * (qOk 17 * pcap) + qOk 17 * c
            ≤ qOk 17 * pcap + L * (qOk 17 * pcap) + qOk 17 * c := by gcongr
          _ = qOk 17 * ((L + 1) * pcap + c) := by ring

/-- The search after the reads, its cost averaged over the last sample's answer. -/
theorem badB_afterSamples (n L L' : ℕ) (zo : List E) (lam : E) (α : List E) (x' : KeccakState) (s' : Edges × A)
    (Sf' : KeccakState → Option (Script Unit)) (hL' : s'.1.length + 1 + nonceFuel ≤ L') (hL : L' + 2 + q0 n ≤ L) :
    ∑' y, Pr{let z ← uState}[z = y] * badB (((readsC 3 ⟨y, []⟩ (Sf' y)).bind fun r5 ↦
      if r5.1.pending.length ≠ rateScalars then
        searchC Whir.queryGrindingBits r5.1 (CProg.ret (A := A) (zo, (⟨lam, α, none⟩ : Coins.CoinTail))) (fun _ y ↦
          (queriesC (n - 5) (q0 n) (q0 n) ⟨y, []⟩).bind fun qs ↦ .ret (zo, ⟨lam, α, some qs⟩)) 0 nonceFuel
      else .step (do
        match ← findNonceM edgePerm Whir.queryGrindingBits r5.1 nonceFuel with
        | none => return (zo, (⟨lam, α, none⟩ : Coins.CoinTail))
        | some nonce => do
          let r ← powStepM edgePerm r5.1 nonce
          let qs ← Coins.queriesM edgePerm (n - 5) (q0 n) (q0 n) r.2
          return (zo, ⟨lam, α, some qs⟩)) .ret)).erase ((x', y) :: s'.1, s'.2) ≤
      2 ^ 17 * ((L + 1) * pcap + L * nInv) + ((L + 1) * pcap + (L * nInv + q0 n * δq L)) := by
  simp only [readsC_three, List.length_cons, List.length_nil, rateScalars]
  simp only [show (0 + 1 + 1 + 1 : ℕ) ≠ 4 by decide, ne_eq, not_false_eq_true, ite_true, erase_searchC]
  refine (badB_searchF_chain' (bits := 17) (by norm_num) (by norm_num) _ (fun y ↦ by simp) x' s' nonceFuel L'
    (by unfold nonceFuel; norm_num) hL' _ _ ((L + 1) * pcap + (L * nInv + q0 n * δq L))
    (fun _ _ ↦ by simp [erase, badB]) (fun y j s'' hs'' ↦ ?_)).trans ?_
  · exact badB_success n L zo lam α _ _ s'' (by omega)
  · have h1 : (s'.1.length + 1 : ℝ≥0∞) ≤ L + 1 := by gcongr; exact_mod_cast (by omega : s'.1.length ≤ L)
    have h2 : (L' : ℝ≥0∞) ≤ L := by exact_mod_cast (by omega : L' ≤ L)
    gcongr

/-- **The tail's cost**, after a tracked answer whose sponge's first sample input has mass at most `2^-192`. -/
theorem badB_tailC (n L : ℕ) (hn : 7 ≤ n) (x : KeccakState) (s : Edges × A)
    (spf : KeccakState → Sponge) (Sf : KeccakState → Option (Script Unit)) (zo : List E) (lam : E) (α : List E)
    (hmass : ∀ z, Pr{let y ← uState}[duplexInput (spf y) = z] ≤ pmax)
    (hL : s.1.length + (n - 6) + 3 + nonceFuel + q0 n ≤ L) :
    ∑' y, Pr{let z ← uState}[z = y] * badB (tailC (A := A) n (spf y) (Sf y) zo lam α).erase ((x, y) :: s.1, s.2) ≤
      ((n - 6) + q0 n : ℕ) * δq L + 2 ^ 17 * ((L + 1) * pcap + L * nInv) + ((L + 1) * pcap + L * nInv) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 7 := ⟨n - 7, by omega⟩
  have hj : j + 7 - 6 = j + 1 := by omega
  unfold tailC
  simp only [hj, samplesC, sampleC, qAt, Bool.false_eq_true, ite_false, CProg.bind, erase]
  refine (badB_chain L x (fun y ↦ duplexInput (spf y)) hmass _ s (by omega)
    (j * δq L + (2 ^ 17 * ((L + 1) * pcap + L * nInv) + ((L + 1) * pcap + (L * nInv + q0 (j + 7) * δq L))))
    fun y ↦ ?_).trans ?_
  · refine badB_samplesC L _ _ j (duplexInput (spf y)) ((x, y) :: s.1, s.2)
      (fun st ↦ Script.afterSample (challengeOf st) (Sf y)) (by simp only [List.length_cons]; omega)
      fun x' s' Sf' hs' ↦ ?_
    exact badB_afterSamples (j + 7) L (s.1.length + j + 2 + nonceFuel) zo lam α x' s' Sf'
      (by simp only [List.length_cons] at hs'; omega) (by omega)
  · exact le_of_eq (by push_cast; ring)

end

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.badB_tailC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms badB_tailC

end V5zCore.PlainZkTable.CoinsAlt
