-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsCore`). `badB_absorb_seed_avg` and
-- `badB_spongeF_avg` follow `formal/Zk5FS/Zk5FS/Openings.lean`'s `badB_absorb_seed`, `badB_spongeF`.
import PlainZkTable.CoinsAltFront

/-!
# The cost of `midC` from the claim's sponge on

* **`badB_spongeF_avg`**: the claim's sponge (`Zk5FS.spongeF`) costs its first block's local cost and `δq L` for
  each later block and the seed, then its continuation's cost averaged over the seed's answer.
* **`badB_sample_chain`**: a squeeze from a sponge whose state is the previous answer costs `δq L` (its input carries
  that answer's capacity, of mass `2^-576 ≤ 2^-192`).
* **`readsC_bind_pure`**, **`absorbC_pure`**: reads with a short queue make no permutation call.
* **`badB_laneRounds`**: `k` lane rounds after a tracked answer cost `k · δq L`.
* **`badB_spongeMid`**: the part of `midC` from the claim's sponge on (the sponge, the root's halves, `λ`, two
  reads, six lane rounds, then a cost-free continuation): `εq` of the first block `+ (blocks + 1 + 7) · δq L`.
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

/-! ## The claim's sponge, the continuation averaged over the seed's answer -/

theorem badB_absorb_seed_avg (L N : ℕ) (K : Sponge → FProg A α) (B : ℝ≥0∞) :
    ∀ (b : ℕ) (d : List UInt8) (x : KeccakState) (s : Edges × A), s.1.length + b + 3 ≤ L → s.1.length + b + 2 ≤ N →
      (∀ (x' : KeccakState) (s' : Edges × A), s'.1.length ≤ N →
        ∑' y, Pr{let z ← uState}[z = y] * badB (K ⟨y, []⟩) ((x', y) :: s'.1, s'.2) ≤ B) →
      ∑' y, Pr{let z ← uState}[z = y] * badB ((absorbF b y d).bind fun st ↦
          .q (seedInput (digestOf st) zeroDigest) fun st' ↦ K ⟨st', []⟩) ((x, y) :: s.1, s.2) ≤
        (b + 2) * δq L + B
  | 0, d, x, s, hs, hN, hK => by
    simp only [absorbF, FProg.bind]
    refine (badB_chain L x (fun y ↦ blockIn y (padBlock d)) (prEvent_state_inj _)
      (fun y y' ↦ .q (seedInput (digestOf y') zeroDigest) fun st' ↦ K ⟨st', []⟩) s (by omega) (δq L + B)
      fun y ↦ ?_).trans (le_of_eq (by push_cast; ring))
    refine badB_chain L _ (fun y ↦ seedInput (digestOf y) zeroDigest)
      (fun z ↦ prEvent_uState_digest _ Zk5FS.seedInput_inj z) (fun _ st' ↦ K ⟨st', []⟩) ((x, y) :: s.1, s.2)
      (by simp only [List.length_cons]; omega) B fun y' ↦ ?_
    exact hK _ ((blockIn y (padBlock d), y') :: (x, y) :: s.1, s.2) (by simp only [List.length_cons]; omega)
  | b + 1, d, x, s, hs, hN, hK => by
    simp only [absorbF, FProg.bind]
    refine (badB_chain L x (fun y ↦ blockIn y (d.take rate)) (prEvent_state_inj _)
      (fun _ y' ↦ (absorbF b y' (d.drop rate)).bind fun st ↦
        .q (seedInput (digestOf st) zeroDigest) fun st' ↦ K ⟨st', []⟩) s (by omega)
      ((b + 2) * δq L + B) fun y ↦ ?_).trans (le_of_eq (by push_cast; ring))
    exact badB_absorb_seed_avg L N K B b (d.drop rate) _ ((x, y) :: s.1, s.2)
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega) hK

/-- **The claim's sponge, then a continuation averaged over the seed's answer.** -/
theorem badB_spongeF_avg (L : ℕ) (c : Commitment) (claim : Claim) (K : Sponge → FProg A α) (s : Edges × A)
    (hs : s.1.length + (pcsClaimBytes c claim).length / rate + 2 ≤ L) (B : ℝ≥0∞)
    (hK : ∀ (x : KeccakState) (s' : Edges × A), s'.1.length ≤ s.1.length + (pcsClaimBytes c claim).length / rate + 1 →
      ∑' y, Pr{let z ← uState}[z = y] * badB (K ⟨y, []⟩) ((x, y) :: s'.1, s'.2) ≤ B) :
    badB ((Zk5FS.spongeF c claim).bind K) s ≤
      εq s (Zk5FS.firstBlock (pcsClaimBytes c claim)) + ((pcsClaimBytes c claim).length / rate + 1 : ℕ) * δq L +
        B := by
  generalize hd : pcsClaimBytes c claim = d at hs hK ⊢
  simp only [Zk5FS.spongeF, hd, PcsQuotient.EndToEnd.keccakF, FProg.bind_assoc, FProg.bind]
  unfold Zk5FS.firstBlock
  generalize hb : d.length / rate = b at hs hK ⊢
  cases b with
  | zero =>
    simp only [absorbF, FProg.bind, ite_true]
    rw [badB_q, show εq s (blockIn zeroSt (padBlock d)) + ((0 + 1 : ℕ) : ℝ≥0∞) * δq L + B =
      εq s (blockIn zeroSt (padBlock d)) + (δq L + B) by push_cast; ring]
    refine add_le_add le_rfl ?_
    refine badB_chain L _ (fun y ↦ seedInput (digestOf y) zeroDigest)
      (fun z ↦ prEvent_uState_digest _ Zk5FS.seedInput_inj z) (fun _ st' ↦ K ⟨st', []⟩) s (by omega) B
      fun y' ↦ ?_
    exact hK _ ((blockIn zeroSt (padBlock d), y') :: s.1, s.2) (by simp only [List.length_cons]; omega)
  | succ b =>
    simp only [absorbF, FProg.bind, Nat.succ_ne_zero, ite_false]
    rw [badB_q, show εq s (blockIn zeroSt (d.take rate)) + ((b + 1 + 1 : ℕ) : ℝ≥0∞) * δq L + B =
      εq s (blockIn zeroSt (d.take rate)) + ((b + 2) * δq L + B) by push_cast; ring]
    refine add_le_add le_rfl ?_
    exact badB_absorb_seed_avg L (s.1.length + (b + 1) + 1) K B b (d.drop rate) _ s (by omega) (by omega) hK

/-! ## A squeeze after a tracked answer -/

theorem pcap_le_pmax : pcap ≤ pmax := by
  rw [pcap, pmax_eq]
  exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))

theorem duplexInput_cap (y : KeccakState) (pend : List (E × ℕ)) (j : ℕ) (hj : 16 ≤ j) (hj' : j < 25) :
    (duplexInput ⟨y, pend⟩)[j] = y[j] := by
  unfold duplexInput
  rw [Vector.getElem_ofFn, ite_eq_right (show ¬ j < 16 by omega)]
  exact lane_eq' y j hj'

/-- The input of a squeeze carries the sponge's capacity: mass at most `2^-576` in the state. -/
theorem prEvent_duplexInput (pend : KeccakState → List (E × ℕ)) (z : KeccakState) :
    Pr{let y ← uState}[duplexInput ⟨y, pend y⟩ = z] ≤ pmax := by
  refine le_trans ?_ pcap_le_pmax
  rw [← prEvent_cap z]
  refine prEvent_mono _ _ (fun y ↦ ∀ j : Fin 25, 16 ≤ j.val → y[j] = z[j]) fun y h j hj ↦ ?_
  subst h
  rw [Fin.getElem_fin, Fin.getElem_fin]
  exact (duplexInput_cap y (pend y) j.val hj j.isLt).symm

theorem qAt_bind (c : Bool) (x : KeccakState) (k : KeccakState → CProg A α) (g : α → CProg A β) :
    (qAt c x k).bind g = qAt c x fun y ↦ (k y).bind g := by
  unfold qAt; cases c <;> rfl

theorem erase_sampleC_bind (c : Bool) (sp : Sponge) (S : Option (Script Unit))
    (K : E × Sponge × Option (Script Unit) → CProg A β) :
    ((sampleC c sp S).bind K).erase =
      .q (duplexInput sp) fun st ↦ (K (challengeOf st, ⟨st, []⟩, Script.afterSample (challengeOf st) S)).erase := by
  unfold sampleC
  rw [qAt_bind, erase_qAt]
  rfl

/-- **A squeeze chained to the previous answer** costs `δq L`, then its continuation averaged over its answer. -/
theorem badB_sample_chain (L : ℕ) (c : Bool) (pend : KeccakState → List (E × ℕ))
    (S : KeccakState → Option (Script Unit)) (K : KeccakState → E × Sponge × Option (Script Unit) → CProg A β)
    (x : KeccakState) (s : Edges × A) (hs : s.1.length + 1 ≤ L) (B : ℝ≥0∞)
    (hK : ∀ y, ∑' y', Pr{let z ← uState}[z = y'] *
      badB (K y (challengeOf y', ⟨y', []⟩, Script.afterSample (challengeOf y') (S y))).erase
        ((duplexInput ⟨y, pend y⟩, y') :: (x, y) :: s.1, s.2) ≤ B) :
    ∑' y, Pr{let z ← uState}[z = y] * badB ((sampleC c ⟨y, pend y⟩ (S y)).bind (K y)).erase ((x, y) :: s.1, s.2) ≤
      δq L + B := by
  simp only [erase_sampleC_bind]
  exact badB_chain L x (fun y ↦ duplexInput ⟨y, pend y⟩) (prEvent_duplexInput pend)
    (fun y st ↦ (K y (challengeOf st, ⟨st, []⟩, Script.afterSample (challengeOf st) (S y))).erase) s hs B hK

/-! ## Reads with a short queue -/

theorem absorbC_pure (sp : Sponge) (x : E) (tag : ℕ) (k : Sponge → CProg A α) (h : sp.pending.length ≠ rateScalars) :
    absorbC sp x tag k = k { sp with pending := sp.pending ++ [(x, tag)] } := by
  unfold absorbC; rw [ite_eq_right h]

/-- The sponge and script after `k` reads with a short queue. -/
def readsOut : ℕ → Sponge → Option (Script Unit) → Sponge × Option (Script Unit)
  | 0, sp, S => (sp, S)
  | k + 1, sp, S => readsOut k { sp with pending := sp.pending ++ [(Script.msgOf S, dsObserve)] } (Script.afterSend S)

theorem readsOut_state : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)), (readsOut k sp S).1.state = sp.state
  | 0, _, _ => rfl
  | k + 1, _, _ => readsOut_state k _ _

/-- **Reads with a short queue are pure.** -/
theorem readsC_bind_pure (K : Sponge × Option (Script Unit) → CProg A β) :
    ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)), sp.pending.length + k ≤ rateScalars →
      (readsC k sp S).bind K = K (readsOut k sp S)
  | 0, _, _, _ => rfl
  | k + 1, sp, S, h => by
    simp only [readsC]
    rw [absorbC_pure _ _ _ _ (by simp only [rateScalars] at h ⊢; omega), readsC_bind_pure K k _ _
      (by simp only [List.length_append, List.length_singleton]; omega)]
    rfl

/-! ## The lane rounds -/

/-- Two black-box steps and a return cost nothing. -/
theorem badB_steps_ret {γ δ : Type} (m : StateT (Edges × A) ProbComp γ) (m' : γ → StateT (Edges × A) ProbComp δ)
    (f : γ → δ → α) (s : Edges × A) :
    badB (CProg.step m fun a ↦ CProg.step (m' a) fun b ↦ CProg.ret (f a b)).erase s = 0 := by
  simp [erase, badB]

theorem laneRoundsC_succ_bind (k : ℕ) (sp : Sponge) (S : Option (Script Unit))
    (K : List E × Sponge × Option (Script Unit) → CProg A β) :
    ((laneRoundsC (k + 1) sp S).bind K).erase =
      .q (duplexInput sp) fun st ↦
        ((laneRoundsC k (readsOut 2 ⟨st, []⟩ (Script.afterSample (challengeOf st) S)).1
            (readsOut 2 ⟨st, []⟩ (Script.afterSample (challengeOf st) S)).2).bind fun r ↦
          K (challengeOf st :: r.1, r.2.1, r.2.2)).erase := by
  simp only [laneRoundsC, cbind_assoc, CProg.bind]
  rw [erase_sampleC_bind]
  congr 1

/-- **`k` lane rounds after a tracked answer** cost `k · δq L`, then the continuation's. -/
theorem badB_laneRounds (L : ℕ) (B : ℝ≥0∞) :
    ∀ (k : ℕ) (pend : KeccakState → List (E × ℕ)) (S : KeccakState → Option (Script Unit))
      (K : KeccakState → List E × Sponge × Option (Script Unit) → CProg A β) (x : KeccakState) (s : Edges × A),
      s.1.length + k ≤ L → (∀ y r s', badB (K y r).erase s' ≤ B) →
      ∑' y, Pr{let z ← uState}[z = y] *
          badB ((laneRoundsC k ⟨y, pend y⟩ (S y)).bind (K y)).erase ((x, y) :: s.1, s.2) ≤ k * δq L + B
  | 0, pend, S, K, x, s, _, hK => by
    simp only [laneRoundsC, CProg.bind, Nat.cast_zero, zero_mul, zero_add]
    exact wavg_le _ _ _ fun y _ ↦ hK _ _ _
  | k + 1, pend, S, K, x, s, hs, hK => by
    simp only [laneRoundsC_succ_bind]
    refine (badB_chain L x (fun y ↦ duplexInput ⟨y, pend y⟩) (prEvent_duplexInput pend) _ s (by omega)
      (k * δq L + B) fun y ↦ ?_).trans (le_of_eq (by push_cast; ring))
    have h := badB_laneRounds L B k
      (fun st ↦ (readsOut 2 ⟨st, []⟩ (Script.afterSample (challengeOf st) (S y))).1.pending)
      (fun st ↦ (readsOut 2 ⟨st, []⟩ (Script.afterSample (challengeOf st) (S y))).2)
      (fun st r ↦ K y (challengeOf st :: r.1, r.2.1, r.2.2)) (duplexInput ⟨y, pend y⟩) ((x, y) :: s.1, s.2)
      (by simp only [List.length_cons]; omega) (fun _ _ _ ↦ hK _ _ _)
    refine le_of_eq_of_le ?_ h
    refine tsum_congr fun st ↦ ?_
    congr 3

/-! ## From the claim's sponge on -/

theorem badB_ofF_bind (H : α → FProg A β) : ∀ (P : FProg A α) (s : Edges × A),
    badB ((ofF P).erase.bind H) s = badB (P.bind H) s
  | .ret _, _ => rfl
  | .step m k, s => by simp only [ofF, erase, FProg.bind, badB, badB_ofF_bind H (k _)]
  | .q x k, s => by simp only [ofF, erase, FProg.bind, badB, badB_ofF_bind H (k _)]
  | .r k, s => by simp only [ofF, erase, FProg.bind, badB, badB_ofF_bind H (k _)]

/-- **The cost from the seed's answer on**: the root's halves absorbed, `λ`, two reads, six lane rounds, then a
continuation of cost at most `B`. -/
theorem badB_fromSeed (L : ℕ) (a0 a1 : E) (S0 : Option (Script Unit))
    (Kf : E × Sponge × Option (Script Unit) → List E × Sponge × Option (Script Unit) → CProg A β) (B : ℝ≥0∞)
    (hKf : ∀ r1 r3 s', badB (Kf r1 r3).erase s' ≤ B) (x : KeccakState) (s : Edges × A) (hs : s.1.length + 8 ≤ L) :
    ∑' y, Pr{let z ← uState}[z = y] * badB (absorbC ⟨y, []⟩ a0 dsObserve fun sp ↦
        absorbC sp a1 dsObserve fun sp ↦ (sampleC true sp S0).bind fun r1 ↦
          (readsC 2 r1.2.1 r1.2.2).bind fun r2 ↦ (laneRoundsC 6 r2.1 r2.2).bind fun r3 ↦ Kf r1 r3).erase
        ((x, y) :: s.1, s.2) ≤ 7 * δq L + B := by
  have e : ∀ y : KeccakState, (absorbC ⟨y, []⟩ a0 dsObserve fun sp ↦
        absorbC sp a1 dsObserve fun sp ↦ (sampleC true sp S0).bind fun r1 ↦
          (readsC 2 r1.2.1 r1.2.2).bind fun r2 ↦ (laneRoundsC (A := A) 6 r2.1 r2.2).bind fun r3 ↦ Kf r1 r3) =
      (sampleC true ⟨y, [(a0, dsObserve), (a1, dsObserve)]⟩ S0).bind fun r1 ↦
        (laneRoundsC 6 (readsOut 2 r1.2.1 r1.2.2).1 (readsOut 2 r1.2.1 r1.2.2).2).bind fun r3 ↦ Kf r1 r3 := by
    intro y
    rw [absorbC_pure _ _ _ _ (by simp [rateScalars]), absorbC_pure _ _ _ _ (by simp [rateScalars])]
    simp only [List.nil_append, List.singleton_append]
    unfold sampleC
    rw [qAt_bind, qAt_bind]
    congr 1
  simp only [e]
  refine (badB_sample_chain L true (fun _ ↦ [(a0, dsObserve), (a1, dsObserve)]) (fun _ ↦ S0) _ x s (by omega)
    (6 * δq L + B) fun y ↦ ?_).trans (le_of_eq (by ring))
  have h := badB_laneRounds L B 6
    (fun st ↦ (readsOut 2 ⟨st, []⟩ (Script.afterSample (challengeOf st) S0)).1.pending)
    (fun st ↦ (readsOut 2 ⟨st, []⟩ (Script.afterSample (challengeOf st) S0)).2)
    (fun st r3 ↦ Kf (challengeOf st, ⟨st, []⟩, Script.afterSample (challengeOf st) S0) r3)
    (duplexInput ⟨y, [(a0, dsObserve), (a1, dsObserve)]⟩) ((x, y) :: s.1, s.2)
    (by simp only [List.length_cons]; omega) (fun _ _ _ ↦ hKf _ _ _)
  refine le_of_eq_of_le ?_ (h.trans (le_of_eq (by push_cast; ring)))
  refine tsum_congr fun st ↦ ?_
  congr 3

/-- **The part of `midC` from the claim's sponge on**: the sponge, the root's halves, `λ`, two reads, six lane
rounds, then a continuation of cost at most `B`. -/
theorem badB_spongeMid (L : ℕ) (c : Commitment) (claim : Claim) (a0 a1 : E) (S0 : Option (Script Unit))
    (Kf : E × Sponge × Option (Script Unit) → List E × Sponge × Option (Script Unit) → CProg A β) (B : ℝ≥0∞)
    (hKf : ∀ r1 r3 s', badB (Kf r1 r3).erase s' ≤ B) (s : Edges × A)
    (hs : s.1.length + (pcsClaimBytes c claim).length / rate + 2 + 8 ≤ L) :
    badB ((ofF (Zk5FS.spongeF c claim)).bind fun sp ↦ absorbC sp a0 dsObserve fun sp ↦
        absorbC sp a1 dsObserve fun sp ↦ (sampleC true sp S0).bind fun r1 ↦
          (readsC 2 r1.2.1 r1.2.2).bind fun r2 ↦ (laneRoundsC 6 r2.1 r2.2).bind fun r3 ↦ Kf r1 r3).erase s ≤
      εq s (Zk5FS.firstBlock (pcsClaimBytes c claim)) + ((pcsClaimBytes c claim).length / rate + 1 : ℕ) * δq L +
        (7 * δq L + B) := by
  rw [erase_bind, badB_ofF_bind]
  refine badB_spongeF_avg L c claim _ s (by omega) _ fun x s' hs' ↦ ?_
  exact badB_fromSeed L a0 a1 S0 Kf B hKf x s' (by omega)

end

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.badB_spongeMid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms badB_spongeMid

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.badB_laneRounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms badB_laneRounds

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.badB_steps_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms badB_steps_ret

end V5zCore.PlainZkTable.CoinsAlt
