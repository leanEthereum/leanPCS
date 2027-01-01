/-
  LeanPcs.Protocol.Compile.Rom.Complete

  The proof-of-work potential: a bound on the probability that a computation run after an
  adversary against the random oracles rejects because a proof-of-work search ran out of fuel.
-/

module

public import LeanPcs.Protocol.Compile.Rom.Prover
public import LeanPcs.Protocol.Compile.Rom.Final
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanPcs.Protocol.WithHash
public import LeanVM.Protocol.Compile.Rom.Complete

/-!
# The proof-of-work potential

An honest prover fails only at a proof-of-work search, at a sponge whose capacity `c` and waiting
scalars `ps` (all of tag `1`, at most three) fix the inputs of the nonces,
`nonceInput c ps n`, and whose `fuel` nonces all fail. A potential on the log (`powPot`) sums,
over the positions `(c, ps)` some of whose nonce inputs below `fuel` the log holds (`keys`), the
probability `missProb bits ^ untried` that the nonces not yet in the log all fail `passK` (a
`bits`-bit proof of work), or `0` once one passed (`powTerm`). Here `missProb` and `passK` are
upstream's `LeanVM.Protocol.Compile.Rom.missProb` and `LeanVM.Protocol.Compile.Rom.passK`. A nonce
that fails the prover's search, of a narrower grind, fails `passK` too (upstream's
`LeanVM.Protocol.Compile.Rom.powOk_of_passK`). A fresh permutation query keeps a position's term a
martingale (`powTerm_step`), because a nonce fails with probability exactly `missProb bits`
(upstream's `LeanVM.Protocol.Compile.Rom.avg_missProb_eq`), and a position new to the log starts
with its first nonce, its term averaging to `missProb bits ^ fuel` (`powPot_stepF`); hash queries
change nothing (`powPot_append_inl`). The potential engine of
`LeanPcs.Protocol.ToVCVio.Rom.Potential` turns this into the bound. No collision term is needed:
a position's term counts the nonce inputs in the log, whoever queried them.

## Main results

* `prEvent_romExperiment_le_powPot`: for an adversary `A`, then a computation `V` on its output,
  of `Q` queries together, where every log on which `A`'s output meets an event `E` and `V`
  rejects has potential at least `1`, `V` rejects with `E` with probability at most
  `Q · (1 - 2^-bits (1 - 2^-64))^fuel`.
* `searchM_eq_some_none`, `findNonceBelow_eq_some_none`: where the honest prover's search fails.
-/

open LeanVM.Protocol.Compile

namespace LeanPcs.Protocol.Compile.Rom
open LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.Verifier
  LeanPcs.Field
open LeanVM.Protocol (Digest256)
open LeanPcs.Protocol.Rom OracleComp OracleSpec LeanVM.Protocol.Rom
open LeanVM.Prover (nonceOf searchM)
open LeanVM.Prover (findNonceBelow)
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest256` and `KeccakState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Proof-of-work positions -/

/-- The permutation input of the nonce `n` at the capacity `c` with the waiting scalars `ps`: the
nonce absorbed with tag `4` after them, then the permutation (`absorbNonce`). -/
def nonceInput (c : Fin 9 → UInt64) (ps : List (E × ℕ)) (n : ℕ) : KeccakState :=
  duplexOf c (ps ++ [(LeanVM.Prover.nonceOf n, dsPowNonce)])

theorem nonceOf_inj {n n' : ℕ} (hn : n < 2 ^ 64) (hn' : n' < 2 ^ 64)
    (h : LeanVM.Prover.nonceOf n = LeanVM.Prover.nonceOf n') : n = n' := by
  have h0 := congrArg (fun x : E ↦ (x.limb 0).toBitVec.toNat) h
  simp only [LeanVM.Prover.nonceOf, limb_ofLimbs, K.ofBits] at h0
  change (BitVec.ofNat 64 n).toNat = (BitVec.ofNat 64 n').toNat at h0
  simp only [BitVec.toNat_ofNat] at h0
  rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn'] at h0

theorem validPending_key {κ : PowKey} (hκ : Rom.KeyOk κ) (n : ℕ) :
    ValidPending (κ.2 ++ [(LeanVM.Prover.nonceOf n, dsPowNonce)]) := by
  refine ⟨by simp; have := hκ.1; omega, fun e he ↦ ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact Or.inl (hκ.2 e he)
  · rw [List.mem_singleton] at he; subst he; exact Or.inr rfl

/-- Nonce inputs name their position and nonce. -/
theorem nonceInput_inj {κ κ' : PowKey} (hκ : Rom.KeyOk κ) (hκ' : Rom.KeyOk κ') {n n' : ℕ}
    (hn : n < 2 ^ 64) (hn' : n' < 2 ^ 64)
    (h : nonceInput κ.1 κ.2 n = nonceInput κ'.1 κ'.2 n') : κ = κ' ∧ n = n' := by
  have hc := congrArg Rom.capOf h
  simp only [nonceInput, capOf_duplexOf] at hc
  have hp := congrArg parsePending h
  simp only [nonceInput, parsePending_duplexOf _ (validPending_key hκ n),
    parsePending_duplexOf _ (validPending_key hκ' n')] at hp
  obtain ⟨hps, hlast⟩ := List.append_inj' hp rfl
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hlast
  exact ⟨Prod.ext hc hps, nonceOf_inj hn hn' hlast⟩

section Pot

variable (bits fuel : ℕ)

open Classical in
/-- The position of a nonce input below `fuel`, if the input is one. -/
noncomputable def keyOf (t : KeccakState) : Option PowKey :=
  if h : ∃ κ : PowKey, ∃ n, Rom.KeyOk κ ∧ n < fuel ∧ t = nonceInput κ.1 κ.2 n then some h.choose
  else none

open Classical in
/-- The positions some of whose nonce inputs below `fuel` the log holds. -/
noncomputable def keys (ℓ : Log 4) : Finset PowKey := ((fIns ℓ).filterMap (keyOf fuel)).toFinset

open Classical in
/-- The nonces below `fuel` the log has tried at a position. -/
noncomputable def tried (ℓ : Log 4) (κ : PowKey) : Finset ℕ :=
  (Finset.range fuel).filter fun n ↦ lookF ℓ (nonceInput κ.1 κ.2 n) ≠ none

/-- Some nonce below `fuel` passes at a position, in the log, its challenge outside `K`
(`passK`). -/
def Solved (ℓ : Log 4) (κ : PowKey) : Prop :=
  ∃ n < fuel, ∃ v, lookF ℓ (nonceInput κ.1 κ.2 n) = some v ∧ passK bits v = true

open Classical in
/-- The term of a position: `0` once a nonce below `fuel` passed, otherwise the probability that
the nonces below `fuel` not yet tried all fail. -/
noncomputable def powTerm (ℓ : Log 4) (κ : PowKey) : ℝ≥0∞ :=
  if Solved bits fuel ℓ κ then 0 else missProb bits ^ (fuel - (tried fuel ℓ κ).card)

/-- **The proof-of-work potential**: the terms of the positions the log holds. -/
noncomputable def powPot (ℓ : Log 4) : ℝ≥0∞ := ∑ κ ∈ keys fuel ℓ, powTerm bits fuel ℓ κ

theorem powPot_nil : powPot bits fuel [] = 0 := by
  simp [powPot, keys, fIns]

end Pot

/-! ## The step -/

section Step

variable {bits fuel : ℕ}

theorem keyOf_spec {t : KeccakState} {κ : PowKey} (h : keyOf fuel t = some κ) :
    ∃ n, Rom.KeyOk κ ∧ n < fuel ∧ t = nonceInput κ.1 κ.2 n := by
  unfold keyOf at h
  split at h
  next hex =>
    cases h
    exact hex.choose_spec
  · cases h

theorem keyOf_nonceInput (hfuel : fuel ≤ 2 ^ 64) {κ : PowKey} (hκ : Rom.KeyOk κ) {n : ℕ}
    (hn : n < fuel) : keyOf fuel (nonceInput κ.1 κ.2 n) = some κ := by
  have hex : ∃ κ' : PowKey, ∃ n', Rom.KeyOk κ' ∧ n' < fuel ∧
      nonceInput κ.1 κ.2 n = nonceInput κ'.1 κ'.2 n' := ⟨κ, n, hκ, hn, rfl⟩
  unfold keyOf
  split
  next hex' =>
    obtain ⟨n', hκ', hn', he⟩ := hex'.choose_spec
    exact congrArg some (nonceInput_inj hκ hκ' (by omega) (by omega) he).1.symm
  · exact absurd hex ‹_›

/-- The terms of a position whose nonce inputs below `fuel` all differ from `t` do not move. -/
theorem powTerm_append_of_ne {ℓ : Log 4} {e : Entry 4} {κ : PowKey}
    (hne : ∀ n < fuel, lookF (ℓ ++ [e]) (nonceInput κ.1 κ.2 n) = lookF ℓ (nonceInput κ.1 κ.2 n)) :
    powTerm bits fuel (ℓ ++ [e]) κ = powTerm bits fuel ℓ κ := by
  have hS : Solved bits fuel (ℓ ++ [e]) κ ↔ Solved bits fuel ℓ κ := by
    unfold Solved
    constructor
    · rintro ⟨n, hn, d, hd, hp⟩; exact ⟨n, hn, d, (hne n hn) ▸ hd, hp⟩
    · rintro ⟨n, hn, d, hd, hp⟩; exact ⟨n, hn, d, (hne n hn).symm ▸ hd, hp⟩
  have hT : tried fuel (ℓ ++ [e]) κ = tried fuel ℓ κ := by
    unfold tried
    refine Finset.filter_congr fun n hn ↦ ?_
    rw [hne n (Finset.mem_range.mp hn)]
  have hS' := propext hS
  unfold powTerm
  rw [hT, hS']

/-- **A position's term is a martingale** at a fresh nonce input of it. -/
theorem powTerm_step (hb : bits ≤ 64) (hfuel : fuel ≤ 2 ^ 64) {ℓ : Log 4}
    {κ : PowKey} (hκ : Rom.KeyOk κ) {n0 : ℕ} (hn0 : n0 < fuel)
    (ht : lookF ℓ (nonceInput κ.1 κ.2 n0) = none) :
    (∑ u, powTerm bits fuel (ℓ ++ [.inr (nonceInput κ.1 κ.2 n0, u)]) κ) / Fintype.card KeccakState ≤
      powTerm bits fuel ℓ κ := by
  set t := nonceInput κ.1 κ.2 n0
  by_cases hs : Solved bits fuel ℓ κ
  · refine avg_le_of_le fun u ↦ ?_
    have hs' : Solved bits fuel (ℓ ++ [.inr (t, u)]) κ := by
      obtain ⟨n, hn, d, hd, hp⟩ := hs
      exact ⟨n, hn, d, lookF_append_of_some hd _, hp⟩
    simp [powTerm, hs']
  · have hl : ∀ u, ∀ n < fuel, n ≠ n0 →
        lookF (ℓ ++ [.inr (t, u)]) (nonceInput κ.1 κ.2 n) = lookF ℓ (nonceInput κ.1 κ.2 n) :=
      fun u n hn hne ↦ lookF_append_inr_of_ne (fun h ↦ hne (nonceInput_inj hκ hκ
        (by omega) (by omega) h).2) u
    have hT : ∀ u, tried fuel (ℓ ++ [.inr (t, u)]) κ = insert n0 (tried fuel ℓ κ) := by
      intro u
      ext n
      simp only [tried, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      by_cases hnn : n = n0
      · subst hnn
        simp [t, lookF_append_inr_self ht, hn0]
      · simp only [hnn, false_or]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [hl u n h1 hnn] at h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [hl u n h1 hnn]⟩
    have hn0T : n0 ∉ tried fuel ℓ κ := by
      simp only [tried, Finset.mem_filter, not_and, not_not]
      intro _
      exact ht
    have hcard : (tried fuel ℓ κ).card < fuel := by
      have hsub : insert n0 (tried fuel ℓ κ) ⊆ Finset.range fuel := by
        intro n hn
        rcases Finset.mem_insert.mp hn with rfl | hn
        · exact Finset.mem_range.mpr hn0
        · exact (Finset.mem_filter.mp hn).1
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hn0T, Finset.card_range] at this
      omega
    have hpt : ∀ u, powTerm bits fuel (ℓ ++ [.inr (t, u)]) κ =
        Rom.ind (passK bits u = false) *
          missProb bits ^ (fuel - ((tried fuel ℓ κ).card + 1)) := by
      intro u
      have hS : Solved bits fuel (ℓ ++ [.inr (t, u)]) κ ↔ passK bits u = true := by
        constructor
        · rintro ⟨n, hn, d, hd, hp⟩
          by_cases hnn : n = n0
          · subst hnn
            rw [lookF_append_inr_self ht] at hd
            cases hd; exact hp
          · exact absurd ⟨n, hn, d, by rwa [hl u n hn hnn] at hd, hp⟩ hs
        · intro hp
          exact ⟨n0, hn0, u, lookF_append_inr_self ht u, hp⟩
      unfold powTerm
      rw [hT u, Finset.card_insert_of_notMem hn0T]
      by_cases hp : passK bits u = true
      · simp [hS.mpr hp, hp, Rom.ind]
      · have hf : passK bits u = false := by simpa using hp
        simp [mt hS.mp hp, hf, Rom.ind]
    simp only [hpt]
    rw [← Finset.sum_mul, ENNReal.div_eq_inv_mul, ← mul_assoc, ← ENNReal.div_eq_inv_mul,
      avg_missProb_eq hb]
    unfold powTerm
    simp only [hs, ↓reduceIte]
    rw [← pow_succ']
    exact le_of_eq (by congr 1; omega)

/-- **The potential's step at the permutation**: a fresh query raises it by at most
`(1 - 2^-bits (1 - 2^-64))^fuel` in expectation. -/
theorem powPot_stepF (hb : bits ≤ 64) (hfuel : fuel ≤ 2 ^ 64) {ℓ : Log 4}
    {t : KeccakState} (ht : lookF ℓ t = none) :
    (∑ u, powPot bits fuel (ℓ ++ [.inr (t, u)])) / Fintype.card KeccakState ≤
      powPot bits fuel ℓ + missProb bits ^ fuel := by
  classical
  -- the terms of the positions other than `t`'s do not move
  have hother : ∀ u κ, (∀ n < fuel, nonceInput κ.1 κ.2 n ≠ t) →
      powTerm bits fuel (ℓ ++ [.inr (t, u)]) κ = powTerm bits fuel ℓ κ := fun u κ hne ↦
    powTerm_append_of_ne fun n hn ↦ lookF_append_inr_of_ne (hne n hn) u
  have havg : ∀ (K : Finset PowKey), (∀ κ ∈ K, ∀ n < fuel, nonceInput κ.1 κ.2 n ≠ t) →
      (∑ u, ∑ κ ∈ K, powTerm bits fuel (ℓ ++ [.inr (t, u)]) κ) / Fintype.card KeccakState =
        ∑ κ ∈ K, powTerm bits fuel ℓ κ := by
    intro K hK
    rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun κ hκ ↦ ?_
    simp only [hother _ κ (hK κ hκ)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
      one_mul]
  rcases hk : keyOf fuel t with _ | κ0
  · -- `t` is no nonce input below `fuel`
    have hkeys : ∀ u, keys fuel (ℓ ++ [.inr (t, u)]) = keys fuel ℓ := by
      intro u; ext κ; simp [keys, fIns_append_inr, hk]
    have hne : ∀ κ ∈ keys fuel ℓ, ∀ n < fuel, nonceInput κ.1 κ.2 n ≠ t := by
      intro κ hκ n hn he
      obtain ⟨κ', -, hκ'⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hκ)
      obtain ⟨-, hκok, -, -⟩ := keyOf_spec hκ'
      rw [← he, keyOf_nonceInput hfuel hκok hn] at hk
      cases hk
    simp only [powPot, hkeys]
    rw [havg _ hne]
    exact le_self_add
  · obtain ⟨n0, hκ0, hn0, rfl⟩ := keyOf_spec hk
    have hkeys : ∀ u, keys fuel (ℓ ++ [.inr (nonceInput κ0.1 κ0.2 n0, u)]) =
        insert κ0 (keys fuel ℓ) := by
      intro u; ext κ; simp [keys, fIns_append_inr, hk, eq_comm]
    have hne : ∀ κ ∈ keys fuel ℓ, κ ≠ κ0 → ∀ n < fuel, nonceInput κ.1 κ.2 n ≠
        nonceInput κ0.1 κ0.2 n0 := by
      intro κ hκ hκne n hn he
      obtain ⟨t', -, hκ'⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hκ)
      obtain ⟨-, hκok, -, -⟩ := keyOf_spec hκ'
      exact hκne (nonceInput_inj hκok hκ0 (by omega) (by omega) he).1
    set T := nonceInput κ0.1 κ0.2 n0
    simp only [powPot, hkeys]
    have hstep0 := powTerm_step hb hfuel hκ0 hn0 ht
    by_cases hmem : κ0 ∈ keys fuel ℓ
    · simp only [Finset.insert_eq_of_mem hmem]
      have e1 : (∑ u, ∑ κ ∈ keys fuel ℓ, powTerm bits fuel (ℓ ++ [.inr (T, u)]) κ) =
          (∑ u, powTerm bits fuel (ℓ ++ [.inr (T, u)]) κ0) +
            ∑ u, ∑ κ ∈ (keys fuel ℓ).erase κ0, powTerm bits fuel (ℓ ++ [.inr (T, u)]) κ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ (Finset.add_sum_erase _ _ hmem).symm
      rw [e1, ENNReal.add_div,
        havg _ fun κ hκ ↦ hne κ (Finset.mem_of_mem_erase hκ) (Finset.ne_of_mem_erase hκ)]
      refine (add_le_add hstep0 le_rfl).trans ?_
      rw [Finset.add_sum_erase _ _ hmem]
      exact le_self_add
    · have e1 : (∑ u, ∑ κ ∈ insert κ0 (keys fuel ℓ), powTerm bits fuel (ℓ ++ [.inr (T, u)]) κ) =
          (∑ u, powTerm bits fuel (ℓ ++ [.inr (T, u)]) κ0) +
            ∑ u, ∑ κ ∈ keys fuel ℓ, powTerm bits fuel (ℓ ++ [.inr (T, u)]) κ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_insert hmem
      rw [e1, ENNReal.add_div, havg _ fun κ hκ ↦ hne κ hκ fun h ↦ hmem (h ▸ hκ)]
      have hnew : powTerm bits fuel ℓ κ0 ≤ missProb bits ^ fuel := by
        have hT : tried fuel ℓ κ0 = ∅ := by
          refine Finset.filter_false_of_mem fun n hn hl ↦ hmem ?_
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hl
          refine List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨nonceInput κ0.1 κ0.2 n, ?_,
            keyOf_nonceInput hfuel hκ0 (Finset.mem_range.mp hn)⟩)
          obtain ⟨i, hi, hei, -⟩ := (lookF_eq_some_iff ℓ _ v).mp hv
          exact mem_fIns_of_getElem hi hei
        unfold powTerm
        split
        · exact bot_le
        · rw [hT, Finset.card_empty, Nat.sub_zero]
      rw [add_comm]
      exact add_le_add le_rfl (hstep0.trans hnew)

/-- A hash query changes the potential not at all. -/
theorem powPot_append_inl (ℓ : Log 4) (e : Bytes × Digest256) :
    powPot bits fuel (ℓ ++ [.inl e]) = powPot bits fuel ℓ := by
  have hk : keys fuel (ℓ ++ [.inl e]) = keys fuel ℓ := by
    simp [keys, fIns_append_inl]
  simp only [powPot, hk]
  refine Finset.sum_congr rfl fun κ _ ↦ powTerm_append_of_ne fun n _ ↦ lookF_append_inl ℓ e _

end Step

/-! ## Failure of the honest prover -/

section Failure

variable {F : KeccakState → Option KeccakState}

/-- A proof-of-work step's fourth lane, in `Option`, is the answer's at the position's nonce
input. -/
theorem absorbNonce_option' {sp : Sponge} {n : ℕ} {r : UInt64 × Sponge}
    (h : absorbNonce F sp (LeanVM.Prover.nonceOf n) = some r) :
    ∃ c ps u, F (nonceInput c ps n) = some u ∧ r.1 = LeanVM.Semantics.Keccak.lane u 3 ∧ r.2.state = u ∧
      r.2.pending = [] ∧
      (if sp.pending.length = 4 then ps = [] ∧ ∃ v, F (duplexInput sp) = some v ∧ c = Rom.capOf v
        else ps = sp.pending ∧ c = Rom.capOf sp.state) := by
  obtain ⟨sp', ha, u, hu, rfl⟩ := (absorbNonce_option _ _ _ _).mp h
  rw [absorb_option] at ha
  split at ha
  next h4 =>
    obtain ⟨v, hv, rfl⟩ := ha
    refine ⟨Rom.capOf v, [], u, ?_, rfl, rfl, rfl, by simp [h4, hv]⟩
    rw [duplexInput_eq] at hu
    exact hu
  next h4 =>
    subst ha
    refine ⟨Rom.capOf sp.state, sp.pending, u, ?_, rfl, rfl, rfl, by simp [h4]⟩
    rw [duplexInput_eq] at hu
    exact hu

theorem searchM_eq_some_none {bits : ℕ} {sp : Sponge} :
    ∀ (count n : ℕ), searchM F bits sp n count = some none →
      ∀ j, n ≤ j → j < n + count →
        ∃ r, absorbNonce F sp (LeanVM.Prover.nonceOf j) = some r ∧ powOk bits r.1 = false
  | 0, _, _ => fun _ h1 h2 ↦ by omega
  | count + 1, n, h => by
    change (absorbNonce F sp (LeanVM.Prover.nonceOf n)).bind _ = _ at h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next hp =>
      intro j hj1 hj2
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
      · exact ⟨r, hr, Bool.eq_false_iff.mpr hp⟩
      · exact searchM_eq_some_none count (n + 1) h j hlt (by omega)

theorem findNonceBelow_eq_some_none {bits : ℕ} {sp : Sponge} {fuel : ℕ}
    (h : LeanVM.Prover.findNonceBelow F bits sp fuel = some none) :
    ∀ n < fuel, ∃ r, absorbNonce F sp (LeanVM.Prover.nonceOf n) = some r ∧ powOk bits r.1 = false := by
  unfold LeanVM.Prover.findNonceBelow at h
  exact fun n hn ↦ searchM_eq_some_none fuel 0 h n (Nat.zero_le n) (by omega)

end Failure

/-! ## The honest prover against the random oracles -/

/-- A run of an adversary then a computation against the logged oracles, from any log: with every
query answered from the final log, the adversary outputs its output and the computation its
verdict. -/
private theorem look_of_mem_support {α : Type} {A : OracleComp LeanVM.KeccakCalls α}
    {V : α → OracleComp LeanVM.KeccakCalls Bool} {ℓ₀ : Log 4} {z : (α × Bool) × Log 4}
    (hz : z ∈ support ((simulateQ loggedRO (A >>= fun a ↦ (a, ·) <$> V a)).run ℓ₀)) :
    simulateQ (lookImpl z.2) A = some z.1.1 ∧ simulateQ (lookImpl z.2) (V z.1.1) = some z.1.2 := by
  have h := (simulateQ_look_of_mem_support _ ℓ₀ z hz).2 z.2 (List.prefix_refl _)
  rw [simulateQ_bind] at h
  obtain ⟨a, hA, h⟩ := Option.bind_eq_some_iff.mp h
  rw [simulateQ_map] at h
  obtain ⟨b, hb, hab⟩ := Option.map_eq_some_iff.mp h
  rw [← hab]
  exact ⟨hA, hb⟩

/-- **The potential bound, for an adversary then a computation.** For `bits ≤ 64`, a fuel of at
most `2^64` and an event `E` of the adversary's output: if on every log on which the adversary `A`
outputs `a` with `E a` and the computation `V a` rejects, the potential is at least `1`, then `V`
rejects with `E` of `A`'s output with probability at most `Q · (1 - 2^-bits (1 - 2^-64))^fuel`,
`Q` the queries of `A` and `V` together. -/
theorem prEvent_romExperiment_le_powPot {α : Type} {bits fuel : ℕ} (hb : bits ≤ 64)
    (hfuel : fuel ≤ 2 ^ 64) (A : OracleComp LeanVM.KeccakCalls α) (V : α → OracleComp LeanVM.KeccakCalls Bool)
    {QA QV : ℕ} (hA : IsTotalQueryBound A QA) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (E : α → Prop)
    (hE : ∀ ℓ a, E a → simulateQ (lookImpl ℓ) A = some a →
      simulateQ (lookImpl ℓ) (V a) = some false → 1 ≤ powPot bits fuel ℓ) :
    Pr{let z ← romExperiment A V}[E z.1.1 ∧ z.1.2 = false] ≤
      ((QA + QV : ℕ) : ℝ≥0∞) * missProb bits ^ fuel := by
  rw [prEvent_romExperiment_eq_logExperiment _ _ fun r _ ↦ E r.1 ∧ r.2 = false]
  have hstep : LogFreshStepBound (powPot bits fuel) (missProb bits ^ fuel) := by
    rw [logFreshStepBound_iff]
    refine ⟨fun ℓ x _ ↦ ?_, fun ℓ s hs' ↦ ?_⟩
    · simp only [powPot_append_inl]
      exact (avg_le_of_le fun _ ↦ le_rfl).trans le_self_add
    · exact powPot_stepF hb hfuel ((lookR_eq_none_iff ℓ s).mpr hs')
  have h := prEvent_run_loggedRO_le_of_freshStepBound hstep _ (QA + QV)
    (isTotalQueryBound_bind hA fun a ↦ (isQueryBound_map_iff (V a) _ QV _ _).mpr (hV a)) []
    (fun (r : α × Bool) _ ↦ E r.1 ∧ r.2 = false) fun z hz hev ↦ by
      obtain ⟨hA', hV'⟩ := look_of_mem_support hz
      exact hE _ _ hev.1 hA' (hev.2 ▸ hV')
  rw [powPot_nil, zero_add] at h
  exact h

end
end LeanPcs.Protocol.Compile.Rom
