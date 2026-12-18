-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: `hflag`, the honest prover's facts).
import PlainZkTable.FlagFacts

/-!
# The prefix congruence of the honest prover (`ProverFacts.full`, `ProverFacts.qfree`)

At the coins of the run of `t₀` over `F` (`idCoins`), `F` answering the run's answers `ys` (`Calls`):

* **`pf_full`**: two tables with the same view have the same heads at every prefix of `ys` (the run on the feed of
  `F`'s answers, `runA_congr` strictly);
* **`pf_qfree`**: with any query positions, before an output with a proof, the same (not strictly: the same calls,
  and the output without a proof is the commitment alone).

Deterministic statements about the honest prover alone (`post`), for every claim point.
-/

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open WhirView PcsQuotient

noncomputable section

variable (L : Layout)

theorem withQ_z {n m nq : ℕ} (c : OpenCoins n m nq) (Q : Fin nq → Fin (2 ^ (n - 5))) :
    (BadProb.withQ c Q).z = c.z := rfl

theorem withQ_lam {n m nq : ℕ} (c : OpenCoins n m nq) (Q : Fin nq → Fin (2 ^ (n - 5))) :
    (BadProb.withQ c Q).lam = c.lam := rfl

theorem withQ_α {n m nq : ℕ} (c : OpenCoins n m nq) (Q : Fin nq → Fin (2 ^ (n - 5))) :
    (BadProb.withQ c Q).α = c.α := rfl

/-- Two runs with one state, and one output once past their calls, give the same heads. -/
theorem heads_congr {α : Type} (R R' : (OpenOut × α) × FS) (k : ℕ) (hs : R.2 = R'.2)
    (ho : R.2.2.length ≤ k → R.1.1 = R'.1.1) :
    (if h : k < R.2.2.length then (Sum.inl (R.2.2[k]) : (Γ₀ L).DA) else Sum.inr R.1.1) =
      (if h : k < R'.2.2.length then (Sum.inl (R'.2.2[k]) : (Γ₀ L).DA) else Sum.inr R'.1.1) := by
  obtain ⟨⟨o, a⟩, s⟩ := R
  obtain ⟨⟨o', a'⟩, s'⟩ := R'
  dsimp only at hs ho ⊢
  subst hs
  by_cases h : k < s.2.length
  · simp only [h, dite_true]
  · simp only [h, dite_false, ho (by omega)]

theorem take_W (p : Fin L.dv → E) (F : KeccakState → KeccakState) (t₀ : Table L.n) (dg : Fin (nLeaves L) → Digest)
    (ys : List KeccakState) (hC : Calls L p F t₀ dg ys) (k : ℕ) (hk : k ≤ ys.length) :
    ys.take k = (Wf L p F t₀ dg).take k ∧ k ≤ (Wf L p F t₀ dg).length := by
  obtain ⟨hle, hys⟩ := ys_prefix L p F t₀ dg ys hC
  refine ⟨?_, by omega⟩
  rw [hys, List.take_take, min_eq_left hk]

/-- **The prefix congruence, at the run's coins.** -/
theorem pf_full (hadm : Whir.Admissible L.n logInvRate) {nq : ℕ} (hnq : q0 L.n ≤ nq) (p : Fin L.dv → E) :
    ∀ F t₀ dg ys, Calls L p F t₀ dg ys → ∀ t t',
      view (idCoins L nq p F t₀ dg) (L.point p) t = view (idCoins L nq p F t₀ dg) (L.point p) t' →
      ∀ k ≤ ys.length, hd L p t dg (ys.take k) = hd L p t' dg (ys.take k) := by
  intro F t₀ dg ys hC t t' hv k hk
  obtain ⟨e, hkW⟩ := take_W L p F t₀ dg ys hC k hk
  rw [e]
  obtain ⟨-, -, -, h4⟩ := runA_congr L true hadm p F t₀ dg (idCoins L nq p F t₀ dg) rfl rfl rfl
    (fun _ ↦ ⟨rfl, hnq⟩) t t' hv
  rw [hd_run L p t dg _ k hkW, hd_run L p t' dg _ k hkW, h4 rfl]

/-- **The prefix congruence before an output with a proof, at any query positions.** -/
theorem pf_qfree (hadm : Whir.Admissible L.n logInvRate) {nq : ℕ} (p : Fin L.dv → E) :
    ∀ F t₀ dg ys, Calls L p F t₀ dg ys → ∀ (Q' : Fin nq → Fin (2 ^ (L.n - 5))) t t',
      view (BadProb.withQ (idCoins L nq p F t₀ dg) Q') (L.point p) t =
        view (BadProb.withQ (idCoins L nq p F t₀ dg) Q') (L.point p) t' →
      ∀ k ≤ ys.length, (∀ o, hd L p t₀ dg (ys.take k) = .inr o → o.2 = none) →
      hd L p t dg (ys.take k) = hd L p t' dg (ys.take k) := by
  intro F t₀ dg ys hC Q' t t' hv k hk hnone₀
  obtain ⟨e, hkW⟩ := take_W L p F t₀ dg ys hC k hk
  rw [e] at hnone₀ ⊢
  set W := Wf L p F t₀ dg
  obtain ⟨hst, hnone, hcom, -⟩ := runA_congr L false hadm p F t₀ dg (BadProb.withQ (idCoins L nq p F t₀ dg) Q')
    (withQ_z _ _) (withQ_lam _ _) (withQ_α _ _) (fun h ↦ by cases h) t t' hv
  obtain ⟨⟨hn0, -, -, -⟩, -, hl0⟩ := postA_shape L p t t₀ (Array.ofFn dg) (W, []) (W, []) rfl
  rw [hd_run L p t dg W k hkW, hd_run L p t' dg W k hkW]
  refine heads_congr _ _ k hst fun hge ↦ ?_
  have hge₀ : (runA L p t₀ dg W).2.2.length ≤ k := by
    have : (runA L p t dg W).2.2.length = (runA L p t₀ dg W).2.2.length := by
      have h := hl0
      dsimp only at h
      simp only [List.length_nil, Nat.add_zero] at h
      exact h
    omega
  have h₀ := hnone₀ _ (hd_run_ge L p t₀ dg W k hkW hge₀)
  have hnt : (runA L p t dg W).1.1.2 = none := by
    have : (runA L p t dg W).1.1.2.isNone = true := by
      rw [show (runA L p t dg W).1.1.2.isNone = (runA L p t₀ dg W).1.1.2.isNone from hn0, h₀]
      rfl
    exact Option.isNone_iff_eq_none.1 this
  have hnt' : (runA L p t' dg W).1.1.2 = none := by
    rw [← Option.isNone_iff_eq_none, ← hnone, hnt]
    rfl
  exact Prod.ext hcom (hnt.trans hnt'.symm)

/-- **The honest prover's facts**, given the opened leaves' (`reveal`). -/
theorem proverFacts_of_reveal (hadm : Whir.Admissible L.n logInvRate) (p : Fin L.dv → E)
    (hrev : ∀ F t₀ dg ys, Calls L p F t₀ dg ys → ∀ o, hd L p t₀ dg ys = .inr o → o.2.isSome →
      ∀ t₁ t₂, hd L p t₁ dg ys = hd L p t₂ dg ys →
      ∀ j, leaf t₁ ((idCoins L (q0 L.n) p F t₀ dg).Q j) = leaf t₂ ((idCoins L (q0 L.n) p F t₀ dg).Q j)) :
    ProverFacts L p (q0 L.n) :=
  ⟨pf_full L hadm le_rfl p, pf_qfree L hadm p, hrev⟩

end

/-- info: 'V5zCore.PlainZkTable.pf_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pf_full

/-- info: 'V5zCore.PlainZkTable.pf_qfree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pf_qfree

end V5zCore.PlainZkTable
