-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: `hflag` from the run and the prover).
import PlainZkTable.FlagDefs

/-!
# `hflag` from the run and the prover

A flagged run of the honest opening's history game (`RunFacts`: its queries `.inl dg, .inr y₁, …`, its answers the
prover's heads `hd`, each call answered by the permutation's edges, the flag holding a state of the run and a bad
query of it) ends with coins in `BadStar`, when the prover has the prefix congruence and shows its opened leaves
(`ProverFacts`):

* the run's coins `coinsOf z` are `idCoins` of the table of the run (`runTable`) against the edges (`edgeF`), and the
  edges answer the run's stream along that table's run (`Consistent`);
* if the coins are not in `BadStar`, they are `Good`, and for every leaf `i` some query positions missing `i` make
  them `Good`; then every state after a step of the run is good (`goodH`): the classes `κH` are the heads at the
  prefixes, a function of the view at the coins (`full`, Lemma 3's shift by `Cancels`; (V5) at the leaves off the
  query positions), of the view at query positions missing `i` before an output with a proof (`qfree`), and at the
  output with a proof the leaves at the query positions are revealed (`reveal`, in `newRev`).

`badStar_of_runFacts` is the run-by-run statement; `hflag_of_facts` is `theorem1_hist`'s and `theorem5_hist`'s
hypothesis `hflag`, from `RunFacts` for every flagged run and `ProverFacts`.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open PcsQuotient E2ECompleteness.Pcs WhirView
open scoped ENNReal

noncomputable section

variable (L : Layout)

/-- The table of the run gives the run's answers. -/
theorem κH_runTable (p : Fin L.dv → E) (s : (honestG L).DS) (t : Table L.n)
    (h : (Γ₀ L).κH p s t = s.2.1) : (Γ₀ L).κH p s (runTable L p s) = s.2.1 := by
  unfold runTable
  split
  · rename_i h'
    exact h'.choose_spec
  · rename_i h'
    exact (h' ⟨t, h⟩).elim

/-- **A flagged run ends with prefix-bad coins**, given the run's facts and the prover's. -/
theorem badStar_of_runFacts (N2 : (Fin L.dv → E) → Prop)
    (hfree : ∀ i : Fin (nLeaves L), ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq),
      L.BlockFree c q i.val)
    {nq : ℕ} (p : Fin L.dv → E) (hPF : ProverFacts L p nq) (t : Table L.n) (z : Bool × (honestG L).FState)
    (hR : RunFacts L (fun q ↦ ((Γ₀ L).histView N2 q hfree).bad) p t z) :
    BadProb.BadStar L p (coinsOf L nq p z) := by
  obtain ⟨dg, ys, ds, d, hqs, has, -, hpre, hbad, hcons⟩ := hR
  -- the table of the run and the edges
  have hrt := κH_runTable L p z.2.2.1 t (by rw [κH_runQs L p z.2.2.1 t dg ys hqs, has])
  rw [κH_runQs L p z.2.2.1 _ dg ys hqs, has] at hrt
  have hhd : ∀ j ≤ ys.length, hd L p (runTable L p z.2.2.1) dg (ys.take j) = hd L p t dg (ys.take j) := by
    intro j hj
    have h := congrArg (fun l ↦ l[j]?) hrt
    rw [List.getElem?_eq_getElem (by rw [length_hdList]; omega),
      List.getElem?_eq_getElem (by rw [length_hdList]; omega), getElem_hdList, getElem_hdList] at h
    exact Option.some.inj h
  have hdg : startDigests (N := nLeaves L) z.2.2.1.1 = dg := by rw [hqs]; rfl
  set t₀ := runTable L p z.2.2.1
  set F := edgeF z.2.1
  have hC : Calls L p F t₀ dg ys := by
    intro j hj
    obtain ⟨x, hx, hl⟩ := hcons j hj
    exact ⟨x, by rw [hhd j hj.le, hx], by simp [F, edgeF, hl]⟩
  rw [coinsOf_eq, hdg]
  set c := idCoins L nq p F t₀ dg
  by_contra hB
  have hG : BadProb.Good L p c := Classical.byContradiction fun h ↦ hB (Or.inl h)
  have hS : ¬ BadProb.ScalarBad L p c := fun h ↦ hB (Or.inr h)
  -- the bad step's state is good
  obtain ⟨t', ht'⟩ := hbad
  apply ht'
  rw [hqs] at hpre
  obtain ⟨k, hk, hpk⟩ := prefix_runQs L hpre
  have hs'1 : ((honestG L).step p t' ds d).2.1 = runQs L dg (ys.take k) := hpk
  have hκ : ∀ t₁, (Γ₀ L).κH p ((honestG L).step p t' ds d).2 t₁ = hdList L p t₁ dg (ys.take k) :=
    fun t₁ ↦ κH_runQs L p _ t₁ dg _ hs'1
  have hlk : (ys.take k).length = k := by simp; omega
  have href : ∀ t₁ t₂, (∀ j ≤ k, hd L p t₁ dg (ys.take j) = hd L p t₂ dg (ys.take j)) →
      (Γ₀ L).κH p ((honestG L).step p t' ds d).2 t₁ = (Γ₀ L).κH p ((honestG L).step p t' ds d).2 t₂ := by
    intro t₁ t₂ h
    rw [hκ, hκ]
    refine hdList_eq_of L p t₁ t₂ dg _ fun j hj ↦ ?_
    rw [hlk] at hj
    rw [List.take_take, min_eq_left hj]
    exact h j hj
  have hfull : ∀ t₁ t₂, view c (L.point p) t₁ = view c (L.point p) t₂ →
      (Γ₀ L).κH p ((honestG L).step p t' ds d).2 t₁ = (Γ₀ L).κH p ((honestG L).step p t' ds d).2 t₂ :=
    fun t₁ t₂ hv ↦ href t₁ t₂ fun j hj ↦ hPF.full F t₀ dg ys hC t₁ t₂ hv j (by omega)
  refine ⟨fun _ D D' hD ↦ ((Γ₀ L).histView N2 p hfree).shift_of_cancels hD c hG.1 _ hfull, fun i hi ↦ ?_⟩
  by_cases hQ : ∀ j, c.Q j ≠ i
  · exact ⟨p, 1, nq, c, hG.2 i hQ, hfull⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j, c.Q j = i := by
    by_contra h
    exact hQ fun j hj ↦ h ⟨j, hj⟩
  obtain ⟨Q', hQ', hG'⟩ : ∃ Q' : Fin nq → Fin (2 ^ (L.n - 5)), (∀ j, Q' j ≠ i) ∧
      BadProb.Good L p (BadProb.withQ c Q') := by
    by_contra h
    exact hS ⟨i, fun Q hQ hg ↦ h ⟨Q, hQ, hg⟩⟩
  by_cases hrev : k = ys.length ∧ ∃ o, hd L p t₀ dg ys = .inr o ∧ o.2.isSome
  · -- the output with a proof reveals the leaf
    exfalso
    obtain ⟨hk', o, ho, hso⟩ := hrev
    apply hi
    refine Finset.mem_union_right _ ?_
    unfold TGame.newRev
    classical
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun t₁ t₂ h₁ h₂ ↦ ?_⟩
    have e : ∀ t₃, (Γ₀ L).ans p t₃ ds.1 d = hd L p t₃ dg ys := fun t₃ ↦ by
      have h3 := ans_runQs L p t₃ ds.1 (hq L d) dg (ys.take k) hpk
      rw [hk', List.take_length] at h3
      exact h3
    have hr := hPF.reveal F t₀ dg ys hC o ho hso t₁ t₂ (by rw [← e, ← e, h₁, h₂])
    rw [← hj₀]
    exact hr j₀
  · refine ⟨p, 1, nq, BadProb.withQ c Q', hG'.2 i hQ', fun t₁ t₂ hv ↦
      href t₁ t₂ fun j hj ↦ hPF.qfree F t₀ dg ys hC Q' t₁ t₂ hv j (by omega) fun o ho ↦ ?_⟩
    rcases Nat.lt_or_ge j ys.length with hlt | hge
    · obtain ⟨x, hx, -⟩ := hcons j hlt
      rw [hhd j hlt.le, hx] at ho
      cases ho
    · have hj' : j = ys.length := by omega
      subst hj'
      rw [List.take_length] at ho
      cases h2 : o.2 with
      | none => rfl
      | some _ => exact absurd ⟨by omega, o, ho, by rw [h2]; rfl⟩ hrev

/-- **`hflag`** (`theorem1_hist`'s and `theorem5_hist`'s hypothesis) from the facts of every flagged run and the
prover's. -/
theorem hflag_of_facts [SampleableType (Fin L.maskDim → K)] (N2 : (Fin L.dv → E) → Prop)
    (hfree : ∀ i : Fin (nLeaves L), ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq),
      L.BlockFree c q i.val)
    {nq : ℕ} (hPF : ∀ p, N2 p → ProverFacts L p nq)
    (hrun : ∀ D p A, ∀ z ∈ support ((honestG L).flagExp
      (fun q ↦ ((Γ₀ L).histView N2 q hfree).bad) D p A), TGame.Flagged _ z.2 →
      ∃ ω, RunFacts L (fun q ↦ ((Γ₀ L).histView N2 q hfree).bad) p (L.table D ω) z) :
    ∀ D p A, N2 p → ∀ z ∈ support ((honestG L).flagExp
      (fun q ↦ ((Γ₀ L).histView N2 q hfree).bad) D p A),
      TGame.Flagged _ z.2 → BadProb.BadStar L p (coinsOf L nq p z) := by
  intro D p A hN z hz hf
  obtain ⟨ω, hR⟩ := hrun D p A z hz hf
  exact badStar_of_runFacts L N2 hfree p (hPF p hN) _ z hR

/-- **`hflag` from the permutation's edges `E₀`**: as `hflag_of_facts`, for the runs from every `E₀` the facts are
given for (`badStar_of_runFacts` is run by run, so the start state does not enter). -/
theorem hflag_of_factsE₀ [SampleableType (Fin L.maskDim → K)] (N2 : (Fin L.dv → E) → Prop)
    (hfree : ∀ i : Fin (nLeaves L), ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq),
      L.BlockFree c q i.val)
    {nq : ℕ} (hPF : ∀ p, N2 p → ProverFacts L p nq) (good : PermutationEdges KeccakState → Prop)
    (hrun : ∀ D p A E₀, good E₀ → ∀ z ∈ support ((honestG L).flagExpFrom
      (fun q ↦ ((Γ₀ L).histView N2 q hfree).bad) D p A E₀), TGame.Flagged _ z.2 →
      ∃ ω, RunFacts L (fun q ↦ ((Γ₀ L).histView N2 q hfree).bad) p (L.table D ω) z) :
    ∀ D p A E₀, good E₀ → N2 p → ∀ z ∈ support ((honestG L).flagExpFrom
      (fun q ↦ ((Γ₀ L).histView N2 q hfree).bad) D p A E₀),
      TGame.Flagged _ z.2 → BadProb.BadStar L p (coinsOf L nq p z) := by
  intro D p A E₀ hE₀ hN z hz hf
  obtain ⟨ω, hR⟩ := hrun D p A E₀ hE₀ z hz hf
  exact badStar_of_runFacts L N2 hfree p (hPF p hN) _ z hR

end

/-- info: 'V5zCore.PlainZkTable.badStar_of_runFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms badStar_of_runFacts

/-- info: 'V5zCore.PlainZkTable.hflag_of_factsE₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hflag_of_factsE₀

end V5zCore.PlainZkTable
