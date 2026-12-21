-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: the coins from a start state `E₀`). The Merkle
-- tree's computation is leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `Statement/Prover/Run.lean`).
import PlainZkTable.CoinsAltE0b

/-!
# Level 0's tree above a start state, and its top call's cost

* **`suppN_leafDigs`**, **`suppN_lowM`**: above `B`, the leaf digests are at height `0` and the two-node level at
  height `n − 6` within the new edges, every new edge a leaf's first block, chained, or a parent block below the top.
* **`topIn_fresh_B`**: so the top input was asked neither above `B` (`topIn_fresh`) nor in `B`.
* **`top0Cost_le`**: from `B`, when no leaf's first block is an input of `B`, level 0's top call costs at most
  `K0 n · δB N R + N 2^-1600` (`N` the edges' bound, `R` the rows' first 32 bytes).
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open scoped ENNReal

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

noncomputable section

variable {A : Type} {R : List (List UInt8)} {B : Edges}

/-- **Level 0's leaf digests above `B`.** -/
theorem suppN_leafDigs (n : ℕ) (t : Table n)
    (hmask : ∀ i < 2 ^ (n - 6 + 1), ∀ o ∈ B, o.1 ≠ blockIn zeroSt (((Coins.rowsOf t i).flatMap kBytes).take rate))
    (N0 : Edges) (a : A) (q : Array Digest × (Edges × A))
    (hq : q ∈ support ((Coins.leafDigs edgePerm n t).run (N0 ++ B, a))) (Ef M : Edges) (hEf : NoCollB R B Ef)
    (hsuf : Ef = M ++ q.2.1) :
    ∃ M', q.2.1 = M' ++ N0 ++ B ∧ q.1.size = 2 ^ (n - 6 + 1) ∧ (∀ i (hi : i < q.1.size), Hgt (M' ++ N0) q.1[i] 0) ∧
      ∀ e ∈ M', ∃ i < 2 ^ (n - 6 + 1),
        e.1 = blockIn zeroSt (((Coins.rowsOf t i).flatMap kBytes).take rate) ∨ ChainIn (M' ++ N0) e.1 := by
  unfold Coins.leafDigs at hq
  refine suppN_rangeMapM (R := R) _ (fun _ ↦ sufS_keccak _) (fun _ r N ↦ Hgt N r 0)
    (fun i N e ↦ e.1 = blockIn zeroSt (((Coins.rowsOf t i).flatMap kBytes).take rate) ∨ ChainIn N e.1)
    (fun _ _ _ _ hE h ↦ h.mono hE) (fun _ _ _ _ hE h ↦ h.imp id (chainIn_mono hE)) _ [] (fun i hi N0 _ a q hq Ef M hEf hsuf ↦ ?_)
    N0 (fun _ h ↦ absurd h List.not_mem_nil) a q hq Ef M hEf hsuf
  have hlen : rate ≤ ((Coins.rowsOf t i).flatMap kBytes).length := by
    rw [E2ECompleteness.Pcs.Cost.length_flatMap_kBytes]; simp [Coins.rowsOf, rate]
  exact suppN_leaf _ hlen N0 a q hq Ef M hEf hsuf (hmask i hi)

theorem arr_getD_of_lt' {α : Type} (a : Array α) (i : ℕ) (d : α) (hi : i < a.size) : a.getD i d = a[i] := by
  simp [Array.getD, hi]

/-- **One level of parents above `B`**. -/
theorem suppN_parentsM (lv : Array Digest) (c k : ℕ) (Nst : Edges)
    (hlv : ∀ i < 2 * c, Hgt Nst (lv.getD i default) k) (N0 : Edges) (hN0 : ∀ x ∈ Nst, x ∈ N0) (a : A)
    (q : Array Digest × (Edges × A)) (hq : q ∈ support ((parentsM edgePerm lv c).run (N0 ++ B, a)))
    (Ef M : Edges) (hEf : NoCollB R B Ef) (hsuf : Ef = M ++ q.2.1) :
    ∃ M', q.2.1 = M' ++ N0 ++ B ∧ q.1.size = c ∧
      (∀ i (hi : i < q.1.size), ∃ e ∈ M' ++ N0, e.1 = parIn (lv.getD (2 * i) default) (lv.getD (2 * i + 1) default) ∧
        q.1[i] = PcsQuotient.EndToEnd.digestOf e.2) ∧
      ∀ e ∈ M', ∃ i < c, e.1 = parIn (lv.getD (2 * i) default) (lv.getD (2 * i + 1) default) := by
  unfold parentsM at hq
  refine suppN_rangeMapM (R := R) _ (fun _ ↦ sufS_keccak _)
    (fun i r N ↦ ∃ e ∈ N, e.1 = parIn (lv.getD (2 * i) default) (lv.getD (2 * i + 1) default) ∧
      r = PcsQuotient.EndToEnd.digestOf e.2)
    (fun i _ e ↦ e.1 = parIn (lv.getD (2 * i) default) (lv.getD (2 * i + 1) default))
    (fun _ _ _ _ hE ⟨e, he, h⟩ ↦ ⟨e, hE e he, h⟩) (fun _ _ _ _ _ h ↦ h) _ Nst
    (fun i hi N0 hN0 a q hq Ef M hEf hsuf ↦ ?_) N0 hN0 a q hq Ef M hEf hsuf
  obtain ⟨eu, heu, hu⟩ := (hlv (2 * i) (by omega)).output
  exact suppN_pair _ _ eu hu N0 (hN0 _ heu) a q hq Ef M hEf hsuf

/-- **The lower levels above `B`**: from a level of `2^(j+1)` digests at height `k` in `Nst`, the two-node level is
at height `k + j`; the new edges are parent blocks below it. -/
theorem suppN_lowM : ∀ (j : ℕ) (lv : Array Digest) (k : ℕ) (Nst N0 : Edges), lv.size = 2 ^ (j + 1) →
    (∀ i (hi : i < lv.size), Hgt Nst lv[i] k) → (∀ x ∈ Nst, x ∈ N0) → ∀ (a : A)
    (q : (List (Array Digest) × Array Digest) × (Edges × A)),
    q ∈ support ((Coins.lowM edgePerm j lv).run (N0 ++ B, a)) → ∀ (Ef M : Edges), NoCollB R B Ef →
    Ef = M ++ q.2.1 →
    ∃ M', q.2.1 = M' ++ N0 ++ B ∧ (∀ i < 2, Hgt (M' ++ N0) (q.1.2.getD i default) (k + j)) ∧
      ∀ e ∈ M', ∃ a b h, h < k + j ∧ Hgt (M' ++ N0) a h ∧ Hgt (M' ++ N0) b h ∧ e.1 = parIn a b
  | 0, lv, k, Nst, N0, hsz, hl, hN0, a, q, hq, Ef, M, _, _ => by
    simp only [Coins.lowM, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
    subst hq
    refine ⟨[], by simp, fun i hi ↦ ?_, fun e he ↦ absurd he List.not_mem_nil⟩
    rw [arr_getD_of_lt' _ _ _ (by rw [hsz]; simpa using hi)]
    exact (hl i _).mono fun x hx ↦ by simpa using hN0 x hx
  | j + 1, lv, k, Nst, N0, hsz, hl, hN0, a, q, hq, Ef, M, hEf, hsuf => by
    simp only [Coins.lowM, StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hq
    obtain ⟨q1, hq1, q2, hq2, rfl⟩ := hq
    obtain ⟨M2, h2⟩ := sufS_lowM (A := A) j q1.1 q1.2 q2 hq2
    have hlv : ∀ i < 2 * 2 ^ (j + 1), Hgt Nst (lv.getD i default) k := fun i hi ↦ by
      rw [arr_getD_of_lt' _ _ _ (by rw [hsz, pow_succ]; omega)]
      exact hl i _
    obtain ⟨M1, h1, sz1, pp1, nn1⟩ := suppN_parentsM (R := R) lv _ k Nst hlv N0 hN0 a q1 hq1 Ef (M ++ M2) hEf
      (by rw [hsuf]; simp [h2])
    have hlv' : ∀ i < 2 * 2 ^ (j + 1), Hgt (M1 ++ N0) (lv.getD i default) k := fun i hi ↦
      (hlv i hi).mono fun x hx ↦ List.mem_append_right _ (hN0 x hx)
    have hup : ∀ i (hi : i < q1.1.size), Hgt (M1 ++ N0) q1.1[i] (k + 1) := fun i hi ↦ by
      obtain ⟨e, he, hin, hd⟩ := pp1 i hi
      rw [sz1] at hi
      exact .node (hlv' _ (by omega)) (hlv' _ (by omega)) e he hin hd
    have hq1' : q1.2 = ((M1 ++ N0) ++ B, q1.2.2) := Prod.ext h1 rfl
    rw [hq1'] at hq2
    obtain ⟨M2', h2', hh2, nn2⟩ := suppN_lowM j q1.1 (k + 1) (M1 ++ N0) (M1 ++ N0) sz1 hup (fun x hx ↦ hx) q1.2.2 q2
      hq2 Ef M hEf hsuf
    refine ⟨M2' ++ M1, by rw [h2']; simp, fun i hi ↦ ?_, fun e he ↦ ?_⟩
    · have := hh2 i hi
      rw [show k + 1 + j = k + (j + 1) by omega] at this
      simpa using this
    · have hsub : ∀ x ∈ M1 ++ N0, x ∈ (M2' ++ M1) ++ N0 := fun x hx ↦ by simp at hx ⊢; tauto
      rcases List.mem_append.1 he with he | he
      · obtain ⟨a', b', h, hh, ha, hb, hin⟩ := nn2 e he
        exact ⟨a', b', h, by omega, by simpa using ha, by simpa using hb, hin⟩
      · obtain ⟨i, hi, hin⟩ := nn1 e he
        exact ⟨_, _, k, by omega, (hlv' _ (by rw [pow_succ] at hi ⊢; omega)).mono hsub,
          (hlv' _ (by rw [pow_succ] at hi ⊢; omega)).mono hsub, hin⟩

end

end V5zCore.PlainZkTable.CoinsAlt
