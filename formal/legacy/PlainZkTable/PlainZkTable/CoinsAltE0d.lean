-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: the coins from a start state `E₀`).
import PlainZkTable.CoinsAltE0c

/-!
# Level 0's top call from a start state

**`topIn_fresh_B`**: run for real from a start state `B` with no leaf's first block an input of `B`, and the new
edges good above `B`, level 0's top input was not asked. **`top0Cost_le`**: so its cost from `B` is at most
`K0 n · δB Nb R + Nb 2^-1600`.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open scoped ENNReal

set_option autoImplicit false

noncomputable section

variable {A : Type}

theorem inDom_of_mem {E : Edges} (a : A) {x : KeccakState} (h : x ∈ E.map Prod.fst) : inDom (E, a) x := by
  induction E with
  | nil => simp at h
  | cons e E ih =>
    obtain ⟨u, v⟩ := e
    rw [inDom_cons]
    simp only [List.map_cons, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (ih h)

/-- No leaf's first block is an input of `B`. -/
def MaskOK (n : ℕ) (t : Table n) (B : Edges) : Prop :=
  ∀ i < 2 ^ (n - 6 + 1), ∀ o ∈ B, o.1 ≠ blockIn zeroSt (((Coins.rowsOf t i).flatMap kBytes).take rate)

/-- **Level 0's top input was not asked**, from `B`. -/
theorem topIn_fresh_B (n : ℕ) (t : Table n) (B : Edges) (hmask : MaskOK n t B) (a : A)
    (p₁ : Array Digest × (Edges × A)) (hp₁ : p₁ ∈ support ((Coins.leafDigs edgePerm n t).run (B, a)))
    (q : (List (Array Digest) × Array Digest) × (Edges × A))
    (hq : q ∈ support ((Coins.lowM edgePerm (n - 6) p₁.1).run p₁.2))
    (hEf : NoCollB (rowsR n t) B q.2.1) : ¬ inDom q.2 (topIn q.1.2) := by
  obtain ⟨M2, h2⟩ := sufS_lowM (A := A) (n - 6) p₁.1 p₁.2 q hq
  have hp₁' : p₁ ∈ support ((Coins.leafDigs edgePerm n t).run ([] ++ B, a)) := by simpa using hp₁
  obtain ⟨M1, h1, sz1, hh1, nn1⟩ := suppN_leafDigs (R := rowsR n t) n t hmask [] a p₁ hp₁' q.2.1 M2 hEf h2
  have hp₁2 : p₁.2 = ((M1 ++ []) ++ B, p₁.2.2) := Prod.ext h1 rfl
  rw [hp₁2] at hq
  obtain ⟨M', h', hh, nn⟩ := suppN_lowM (R := rowsR n t) (n - 6) p₁.1 0 (M1 ++ []) (M1 ++ []) sz1 hh1
    (fun x hx ↦ hx) p₁.2.2 q hq q.2.1 [] hEf (by simp)
  simp only [List.append_nil, zero_add] at h' hh nn
  set N := M' ++ M1 with hN
  have hfin : q.2.1 = N ++ B := by rw [h', hN, List.append_assoc]
  obtain ⟨Nf, hNf, hNCN⟩ := hEf
  have hNN : Nf = N := by rw [hfin] at hNf; exact (List.append_cancel_right hNf).symm
  rw [hNN] at hNCN
  have hNC : NoColl (rowsR n t) N := hNCN.noColl
  have hcls : ∀ e ∈ N, (∃ i < 2 ^ (n - 6 + 1),
      e.1 = blockIn zeroSt ((((Coins.rowsOf t i).flatMap kBytes)).take rate)) ∨
      ChainIn N e.1 ∨ ∃ a b h, h < n - 6 ∧ Hgt N a h ∧ Hgt N b h ∧ e.1 = parIn a b := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact Or.inr (Or.inr (nn e he))
    · obtain ⟨i, hi, h | h⟩ := nn1 e (by simpa using he)
      · exact Or.inl ⟨i, hi, h⟩
      · exact Or.inr (Or.inl (chainIn_mono (fun x hx ↦ List.mem_append_right M' (by simpa using hx)) h))
  have hfreshN := topIn_fresh n t N q.2.2 q.1.2 (n - 6) hNC (fun i hi ↦ hh i hi) hcls
  -- the start state: the top's left digest is a good new answer's
  obtain ⟨e0, he0, hd0⟩ := (hh 0 (by norm_num)).output
  have hnotB : ∀ o ∈ B, o.1 ≠ topIn q.1.2 := by
    rw [topIn_eq, hd0]
    exact not_B_parent (Ef := N ++ B) (M := []) ⟨N, rfl, hNCN⟩ (by simp) he0 _
  intro hin
  have hmem := mem_of_inDom hin
  rw [hfin] at hmem
  simp only [List.map_append, List.mem_append] at hmem
  rcases hmem with h | h
  · exact hfreshN (inDom_of_mem q.2.2 h)
  · obtain ⟨o, ho, hox⟩ := List.mem_map.1 h
    exact hnotB o ho hox

open Classical in
/-- **Level 0's top call's cost from `B`**, no leaf's first block an input of `B`. -/
theorem top0Cost_le (L : Layout) (t : Table L.n) (B : Edges) (hmask : MaskOK L.n t B) (Nb : ℕ)
    (hN : 2 * Nb ≤ Fintype.card KeccakState) (hB : B.length + K0 L.n ≤ Nb) :
    top0Cost L t (B, ()) ≤ K0 L.n * δB Nb (rowsR L.n t) + Nb * nInv := by
  have hNC := nciB_level0 (A := Unit) (R := rowsR L.n t) (B := B) hN L.n t
  have key : ∀ p₁ ∈ support ((Coins.leafDigs (m := StateT (Edges × Unit) ProbComp) edgePerm L.n t).run (B, ())),
      ∀ q ∈ support ((Coins.lowM edgePerm (L.n - 6) p₁.1).run p₁.2),
      εq q.2 (topIn q.1.2) ≤ (if NoCollB (rowsR L.n t) B q.2.1 then 0 else 1) + Nb * nInv := by
    intro p₁ hp₁ q hq
    have hlen : q.2.1.length ≤ Nb := by
      have h1 := hNC.1 (B, ()) q (by rw [StateT.run_bind, mem_support_bind_iff]; exact ⟨p₁, hp₁, hq⟩)
      simp only at h1
      omega
    refine (εq_le _ _).trans (add_le_add ?_ ?_)
    · by_cases h1 : inDom q.2 (topIn q.1.2)
      · by_cases h2 : NoCollB (rowsR L.n t) B q.2.1
        · exact absurd h1 (topIn_fresh_B L.n t B hmask () p₁ hp₁ q hq h2)
        · simp [h1, h2]
      · simp [h1]
    · gcongr
  unfold top0Cost
  calc _ ≤ ∑' p₁, Pr{let x ← (Coins.leafDigs (m := StateT (Edges × Unit) ProbComp) edgePerm L.n t).run (B, ())}[
          x = p₁] * ∑' q, Pr{let x ← (Coins.lowM edgePerm (L.n - 6) p₁.1).run p₁.2}[x = q] *
            ((if NoCollB (rowsR L.n t) B q.2.1 then 0 else 1) + Nb * nInv) :=
        tsum_le_of_support _ _ _ fun p₁ hp₁ ↦ tsum_le_of_support _ _ _ fun q hq ↦ key p₁ hp₁ q hq
    _ = Pr{let q ← ((Coins.leafDigs edgePerm L.n t >>= fun dg ↦
          Coins.lowM edgePerm (L.n - 6) dg)).run (B, ())}[¬ NoCollB (rowsR L.n t) B q.2.1] + Nb * nInv := by
        simp_rw [tsum_add_const]
        rw [StateT.run_bind, prEvent_bind_eq_tsum]
        congr 1
        refine tsum_congr fun p ↦ ?_
        congr 1
        rw [prEvent_eq_tsum_ite]
        exact tsum_congr fun q ↦ by split_ifs <;> simp_all
    _ ≤ K0 L.n * δB Nb (rowsR L.n t) + Nb * nInv := by
        refine add_le_add ((hNC.2 (B, ()) noCollB_base (by simpa using hB)).trans le_rfl) le_rfl

end

end V5zCore.PlainZkTable.CoinsAlt

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.top0Cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.top0Cost_le
