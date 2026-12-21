-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsCore`).
import PlainZkTable.CoinsAltMid
import PlainZkTable.CoinsAltTail
import PlainZkTable.CoinsAltSupp

/-!
# The cost of `coinsC`

`coinsC`'s tracked queries cost, along its ideal run (`badB_coinsC`):
* **level 0's top call** (`TopFresh0`) and **level 1's top call** (`TopFresh1`): their inputs are the hashes of their
  two children's digests; that they were not asked before is the Merkle trees' domain separation (left as the two
  hypotheses: their expected local costs);
* **the middle** (`badB_midC`): the out-of-domain point and the claim's first block are fresh in level 0's root, the
  sponge's calls in the previous answer;
* **the tail** (`badB_tailC`): level 1's out-of-domain samples (the first fresh in level 1's root), the proof of
  work, the query squeezes.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open FProg CProg
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- **Level 0's top call is fresh up to `ε0`**: its expected local cost after the leaves and the lower levels (run
for real from no edge). -/
def TopFresh0 (L : Layout) (ε0 : ℝ≥0∞) : Prop :=
  ∀ t : Table L.n,
    ∑' p, Pr{let x ← (Coins.leafDigs (m := StateT (Edges × Unit) ProbComp) edgePerm L.n t).run ([], ())}[x = p] *
      ∑' q, Pr{let x ← (Coins.lowM edgePerm (L.n - 6) p.1).run p.2}[x = q] * εq q.2 (topIn q.1.2) ≤ ε0

/-- The ideal run of the middle after level 0's top answer. -/
def midIdeal (L : Layout) (p : Fin L.dv → E) (t : Table L.n)
    (q : (List (Array Digest) × Array Digest) × (Edges × Unit)) (yT : KeccakState) :
    ProbComp (MidOut × (Edges × Unit)) :=
  (interpI (midC (A := Unit) L.n t.toArray (List.ofFn (L.point p)) q.1 yT).erase).run
    ((topIn q.1.2, yT) :: q.2.1, q.2.2)

/-- **Level 1's top call is fresh up to `ε1`**: its expected local cost along the ideal run up to it. -/
def TopFresh1 (L : Layout) (ε1 : ℝ≥0∞) : Prop :=
  ∀ (p : Fin L.dv → E) (t : Table L.n),
    ∑' p₁, Pr{let x ← (Coins.leafDigs (m := StateT (Edges × Unit) ProbComp) edgePerm L.n t).run ([], ())}[x = p₁] *
      ∑' q, Pr{let x ← (Coins.lowM edgePerm (L.n - 6) p₁.1).run p₁.2}[x = q] *
        ∑' yT, Pr{let z ← uState}[z = yT] *
          ∑' o, Pr{let x ← midIdeal L p t q yT}[x = o] * εq o.2 (topIn o.1.2.2.2.2) ≤ ε1

theorem badB_map {A α β : Type} (P : CProg A α) (f : α → β) (s : Edges × A) :
    badB (P.map f).erase s = badB P.erase s := by
  rw [erase_map, Zk5FS.OpeningAlt.badB_bind]
  simp [badB]

/-- The tail's bound at `Lb` edges. -/
def εtail (n Lb : ℕ) : ℝ≥0∞ :=
  ((n - 6) + q0 n : ℕ) * δq Lb + 2 ^ 17 * ((Lb + 1) * pcap + Lb * nInv) + ((Lb + 1) * pcap + Lb * nInv)

/-- The middle's bound at `Lb` edges. -/
def εmid (n Lb : ℕ) : ℝ≥0∞ :=
  n * (Lb * pmax) + n * (Lb * nInv) + (Lb * pmax + Lb * nInv + (((82 + 24 * n) / rate + 1 : ℕ) * δq Lb + 7 * δq Lb))

/-- **The end's cost**, after level 1's top answer. -/
theorem badB_post (n Lb : ℕ) (hn : 7 ≤ n) (o : MidOut) (ho1 : o.2.2.1.2.1.pending.length = 2)
    (ho2 : o.2.2.2.1.length = n - 7) (x : KeccakState) (s : Edges × Unit)
    (hL : s.1.length + (n - 6) + 3 + nonceFuel + q0 n ≤ Lb) :
    ∑' y, Pr{let z ← uState}[z = y] * badB (postC (A := Unit) n o y).erase ((x, y) :: s.1, s.2) ≤ εtail n Lb := by
  simp_rw [postC_eq n o _ ho1]
  exact badB_tailC n Lb hn x s _ (fun _ ↦ Script.afterCommit o.2.2.1.2.2) o.1 o.2.1.1 o.2.2.1.1
    (fun z ↦ prEvent_postInput n o ho2 o.2.2.1.2.1 ho1 z) hL

theorem tsum_le_of_support {γ : Type} (X : ProbComp γ) (f g : γ → ℝ≥0∞) (h : ∀ a ∈ support X, f a ≤ g a) :
    ∑' a, Pr{let y ← X}[y = a] * f a ≤ ∑' a, Pr{let y ← X}[y = a] * g a := by
  classical
  refine ENNReal.tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ support X
  · gcongr; exact h a ha
  · rw [prEvent_eq_zero_of_not_mem_support _ ha, zero_mul, zero_mul]

theorem tsum_idealPerm {A : Type} (x : KeccakState) (s : Edges × A) (f : KeccakState × (Edges × A) → ℝ≥0∞) :
    ∑' p, Pr{let y ← (idealPerm x).run s}[y = p] * f p =
      ∑' y, Pr{let z ← uState}[z = y] * f (y, ((x, y) :: s.1, s.2)) :=
  tsum_map uState (fun y ↦ (y, ((x, y) :: s.1, s.2))) f

/-- The cost of `coinsC` written out. -/
theorem badB_coinsC_eq (L : Layout) (p : Fin L.dv → E) (t : Table L.n) :
    badB (coinsC (A := Unit) L (q0 L.n) p t).erase ([], ()) =
      ∑' p₁, Pr{let x ← (Coins.leafDigs (m := StateT (Edges × Unit) ProbComp) edgePerm L.n t).run ([], ())}[x = p₁] *
        ∑' q, Pr{let x ← (Coins.lowM edgePerm (L.n - 6) p₁.1).run p₁.2}[x = q] *
          (εq q.2 (topIn q.1.2) + ∑' yT, Pr{let z ← uState}[z = yT] *
            (badB (midC (A := Unit) L.n t.toArray (List.ofFn (L.point p)) q.1 yT).erase
                ((topIn q.1.2, yT) :: q.2.1, q.2.2) +
              ∑' o, Pr{let x ← midIdeal L p t q yT}[x = o] *
                (εq o.2 (topIn o.1.2.2.2.2) + ∑' y₁, Pr{let z ← uState}[z = y₁] *
                  badB (postC (A := Unit) L.n o.1 y₁).erase ((topIn o.1.2.2.2.2, y₁) :: o.2.1, o.2.2)))) := by
  unfold coinsC
  simp only [erase, badB, badB_map]
  refine tsum_congr fun p₁ ↦ ?_
  rw [coinPrefixC_eq]
  simp only [erase, badB]
  refine congrArg _ (tsum_congr fun q ↦ ?_)
  rw [tsum_idealPerm]
  refine congrArg _ (congrArg _ (tsum_congr fun yT ↦ ?_))
  rw [erase_bind, Zk5FS.OpeningAlt.badB_bind]
  refine congrArg _ (congrArg _ (tsum_congr fun o ↦ ?_))
  simp only [erase, badB]
  rw [tsum_idealPerm]
  rfl

/-- The leaves run for real from no edge. -/
abbrev leafRun (L : Layout) (t : Table L.n) : ProbComp (Array Digest × (Edges × Unit)) :=
  (Coins.leafDigs (m := StateT (Edges × Unit) ProbComp) edgePerm L.n t).run ([], ())

theorem lb_facts (n : ℕ) (hn : n ≤ 28) (hq0 : q0 n ≤ 256) (a b : ℕ) (ha : a ≤ 2 ^ (n - 3) + 2 ^ (n - 5))
    (hb : b ≤ a + 1 + 2 ^ 26) :
    a + 1 + n + (82 + 24 * n) / rate + 10 ≤ 2 ^ 28 ∧ b + (n - 6) + 3 + nonceFuel + q0 n ≤ 2 ^ 28 ∧
      a + 1 ≤ 2 ^ 28 := by
  have h1 : 2 ^ (n - 3) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (n - 5) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (82 + 24 * n) / rate ≤ 6 := by simp only [rate]; omega
  simp only [nonceFuel]
  refine ⟨by omega, by omega, by omega⟩

open Classical in
/-- **The cost of `coinsC`**: the two top calls' (`ε0`, `ε1`), the middle's and the tail's. -/
theorem badB_coinsC (L : Layout) (hn : 7 ≤ L.n) (hn28 : L.n ≤ 28) (hq0 : q0 L.n ≤ 256) {ε0 ε1 : ℝ≥0∞}
    (h0 : TopFresh0 L ε0) (h1 : TopFresh1 L ε1) (p : Fin L.dv → E) (t : Table L.n) :
    badB (coinsC (A := Unit) L (q0 L.n) p t).erase ([], ()) ≤
      ε0 + ε1 + (εmid L.n (2 ^ 28) + εtail L.n (2 ^ 28)) := by
  rw [badB_coinsC_eq]
  have hpt : (List.ofFn (L.point p)).length = L.n := List.length_ofFn
  set C := εmid L.n (2 ^ 28) + εtail L.n (2 ^ 28)
  have key : ∀ p₁ ∈ support ((Coins.leafDigs (m := StateT (Edges × Unit) ProbComp) edgePerm L.n t).run ([], ())),
      ∀ q ∈ support ((Coins.lowM edgePerm (L.n - 6) p₁.1).run p₁.2),
      (εq q.2 (topIn q.1.2) + ∑' yT, Pr{let z ← uState}[z = yT] *
            (badB (midC (A := Unit) L.n t.toArray (List.ofFn (L.point p)) q.1 yT).erase
                ((topIn q.1.2, yT) :: q.2.1, q.2.2) +
              ∑' o, Pr{let x ← midIdeal L p t q yT}[x = o] *
                (εq o.2 (topIn o.1.2.2.2.2) + ∑' y₁, Pr{let z ← uState}[z = y₁] *
                  badB (postC (A := Unit) L.n o.1 y₁).erase ((topIn o.1.2.2.2.2, y₁) :: o.2.1, o.2.2)))) ≤
      εq q.2 (topIn q.1.2) + (∑' yT, Pr{let z ← uState}[z = yT] *
          ∑' o, Pr{let x ← midIdeal L p t q yT}[x = o] * εq o.2 (topIn o.1.2.2.2.2)) + C := by
    intro p₁ hp₁ q hq
    obtain ⟨hr0, hq2'⟩ := hS_pre L (by omega) t ([], ()) p₁ hp₁ q hq
    have hq2 : q.2.1.length ≤ 2 ^ (L.n - 3) + 2 ^ (L.n - 5) := by simpa using hq2'
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    simp_rw [tsum_add_le]
    rw [← add_assoc, add_comm (∑' yT, _ * badB _ _), add_assoc]
    refine add_le_add le_rfl ?_
    obtain ⟨hmid, -, ha⟩ := lb_facts L.n hn28 hq0 q.2.1.length 0 hq2 (by omega)
    refine add_le_add ?_ ?_
    · -- the middle
      refine (badB_midC L.n (2 ^ 28) (by omega) t.toArray (List.ofFn (L.point p)) (by omega) q.1 hr0
        (topIn q.1.2) q.2 (by rw [hpt]; exact hmid)).trans ?_
      rw [hpt]
      unfold εmid
      have hle : ((q.2.1.length : ℝ≥0∞) + 1) ≤ (2 ^ 28 : ℕ) := by exact_mod_cast ha
      gcongr
    · -- the end
      refine wavg_le _ _ _ fun yT _ ↦ wavg_le _ _ _ fun o ho ↦ ?_
      obtain ⟨hlen, hpend, hr1⟩ := hI_midC L.n hn t.toArray (List.ofFn (L.point p)) q.1 yT _ o ho
      simp only [List.length_cons] at hlen
      have hM := Mmid_le (n := L.n) (m := (List.ofFn (L.point p)).length) hn28 (by rw [hpt]; exact hn28)
      exact badB_post L.n (2 ^ 28) hn o.1 hpend hr1 _ o.2
        (lb_facts L.n hn28 hq0 q.2.1.length o.2.1.length hq2 (by omega)).2.1
  calc _ ≤ ∑' p₁, Pr{let x ← leafRun L t}[x = p₁] * ∑' q, Pr{let x ← (Coins.lowM edgePerm (L.n - 6) p₁.1).run p₁.2}[x = q] *
            (εq q.2 (topIn q.1.2) + (∑' yT, Pr{let z ← uState}[z = yT] *
              ∑' o, Pr{let x ← midIdeal L p t q yT}[x = o] * εq o.2 (topIn o.1.2.2.2.2)) + C) :=
        tsum_le_of_support _ _ _ fun p₁ hp₁ ↦ tsum_le_of_support _ _ _ fun q hq ↦ key p₁ hp₁ q hq
    _ ≤ ε0 + ε1 + C := by
        have hin : ∀ p₁ : Array Digest × (Edges × Unit),
            ∑' q, Pr{let x ← (Coins.lowM edgePerm (L.n - 6) p₁.1).run p₁.2}[x = q] *
              (εq q.2 (topIn q.1.2) + (∑' yT, Pr{let z ← uState}[z = yT] *
                ∑' o, Pr{let x ← midIdeal L p t q yT}[x = o] * εq o.2 (topIn o.1.2.2.2.2)) + C) =
            (∑' q, Pr{let x ← (Coins.lowM edgePerm (L.n - 6) p₁.1).run p₁.2}[x = q] * εq q.2 (topIn q.1.2)) +
              (∑' q, Pr{let x ← (Coins.lowM edgePerm (L.n - 6) p₁.1).run p₁.2}[x = q] *
                ∑' yT, Pr{let z ← uState}[z = yT] *
                  ∑' o, Pr{let x ← midIdeal L p t q yT}[x = o] * εq o.2 (topIn o.1.2.2.2.2)) + C := fun p₁ ↦ by
          rw [tsum_add_const, tsum_add_le]
        simp_rw [hin]
        rw [tsum_add_const, tsum_add_le]
        exact add_le_add (add_le_add (h0 t) (h1 p t)) le_rfl

end

end V5zCore.PlainZkTable.CoinsAlt
