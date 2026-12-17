-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O), after `formal/EndToEnd/ZK/PcsIdealC.lean`.
import Zk5FS.Positions

/-!
# The ideal run's challenges and revealed scalars are independent and uniform

**`ideal_joint5`**: the challenges and revealed scalars of the ideal run of `phaseF5` (tracked answers independent and
uniform), from any state, have the distribution of `sampleJoint5`: each challenge and each scalar uniform and
independent, drawn in the transcript's order. They are the stream's elements at `Φ5`, `Aof5` (`stream`,
`phaseF5_outputs`), and the stream's other element (`c₀`'s first block) is drawn and dropped.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient.EndToEnd PcsQuotient5
open scoped ENNReal

namespace Zk5FS

open FProg

/-- **Independent uniform challenges and revealed scalars**, drawn in the transcript's order: `W`'s point, its
answer, `α`, `T`'s point, its answer, `s`, `C, Y, V, X`, `c₀, c₂₃, r`. -/
noncomputable def sampleJoint5 (mv : ℕ) : ProbComp (Challenges5 × List E) := do
  let zW ← iidE (mv + 2)
  let oW ← eDist
  let α ← eDist
  let zT ← iidE (mv + 4)
  let oT ← eDist
  let s ← eDist
  let vC ← eDist
  let vY ← eDist
  let vV ← eDist
  let vX ← eDist
  let c0 ← eDist
  let c23 ← eDist
  let r ← eDist
  pure (⟨zW, α, zT, s, c0, c23, r⟩, [oW, oT, vC, vY, vV, vX])

theorem getD_at {L pre l r : List E} (hL : L = pre ++ (l ++ r)) {k n : ℕ} (hk : k < l.length)
    (hn : n = pre.length + k) : L.getD n 0 = l.getD k 0 := by
  subst hL hn
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_append_left, hk]

theorem map_at {L pre l r : List E} (hL : L = pre ++ (l ++ r)) {a m : ℕ} (ha : a = pre.length)
    (hm : m = l.length) : (List.range m).map (fun j ↦ L.getD (a + j) 0) = l := by
  subst hm
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_at hL h2 (by omega)]
  simp [List.getD_eq_getElem?_getD, h2]

/-- The stream cut into the phase's segments. -/
theorem split_concat5 (mv : ℕ) (l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 : List E) (h1 : l1.length = mv + 2)
    (h2 : l2.length = 1) (h3 : l3.length = 1) (h4 : l4.length = mv + 4) (h5 : l5.length = 1) (h6 : l6.length = 1)
    (h7 : l7.length = 4) (h8 : l8.length = 2) (h9 : l9.length = 1) (h10 : l10.length = 1) :
    (Φ5 mv (l1 ++ (l2 ++ (l3 ++ (l4 ++ (l5 ++ (l6 ++ (l7 ++ (l8 ++ (l9 ++ l10))))))))),
      Aof5 mv (l1 ++ (l2 ++ (l3 ++ (l4 ++ (l5 ++ (l6 ++ (l7 ++ (l8 ++ (l9 ++ l10)))))))))) =
      ((⟨l1, l3.getD 0 0, l4, l6.getD 0 0, l8.getD 1 0, l9.getD 0 0, l10.getD 0 0⟩ : Challenges5),
        [l2.getD 0 0, l5.getD 0 0, l7.getD 0 0, l7.getD 1 0, l7.getD 2 0, l7.getD 3 0]) := by
  generalize hL : l1 ++ (l2 ++ (l3 ++ (l4 ++ (l5 ++ (l6 ++ (l7 ++ (l8 ++ (l9 ++ l10)))))))) = L
  have hzW : (List.range (mv + 2)).map (fun j ↦ L.getD j 0) = l1 := by
    have := map_at (pre := []) (a := 0) hL.symm rfl h1.symm
    simpa only [Nat.zero_add] using this
  have hα : L.getD (mv + 3) 0 = l3.getD 0 0 :=
    getD_at (pre := l1 ++ l2) (r := (l4 ++ (l5 ++ (l6 ++ (l7 ++ (l8 ++ (l9 ++ l10))))))) (by rw [← hL]; simp only [List.append_assoc]) (by omega) (by simp [h1, h2])
  have hzT : (List.range (mv + 4)).map (fun j ↦ L.getD (mv + 4 + j) 0) = l4 :=
    map_at (pre := l1 ++ l2 ++ l3) (r := (l5 ++ (l6 ++ (l7 ++ (l8 ++ (l9 ++ l10)))))) (by rw [← hL]; simp only [List.append_assoc]) (by simp [h1, h2, h3]) h4.symm
  have hs : L.getD (2 * mv + 9) 0 = l6.getD 0 0 :=
    getD_at (pre := l1 ++ l2 ++ l3 ++ l4 ++ l5) (r := (l7 ++ (l8 ++ (l9 ++ l10)))) (by rw [← hL]; simp only [List.append_assoc]) (by omega) (by simp [h1, h2, h3, h4, h5]; omega)
  have hc0 : L.getD (2 * mv + 15) 0 = l8.getD 1 0 :=
    getD_at (pre := l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7) (r := (l9 ++ l10)) (by rw [← hL]; simp only [List.append_assoc]) (by omega)
      (by simp [h1, h2, h3, h4, h5, h6, h7]; omega)
  have hc23 : L.getD (2 * mv + 16) 0 = l9.getD 0 0 :=
    getD_at (pre := l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8) (r := l10) (by rw [← hL]; simp only [List.append_assoc]) (by omega)
      (by simp [h1, h2, h3, h4, h5, h6, h7, h8]; omega)
  have hr : L.getD (2 * mv + 17) 0 = l10.getD 0 0 :=
    getD_at (pre := l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9) (r := []) (by rw [← hL]; simp only [List.append_assoc, List.append_nil]) (by omega)
      (by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]; omega)
  have hoW : L.getD (mv + 2) 0 = l2.getD 0 0 :=
    getD_at (pre := l1) (r := (l3 ++ (l4 ++ (l5 ++ (l6 ++ (l7 ++ (l8 ++ (l9 ++ l10)))))))) (by rw [← hL]) (by omega) (by simp [h1])
  have hoT : L.getD (2 * mv + 8) 0 = l5.getD 0 0 :=
    getD_at (pre := l1 ++ l2 ++ l3 ++ l4) (r := (l6 ++ (l7 ++ (l8 ++ (l9 ++ l10))))) (by rw [← hL]; simp only [List.append_assoc]) (by omega) (by simp [h1, h2, h3, h4]; omega)
  have hv : ∀ k < 4, L.getD (2 * mv + 10 + k) 0 = l7.getD k 0 := fun k hk ↦
    getD_at (pre := l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6) (r := (l8 ++ (l9 ++ l10))) (by rw [← hL]; simp only [List.append_assoc]) (by omega)
      (by simp [h1, h2, h3, h4, h5, h6]; omega)
  have hv0 := hv 0 (by omega)
  have hv1 := hv 1 (by omega)
  have hv2 := hv 2 (by omega)
  have hv3 := hv 3 (by omega)
  simp only [Nat.add_zero, show 2 * mv + 10 + 1 = 2 * mv + 11 by omega, show 2 * mv + 10 + 2 = 2 * mv + 12 by omega,
    show 2 * mv + 10 + 3 = 2 * mv + 13 by omega] at hv0 hv1 hv2 hv3
  simp only [Φ5, Aof5, hzW, hα, hzT, hs, hc0, hc23, hr, hoW, hoT, hv0, hv1, hv2, hv3]

theorem iidE_four : iidE 4 = (do let a ← eDist; let b ← eDist; let c ← eDist; let d ← eDist; pure [a, b, c, d]) := by
  rw [show (4 : ℕ) = 1 + 3 from rfl, iidE_add, iidE_one, iidE_three]
  simp

/-- **The stream's challenge and scalar positions are independent uniform challenges and scalars.** -/
theorem joint_iidE5 (mv : ℕ) :
    (fun es ↦ (Φ5 mv es, Aof5 mv es)) <$> iidE (2 * mv + 18) =ᵈ sampleJoint5 mv := by
  rw [show 2 * mv + 18 = (mv + 2) + (1 + (1 + ((mv + 4) + (1 + (1 + (4 + (2 + (1 + 1)))))))) by ring]
  simp only [iidE_add (mv + 2), iidE_add 1, iidE_add (mv + 4), iidE_add 4, iidE_add 2]
  simp only [map_bind, map_pure, LawfulMonad.bind_assoc, pure_bind]
  have hL : ∀ l1 ∈ support (iidE (mv + 2)), (do
      let l2 ← iidE 1
      let l3 ← iidE 1
      let l4 ← iidE (mv + 4)
      let l5 ← iidE 1
      let l6 ← iidE 1
      let l7 ← iidE 4
      let l8 ← iidE 2
      let l9 ← iidE 1
      let l10 ← iidE 1
      pure (Φ5 mv (l1 ++ (l2 ++ (l3 ++ (l4 ++ (l5 ++ (l6 ++ (l7 ++ (l8 ++ (l9 ++ l10))))))))),
        Aof5 mv (l1 ++ (l2 ++ (l3 ++ (l4 ++ (l5 ++ (l6 ++ (l7 ++ (l8 ++ (l9 ++ l10)))))))))) : ProbComp _) = (do
      let l2 ← iidE 1
      let l3 ← iidE 1
      let l4 ← iidE (mv + 4)
      let l5 ← iidE 1
      let l6 ← iidE 1
      let l7 ← iidE 4
      let l8 ← iidE 2
      let l9 ← iidE 1
      let l10 ← iidE 1
      pure ((⟨l1, l3.getD 0 0, l4, l6.getD 0 0, l8.getD 1 0, l9.getD 0 0, l10.getD 0 0⟩ : Challenges5),
        [l2.getD 0 0, l5.getD 0 0, l7.getD 0 0, l7.getD 1 0, l7.getD 2 0, l7.getD 3 0])) := by
    intro l1 h1
    refine bind_congr_of_forall_mem_support _ fun l2 h2 ↦ bind_congr_of_forall_mem_support _ fun l3 h3 ↦
      bind_congr_of_forall_mem_support _ fun l4 h4 ↦ bind_congr_of_forall_mem_support _ fun l5 h5 ↦
      bind_congr_of_forall_mem_support _ fun l6 h6 ↦ bind_congr_of_forall_mem_support _ fun l7 h7 ↦
      bind_congr_of_forall_mem_support _ fun l8 h8 ↦ bind_congr_of_forall_mem_support _ fun l9 h9 ↦
      bind_congr_of_forall_mem_support _ fun l10 h10 ↦ ?_
    rw [split_concat5 mv _ _ _ _ _ _ _ _ _ _ (length_of_mem_iidE _ _ h1) (length_of_mem_iidE _ _ h2)
      (length_of_mem_iidE _ _ h3) (length_of_mem_iidE _ _ h4) (length_of_mem_iidE _ _ h5)
      (length_of_mem_iidE _ _ h6) (length_of_mem_iidE _ _ h7) (length_of_mem_iidE _ _ h8)
      (length_of_mem_iidE _ _ h9) (length_of_mem_iidE _ _ h10)]
  rw [bind_congr_of_forall_mem_support _ hL, iidE_one, iidE_two, iidE_four, sampleJoint5]
  simp only [LawfulMonad.bind_assoc, pure_bind, List.getD_cons_zero, List.getD_cons_succ]
  -- `c₀`'s first block dropped.
  refine EvalDistEq.bind_right _ fun _ ↦ EvalDistEq.bind_right _ fun _ ↦ EvalDistEq.bind_right _ fun _ ↦
    EvalDistEq.bind_right _ fun _ ↦ EvalDistEq.bind_right _ fun _ ↦ EvalDistEq.bind_right _ fun _ ↦
    EvalDistEq.bind_right _ fun _ ↦ EvalDistEq.bind_right _ fun _ ↦ EvalDistEq.bind_right _ fun _ ↦
    EvalDistEq.bind_right _ fun _ ↦ evalDistEq_bind_drop _ _

/-- **The ideal run's challenges and revealed scalars are independent and uniform**, from any state, on every
observation. -/
theorem ideal_joint5 {A : Type} (c : HalfCircuit) (stmt : Statement) (s : Edges × A)
    (h : Challenges5 → List E → ℝ≥0∞) :
    ∑' o, Pr{let y ← (interpI (phaseF5 (A := A) c stmt)).run s}[y = o] * h o.1.1 (answersOf5 o.1.2) =
      ∑' z, Pr{let y ← sampleJoint5 c.cellVars}[y = z] * h z.1 z.2 := by
  classical
  rw [tsum_evalDistEq (stream _ _ (countQ_phaseF5 c stmt) _) (fun o ↦ h o.1.1 (answersOf5 o.1.2)),
    tsum_prEvent_bind_mul]
  have hes : ∀ es, ∑' o, Pr{let y ← (interpS (phaseF5 (A := A) c stmt) es).run s}[y = o] *
      h o.1.1 (answersOf5 o.1.2) = h (Φ5 c.cellVars es) (Aof5 c.cellVars es) := fun es ↦
    tsum_const_on_support _ _ _ fun o ho ↦ by
      obtain ⟨e1, e2⟩ := phaseF5_outputs _ _ _ _ o ho
      rw [e1, e2]
  simp only [hes]
  rw [show (∑' es, Pr{let y ← iidE (2 * c.cellVars + 18)}[y = es] * h (Φ5 c.cellVars es) (Aof5 c.cellVars es)) =
      ∑' z, Pr{let y ← (fun es ↦ (Φ5 c.cellVars es, Aof5 c.cellVars es)) <$> iidE (2 * c.cellVars + 18)}[y = z] *
        h z.1 z.2 from
    (tsum_map (iidE _) (fun es ↦ (Φ5 c.cellVars es, Aof5 c.cellVars es)) fun z : Challenges5 × List E ↦
      h z.1 z.2).symm,
    tsum_evalDistEq (joint_iidE5 c.cellVars) (fun z : Challenges5 × List E ↦ h z.1 z.2)]

end Zk5FS
