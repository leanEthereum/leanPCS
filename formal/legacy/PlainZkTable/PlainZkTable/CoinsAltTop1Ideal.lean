-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: toward `TopFresh1`).
import PlainZkTable.CoinsAltTopProb

/-!
# Collision-free edges along an ideal run

An ideal answer (`idealPerm`: a uniform state, recorded) keeps the edges collision-free (`NoColl`) but with
probability `(|E| + |R|) 2^-256 + 2^-512 ≤ δN R N` (`prEvent_not_noColl_idealPerm`, `nc_idealPerm`). **`NCF R N P c`**:
a program with tracked queries whose steps break `NoColl` within their `NC` budgets and whose tracked queries are at
most the rest of `c`; then its ideal run breaks `NoColl` with probability at most `c δN R N` (`ncf_interpI`).
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover PcsQuotient
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open scoped ENNReal

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

noncomputable section

variable {A α γ : Type} {R : List (List UInt8)} {N : ℕ}

theorem idealPerm_run' (x : KeccakState) (s : Edges × A) :
    (idealPerm x).run s = (fun y ↦ (y, ((x, y) :: s.1, s.2))) <$> uState := rfl

/-- **An ideal answer keeps the edges collision-free**, but with probability `(|E| + |R|) 2^-256 + 2^-512`. -/
theorem prEvent_not_noColl_idealPerm (E : Edges) (a : A) (hE : NoColl R E) (x : KeccakState) :
    Pr{let p ← (idealPerm x).run (E, a)}[¬ NoColl R p.2.1] ≤
      (E.length + R.length) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
  classical
  rw [idealPerm_run', prEvent_map]
  have hev : ∀ y, ¬ NoColl R ((x, y) :: E) → capZ y ∨
      (∃ e ∈ E, PcsQuotient.EndToEnd.digestOf y = PcsQuotient.EndToEnd.digestOf e.2) ∨
      ∃ b ∈ R, digestBytes (PcsQuotient.EndToEnd.digestOf y) = b := by
    intro y hy
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3⟩ := hc
    apply hy
    refine ⟨fun e he ↦ ?_, fun e he e' he' hd ↦ ?_, fun e he b hb ↦ ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact h1
      · exact hE.1 e he
    · rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
      · rfl
      · exact absurd hd (h2 e' he')
      · exact absurd hd.symm (h2 e he)
      · exact hE.2.1 e he e' he' hd
    · rcases List.mem_cons.1 he with rfl | he
      · exact h3 b hb
      · exact hE.2.2 e he b hb
  refine (prEvent_mono _ _ _ fun y h ↦ hev y h).trans ?_
  refine (prEvent_or_le _ _ _).trans ?_
  rw [prEvent_capZ, add_comm]
  gcongr
  refine (prEvent_or_le _ _ _).trans ?_
  rw [add_mul]
  gcongr
  · exact prEvent_exists_mem_le' uState (fun y (e : KeccakState × KeccakState) ↦
      PcsQuotient.EndToEnd.digestOf y = PcsQuotient.EndToEnd.digestOf e.2) _ (fun e ↦ (prEvent_digestOf_eq _).le) E
  · refine prEvent_exists_mem_le' uState (fun y (b : List UInt8) ↦
      digestBytes (PcsQuotient.EndToEnd.digestOf y) = b) _ (fun b ↦ ?_) R
    by_cases hb : ∃ d, digestBytes d = b
    · obtain ⟨d, rfl⟩ := hb
      rw [← prEvent_digestOf_eq d]
      exact prEvent_mono _ _ _ fun y h ↦ digestBytes_injective h
    · push Not at hb
      rw [(prEvent_eq_zero_iff _ _).2 fun y _ h ↦ hb _ h]
      exact zero_le

theorem addsS_idealPerm (x : KeccakState) : AddsS (A := A) (idealPerm x) 1 := fun s p hp ↦ by
  rw [idealPerm_run', support_map] at hp
  obtain ⟨y, -, rfl⟩ := hp
  simp

theorem nc_idealPerm (x : KeccakState) : NC (A := A) R N (idealPerm x) 1 := by
  refine ⟨addsS_idealPerm x, fun s hs hl ↦ ?_⟩
  obtain ⟨E, a⟩ := s
  refine (prEvent_not_noColl_idealPerm E a hs x).trans ?_
  rw [Nat.cast_one, one_mul, δN]
  have hE : (E.length : ℝ≥0∞) ≤ N := by simp at hl; exact_mod_cast (by omega : E.length ≤ N)
  calc ((E.length : ℝ≥0∞) + R.length) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + ((2 : ℝ≥0∞) ^ 512)⁻¹
      ≤ ((N : ℝ≥0∞) + R.length) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + ((2 : ℝ≥0∞) ^ 512)⁻¹ := by gcongr
    _ ≤ 2 * (((N : ℝ≥0∞) + R.length) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + ((2 : ℝ≥0∞) ^ 512)⁻¹) := by
        rw [two_mul]; exact le_add_self

theorem nc_rDraw : NC (A := A) R N (rDraw (A := A)) 0 := by
  refine ⟨addsS_indep rDraw_indep, fun s hs _ ↦ ?_⟩
  rw [show (rDraw (A := A)).run s = (fun e ↦ (e, s)) <$> eDist from rfl, prEvent_map]
  simp [hs]

/-! ## Programs with tracked queries -/

/-- **The ideal run's budget**: steps within their `NC` budgets, one call a tracked query, at most `c` in all. -/
def NCF (R : List (List UInt8)) (N : ℕ) : FProg A α → ℕ → Prop
  | .ret _, _ => True
  | .step m k, c => ∃ a b, a + b ≤ c ∧ NC R N m a ∧ ∀ x, NCF R N (k x) b
  | .q _ k, c => ∃ b, b + 1 ≤ c ∧ ∀ y, NCF R N (k y) b
  | .r k, c => ∀ e, NCF R N (k e) c

/-- **The ideal run keeps the edges collision-free**, but with probability `c δN R N`, and adds at most `c` edges. -/
theorem ncf_interpI : ∀ (P : FProg A α) (c : ℕ), NCF R N P c → NC R N (interpI P) c := by
  intro P
  induction P with
  | ret a => intro c _; exact (nc_pure a).mono (Nat.zero_le _)
  | step m k ih =>
    intro c ⟨a, b, hab, hm, hk⟩
    exact (hm.bind fun x ↦ ih x b (hk x)).mono hab
  | q x k ih =>
    intro c ⟨b, hb, hk⟩
    exact ((nc_idealPerm x).bind fun y ↦ ih y b (hk y)).mono (by omega)
  | r k ih =>
    intro c hk
    exact ((nc_rDraw).bind fun e ↦ ih e c (hk e)).mono (by omega)

end

end V5zCore.PlainZkTable.CoinsAlt

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.ncf_interpI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.ncf_interpI
