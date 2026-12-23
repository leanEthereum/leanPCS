-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. π2v8's verifier arithmetic against `RecPiop.Post28`
-- (`Lemmas/Verify7.lean`'s `checks_claims_iff_post27` for π2v8: `κ(t)` computed, the setup's claim `σ' = σ(t)`).
import RecStatement.Verifier8
import RecPiop.Rounds8

/-!
# π2v8's verifier at `t`: the checks and the claims are `Post28`

`CoreSpec.run8 S terms kents inp` is `run7` at `inp` with `ξ := κ(t)` (`kappaAt`, the verifier's own). **`checks_claims_iff_post28`**:
`checks_claims_iff_post27` for π2v8: under `SpecOf`, `PubSide7`, and `κ(t)` the model's (`kappa_eq`), the nonzero product, the
value of `Q`'s claim, `σ' = σ(t)` (no `ρ`) and `W`'s fold hold iff `t ∉ V_m` and `RecPiop.Post28` (the round's message is
`a ++ [σ']`).
-/

set_option linter.unusedSectionVars false

namespace RecStatement

open Finset RecPiop LeanVM.Parameters UniStatement

variable {n : ℕ} {S : CoreSpec E} {G : RecPiop.Circuit E} {B : QuotientSecurity.CantorBasis E n}
  {pairOf : ℕ → RecPiop.Block × ℕ} {portOf : ℕ → ℕ} {pubOf : List E → ℕ → List E} {terms : List (ℕ × LinF E)}

/-- **The same with `RecPiop.Post28`** (π2v8), for any tables' model `Mo`: `κ(t)` the verifier's equals the model's
`κP.eval t` (`kappa_eq`), the setup's claim is `σ' = σ(t)`, the round's message is `a ++ [σ']`. -/
theorem checks_claims_iff_post28 {St M : Type} (hS : SpecOf S G B pairOf portOf pubOf) (hV : G.Valid)
    (hP : PubSide7 S G pubOf terms portOf) (inp : Inputs E) (kents : List (ℕ × E))
    (hα : ∀ yl ∈ terms, inp.α + S.ω yl.1 ≠ 0)
    (hscale : S.scale ≠ 0) (Mo : Model7 G (Heap.omega B) M) (pubOf' : St → ℕ → List E) (s : St)
    (hpub : pubOf' s = pubOf inp.scalars) (cW cQ : M) (ha : inp.a.length = 2 ^ G.logW) (q0t q1t : E)
    (hq : (Mo.qP cQ).eval inp.t = q0t + QuotientSecurity.sq^[G.logN] inp.t * q1t)
    (ht : QuotientSecurity.sq^[G.logN] inp.t ≠ 0)
    (kappa_eq : kappaAt S kents inp.t = Mo.setup.κP.eval inp.t) :
    ((S.run8 terms kents inp).all ≠ 0 ∧
        (S.run8 terms kents inp).value = S.scale * (inp.t * (S.run8 terms kents inp).wm⁻¹) *
          ((1 + (S.run8 terms kents inp).z0) * (1 + (S.run8 terms kents inp).z1) * (Mo.hP cQ).eval inp.t +
            (S.run8 terms kents inp).z0 * (1 + (S.run8 terms kents inp).z1) * q0t +
            (1 + (S.run8 terms kents inp).z0) * (S.run8 terms kents inp).z1 * q1t +
            (S.run8 terms kents inp).z0 * (S.run8 terms kents inp).z1 * (Mo.gP cQ).eval inp.t) ∧
        inp.s = Mo.setup.σP.eval inp.t ∧
        (S.run inp).fold = foldAt G.logW (Mo.fold cW inp.t) inp.ρ) ↔
      (QuotientSecurity.sq^[G.logN] inp.t ≠ 0 ∧
        Post28 G (Heap.omega B) Mo pubOf' s cW [inp.α, inp.γ] cQ [inp.t] (inp.a ++ [inp.s]) [inp.ρ]) := by
  have key : ((S.run8 terms kents inp).all ≠ 0 ∧
      (S.run8 terms kents inp).value = S.scale * (inp.t * (S.run8 terms kents inp).wm⁻¹) *
        ((1 + (S.run8 terms kents inp).z0) * (1 + (S.run8 terms kents inp).z1) * (Mo.hP cQ).eval inp.t +
          (S.run8 terms kents inp).z0 * (1 + (S.run8 terms kents inp).z1) * q0t +
          (1 + (S.run8 terms kents inp).z0) * (S.run8 terms kents inp).z1 * q1t +
          (S.run8 terms kents inp).z0 * (S.run8 terms kents inp).z1 * (Mo.gP cQ).eval inp.t)) ↔
      G.QClaim7 (Heap.omega B) (G.cOf (Heap.omega B) (pubOf inp.scalars) inp.γ inp.α)
        (cellsOf G.logW (Heap.omega B) (fun k ↦ inp.a.getD k 0) inp.t) inp.s (kappaAt S kents inp.t) inp.α inp.γ inp.t
        ((Mo.hP cQ).eval inp.t) (q0t + QuotientSecurity.sq^[G.logN] inp.t * q1t) ((Mo.gP cQ).eval inp.t) :=
    checks_claims_iff7 hS hV hP (inp.withKappa S kents) ht hα hscale ((Mo.hP cQ).eval inp.t) q0t q1t
      ((Mo.gP cQ).eval inp.t)
  have hfv : ∀ k < 2 ^ G.logW, foldVals (inp.a ++ [inp.s]) k = inp.a.getD k 0 := by
    intro k hk
    unfold foldVals
    rw [List.getD_append _ _ _ _ (by omega)]
  have hsig : sigOf8 G.logW (inp.a ++ [inp.s]) = inp.s := by
    unfold sigOf8
    rw [List.getD_append_right _ _ _ _ (by omega), ha, Nat.sub_self]
    rfl
  have hcells : cellsOf G.logW (Heap.omega B) (foldVals (inp.a ++ [inp.s])) inp.t =
      cellsOf G.logW (Heap.omega B) (fun k ↦ inp.a.getD k 0) inp.t :=
    funext fun x ↦ cellsOf_congr G.logW (Heap.omega B) hfv inp.t x
  have hfold : foldAt G.logW (foldVals (inp.a ++ [inp.s])) inp.ρ =
      foldAt G.logW (fun k ↦ inp.a.getD k 0) inp.ρ :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hfv k (Finset.mem_range.mp hk)]
  unfold Post28 ag
  simp only [List.getD_cons_zero, List.getD_cons_succ, hsig, hcells, hfold, hpub]
  rw [← kappa_eq]
  rw [← hq] at key
  rw [run_fold hS inp]
  constructor
  · rintro ⟨hall, hval, hst, hf⟩
    exact ⟨ht, hst, key.mp ⟨hall, hval⟩, hf⟩
  · rintro ⟨-, hst, hQ, hf⟩
    obtain ⟨hall, hval⟩ := key.mpr hQ
    exact ⟨hall, hval, hst, hf⟩

end RecStatement

/-- info: 'RecStatement.checks_claims_iff_post28' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecStatement.checks_claims_iff_post28
