-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. π2v8's PIOP at the setup's circuit and π2's extraction
-- (`Pi2V7.lean`'s `pi2Piop7` … `pi2Extraction7_sat` for π2v8; `Pi2V8.lean` has the facts, tables, acceptance, experiment).
import RecCompose.Pi2V8
import RecStatement.Lemmas.Verify8

/-!
# π2v8's PIOP at the setup's circuit, and π2's extraction

`Pi2V7.lean`'s `pi2Piop7`, `pi2Piop7_err`, `pi2Piop7_pre`, `pi2Piop7_post`, `pi2Extraction7_of_layers`, `pi2Extraction7_sat` for
π2v8: the PIOP is `RecPiop.piop8` (errors `err7`'s, the same bound `pi2_rounds_le7`), the last state from the verifier's arithmetic
through `checks_claims_iff_post28` (`κ(t)` the verifier's, equal to the model's by `Pi2Tables8.kappa_eq`; the setup's claim
`σ' = σ(t)`).
-/

set_option linter.unusedSectionVars false

namespace RecCompose

attribute [local instance high] LeanVM.Protocol.instSampleableTypeE

open RecStatement LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash Finset
open OracleComp OracleSpec Common
open scoped ENNReal

variable {D : RecDeployment} {hold : RecSetupRoots → Inputs E → Stk → Stk → Prop} {r : ℕ}

/-- **π2v8's PIOP at the setup's circuit** (`RecPiop.piop8`). -/
noncomputable def pi2Piop8 (C : Pi2Circuits D) (Fa : Pi2Facts8 D C r) (T : Pi2Tables8 D C Fa hold)
    (roots : RecSetupRoots) : Compose.Piop (pi2K8 r) Stk :=
  RecPiop.piop8 (T.model roots) (fun s ↦ Fa.pubOf roots s.2) (pi2K8 r)
    (by rw [Fa.logW roots]; rfl) (Fa.valid roots)
    (RecPiop.Points.ofCantor UniComplete.Domain.basisE) (by rw [Fa.logN roots]; norm_num) (C.d roots)
    (fun s c ↦ hbindM_of C Fa.toPi2Facts7 T.model T.witness_eval roots s c)

theorem pi2Piop8_err (C : Pi2Circuits D) (Fa : Pi2Facts8 D C r) (T : Pi2Tables8 D C Fa hold)
    (roots : RecSetupRoots) :
    ∀ j < 3, (pi2Fac j : ℝ≥0∞) * (pi2Piop8 C Fa T roots).err j ≤ pi2RoundErr7 := by
  intro j hj
  obtain ⟨h0, h1, h2⟩ := pi2_rounds_le7 (C.G roots) (Fa.logN roots) (by rw [Fa.logW roots]; exact Fa.logW_le)
    (C.d roots) (Fa.four roots) (RecPiop.Circuit.nP_le (Fa.valid roots))
  show (pi2Fac j : ℝ≥0∞) * RecPiop.err7 (C.G roots) (C.d roots) j ≤ pi2RoundErr7
  interval_cases j
  · exact h0
  · exact h1
  · exact h2

/-- **The protocol's first state is the circuit's relation, with the holes zero**, of the candidate's witness values. -/
theorem pi2Piop8_pre (C : Pi2Circuits D) (Fa : Pi2Facts8 D C r) (T : Pi2Tables8 D C Fa hold)
    (roots : RecSetupRoots) (s : Pi2St) (c : Stk) (m : List E) (h : (pi2Piop8 C Fa T roots).pre s [] (some c, m)) :
    (C.G roots).Satisfies7 (Fa.pubOf roots s.2) (RecCircuit.emb (witnessOfStk D roots c)) := by
  change RecPiop.pre8 (C.G roots) pi2Omega (T.model roots) (fun s ↦ Fa.pubOf roots s.2) s [] (some c, m) at h
  unfold RecPiop.pre8 at h
  rw [ite_eq_left List.length_nil] at h
  obtain ⟨c', hc', hrel⟩ := h
  cases Option.some.inj hc'
  refine satisfies7_congr (Fa.valid roots) (fun i hi ↦ ?_) hrel
  rw [T.witness_eval roots c i hi]
  rfl

/-- **The verifier's arithmetic gives the PIOP's last state** (`RecStatement.checks_claims_iff_post28`, the analogue of
`pi2Piop_post`): the verifier's acceptance with true claims implies `RecPiop.post8`. -/
theorem pi2Piop8_post (C : Pi2Circuits D) (Fa : Pi2Facts8 D C r) (T : Pi2Tables8 D C Fa hold)
    (roots : RecSetupRoots) (s : Pi2St) (cW cQ : Stk) (ow oq c₀ c₁ vals c₂ : List E)
    (hacc : Pi2Acc8 Fa hold roots s cW cQ ow oq c₀ c₁ vals c₂) :
    (pi2Piop8 C Fa T roots).post s [((some cW, ow), c₀), ((some cQ, oq), c₁)] (none, vals) c₂ := by
  obtain ⟨inp, hs, rfl, rfl, rfl, rfl, ha, hall, hcl⟩ := hacc
  have hS := Fa.spec roots
  obtain ⟨ht, hα⟩ := run7_all_facts hS (inp.withKappa (Fa.core roots) (Fa.kents roots)) hall
  obtain ⟨q0t, q1t, hq, hval, hst, hf⟩ := T.claims roots cW cQ inp hall hcl
  have hpub : (fun s : Pi2St ↦ Fa.pubOf roots s.2) s = Fa.pubOf roots inp.scalars := by simp only [hs]
  have key := (checks_claims_iff_post28 (hS := hS) (Fa.valid roots) (Fa.pub7 roots) inp (Fa.kents roots) hα
    (Fa.scale_ne roots) (T.model roots) (fun s : Pi2St ↦ Fa.pubOf roots s.2) s hpub cW cQ
    (by rw [Fa.logW roots]; exact ha) q0t q1t hq ht (T.kappa_eq roots inp.t)).mp ⟨hall, hval, hst, hf⟩
  have hpost : RecPiop.post8 (C.G roots) pi2Omega (T.model roots) (fun s ↦ Fa.pubOf roots s.2) s
      [((some cW, ow), [inp.α, inp.γ]), ((some cQ, oq), [inp.t])] (none, inp.a ++ [inp.s]) [inp.ρ] := by
    unfold RecPiop.post8
    rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left (by simp)]
    exact ⟨cW, cQ, rfl, rfl, key.2⟩
  exact hpost

/-! ## π2's extraction -/

/-- **π2v8's extraction from its layers**: the Fiat–Shamir layer (an input), the tables' layer and the circuit's facts
give, for the experiment, that the contract's acceptance without a candidate of `W`'s committed word satisfying the
compiled circuit's relation **with the holes zero** has probability at most `pi2Bound7 Q`. -/
theorem pi2Extraction8_of_layers (C : Pi2Circuits D) (Fa : Pi2Facts8 D C r) (T : Pi2Tables8 D C Fa hold)
    (X : Pi2Exp) (hfs : Pi2FsLayer8 r X (Pi2Acc8 Fa hold)) (A : X.Adv) (Q : ℕ) (hQ : X.cost A Q) :
    Pr{let z ← X.run A}[X.acc z = true ∧ ¬ ∃ w ∈ X.cands z, (C.G (X.rts z)).Satisfies7
      (Fa.pubOf (X.rts z) (X.stmt z).2) (RecCircuit.emb (witnessOfStk D (X.rts z) w))] ≤ pi2Bound7 Q :=
  hfs (pi2Piop8 C Fa T) pi2RoundErr7 (pi2Piop8_err C Fa T)
    (fun roots s c ↦ (C.G roots).Satisfies7 (Fa.pubOf roots s.2) (RecCircuit.emb (witnessOfStk D roots c)))
    (fun roots s c m hpre ↦ pi2Piop8_pre C Fa T roots s c m hpre)
    (fun roots s cW cQ ow oq c₀ c₁ vals c₂ hacc ↦ pi2Piop8_post C Fa T roots s cW cQ ow oq c₀ c₁ vals c₂ hacc) A Q hQ

/-- The relation with the holes zero implies π2v4's (what `Pi2Layers.extraction` states). -/
theorem pi2Extraction8_sat (C : Pi2Circuits D) (Fa : Pi2Facts8 D C r) (T : Pi2Tables8 D C Fa hold)
    (X : Pi2Exp) (hfs : Pi2FsLayer8 r X (Pi2Acc8 Fa hold)) (A : X.Adv) (Q : ℕ) (hQ : X.cost A Q) :
    Pr{let z ← X.run A}[X.acc z = true ∧ ¬ ∃ w ∈ X.cands z, (C.G (X.rts z)).Satisfies
      (Fa.pubOf (X.rts z) (X.stmt z).2) (RecCircuit.emb (witnessOfStk D (X.rts z) w))] ≤ pi2Bound7 Q :=
  (prEvent_mono _ _ _ fun _ hz ↦ ⟨hz.1, fun ⟨w, hw, hrel⟩ ↦ hz.2 ⟨w, hw, hrel.sat⟩⟩).trans
    (pi2Extraction8_of_layers C Fa T X hfs A Q hQ)
end RecCompose

/-- info: 'RecCompose.pi2Extraction8_of_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.pi2Extraction8_of_layers

/-- info: 'RecCompose.pi2Extraction8_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.pi2Extraction8_sat
