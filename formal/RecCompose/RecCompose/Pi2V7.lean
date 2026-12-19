-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. π2v7 (`docs/night/rlcvp.md`) on the recursion's
-- composition: the analogue of `Numbers.lean` and `Layers.lean`, with the Fiat–Shamir layer and the verifier's
-- arithmetic as the named inputs left.
import RecCompose.Layers
import RecCompose.Numbers
import RecPiop
import RecStatement.Lemmas.Verify7

/-!
# π2v7 in the recursion: the bound, and π2's extraction from its layers

**What is proved here.** π2v7's PIOP (`RecPiop.piop7`: the linear copy argument with virtual pushes, rounds `α, γ`; `t`;
`ρ`) is composed with π2's Fiat–Shamir layer and openings exactly as `Layers.lean` composes π2v4's: the bound
`pi2Bound7` (the seven-claim openings' `pi2OpenErr`, the six claims of π2v7 being charged once as before, the chain's
rounds `pi2RoundErr7 = 9952 · 3564 · (4N + 3)/2^192`, the seed's pair, the permutation: **`pi2Bound7_le_bits`**, at most
`2^-64` at `Q ≤ 2^64`), the circuit's facts without the verifier's constants (`Pi2Facts7`), the tables' layer
(`Pi2Tables7`: `RecPiop.Model7`, the witness on `V_m`, the verifier's arithmetic `post`), the ports' binding with the
hazard bookkeeping `Σ_j d_j = 4` (`hbind7_of`), and **`pi2Extraction7_of_layers`**: from the layer, π2's extraction
for the strengthened relation `Satisfies7` (the circuit's relation **and the holes zero**).

**What is not proved here (the named inputs).** (1) `Pi2FsLayer7`, the Fiat–Shamir layer and the openings for π2v7's
transcript (`leanvm-rec-pi2v7`: `α, γ` then `t` then `ρ`; six claims; `κ(t), σ(t)` in the stream): it is
`Layers.lean`'s `Pi2FsLayer` with π2v7's rounds, and its proof is the port of `FsDefs … FsClosed` to that transcript.
It is stated over an abstract experiment (`Pi2Exp`) because `RecStatement`'s experiment runs π2v4's verifier; so no
end theorem against `KvHolds` (`recKnowledgeSoundness_reduction_real`'s analogue) yet. (2) The circuit's facts:
`Pi2Facts7` (the compiled circuit valid, `SpecOf` and `PubSide7` of the π2v7 verifier's constants, the ports' binding),
the tables' `Pi2Tables7.claims` (the PCS claims, true on the candidates, as the model's values) and `hold`
(`Pi2ClaimsHold`'s analogue). **Proved from them**: the verifier's arithmetic (`RecStatement.checks_claims_iff_post27`)
gives the PIOP's last state (`pi2Piop7_post`), and `pi2Extraction7_of_layers`. The rows' width is the parameter `r`
(`r = 4` for D16v, `3` for D8t); the compiler's soundness at `r = 3` is `Pi2Facts7`'s `valid`/`logW`/`spec` hypotheses.
-/

set_option linter.unusedSectionVars false

namespace RecCompose

attribute [local instance high] LeanVM.Protocol.instSampleableTypeE

open RecStatement LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash Finset
open OracleComp OracleSpec Common
open scoped ENNReal

/-! ## π2v7's bound -/

/-- **π2v7's rounds' largest error times its lists**: `L_W L_Q (4N + 3)/|E|` at `N = 2^24` (round `1` is
`(4N + 1)/|E|`; round `0`'s `(2N + 2 nP − 1 + 4)/|E|` over `L_W` and round `2`'s `2^r/|E|` are below it). -/
noncomputable def pi2RoundErr7 : ℝ≥0∞ :=
  ((9952 * 3564 * (4 * 2 ^ 24 + 3) : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞)

/-- **π2v7's bound** `ε2` at `Q` adversary calls. -/
noncomputable def pi2Bound7 (Q : ℕ) : ℝ≥0∞ := pi2BoundE pi2RoundErr7 Q

/-- **Each of π2v7's rounds' errors, times the lists of the roots before it, is at most `pi2RoundErr7`**
(`N = 2^24`, rows of `2^r ≤ 16`, the ports' `d_j` summing to `4`, `nP ≤ N`). -/
theorem pi2_rounds_le7 (G : RecPiop.Circuit E) (hN : G.logN = 24) (hW : G.logW ≤ 4) (d : ℕ → ℕ)
    (hd : ∑ j ∈ range G.nP, d j = 4) (hnP : G.nP ≤ G.N) :
    ((9952 : ℕ) : ℝ≥0∞) * RecPiop.err7 G d 0 ≤ pi2RoundErr7 ∧
      ((9952 * 3564 : ℕ) : ℝ≥0∞) * RecPiop.err7 G d 1 ≤ pi2RoundErr7 ∧
      ((9952 * 3564 : ℕ) : ℝ≥0∞) * RecPiop.err7 G d 2 ≤ pi2RoundErr7 := by
  have key : ∀ a b : ℕ, a * b ≤ 9952 * 3564 * (4 * 2 ^ 24 + 3) →
      (a : ℝ≥0∞) * ((b : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞)) ≤ pi2RoundErr7 := by
    intro a b hab
    unfold pi2RoundErr7
    rw [← mul_div_assoc, ← Nat.cast_mul]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr hab) _
  have hNv : G.N = 2 ^ 24 := RecPiop.N_of_logN hN
  have hW16 : 2 ^ G.logW ≤ 16 := by
    calc 2 ^ G.logW ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hW
      _ = 16 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold RecPiop.err7
    rw [ite_eq_left rfl, hd]
    refine key _ _ ?_
    rw [hNv] at hnP
    norm_num
    omega
  · unfold RecPiop.err7
    rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0), ite_eq_left rfl, hNv]
    exact key _ _ (by norm_num)
  · unfold RecPiop.err7
    rw [ite_eq_right (by decide : (2 : ℕ) ≠ 0), ite_eq_right (by decide : (2 : ℕ) ≠ 1)]
    exact key _ _ (by norm_num; omega)

theorem pi2RoundErr7_eq :
    pi2RoundErr7 = ((9952 * 3564 * (4 * 2 ^ 24 + 3) * 2 ^ 64 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  unfold pi2RoundErr7
  rw [card_E_eq]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (256 : ℕ) = 192 + 64 from rfl, pow_add,
    ENNReal.mul_div_mul_right _ _ (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

section Bits

/-- **π2's bound in bits**: at most `2^-64` for an adversary of at most `2^64` calls of `π` and `π⁻¹` (`2^-64.93` at
`2^64`), i.e. at least `128` bits as `Q / ε2`. -/
theorem pi2Bound7_le_bits (Q : ℕ) (hQ : Q ≤ 2 ^ 64) : pi2Bound7 Q ≤ (2 : ℝ≥0∞)⁻¹ ^ 64 := by
  unfold pi2Bound7 pi2BoundE pi2OpenErr
  rw [pi2RoundErr7_eq, eps128_eq, eps156_eq, a256]
  have hN : pi2N Q ≤ 18446744082299486208 := by
    unfold pi2N
    have : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    have : (2 : ℕ) ^ 33 = 8589934592 := by norm_num
    omega
  set X : ℕ := 18446744082299486208 with hX
  have b1 : (pi2N Q : ℝ≥0∞) * (((269 * 2 ^ 119 + 2 ^ 100 : ℕ) : ℝ≥0∞) / 2 ^ 256 +
      ((5 * pi2N Q : ℕ) : ℝ≥0∞) / 2 ^ 256) ≤
      ((X * (269 * 2 ^ 119 + 2 ^ 100 + 5 * X) : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
    rw [a256, d256]
    exact le256 (Nat.mul_le_mul hN (by omega))
  have b2 : (pi2N Q : ℝ≥0∞) * (((9952 * 3564 * (4 * 2 ^ 24 + 3) * 2 ^ 64 : ℕ) : ℝ≥0∞) / 2 ^ 256 +
      ((8 * pi2N Q : ℕ) : ℝ≥0∞) / 2 ^ 256) ≤
      ((X * (9952 * 3564 * (4 * 2 ^ 24 + 3) * 2 ^ 64 + 8 * X) : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
    rw [a256, d256]
    exact le256 (Nat.mul_le_mul hN (by omega))
  have b3 : ((2 * pi2N Q ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤ ((2 * X ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 :=
    le256 (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hN 2))
  have b4 : ((2 ^ 81 + Q : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 508 ≤ ((1 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
    have hq : (2 ^ 81 + Q) ^ 2 ≤ 2 ^ 164 := by
      have h82 : 2 ^ 81 + Q ≤ 2 ^ 82 := by
        have : (2 : ℕ) ^ 82 = 2 ^ 81 + 2 ^ 81 := by norm_num
        have h64 : (2 : ℕ) ^ 64 ≤ 2 ^ 81 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
        omega
      calc (2 ^ 81 + Q) ^ 2 ≤ (2 ^ 82) ^ 2 := Nat.pow_le_pow_left h82 2
        _ = 2 ^ 164 := by norm_num
    rw [← Nat.cast_pow]
    calc (((2 ^ 81 + Q) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 508 ≤ ((2 ^ 164 : ℕ) : ℝ≥0∞) / 2 ^ 508 :=
          ENNReal.div_le_div_right (Nat.cast_le.mpr hq) _
      _ = (2 : ℝ≥0∞)⁻¹ ^ 344 := by
          rw [Nat.cast_pow, Nat.cast_ofNat, show (508 : ℕ) = 164 + 344 from rfl, WhirBridge.two_pow_div_two_pow]
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 256 :=
          pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.mpr (by norm_num)) (by norm_num)
      _ = ((1 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
          rw [Nat.cast_one, one_div, ENNReal.inv_pow]
  refine (add_le_add (add_le_add (add_le_add b1 b2) b3) b4).trans ?_
  rw [a256, a256, a256]
  calc _ ≤ ((2 ^ 192 : ℕ) : ℝ≥0∞) / 2 ^ 256 := le256 (by rw [hX]; norm_num)
    _ = (2 : ℝ≥0∞)⁻¹ ^ 64 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, show (256 : ℕ) = 192 + 64 from rfl, WhirBridge.two_pow_div_two_pow]

end Bits

/-- **π2v7's rounds as a chain**: `pi2K` with `RecPiop.pi2Rounds7 r`. -/
def pi2K7 (r : ℕ) : Compose.ChainSpec E Pi2St := { pi2K with rounds := RecPiop.pi2Rounds7 r }

/-! ## The experiment, the facts, the tables -/

/-- **An abstract experiment on π2's proofs**: `RecStatement`'s `recSoundnessExperiment2 D` runs π2v4's verifier, so the
π2v7 layer is stated over any experiment with these observables: its adversaries and their cost, its outcomes `z` with
the contract's acceptance, the candidates of `W`'s committed word (π2's extractor's list), the statement and the
setup's commitments. -/
structure Pi2Exp where
  Adv : Type
  Z : Type
  cost : Adv → ℕ → Prop
  run : Adv → ProbComp Z
  acc : Z → Bool
  cands : Z → List Stk
  stmt : Z → Pi2St
  rts : Z → RecSetupRoots

/-- **The verifier's acceptance with true claims** (an input of the layer): the contract's checks pass, with π2v7's six
claims true on the candidates (`Pi2ClaimsHold`'s analogue), for the run's `α, γ`, `t`, the stream's values (the `2^r` fold
values, `κ(t)`, `σ(t)`) and `ρ`. -/
abbrev Acc7 : Type :=
  RecSetupRoots → Pi2St → Stk → Stk → List E → List E → List E → List E → List E → List E → Prop

/-- **The Fiat–Shamir layer and the openings for π2v7** (not proved here: `Layers.lean`'s `Pi2FsLayer` at π2v7's rounds
`RecPiop.pi2Rounds7 r`, `Compose.Piop` families whose last state follows from the verifier's acceptance with true
claims, `Acc7`). -/
def Pi2FsLayer7 (r : ℕ) (X : Pi2Exp) (acc7 : Acc7) : Prop :=
  ∀ (R : RecSetupRoots → Compose.Piop (pi2K7 r) Stk) (e : ℝ≥0∞),
    (∀ roots, ∀ j < 3, (pi2Fac j : ℝ≥0∞) * (R roots).err j ≤ e) →
    ∀ (P : RecSetupRoots → Pi2St → Stk → Prop),
      (∀ roots s c m, (R roots).pre s [] (some c, m) → P roots s c) →
      (∀ roots (s : Pi2St) (cW cQ : Stk) (ow oq c₀ c₁ vals c₂ : List E), acc7 roots s cW cQ ow oq c₀ c₁ vals c₂ →
        (R roots).post s [((some cW, ow), c₀), ((some cQ, oq), c₁)] (none, vals) c₂) →
      ∀ (A : X.Adv) (Q : ℕ), X.cost A Q →
        Pr{let z ← X.run A}[X.acc z = true ∧ ¬ ∃ w ∈ X.cands z, P (X.rts z) (X.stmt z) w] ≤ pi2BoundE e Q

variable {D : RecDeployment}

/-- **The circuit's facts for π2v7** (`Pi2Facts` without the verifier's constants: the verifier's arithmetic is
`Pi2Tables7.post`): the circuit valid, `2^24` positions, rows of `2^r ≤ 16`, the four four-limb ports, the public limbs
and their binding. -/
structure Pi2Facts7 (D : RecDeployment) (C : Pi2Circuits D) (r : ℕ) where
  pubOf : RecSetupRoots → List E → ℕ → List E
  core : RecSetupRoots → CoreSpec E
  terms : RecSetupRoots → List (ℕ × LinF E)
  pairOf : RecSetupRoots → ℕ → RecPiop.Block × ℕ
  portOf : RecSetupRoots → ℕ → ℕ
  spec : ∀ roots, SpecOf (core roots) (C.G roots) UniComplete.Domain.basisE (pairOf roots) (portOf roots)
    (pubOf roots)
  pub7 : ∀ roots, PubSide7 (core roots) (C.G roots) (pubOf roots) (terms roots) (portOf roots)
  scale_ne : ∀ roots, (core roots).scale ≠ 0
  valid : ∀ roots, (C.G roots).Valid
  logN : ∀ roots, (C.G roots).logN = 24
  logW : ∀ roots, (C.G roots).logW = r
  logW_le : r ≤ 4
  four : ∀ roots, ∑ j ∈ range (C.G roots).nP, C.d roots j = 4
  pub_len : ∀ roots scalars, ∀ j < (C.G roots).nP, (pubOf roots scalars j).length = ((C.G roots).limbs j).length
  pub_canon : ∀ roots scalars, ∀ j < (C.G roots).nP, ∀ u : List E, u.length = ((C.G roots).limbs j).length →
    (∀ x ∈ u, x ∈ subK) →
    (∀ γ, RecPiop.fpList ((C.G roots).limbs j) γ u = (C.G roots).pubFp γ (pubOf roots scalars) j) →
      u = pubOf roots scalars j

/-- **The verifier's acceptance with true claims, concretely** (the layer's input `Acc7`): the run's inputs are the
transcript's (`α, γ`; `t`; the `2^r` fold values, `κ'`, `σ'`; `ρ`), the one product `all` of `run7` is nonzero and the
PCS claims hold of the candidates (`hold`, the analogue of `Pi2ClaimsHold`). -/
def Pi2Acc7 {r : ℕ} {C : Pi2Circuits D} (Fa : Pi2Facts7 D C r)
    (hold : RecSetupRoots → Inputs E → Stk → Stk → Prop) : Acc7 :=
  fun roots s cW cQ _ _ c₀ c₁ vals c₂ ↦ ∃ inp : Inputs E, inp.scalars = s.2 ∧ c₀ = [inp.α, inp.γ] ∧ c₁ = [inp.t] ∧
    vals = inp.a ++ [inp.ξ, inp.s] ∧ c₂ = [inp.ρ] ∧ inp.a.length = 2 ^ r ∧
    ((Fa.core roots).run7 (Fa.terms roots) inp).all ≠ 0 ∧ hold roots inp cW cQ

/-- **The tables' layer for π2v7**: what the candidates stand for (`RecPiop.Model7`: `W`'s polynomial with the witness
on `V_m`, `Q`'s `H`, `A`, `G`, the setup's `σ`, `κ`), and the claims, true on the candidates, as the model's values
(`RecCompose.Pi2Tables.claims`'s analogue): `Q`'s claim's value is the slots' combination at `(z_0, z_1)` with `q`'s digits'
values `q_0(t), q_1(t)`, the setup's `κ' + ρ σ' = κ(t) + ρ σ(t)`, `W`'s fold the true one. -/
structure Pi2Tables7 (D : RecDeployment) (C : Pi2Circuits D) {r : ℕ} (Fa : Pi2Facts7 D C r)
    (hold : RecSetupRoots → Inputs E → Stk → Stk → Prop) where
  model : ∀ roots, RecPiop.Model7 (C.G roots) pi2Omega Stk
  witness_eval : ∀ roots (c : Stk), ∀ i < (C.G roots).N,
    ((model roots).wP c).eval (pi2Omega i) = ofK (witnessOfStk D roots c i)
  claims : ∀ roots (cW cQ : Stk) (inp : Inputs E), ((Fa.core roots).run7 (Fa.terms roots) inp).all ≠ 0 →
    hold roots inp cW cQ →
      ∃ q0t q1t : E,
        ((model roots).qP cQ).eval inp.t = q0t + QuotientSecurity.sq^[(C.G roots).logN] inp.t * q1t ∧
        ((Fa.core roots).run7 (Fa.terms roots) inp).value = (Fa.core roots).scale *
          (inp.t * ((Fa.core roots).run7 (Fa.terms roots) inp).wm⁻¹) *
          ((1 + ((Fa.core roots).run7 (Fa.terms roots) inp).z0) * (1 + ((Fa.core roots).run7 (Fa.terms roots) inp).z1) *
              ((model roots).hP cQ).eval inp.t +
            ((Fa.core roots).run7 (Fa.terms roots) inp).z0 * (1 + ((Fa.core roots).run7 (Fa.terms roots) inp).z1) *
              q0t +
            (1 + ((Fa.core roots).run7 (Fa.terms roots) inp).z0) * ((Fa.core roots).run7 (Fa.terms roots) inp).z1 *
              q1t +
            ((Fa.core roots).run7 (Fa.terms roots) inp).z0 * ((Fa.core roots).run7 (Fa.terms roots) inp).z1 *
              ((model roots).gP cQ).eval inp.t) ∧
        inp.ξ + inp.ρ * inp.s = (model roots).setup.κP.eval inp.t + inp.ρ * (model roots).setup.σP.eval inp.t ∧
        ((Fa.core roots).run inp).fold =
          RecPiop.foldAt (C.G roots).logW ((model roots).fold cW inp.t) inp.ρ

/-- **The copy argument's binding** (π2v7, the hazard bookkeeping `Σ_j d_j = 4`): a port's limbs that are not the public ones agree on at most `d_j` of the `γ`s
(`0` for three limbs, `1` for four), the witness's limbs in `K`: the fingerprints are affine in `γ`, and they agree at every
`γ` only at the public limbs (`Pi2Facts.pub_canon`). -/
theorem hbindM_of {r : ℕ} (C : Pi2Circuits D) (Fa : Pi2Facts7 D C r)
    (model : ∀ roots, RecPiop.Model7 (C.G roots) pi2Omega Stk)
    (hwit : ∀ roots (c : Stk), ∀ i < (C.G roots).N,
      ((model roots).wP c).eval (pi2Omega i) = ofK (witnessOfStk D roots c i))
    (roots : RecSetupRoots)
    (s : Pi2St) (c : Stk) :
    ∀ j < (C.G roots).nP,
      (C.G roots).limbVals (fun i ↦ ((model roots).wP c).eval (pi2Omega i)) j ≠ Fa.pubOf roots s.2 j →
      (univ.filter fun γ : E ↦ (C.G roots).push (fun i ↦ ((model roots).wP c).eval (pi2Omega i)) γ
        ((C.G roots).port j) = (C.G roots).pubFp γ (Fa.pubOf roots s.2) j).card ≤ C.d roots j := by
  intro j hj hne
  have hV := Fa.valid roots
  have hl := limbs_toPiop (C.compile_okAt roots.pi1) hj
  have hwK : ∀ x ∈ (C.G roots).limbVals (fun i ↦ ((model roots).wP c).eval (pi2Omega i)) j, x ∈ subK := by
    intro x hx
    unfold RecPiop.Circuit.limbVals at hx
    obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hx
    have hp := (C.G roots).port_lt hV hj
    have hlt : (C.G roots).base ((C.G roots).port j) + l.cell < (C.G roots).N := by
      refine (C.G roots).base_add_lt hV hp.1 ((C.G roots).role_reads_lt hV (i := (C.G roots).port j) ?_)
      unfold RecPiop.Circuit.limbs at hl'
      cases hr : (C.G roots).role ((C.G roots).port j) with
      | port ls =>
        rw [hr] at hl'
        rw [RecPiop.Role.reads]
        exact List.mem_map.mpr ⟨l, hl', rfl⟩
      | forward => rw [hr] at hl'; simp at hl'
      | expr p => rw [hr] at hl'; simp at hl'
    simp only
    rw [hwit roots c _ hlt]
    exact RingHom.mem_fieldRange.mpr ⟨_, rfl⟩
  have hpl := Fa.pub_len roots s.2 j hj
  have hul : ((C.G roots).limbVals (fun i ↦ ((model roots).wP c).eval (pi2Omega i)) j).length =
      ((C.G roots).limbs j).length := by rw [RecPiop.Circuit.limbVals, List.length_map]
  have hcan := Fa.pub_canon roots s.2 j hj _ hul hwK
  have hpush := fun γ ↦ RecPiop.Circuit.push_port hV hj (fun i ↦ ((model roots).wP c).eval (pi2Omega i)) γ
  unfold Pi2Circuits.d
  rcases source_limbs ((C.compiled roots.pi1).circuit.ports.getD j default).source with h3 | h4
  · have e3 : List.range 3 = [0, 1, 2] := rfl
    rw [h3, e3] at hl
    have hl' : (C.G roots).limbs j = RecPiop.elemLimbs 0 1 2 Primitives.F192.Y := hl
    rw [ite_eq_right (by omega)]
    -- no `γ` in a three-limb fingerprint: one agreement is every agreement
    refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun γ _ hγ ↦
      hne (hcan fun γ' ↦ ?_)))
    rw [hpush] at hγ
    unfold RecPiop.Circuit.pubFp at hγ ⊢
    rw [hl'] at hγ ⊢ hul hpl
    obtain ⟨a, b, d, ha⟩ := RecPiop.list_three (hul.trans rfl)
    obtain ⟨a', b', d', hb⟩ := RecPiop.list_three (hpl.trans rfl)
    rw [ha, hb, RecPiop.fpList_elem, RecPiop.fpList_elem] at hγ ⊢
    exact hγ
  · have e4 : List.range 4 = [0, 1, 2, 3] := rfl
    rw [h4, e4] at hl
    have hl' : (C.G roots).limbs j = RecPiop.rootLimbs 0 1 2 3 Primitives.F192.Y := hl
    rw [ite_eq_left h4]
    -- an affine function of `γ`, not zero (else every `γ` agrees): at most one root
    by_cases hall : ∀ γ, RecPiop.fpList ((C.G roots).limbs j) γ
        ((C.G roots).limbVals (fun i ↦ ((model roots).wP c).eval (pi2Omega i)) j) =
        (C.G roots).pubFp γ (Fa.pubOf roots s.2) j
    · exact absurd (hcan hall) hne
    · rw [not_forall] at hall
      obtain ⟨γ₀, hγ₀⟩ := hall
      unfold RecPiop.Circuit.pubFp at hγ₀
      rw [hl'] at hγ₀ hul hpl
      obtain ⟨a, b, d, e, ha⟩ := RecPiop.list_four (hul.trans rfl)
      obtain ⟨a', b', d', e', hb⟩ := RecPiop.list_four (hpl.trans rfl)
      rw [ha, hb, RecPiop.fpList_root, RecPiop.fpList_root] at hγ₀
      set e₀ := (a + Primitives.F192.Y * b) - (a' + Primitives.F192.Y * b')
      set e₁ := (d + Primitives.F192.Y * e) - (d' + Primitives.F192.Y * e')
      have hne0 : e₀ + γ₀ * e₁ ≠ 0 := fun h0 ↦ hγ₀ (by linear_combination h0)
      refine (Finset.card_le_card (t := univ.filter fun γ : E ↦ e₀ + γ * e₁ = 0) fun γ hγ ↦ ?_).trans ?_
      · rw [Finset.mem_filter] at hγ ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h := hγ.2
        rw [hpush] at h
        unfold RecPiop.Circuit.pubFp at h
        rw [hl', ha, hb, RecPiop.fpList_root, RecPiop.fpList_root] at h
        linear_combination h
      · by_cases h1 : e₁ = 0
        · have h0 : e₀ ≠ 0 := fun h0 ↦ hne0 (by rw [h0, h1, mul_zero, add_zero])
          rw [Finset.filter_false_of_mem fun γ _ hγ ↦ h0 (by rw [h1, mul_zero, add_zero] at hγ; exact hγ)]
          exact Nat.zero_le _
        · refine (Finset.card_le_card (t := {-e₀ / e₁}) fun γ hγ ↦ ?_).trans (Finset.card_singleton _).le
          rw [Finset.mem_filter] at hγ
          rw [Finset.mem_singleton]
          field_simp
          linear_combination hγ.2



theorem hbind7_of {hold : RecSetupRoots → Inputs E → Stk → Stk → Prop} {r : ℕ} (C : Pi2Circuits D) (Fa : Pi2Facts7 D C r)
    (T : Pi2Tables7 D C Fa hold) (roots : RecSetupRoots) (s : Pi2St) (c : Stk) :
    ∀ j < (C.G roots).nP,
      (C.G roots).limbVals (fun i ↦ ((T.model roots).wP c).eval (pi2Omega i)) j ≠ Fa.pubOf roots s.2 j →
      (univ.filter fun γ : E ↦ (C.G roots).push (fun i ↦ ((T.model roots).wP c).eval (pi2Omega i)) γ
        ((C.G roots).port j) = (C.G roots).pubFp γ (Fa.pubOf roots s.2) j).card ≤ C.d roots j :=
  hbindM_of C Fa T.model T.witness_eval roots s c

/-! ## The protocol -/

variable {hold : RecSetupRoots → Inputs E → Stk → Stk → Prop} {r : ℕ}

/-- **π2v7's PIOP at the setup's circuit** (`RecPiop.piop7`). -/
noncomputable def pi2Piop7 (C : Pi2Circuits D) (Fa : Pi2Facts7 D C r) (T : Pi2Tables7 D C Fa hold)
    (roots : RecSetupRoots) : Compose.Piop (pi2K7 r) Stk :=
  RecPiop.piop7 (T.model roots) (fun s ↦ Fa.pubOf roots s.2) (pi2K7 r)
    (by rw [Fa.logW roots]; rfl) (Fa.valid roots)
    (RecPiop.Points.ofCantor UniComplete.Domain.basisE) (by rw [Fa.logN roots]; norm_num) (C.d roots)
    (fun s c ↦ hbind7_of C Fa T roots s c)

theorem pi2Piop7_err (C : Pi2Circuits D) (Fa : Pi2Facts7 D C r) (T : Pi2Tables7 D C Fa hold)
    (roots : RecSetupRoots) :
    ∀ j < 3, (pi2Fac j : ℝ≥0∞) * (pi2Piop7 C Fa T roots).err j ≤ pi2RoundErr7 := by
  intro j hj
  obtain ⟨h0, h1, h2⟩ := pi2_rounds_le7 (C.G roots) (Fa.logN roots) (by rw [Fa.logW roots]; exact Fa.logW_le)
    (C.d roots) (Fa.four roots) (RecPiop.Circuit.nP_le (Fa.valid roots))
  show (pi2Fac j : ℝ≥0∞) * RecPiop.err7 (C.G roots) (C.d roots) j ≤ pi2RoundErr7
  interval_cases j
  · exact h0
  · exact h1
  · exact h2

/-- **The relation reads the witness on `[0, N)` only** (π2v7's, the holes zero too). -/
theorem satisfies7_congr {G : RecPiop.Circuit E} (hV : G.Valid) {pub : ℕ → List E} {w w' : ℕ → E}
    (hw : ∀ i < G.N, w i = w' i) (h : G.Satisfies7 pub w) : G.Satisfies7 pub w' :=
  ⟨satisfies_congr hV hw h.sat, fun i hi hh ↦ by rw [← hw i hi]; exact h.holes i hi hh⟩

/-- **The protocol's first state is the circuit's relation, with the holes zero**, of the candidate's witness values. -/
theorem pi2Piop7_pre (C : Pi2Circuits D) (Fa : Pi2Facts7 D C r) (T : Pi2Tables7 D C Fa hold)
    (roots : RecSetupRoots) (s : Pi2St) (c : Stk) (m : List E) (h : (pi2Piop7 C Fa T roots).pre s [] (some c, m)) :
    (C.G roots).Satisfies7 (Fa.pubOf roots s.2) (RecCircuit.emb (witnessOfStk D roots c)) := by
  change RecPiop.pre7 (C.G roots) pi2Omega (T.model roots) (fun s ↦ Fa.pubOf roots s.2) s [] (some c, m) at h
  unfold RecPiop.pre7 at h
  rw [ite_eq_left List.length_nil] at h
  obtain ⟨c', hc', hrel⟩ := h
  cases Option.some.inj hc'
  refine satisfies7_congr (Fa.valid roots) (fun i hi ↦ ?_) hrel
  rw [T.witness_eval roots c i hi]
  rfl

/-- **The verifier's arithmetic gives the PIOP's last state** (`RecStatement.checks_claims_iff_post27`, the analogue of
`pi2Piop_post`): the verifier's acceptance with true claims implies `RecPiop.post7`. -/
theorem pi2Piop7_post (C : Pi2Circuits D) (Fa : Pi2Facts7 D C r) (T : Pi2Tables7 D C Fa hold)
    (roots : RecSetupRoots) (s : Pi2St) (cW cQ : Stk) (ow oq c₀ c₁ vals c₂ : List E)
    (hacc : Pi2Acc7 Fa hold roots s cW cQ ow oq c₀ c₁ vals c₂) :
    (pi2Piop7 C Fa T roots).post s [((some cW, ow), c₀), ((some cQ, oq), c₁)] (none, vals) c₂ := by
  obtain ⟨inp, hs, rfl, rfl, rfl, rfl, ha, hall, hcl⟩ := hacc
  have hS := Fa.spec roots
  obtain ⟨ht, hα⟩ := run7_all_facts hS inp hall
  obtain ⟨q0t, q1t, hq, hval, hst, hf⟩ := T.claims roots cW cQ inp hall hcl
  have hpub : (fun s : Pi2St ↦ Fa.pubOf roots s.2) s = Fa.pubOf roots inp.scalars := by simp only [hs]
  have key := (checks_claims_iff_post27 (hS := hS) (Fa.valid roots) (Fa.pub7 roots) inp hα (Fa.scale_ne roots)
    (T.model roots) (fun s : Pi2St ↦ Fa.pubOf roots s.2) s hpub cW cQ (by rw [Fa.logW roots]; exact ha) q0t q1t hq
    ht).mp ⟨hall, hval, hst, hf⟩
  have hpost : RecPiop.post7 (C.G roots) pi2Omega (T.model roots) (fun s ↦ Fa.pubOf roots s.2) s
      [((some cW, ow), [inp.α, inp.γ]), ((some cQ, oq), [inp.t])] (none, inp.a ++ [inp.ξ, inp.s]) [inp.ρ] := by
    unfold RecPiop.post7
    rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left (by simp)]
    exact ⟨cW, cQ, rfl, rfl, key.2⟩
  exact hpost

/-! ## π2's extraction -/

/-- **π2v7's extraction from its layers**: the Fiat–Shamir layer (an input), the tables' layer and the circuit's facts
give, for the experiment, that the contract's acceptance without a candidate of `W`'s committed word satisfying the
compiled circuit's relation **with the holes zero** has probability at most `pi2Bound7 Q`. -/
theorem pi2Extraction7_of_layers (C : Pi2Circuits D) (Fa : Pi2Facts7 D C r) (T : Pi2Tables7 D C Fa hold)
    (X : Pi2Exp) (hfs : Pi2FsLayer7 r X (Pi2Acc7 Fa hold)) (A : X.Adv) (Q : ℕ) (hQ : X.cost A Q) :
    Pr{let z ← X.run A}[X.acc z = true ∧ ¬ ∃ w ∈ X.cands z, (C.G (X.rts z)).Satisfies7
      (Fa.pubOf (X.rts z) (X.stmt z).2) (RecCircuit.emb (witnessOfStk D (X.rts z) w))] ≤ pi2Bound7 Q :=
  hfs (pi2Piop7 C Fa T) pi2RoundErr7 (pi2Piop7_err C Fa T)
    (fun roots s c ↦ (C.G roots).Satisfies7 (Fa.pubOf roots s.2) (RecCircuit.emb (witnessOfStk D roots c)))
    (fun roots s c m hpre ↦ pi2Piop7_pre C Fa T roots s c m hpre)
    (fun roots s cW cQ ow oq c₀ c₁ vals c₂ hacc ↦ pi2Piop7_post C Fa T roots s cW cQ ow oq c₀ c₁ vals c₂ hacc) A Q hQ

/-- The relation with the holes zero implies π2v4's (what `Pi2Layers.extraction` states). -/
theorem pi2Extraction7_sat (C : Pi2Circuits D) (Fa : Pi2Facts7 D C r) (T : Pi2Tables7 D C Fa hold)
    (X : Pi2Exp) (hfs : Pi2FsLayer7 r X (Pi2Acc7 Fa hold)) (A : X.Adv) (Q : ℕ) (hQ : X.cost A Q) :
    Pr{let z ← X.run A}[X.acc z = true ∧ ¬ ∃ w ∈ X.cands z, (C.G (X.rts z)).Satisfies
      (Fa.pubOf (X.rts z) (X.stmt z).2) (RecCircuit.emb (witnessOfStk D (X.rts z) w))] ≤ pi2Bound7 Q :=
  (prEvent_mono _ _ _ fun _ hz ↦ ⟨hz.1, fun ⟨w, hw, hrel⟩ ↦ hz.2 ⟨w, hw, hrel.sat⟩⟩).trans
    (pi2Extraction7_of_layers C Fa T X hfs A Q hQ)

end RecCompose

/-- info: 'RecCompose.pi2Bound7_le_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.pi2Bound7_le_bits

/-- info: 'RecCompose.pi2Extraction7_of_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.pi2Extraction7_of_layers

/-- info: 'RecCompose.pi2Extraction7_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.pi2Extraction7_sat

/-- info: 'RecCompose.hbind7_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.hbind7_of

/-- info: 'RecCompose.pi2_rounds_le7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.pi2_rounds_le7
