/-
  LeanPcs.Protocol.Compile.Rom.SoundG

  The random-oracle theorem of the compiled verifier in its general form: statement-given roots,
  completed leaves, per-input reference offsets, and a hash programmed on a sub-domain.
-/

module

import LeanPcs.Protocol.Compile.Rom.Step
import LeanPcs.Protocol.Compile.Rom.Final
import LeanPcs.Protocol.Compile.Rom.Eager
public import LeanPcs.Protocol.Compile.Rom.Bridge
public import LeanPcs.Protocol.Compile.Rom.Programmed

/-!
# The random-oracle theorem, general form

`romSound_logGen_lintegral` is the random-oracle theorem of the compiled verifier. For a verifier program
`P` with a doom certificate `C : CertG P G`:

* **the seedings** are a family `σ : SeedsGen kit X`: the statement may give the roots of commitments
  the proof does not carry (`σ.pre`), the root history is a function of the words extracted for
  them (`σ.rootH`), each hash input holds earlier answers at its own offsets (`σ.offsOf`), and the
  hash is programmed on the inputs `σ.prog`;
* **the opened leaves are completed** by `cmp : Completion`, which fits `P` (`Completion.Fits`);
* **the experiment** is `logExperimentProg σ.prog O A V` (`LeanPcs.Protocol.Compile.Rom.Programmed`), at any fixed
  `O`: a fresh hash query at a programmed input is answered by `O` and logged, and every other
  fresh query draws its answer;
* **the verifier** is any oracle computation `V` whose acceptance, with every query answered by a
  log without failure whose programmed entries hold `O`'s answers (`ProgLog`), gives an accepting
  seeded run of `P` from the statement's roots and root history (`AcceptsGen`). It may query the
  hash beyond the seeding and the run, as leanPCS's verifier does for its out-of-domain points.

The bound is the stock one, `(QA + QV) · εmax + failBound σ.toHashRefs (QA + QV)`, on the probability that
`V` accepts while an event `bad` of the log holds, plus `εmax` times the expected number of
programmed entries of the final log (`progCount`), if `bad`, on accepted proofs without failure,
gives a doomed boundary prefix of the extracted history (`DoomedGen`) and the extracted history
(`extractedGen`) failing `G`. With `O` uniform on the programmed inputs the experiment is
`logExperiment` (`LeanPcs.Protocol.Compile.Rom.Eager`), so a bound at every `O` is a bound on the
lazy experiment.

## The proof

The stock one. The potential `pot C.D σ P` rises by at most `εmax + failStep σ.toHashRefs |ℓ|` in expectation
at a fresh drawn answer (`step_ineqH`, `step_ineqF`), and not at all at a programmed one
(`pot_append_inl_prog`): a programmed entry does not fail, whatever its answer, and changes no
record. On a final log without failure the acceptance gives the run, and `final_ineqGen` gives
potential at least one. Nothing in it reads a programmed answer: the failure condition, the
injectivity of the answers and the extraction read the entries that are not programmed, and the
programmed inputs only as holders of earlier answers.
-/


open Spec.Verifier.Compile

namespace LeanPcs.Protocol.Compile.Rom

open _root_.Spec.Field Spec.Keccak Spec.LeanIsa LeanPcs.Protocol.KeccakHash LeanPcs.Protocol.Rom
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

@[expose] public section

variable {dw : ℕ} {kit : HashKit dw}

/- The enumerations of the digests and of `KeccakState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

section Defs

variable {X : Type} (cmp : Completion) (σ : SeedsGen kit X) (P : VerifierProgram Bool)
  (H : Bytes → Option (Digest dw)) (F : KeccakState → Option KeccakState)

/-- **The seeded run of the statement and proof `z` accepts** under the answers `H` and `F`: the
statement's seeding computes a seed, and the run of `P` from its root node, on the statement's
roots and from its root history, its opened leaves completed by `cmp`, returns `true`. -/
def AcceptsGen (z : X × Proof) : Prop :=
  ∃ seed s hist, (σ.seed z.1).run H F = some seed ∧
    xrunC kit cmp H F (nodeAt P (σ.rootH z.1 H)) ⟨⟨seed, [], none⟩, z.2, σ.pre z.1⟩
      (σ.rootH z.1 H) = some (true, s, hist)

/-- **The extracted history** of the seeded run of the statement and proof `z` under the answers
`H` and `F`, from the statement's roots and root history, its opened leaves completed by `cmp`;
`[]` if the run stops before a verdict. -/
noncomputable def extractedGen (z : X × Proof) : List Ev :=
  match (σ.seed z.1).run H F with
  | some seed =>
    match xrunC kit cmp H F (nodeAt P (σ.rootH z.1 H)) ⟨⟨seed, [], none⟩, z.2, σ.pre z.1⟩
      (σ.rootH z.1 H) with
    | some (_, _, hist) => hist
    | none => []
  | none => []

variable {cmp σ P H F}

/-- An accepting seeded run ends with the extracted history. -/
theorem AcceptsGen.xrunC_eq {z : X × Proof} (h : AcceptsGen cmp σ P H F z) :
    ∃ seed s, (σ.seed z.1).run H F = some seed ∧
      xrunC kit cmp H F (nodeAt P (σ.rootH z.1 H)) ⟨⟨seed, [], none⟩, z.2, σ.pre z.1⟩
        (σ.rootH z.1 H) = some (true, s, extractedGen cmp σ P H F z) := by
  obtain ⟨seed, s, hist, hseed, hx⟩ := h
  refine ⟨seed, s, hseed, ?_⟩
  simp only [extractedGen, hseed, hx]

end Defs

/-- Some boundary prefix, past the statement's root history, of the extracted history of the
seeded run on the statement and proof `z`, under the answers `H` and `F`, is doomed. -/
def DoomedGen {X : Type} {P : VerifierProgram Bool} {G : List Ev → Prop} (C : CertG P G)
    (cmp : Completion) (σ : SeedsGen kit X) (H : Bytes → Option (Digest dw))
    (F : KeccakState → Option KeccakState) (z : X × Proof) : Prop :=
  ∃ h₀, h₀ <+: extractedGen cmp σ P H F z ∧ (σ.rootH z.1 H).length ≤ h₀.length ∧ Boundary h₀ ∧
    C.D h₀

/-- **The root histories of a family are roots of the program**: under every answers, the root
history of every statement is a root of the program, and its commitments are the statement's
roots, with the words extracted for them, each one's rows fitting its leaves. -/
def RootOkGen {X : Type} (P : VerifierProgram Bool) (σ : SeedsGen kit X) : Prop :=
  ∀ x (H : Bytes → Option (Digest dw)),
    Rooted P (σ.rootH x H) ∧ RootsInv H (σ.pre x) (σ.rootH x H)

/-- **The verdict of the programmed experiment** is the verifier's value on the adversary's
output with every query answered by the final log. -/
theorem look_of_mem_support_logExperimentProg {α : Type} (S : Bytes → Prop) [DecidablePred S]
    (O : Bytes → Digest dw) (A : OracleComp (HashCalls dw) α)
    (V : α → OracleComp (HashCalls dw) Bool) {z : (α × Bool) × Log dw}
    (hz : z ∈ support (logExperimentProg S O A V)) :
    simulateQ (lookImpl z.2) (V z.1.1) = some z.1.2 := by
  have h := (simulateQ_look_of_mem_support _ [] z
    (support_logExperimentProg_subset S O A V hz)).2 z.2 (List.prefix_refl _)
  rw [simulateQ_bind] at h
  obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.mp h
  rw [simulateQ_map] at h
  obtain ⟨b, hb, hab⟩ := Option.map_eq_some_iff.mp h
  rw [← hab]
  exact hb

/-- The programmed entries of a log: the number of its hash entries at the inputs of `S`. -/
def progCount (S : Bytes → Prop) [DecidablePred S] (ℓ : Log dw) : ℕ :=
  ((leftOf ℓ).filter fun e ↦ decide (S e.1)).length

@[simp] theorem progCount_nil (S : Bytes → Prop) [DecidablePred S] :
    progCount S ([] : Log dw) = 0 := rfl

theorem progCount_append_inl (S : Bytes → Prop) [DecidablePred S] (ℓ : Log dw) (x : Bytes)
    (u : Digest dw) :
    progCount S (ℓ ++ [.inl (x, u)]) = progCount S ℓ + if S x then 1 else 0 := by
  unfold progCount
  rw [leftOf_append, leftOf_inl, List.filter_append, List.length_append]
  by_cases hx : S x <;> simp [hx]

theorem progCount_append_inr (S : Bytes → Prop) [DecidablePred S] (ℓ : Log dw)
    (p : KeccakState × KeccakState) : progCount S (ℓ ++ [.inr p]) = progCount S ℓ := by
  unfold progCount
  rw [leftOf_append, leftOf_inr, List.append_nil]

/-- **The step inequality with the programmed entries counted**: the potential plus `εmax` per
programmed entry rises by at most `εmax + failStep σ k` in expectation at a fresh drawn answer, and
by exactly `εmax` at a programmed one. -/
private theorem potProg_logProgStepAt {X : Type} {P : VerifierProgram Bool} {G : List Ev → Prop}
    (C : CertG P G) (σ : SeedsGen kit X) [DecidablePred σ.prog] (O : Bytes → Digest dw)
    {εmax : ℝ≥0∞} (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax) :
    LogProgStepAt σ.prog O (fun ℓ ↦ pot C.D σ P ℓ + εmax * progCount σ.prog ℓ)
      fun k ↦ εmax + failStep σ.toHashRefs k := by
  refine ⟨fun ℓ x hx _ ↦ ?_, fun ℓ x hx _ ↦ ?_, fun ℓ s hs ↦ ?_⟩
  · simp only [progCount_append_inl, hx, ↓reduceIte, Nat.add_zero]
    rw [avg_add_const, add_right_comm]
    exact add_le_add ((step_ineqH C.D ℓ x).trans (add_le_add le_rfl le_add_self)) le_rfl
  · simp only [progCount_append_inl, hx, ↓reduceIte, pot_append_inl_prog C.D ℓ hx (O x),
      Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← add_assoc]
    exact le_self_add
  · simp only [progCount_append_inr]
    rw [avg_add_const, add_right_comm]
    exact add_le_add (step_ineqF C hε ℓ s ((lookR_eq_none_iff ℓ s).mpr hs)) le_rfl

/-- **The random-oracle theorem, general form, with the programmed entries counted.** For
`εmax < 1`: the probability that the verifier `V` accepts while `bad` holds, plus `εmax` times the
expected number of programmed entries of the final log, is at most
`(QA + QV) · εmax + failBound σ (QA + QV)`. A programmed answer is not drawn, so its query's share
`εmax` of the bound is not spent by the engine: it is left to a cost of that query counted
elsewhere. -/
theorem romSound_logGen_lintegral {X : Type} (P : VerifierProgram Bool) {G : List Ev → Prop}
    (C : CertG P G) (σ : SeedsGen kit X) [DecidablePred σ.prog] (cmp : Completion)
    (hcmp : cmp.Fits P) (hroot : RootOkGen P σ) (hfit : RowsFit P) (εmax : ℝ≥0∞) (hlt : εmax < 1)
    (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax)
    (O : Bytes → Digest dw)
    (A : OracleComp (HashCalls dw) (X × Proof)) (QA : ℕ) (hA : IsTotalQueryBound A QA)
    (V : X × Proof → OracleComp (HashCalls dw) Bool) (QV : ℕ)
    (hV : ∀ z, IsTotalQueryBound (V z) QV)
    (hacc : ∀ z ℓ, ¬ Fail σ.toHashRefs ℓ → ProgLog σ.prog O ℓ →
      simulateQ (lookImpl ℓ) (V z) = some true → AcceptsGen cmp σ P (kit.hashAt ℓ) (lookF ℓ) z)
    (bad : X × Proof → Log dw → Prop)
    (hbad : ∀ z ℓ, ¬ Fail σ.toHashRefs ℓ → ProgLog σ.prog O ℓ →
      simulateQ (lookImpl ℓ) (V z) = some true → bad z ℓ →
        DoomedGen C cmp σ (kit.hashAt ℓ) (lookF ℓ) z ∧
          ¬ G (extractedGen cmp σ P (kit.hashAt ℓ) (lookF ℓ) z))
    [MeasurableSpace (((X × Proof) × Bool) × Log dw)]
    [DiscreteMeasurableSpace (((X × Proof) × Bool) × Log dw)] :
    ∫⁻ z, (ind (z.1.2 = true ∧ bad z.1.1 z.2) + εmax * progCount σ.prog z.2)
        ∂𝒟[logExperimentProg σ.prog O A V] ≤
      (QA + QV : ℕ) * εmax + failBound σ.toHashRefs (QA + QV) := by
  have hε1 : ∀ h, grindBits h = 0 → C.ε h < 1 := fun h hg ↦ by
    have := hε h
    rw [hg, Nat.zero_min, pow_zero, one_mul] at this
    exact this.trans_lt hlt
  rw [← sum_step]
  have h := lintegral_logExperimentProg_le_of_stepAt (potProg_logProgStepAt C σ O hε) A V QA QV
    hA hV (fun z ↦ ind (z.1.2 = true ∧ bad z.1.1 z.2) + εmax * progCount σ.prog z.2) ?_
  · simpa only [pot_nil, progCount_nil, Nat.cast_zero, mul_zero, add_zero, zero_add] using h
  · intro z hz
    refine add_le_add ?_ le_rfl
    by_cases hev : z.1.2 = true ∧ bad z.1.1 z.2
    · rw [ind_of hev]
      obtain ⟨hv, hb⟩ := hev
      by_cases hf : Fail σ.toHashRefs z.2
      · simp only [pot, hf, ↓reduceIte, le_refl]
      · have hp := progLog_of_mem_support_logExperimentProg σ.prog O A V hz
        have hs := look_of_mem_support_logExperimentProg σ.prog O A V hz
        rw [hv] at hs
        obtain ⟨hD, hG⟩ := hbad z.1.1 z.2 hf hp hs hb
        obtain ⟨seed, s, hseed, hx⟩ := (hacc z.1.1 z.2 hf hp hs).xrunC_eq
        exact final_ineqGen C hf hcmp hfit hε1 (hroot _ _).1 (hroot _ _).2 hseed hx hG hD
    · rw [ind_of_not hev]
      exact bot_le

end
end LeanPcs.Protocol.Compile.Rom
