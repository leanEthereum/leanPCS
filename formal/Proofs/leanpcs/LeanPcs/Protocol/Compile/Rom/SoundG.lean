/-
  LeanPcs.Protocol.Compile.Rom.SoundG

  The random-oracle theorem of the compiled verifier in its general form: statement-given roots,
  completed leaves and per-input reference offsets.
-/

module

import LeanPcs.Protocol.Compile.Rom.Step
import LeanPcs.Protocol.Compile.Rom.Final
public import LeanPcs.Protocol.Compile.Rom.Bridge

/-!
# The random-oracle theorem, general form

`romSound_logGen_lintegral` is the random-oracle theorem of the compiled verifier. For a verifier program
`P` with a doom certificate `C : CertG P G`:

* **the seedings** are a family `σ : SeedsGen kit X`: the statement may give the roots of commitments
  the proof does not carry (`σ.pre`), the root history is a function of the words extracted for
  them (`σ.rootH`), and each hash input holds earlier answers at its own offsets (`σ.offsOf`);
* **the opened leaves are completed** by `cmp : Completion`, which fits `P` (`Completion.Fits`);
* **the experiment** is `logExperiment A V` (`LeanPcs.Protocol.ToVCVio.Rom.LoggedOracle`): the
  adversary, then the verifier on its output, against the two lazily sampled random oracles, every
  fresh query logged with its answer;
* **the verifier** is any oracle computation `V` whose acceptance, with every query answered by a
  log without failure, gives an accepting seeded run of `P` from the statement's roots and root
  history (`AcceptsGen`). It may query the hash beyond the seeding and the run.

The bound is the stock one, `(QA + QV) · εmax + failBound σ.toHashRefs (QA + QV)`, on the
probability that `V` accepts while an event `bad` of the log holds, if `bad`, on accepted proofs
without failure, gives a doomed boundary prefix of the extracted history (`DoomedGen`) and the
extracted history (`extractedGen`) failing `G`.

## The proof

The stock one. The potential `pot C.D σ P` rises by at most `εmax + failStep σ.toHashRefs |ℓ|` in
expectation at a fresh answer (`step_ineqH`, `step_ineqF`). On a final log without failure the
acceptance gives the run, and `final_ineqGen` gives potential at least one.
-/

open LeanVM.Protocol.Compile

namespace LeanPcs.Protocol.Compile.Rom
open LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol.Rom
  LeanVM.Protocol.Rom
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
    xrunC kit cmp H F (Rom.nodeAt P (σ.rootH z.1 H)) ⟨⟨seed, [], none⟩, z.2, σ.pre z.1⟩
      (σ.rootH z.1 H) = some (true, s, hist)

/-- **The extracted history** of the seeded run of the statement and proof `z` under the answers
`H` and `F`, from the statement's roots and root history, its opened leaves completed by `cmp`;
`[]` if the run stops before a verdict. -/
noncomputable def extractedGen (z : X × Proof) : List Ev :=
  match (σ.seed z.1).run H F with
  | some seed =>
    match xrunC kit cmp H F (Rom.nodeAt P (σ.rootH z.1 H)) ⟨⟨seed, [], none⟩, z.2, σ.pre z.1⟩
      (σ.rootH z.1 H) with
    | some (_, _, hist) => hist
    | none => []
  | none => []

variable {cmp σ P H F}

/-- An accepting seeded run ends with the extracted history. -/
theorem AcceptsGen.xrunC_eq {z : X × Proof} (h : AcceptsGen cmp σ P H F z) :
    ∃ seed s, (σ.seed z.1).run H F = some seed ∧
      xrunC kit cmp H F (Rom.nodeAt P (σ.rootH z.1 H)) ⟨⟨seed, [], none⟩, z.2, σ.pre z.1⟩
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
roots, with the words extracted for them. -/
def RootOkGen {X : Type} (P : VerifierProgram Bool) (σ : SeedsGen kit X) : Prop :=
  ∀ x (H : Bytes → Option (Digest dw)),
    Rooted P (σ.rootH x H) ∧ RootsInv H (σ.pre x) (σ.rootH x H)

/-- **The verdict of the logged experiment** is the verifier's value on the adversary's output
with every query answered by the final log. -/
theorem look_of_mem_support_logExperiment {α : Type} (A : OracleComp (HashCalls dw) α)
    (V : α → OracleComp (HashCalls dw) Bool) {z : (α × Bool) × Log dw}
    (hz : z ∈ support (logExperiment A V)) :
    simulateQ (lookImpl z.2) (V z.1.1) = some z.1.2 := by
  have h := (simulateQ_look_of_mem_support _ [] z hz).2 z.2 (List.prefix_refl _)
  rw [simulateQ_bind] at h
  obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.mp h
  rw [simulateQ_map] at h
  obtain ⟨b, hb, hab⟩ := Option.map_eq_some_iff.mp h
  rw [← hab]
  exact hb

/-- **The step inequality**: the potential rises by at most `εmax + failStep σ k` in expectation
at a fresh answer, at a log of `k` entries. -/
private theorem pot_logStepAt {X : Type} {P : VerifierProgram Bool} {G : List Ev → Prop}
    (C : CertG P G) (σ : SeedsGen kit X) {εmax : ℝ≥0∞}
    (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax) :
    LogStepAt (pot C.D σ P) fun k ↦ εmax + failStep σ.toHashRefs k :=
  ⟨fun ℓ x _ ↦ (step_ineqH C.D ℓ x).trans (add_le_add le_rfl le_add_self),
    fun ℓ s hs ↦ step_ineqF C hε ℓ s ((lookR_eq_none_iff ℓ s).mpr hs)⟩

/-- **The random-oracle theorem, general form.** For `εmax < 1`: the probability that the
verifier `V` accepts while `bad` holds is at most `(QA + QV) · εmax + failBound σ (QA + QV)`. -/
theorem romSound_logGen_lintegral {X : Type} (P : VerifierProgram Bool) {G : List Ev → Prop}
    (C : CertG P G) (σ : SeedsGen kit X) (cmp : Completion)
    (hcmp : cmp.Fits P) (hroot : RootOkGen P σ) (εmax : ℝ≥0∞) (hlt : εmax < 1)
    (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax)
    (A : OracleComp (HashCalls dw) (X × Proof)) (QA : ℕ) (hA : IsTotalQueryBound A QA)
    (V : X × Proof → OracleComp (HashCalls dw) Bool) (QV : ℕ)
    (hV : ∀ z, IsTotalQueryBound (V z) QV)
    (hacc : ∀ z ℓ, ¬ Fail σ.toHashRefs ℓ →
      simulateQ (lookImpl ℓ) (V z) = some true → AcceptsGen cmp σ P (kit.hashAt ℓ) (lookF ℓ) z)
    (bad : X × Proof → Log dw → Prop)
    (hbad : ∀ z ℓ, ¬ Fail σ.toHashRefs ℓ →
      simulateQ (lookImpl ℓ) (V z) = some true → bad z ℓ →
        DoomedGen C cmp σ (kit.hashAt ℓ) (lookF ℓ) z ∧
          ¬ G (extractedGen cmp σ P (kit.hashAt ℓ) (lookF ℓ) z))
    [MeasurableSpace (((X × Proof) × Bool) × Log dw)]
    [DiscreteMeasurableSpace (((X × Proof) × Bool) × Log dw)] :
    ∫⁻ z, Rom.ind (z.1.2 = true ∧ bad z.1.1 z.2) ∂𝒟[logExperiment A V] ≤
      (QA + QV : ℕ) * εmax + failBound σ.toHashRefs (QA + QV) := by
  have hε1 : ∀ h, grindBits h = 0 → C.ε h < 1 := fun h hg ↦ by
    have := hε h
    rw [hg, Nat.zero_min, pow_zero, one_mul] at this
    exact this.trans_lt hlt
  rw [← sum_step]
  have h := lintegral_logExperiment_le_of_stepAt (pot_logStepAt C σ hε) A V QA QV hA hV
    (fun z ↦ Rom.ind (z.1.2 = true ∧ bad z.1.1 z.2)) ?_
  · simpa only [pot_nil, zero_add] using h
  · intro z hz
    by_cases hev : z.1.2 = true ∧ bad z.1.1 z.2
    · rw [ind_of hev]
      obtain ⟨hv, hb⟩ := hev
      by_cases hf : Fail σ.toHashRefs z.2
      · simp only [pot, hf, ↓reduceIte, le_refl]
      · have hs := look_of_mem_support_logExperiment A V hz
        rw [hv] at hs
        obtain ⟨hD, hG⟩ := hbad z.1.1 z.2 hf hs hb
        obtain ⟨seed, s, hseed, hx⟩ := (hacc z.1.1 z.2 hf hs).xrunC_eq
        exact final_ineqGen C hf hcmp hε1 (hroot _ _).1 (hroot _ _).2 hseed hx hG hD
    · rw [ind_of_not hev]
      exact bot_le

end
end LeanPcs.Protocol.Compile.Rom
