-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Run.Main.Run
public import Mldsa.Fips.SigEncode
public import Plain.Soundness.Holds
public import Security.Mldsa

/-!
# ML-DSA-87's v5p circuit is sound: an accepted frame's extracted cells spell a valid signature

The end statements of the ML-DSA-87 benchmark, for the circuit built for OpenSSL 3.6.2's key (`Spec.Mldsa.Circuit.key`,
`deployed ()`), its padded wiring `σ = paddedSigma (deployed ()).1`, the `μ` and the signature read off numbered cells
by `Spec.Mldsa.Circuit.muOf` and `sigOf` (`Security.Mldsa.SpellsSignature`):

- **`relation_of_sat`**: cells satisfying v5p's relation on `σ` at five words (`Spec.Plain.Satisfies`) spell a `64`-byte
  `μ` and a signature that FIPS 204's Verify_internal on `μ` accepts for the circuit's key (`verifyMu (fipsKey key)`),
  the words being `wordsOf 5 (h40("mldsa87-msg", μ))`: `Mldsa.Wire.deployed_sound`, then `Mldsa.Run.spec_run` from the
  empty builder, then `Mldsa.Run.Parts.verifyMu`;
- **`knowledgeSoundness`**: v5p's knowledge soundness for `σ` (`Plain.Soundness.knowledgeSoundness_of_checks`) with
  its relation read as ML-DSA-87 validity: an adversary of at most `Q` calls of `π`, `π⁻¹` makes an accepted frame
  from which `plainExtractor` does not extract such cells (`Security.Mldsa.BreaksSoundness`) with probability at most
  `Plain.Model.ksBound Q`;
- **`knowledgeSoundness_pk`**: the same for the key FIPS 204 expands from OpenSSL's public key bytes
  (`expandKey (pkDecode (opensslPk ()))`, which `pkKeyCheck` evaluates to be the circuit's);
- **`knowledgeSoundness_bytes`**: the same on bytes (`Security.Mldsa.BreaksSoundnessBytes`): the extracted cells'
  signature, encoded by FIPS 204's sigEncode, is `sigBytes` bytes that ML-DSA.Verify_internal on bytes accepts for
  OpenSSL's public key bytes on every `M′` whose `μ = H(H(pk, 64) ‖ M′, 64)` is the cells' `μ`
  (`spellsSignatureBytes_of`: `Mldsa.Fips.verifyInternal_sigEncode`, `z`'s range from `zCoeffOf`, the key's length
  from `pkKeyCheck`).

The frame carries only `h40("mldsa87-msg", μ)`: that the `μ` the cells spell is a consumer's rests on SHAKE256-320's
collision resistance at the fixed Keccak-f[1600], which no theorem bounds.

Every hypothesis is an evaluated check (`Checks`, `pkKeyCheck`), which `lake exe mldsa-soundness-check` evaluates on
the deployed key.

- **`modelIsDeployed`**: given the evaluated `deployedIndexCheck`, the experiment's honest index commitment with
  Keccak-f[1600] is the deployed constant, and the PIOP contract's function (`Spec.Mldsa.verifyFrame`) is the model's
  verifier at Keccak-f[1600] and that constant (`Security.Mldsa.ModelIsDeployed`), as membership's
  `Membership.Contract.modelIsDeployed`.
-/

@[expose] public section

namespace Mldsa.Soundness

open Spec.Field Spec.Membership Spec.Mldsa.Circuit Mldsa.Link Mldsa.Run
open Security.Membership (Adversary)

/-! ## The deployed run -/

/-- `Gb.finish`'s flag includes the state's `ok`. -/
theorem ok_of_finish {g : Gb} {n : Nat} {pub : List (List Src)} (h : (g.finish n pub).2 = true) : g.ok = true := by
  unfold Gb.finish at h
  generalize g.replay.assertAll g.equal = bf at h
  obtain ⟨b, fine⟩ := bf
  generalize b.finish n pub = cf at h
  obtain ⟨c, fits⟩ := cf
  simp only [Bool.and_eq_true] at h
  exact h.1.1

/-- **The evaluated `deployedOkCheck` makes the deployed run's final state `ok`** (`build`'s flag). -/
theorem ok_of_deployedOkCheck (h : deployedOkCheck () = true) : (Mldsa.Wire.deployedRun ()).2.ok = true := by
  have e : (deployed ()).2 =
      ((Mldsa.Wire.deployedRun ()).2.finish Spec.Mldsa.Circuit.logRows (Mldsa.Wire.deployedRun ()).1).2 := by
    unfold deployed build Mldsa.Wire.deployedRun
    generalize ((Gb.run key).run Gb.new).run = x
    obtain ⟨_, _⟩ := x
    rfl
  unfold deployedOkCheck at h
  rw [e] at h
  exact ok_of_finish h

/-- The deployed run is the run of `run key` from the empty builder. -/
theorem grun_deployed : grun (Gb.run key) Gb.new = Mldsa.Wire.deployedRun () := by
  unfold grun Mldsa.Wire.deployedRun
  rfl

/-- **The deployed run spells a signature's parts**: under every valuation satisfying the deployed run's final state,
the wires of `μ` and of the signature (`deployedSigWires ()`) meet `RunPost` for the circuit's key. -/
theorem deployed_runPost (hok : deployedOkCheck () = true) (hkey : deployedKeyBoundCheck () = true) :
    Forced (Mldsa.Wire.deployedRun ()).2 (RunPost key (Mldsa.Wire.deployedRun ()).1 (deployedSigWires ())) := by
  have h := (spec_run key (tBound_of_check hkey) Gb.new CacheOk.new).2.2
  rw [grun_deployed] at h
  exact h (ok_of_deployedOkCheck hok)

/-! ## The relation -/

/-- Lists of length `5` with the same entries below `5` are equal. -/
theorem list_eq_of_getD {a b : List K} (ha : a.length = 5) (hb : b.length = 5)
    (h : ∀ k < 5, a.getD k 0 = b.getD k 0) : a = b :=
  List.ext_getElem (ha.trans hb.symm) fun k h1 h2 => by
    have e := h k (by omega)
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e

/-- `wordsOf 5` has five words. -/
theorem wordsOf_length (m : Spec.Bytes) : (Spec.wordsOf 5 m).length = 5 := by
  simp [Spec.wordsOf]

/-- **Cells satisfying the circuit spell a valid signature**: for the circuit for OpenSSL's key, given the evaluated
`deployedOkCheck`, `deployedWireCheck` and `deployedKeyBoundCheck`, cells satisfying v5p's relation on its padded wiring
at five words spell a `64`-byte `μ` (`muOf`) and a signature (`sigOf`: `c̃`, `z`, `h` read off their wires) that FIPS
204's Verify_internal on `μ` accepts for the circuit's key, the words being `wordsOf 5 (h40("mldsa87-msg", μ))`. -/
theorem relation_of_sat (hok : deployedOkCheck () = true) (hwire : Mldsa.Wire.deployedWireCheck () = true)
    (hkey : deployedKeyBoundCheck () = true) {words : List K} {cells : ℕ → K} (hlen : words.length = 5)
    (hs : Spec.Plain.Satisfies (paddedSigma (deployed ()).1) words cells) :
    Security.Mldsa.SpellsSignature (fipsKey key) words cells := by
  obtain ⟨hws, hpw⟩ := Mldsa.Wire.deployed_sound hwire hs
  obtain ⟨hmu, ⟨_, _, hp⟩, hpk⟩ := deployed_runPost hok hkey (valOf cells) hws
  exact ⟨hmu, hp.verifyMu, list_eq_of_getD hlen (wordsOf_length _) fun k hk => (hpw k hk).symm.trans (hpk k hk)⟩

/-! ## Knowledge soundness -/

/-- **The evaluated hypotheses** of the end theorems, on the circuit for OpenSSL's key and its padded wiring
(`lake exe mldsa-soundness-check`). -/
structure Checks : Prop where
  /-- The Rust's value-free assertions hold (`build`'s flag, the builder's `ok`). -/
  ok : deployedOkCheck () = true
  /-- The wiring: every cell the valuation reads on its source's cycle. -/
  wire : Mldsa.Wire.deployedWireCheck () = true
  /-- The key: every `t̂[i][s] ≤ q`. -/
  keyBound : deployedKeyBoundCheck () = true
  /-- The padded wiring permutes the cells. -/
  perm : Plain.permCheck (paddedSigma (deployed ()).1) = true
  /-- The padded wiring meets v5p's pole condition. -/
  pole : Plain.poleCheck (paddedSigma (deployed ()).1) = true

/-- **ML-DSA-87's v5p circuit is knowledge-sound for ML-DSA-87 validity**: given the evaluated checks, an adversary of
at most `Q` calls of `π`, `π⁻¹` on every path, whatever the index commitment, makes a frame accepted whose extracted
cells (v5p's `plainExtractor`) do not both satisfy the circuit and spell a `64`-byte `μ` whose
`h40("mldsa87-msg", μ)`'s five words are the statement's words and a signature that FIPS 204's Verify_internal on `μ`
accepts for the circuit's key, with probability at most `Plain.Model.ksBound Q`. -/
theorem knowledgeSoundness (hc : Checks) (adversary : Adversary) (Q : Nat)
    (hQ : ∀ index, (adversary index).QueryCostAtMost Security.Rpm.permutationCallCost Q) :
    Security.Rpm.Pr (Security.Rpm.run (Plain.Model.knowledgeSoundnessExperiment (paddedSigma (deployed ()).1)
      adversary)) (Security.Mldsa.BreaksSoundness (fipsKey key) Plain.Soundness.plainExtractor) ≤
      Plain.Model.ksBound Q := by
  refine (Security.Rpm.Pr_mono _ fun o ⟨hacc, hne⟩ =>
    ⟨hacc, fun ⟨claim, hcl, hsat⟩ => hne ⟨claim, hcl, hsat, ?_⟩⟩).trans
    (Plain.Soundness.knowledgeSoundness_of_checks _ hc.perm hc.pole adversary Q hQ)
  exact relation_of_sat hc.ok hc.wire hc.keyBound (wordsOf_length _) hsat

/-- **The same for OpenSSL's public key**: given also the evaluated `pkKeyCheck`, FIPS 204 expands OpenSSL's public
key bytes (`pkDecode`, ExpandA, `NTT(t1·2^d)`) to a key `K`, and the frames' extracted cells spell signatures valid for
`K` (as in `knowledgeSoundness`) but with probability at most `Plain.Model.ksBound Q`. -/
theorem knowledgeSoundness_pk (hc : Checks) (hpk : pkKeyCheck () = true) :
    ∃ fkey, Spec.Mldsa.Fips204.expandKey (Spec.Mldsa.Fips204.pkDecode (opensslPk ())) = some fkey ∧
      ∀ (adversary : Adversary) (Q : Nat),
        (∀ index, (adversary index).QueryCostAtMost Security.Rpm.permutationCallCost Q) →
        Security.Rpm.Pr (Security.Rpm.run (Plain.Model.knowledgeSoundnessExperiment (paddedSigma (deployed ()).1)
          adversary)) (Security.Mldsa.BreaksSoundness fkey Plain.Soundness.plainExtractor) ≤
          Plain.Model.ksBound Q :=
  ⟨fipsKey key, expandKey_of_check hpk, knowledgeSoundness hc⟩

/-! ## On bytes -/

/-- `zCoeffOf`'s values lie in `[−ZMAX, ZMAX]`. -/
theorem zCoeffOf_range (val : Src → K) (e : ExpInt) : -(zMax : Int) ≤ zCoeffOf val e ∧ zCoeffOf val e ≤ zMax := by
  unfold zCoeffOf
  split
  · next i hi =>
    have := List.mem_range.1 (List.mem_of_find?_eq_some hi)
    omega
  · omega

/-- **The signature numbered cells spell has `z` in sigEncode's range** `[−γ1 + 1, γ1]` (`zCoeffOf`'s, within
`ZMAX = γ1 − β − 1`). -/
theorem sigOf_z_range (cells : ℕ → K) (i : Fin 7) (n : Fin 256) :
    1 - (Spec.Mldsa.Fips204.gamma1 : Int) ≤ (sigOf cells).z[i][n] ∧
      (sigOf cells).z[i][n] ≤ Spec.Mldsa.Fips204.gamma1 := by
  have hz : (zMax : Int) = 524167 := by decide
  have hg : (Spec.Mldsa.Fips204.gamma1 : Int) = 524288 := by decide
  have h : ∀ v : Int, -(zMax : Int) ≤ v ∧ v ≤ zMax →
      1 - (Spec.Mldsa.Fips204.gamma1 : Int) ≤ v ∧ v ≤ Spec.Mldsa.Fips204.gamma1 := fun v hv ↦ by omega
  simp only [sigOf, SigWires.signature, Fin.getElem_fin, Vector.getElem_ofFn]
  exact h _ (zCoeffOf_range _ _)

/-- **A valid signature on `μ` is a valid signature on bytes**: given the evaluated `pkKeyCheck`, cells spelling a
signature valid for the circuit's key (`SpellsSignature`) spell its encoding by FIPS 204's sigEncode, `sigBytes` bytes
that ML-DSA.Verify_internal accepts for OpenSSL's public key bytes on every `M′` of the spelled `μ`
(`SpellsSignatureBytes`). -/
theorem spellsSignatureBytes_of (hpk : pkKeyCheck () = true) {words : List K} {cells : ℕ → K}
    (h : Security.Mldsa.SpellsSignature (fipsKey key) words cells) :
    Security.Mldsa.SpellsSignatureBytes (opensslPk ()) words cells := by
  obtain ⟨hmu, hv, hw⟩ := h
  refine ⟨hmu, Mldsa.Fips.length_sigEncode (Mldsa.Fips.ctilde_hint_of_verifyMu hv).1, fun M hM ↦ ?_, hw⟩
  rw [← hM] at hv
  exact Mldsa.Fips.verifyInternal_sigEncode (pkLength_of_check hpk) (expandKey_of_check hpk) (sigOf_z_range cells) hv

/-- **ML-DSA-87's v5p circuit is knowledge-sound for ML-DSA-87 signatures on bytes**: given the evaluated checks and
`pkKeyCheck`, an adversary of at most `Q` calls of `π`, `π⁻¹` on every path, whatever the index commitment, makes a
frame accepted whose extracted cells (v5p's `plainExtractor`) do not both satisfy the circuit and spell a `64`-byte
`μ` whose `h40("mldsa87-msg", μ)`'s five words are the statement's words and a signature whose encoding by FIPS 204's
sigEncode is `sigBytes` bytes that ML-DSA.Verify_internal on bytes accepts for OpenSSL's public key `pk` on every `M′`
with `H(H(pk, 64) ‖ M′, 64) = μ`, with probability at most `Plain.Model.ksBound Q`. -/
theorem knowledgeSoundness_bytes (hc : Checks) (hpk : pkKeyCheck () = true) (adversary : Adversary) (Q : Nat)
    (hQ : ∀ index, (adversary index).QueryCostAtMost Security.Rpm.permutationCallCost Q) :
    Security.Rpm.Pr (Security.Rpm.run (Plain.Model.knowledgeSoundnessExperiment (paddedSigma (deployed ()).1)
      adversary)) (Security.Mldsa.BreaksSoundnessBytes (opensslPk ()) Plain.Soundness.plainExtractor) ≤
      Plain.Model.ksBound Q :=
  (Security.Rpm.Pr_mono _ fun _ ⟨hacc, hne⟩ =>
    ⟨hacc, fun ⟨claim, hcl, hsat, hsp⟩ => hne ⟨claim, hcl, hsat, spellsSignatureBytes_of hpk hsp⟩⟩).trans
    (knowledgeSoundness hc adversary Q hQ)

/-! ## The model is the deployment -/

/-- **`Security.Mldsa.ModelIsDeployed`**, given the evaluated `deployedIndexCheck` (`lake exe mldsa-soundness-check`):
the deployed index commitment is the game's setup's with Keccak-f[1600] (`deployedIndexCheck_iff`), and the PIOP
contract's function is, by definition, v5p's verifier over a permutation at Keccak-f[1600] and that commitment. -/
theorem modelIsDeployed (h : Security.Mldsa.deployedIndexCheck () = true) : Security.Mldsa.ModelIsDeployed :=
  ⟨Security.Mldsa.deployedIndexCheck_iff.1 h, fun _ ↦ rfl⟩

end Mldsa.Soundness

end
