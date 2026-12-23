-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md; conventions: see AGENTS.md. π2's Fiat–Shamir layer
-- proved (`pi2FsLayer_real`), as `formal/UniSound/UniSound/FsFinal128.lean`'s `fsLayer128_holds` for π1; the Keccak
-- π1's shape numbers are `formal/UniKeccakSound/UniKeccakSound/Fs/LayerK.lean`'s.
import RecCompose.FsGame83
import RecCompose.FsCouple83
import RecCompose.FsCost83
import UniKeccakSound.Fs.LayerK
import RecCompose.FsBind83
import RecCompose.Layers7

/-!
# π2v8's Fiat–Shamir layer, proved

**Changes from `FsClosed.lean`** (the port of `FsDefs … FsGame` to π2v8, namespace `RecCompose.V8`): the layer is
`Pi2FsLayer8 3 (pi2Exp8 D) acc7` (`Pi2V7.lean`), for every acceptance predicate `acc7` that the verifier's acceptance with
true claims implies (`pi2FsLayer8_real`), and for `Pi2Acc8 Fa (Pi2ClaimsHold8 D)` (`pi2FsLayer8_real_acc`). The text
below is the original's (π2v4).

**`pi2FsLayer_real`**: `Pi2FsLayer D` at the real deployment (`RecDeployment.Real8 D`: π2v4 over π1-rec4, π1's three
claims declared in the frame and hashed in π2's circuit), with no premise (`Q`'s out-of-domain binding is
`FsBind.qOodBinding`: the contract reads `W`'s and `Q`'s out-of-domain points off Keccak-256 over the permutation,
`RecStatement.pcsOpenKO`): `pi2FsLayer_of` (FsGame.lean) with its bridges proved, the coupling `pi2GameLeV`
(FsCouple.lean, from the setup's bridge `pi2SetupBridge`, the verifier's `pi2VerifierBridge` on the walk `pi2Walk`,
`pi2WalkReject`, and the extractor's reading `pi2ExtractBridge`) and the composed verifier's facts (FsCost.lean), π1's
shape the Keccak reference `keccak128` (`UniKeccakSound.uniShapesK_ref`: `C1`, `C2`, the setup at `2^27`, `2^26`,
`2^23` words; `UniKeccakSound.layoutVarsSmallK_ref`); the contract's seven PCS openings charged once and `Q`'s binding
(`FsBind.lean`) in `pi2Bound`'s openings term (`pi2OpenErr = 269 · 2^-137 + 2^-156`, `δc 28 ≤ 2^-160` within the
`2^-156`).

The end theorems take it with π2's tables' layer (`Tables.pi2Tables`) and the circuit's facts: `pi2Layers_of`
(`Layers.lean`) gives `Pi2Layers D pi2Bound`, which `End.lean`'s theorems take.
-/

namespace RecCompose.V83

open RecStatement LeanVM.Parameters LeanVM.Protocol
open scoped ENNReal

/-- **π2v8's Fiat–Shamir layer at the real deployment, for any acceptance predicate the verifier's acceptance with true
claims implies** (`pi2FsLayer_of` with its bridges proved): the layer `Pi2FsLayer8 3 (pi2Exp8 D) acc7` for every `acc7`
that holds of the run's inputs when the one product `all` of `run7` is nonzero and the three claims
(`Pi2ClaimsHold8`) are true. -/
theorem pi2FsLayer8_real (D : RecDeployment) (hD : D.Real8) (hk : ∀ r, kentsOf (D.circuitAt r) = []) (acc7 : Acc7)
    (hacc7 : ∀ roots (s : Pi2St) (cW cQ : Stk) (ow oq : List E) (inp : Inputs E), inp.scalars = s.2 →
      inp.a.length = 2 ^ 3 → ((Spec8.of (D.circuitAt roots.pi1)).spec7.spec.core.run8
        (Spec8.of (D.circuitAt roots.pi1)).spec7.terms (Spec8.of (D.circuitAt roots.pi1)).kents inp).all ≠ 0 →
      Pi2ClaimsHold8 D roots inp cW cQ →
      acc7 roots s cW cQ ow oq [inp.α, inp.γ] [inp.t] (inp.a ++ [inp.s]) [inp.ρ]) :
    Pi2FsLayer8 3 (pi2Exp8 D) acc7 := by
  have hs : UniKeccakSound.UniShapesK D.pi1 := UniKeccakSound.uniShapesK_ref D.pi1 hD.2.2.1
  have hv : (UniStatement.setupLayout D.pi1.shape).vars < 256 :=
    (UniKeccakSound.layoutVarsSmallK_ref D.pi1 hD.2.2.1).setup
  exact pi2FsLayer_of D acc7 hD hk hs
    (fun P A => pi2GameLeV D hD hk hs hv (pi2VerifierBridge D hD hk pi2Walk pi2WalkReject) P A)
    (duplexVm_p2Ver D) (cost_p2Ver D hD) (isTotalQueryBound_p2IvAdv D) (expU_p2IvAdv D hs)
    (extractorK_ivLog D hD) (hlab_p2 D hs) p2BreaksRel_congr (by rw [nQ_p2]; norm_num) hacc7

/-- **π2v8's Fiat–Shamir layer at the real deployment, in the form `Pi2V7.lean` takes** (`Pi2FsLayer8 3 (pi2Exp8 D)
(Pi2Acc8 Fa hold)`, `hold := Pi2ClaimsHold8 D`): for the circuit's facts `Fa` whose verifier constants (`core`, `terms`)
are those of the real circuit `cc` without its formulas' constants (`Spec7.of cc.stripConst`), and `kents = kz8` (the effective `κ`: the formulas' constants). -/
theorem pi2FsLayer8_real_acc (D : RecDeployment) (hD : D.Real8) (hk : ∀ r, (Spec8.of (D.circuitAt r)).kents = kz8)
    {C : Pi2Circuits D} (Fa : Pi2Facts8 D C 3)
    (hcore : ∀ roots, Fa.core roots = (Spec7.of cc.stripConst).spec.core)
    (hterms : ∀ roots, Fa.terms roots = (Spec7.of cc.stripConst).terms)
    (hkents : ∀ roots, Fa.kents roots = kz8) :
    Pi2FsLayer8 3 (pi2Exp8 D) (Pi2Acc8 Fa (Pi2ClaimsHold8 D)) := by
  have hk' : ∀ r, kentsOf (D.circuitAt r) = [] := fun r => kentsOf_nil_of_eff (circuitAt_real D hD r) (hk r)
  refine pi2FsLayer8_real D hD hk' _ fun roots s cW cQ ow oq inp hs ha hall hcl => ?_
  refine ⟨inp, hs, rfl, rfl, rfl, rfl, ha, ?_, hcl⟩
  have hsp : Spec8.of (D.circuitAt roots.pi1) = sp8 := spec8_eq (circuitAt_real D hD roots.pi1) (hk' _)
  rw [hsp] at hall
  rw [hcore roots, hterms roots, hkents roots]
  unfold sp8 at hall
  dsimp only at hall
  exact hall

end RecCompose.V83

/-- info: 'RecCompose.V83.pi2FsLayer8_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.V83.pi2FsLayer8_real

/-- info: 'RecCompose.V83.pi2FsLayer8_real_acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.V83.pi2FsLayer8_real_acc
