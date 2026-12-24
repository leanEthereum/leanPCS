-- New here: the verifier at `g` on the honest proof.
module

public import Pi1.Complete.Glue.Prover

/-!
# The verifier at `g` on the honest proof

On the honest stages, given the pieces, the verifier at `g` (`Spec.Pi1.verifyWith`) on the honest stream reads it all:
its prefix (`reduceCombined`) returns the honest output (`PrefixRun`), its end (`finish`, `reduce_eq`) the honest
openings with a zero terminal; every value it requires zero is zero, so it accepts (`verifyWith_honest`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1
  Pi1.Complete.Core Pi1.Sound.Code Pi1.Ids Pi1.Complete.Weights

variable {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}

/-- **The verifier at `g` on the honest stream** returns the claims of the reduction `finish` leaves. -/
theorem verifyWith_honest (P : CorePieces) (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment)
    (s : Stages g deployment choice) {c' : KeccakChannel} {B : Bytes} {red : Reduced E}
    (hw : Written c') (hstream : c'.stream.toList = s.cP.stream.toList ++ B)
    (hfin : ∀ (rest : Bytes) (Z : Array E),
      runC (finish s.out : ChannelM Id (Reduced E)) (permOf g) (R s.cP (B ++ rest) Z) =
        pure (.ok red, R c' rest (Z.push 0))) :
    Id.run (verifyWith (permOf g) deployment.shape s.f.commitment deployment.programIv choice.publicInput
      c'.stream.toList) = some (claims s.f.commitment red) := by
  obtain ⟨zs, hzs, hrun⟩ := P.prefixRun g deployment hD choice hV s
  have hseed := s.hseed
  unfold seedOf at hseed
  unfold verifyWith reduceWith KeccakChannel.initWith
  generalize hiv : contractIvWith (permOf g) deployment.shape deployment.programIv s.f.commitment = iv at hseed ⊢
  have hs : seedWith (permOf g) name iv choice.publicInput = s.seed := hseed
  show ((accepted (runC (do
      let reduced ← reduce deployment.shape (publicWords choice.publicInput)
      if (← get).cursor ≠ (← get).stream.size then throw Error.streamNotConsumed
      pure reduced : ChannelM Id (Reduced E)) (permOf g)
        (KeccakChannel.start (seedWith (permOf g) name iv choice.publicInput) c'.stream.toList))).map
      (claims s.f.commitment)) = _
  rw [hs, reduce_eq, bind_assoc, runC_bind, hstream, start_eq, List.append_assoc, hrun (B ++ []) #[],
    pure_bind]
  simp only [runC_bind]
  rw [hfin [] (#[] ++ zs.toArray), pure_bind]
  have hc : (R c' [] ((#[] ++ zs.toArray).push 0)).cursor = (R c' [] ((#[] ++ zs.toArray).push 0)).stream.size := by
    have h' : c'.cursor = c'.stream.size := hw
    simp [R, KeccakChannel.on, h']
  simp only [runC_get, hc, ne_eq, not_true_eq_false, ↓reduceIte, runC_pure, pure_bind]
  have hz : ((R c' [] ((#[] ++ zs.toArray).push 0)).zeros.all (· == 0)) = true := by
    have hz' : ∀ x ∈ (zs ++ [0] : List E), (x == 0) = true := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · simp [hzs x h]
      · simp at h; simp [h]
    have e : (R c' [] ((#[] ++ zs.toArray).push 0)).zeros = (zs ++ [0]).toArray := by
      simp [R, KeccakChannel.on]
    rw [e, Array.all_toList.symm.trans (by rfl : _ = _)]
    exact List.all_eq_true.mpr hz'
  unfold accepted
  change Option.map (claims s.f.commitment)
    (if ((R c' [] ((#[] ++ zs.toArray).push 0)).zeros.all fun x ↦ x == 0) = true then some red else none) = _
  simp only [hz, ↓reduceIte, Option.map_some]

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.verifyWith_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.verifyWith_honest
