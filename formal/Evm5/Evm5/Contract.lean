-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- `formal/EndToEnd/Evm/Contract.lean` and `Evm/Calldata.lean` for v5c; the calldata's layout is
-- `crates/membership/evm/src/v5z.rs`'s `calldata`, which its `parse` inverts.
import Evm5.Verifier
import Evm.Calldata

/-!
# The v5c contract accepts exactly what v5c's verifier accepts

With what the block proves of declared claim `k` modelled by `Evm.pcsOpen` (the claim read as the block reads it,
then `PcsQuotient.pcsOpening` with the proof's opening `k`), as today's (`formal/EndToEnd/Evm`):

* **`evm_accepts_eq_verify`**: on the calldata of a statement and a v5c proof, with the deployed Keccak-256 and the
  circuit's commitment `index` in storage, the contract's verdict is `PcsQuotient5.verify5` (`verifyWith5` at
  Keccak-f[1600]) on the proof, as `Bool`s; **`evm_accepts_iff_verifyWith`**: the same, as `verifyWith5`;
* **`revert_of_degenerate`**: the contract reverts on a degenerate challenge (`degenerate5`);
* **`evm_accepts_iff_exists`**, over **all** calldata: the contract reverts on calldata of another length
  (`accepts_of_not_wellFormed`), every calldata of `297` bytes is a proof's (`calldata_surjective`, the inverse of
  `v5z.rs`'s `calldata`, its `parse`), so the contract accepts `cd` exactly when `cd` is the calldata of a statement,
  a reduction proof and a frame index that, with the openings, `verify5` accepts.
-/

set_option linter.unusedSectionVars false

namespace Evm5

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash PcsQuotient PcsQuotient.Transcript
  PcsQuotient5 Implementation Evm

local notation "W" => word limbsEquiv

/-! ## On the calldata of a proof -/

/-- **v5c's verifier over Keccak-f[1600]**: the reduction, then the three openings. -/
theorem verify5_eq (index : Commitment) (stmt : Statement) (proof : Proof5) :
    verify5 22 index stmt proof =
      match reduce5 22 index stmt proof.reduction with
      | none => false
      | some r => (r.checks index proof.openings).all fun x => pcsOpening x.1 x.2.1 x.2.2 := by
  have e : verify5 22 index stmt proof = match reduce5 22 index stmt proof.reduction with
      | none => false
      | some r => Id.run (checkAllWith (m := Id) (fun s ↦ pure (keccakF1600 s)) (r.checks index proof.openings)) :=
    rfl
  rw [e]
  split
  · rfl
  · exact checkAllWith_id _

/-- The three claims' points have `1` to `32` coordinates (`26`: `W`'s masked layout, `24`, `28`). -/
theorem claims_lengths (I : Formula.Vals) :
    (Formula.claims I).witness.point.length = 26 ∧ (Formula.claims I).wiring.point.length = 24 ∧
      (Formula.claims I).copy.point.length = 28 := by
  rw [claims_eq]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [coords5, MaskHA.embedPoint, MaskKer.point, MaskKer.kernelBits]; decide

theorem reduce_some {index : Commitment} {stmt : Statement} {p : V5zCore.ReductionProof5} {frame : UInt8}
    {cd : List UInt8} (h : calldata stmt p frame = some cd) {r : Reduced} (hr : reduce5 22 index stmt p = some r) :
    ∃ I : Formula.Vals, r.claims = Formula.claims I := by
  obtain ⟨rw, rt, hw, ht, -⟩ := calldata_some h
  rw [reduce_eq index stmt p hw ht] at hr
  set I := chainVals index stmt p
  rw [show claimsAt5 22 stmt I.α I.s I.t I.r p.vals p.nextU p.nextV =
      claimsAt5 22 I.stmt I.α I.s I.t I.r I.vals I.nU I.nV from rfl,
    Formula.claimsAt5_eq] at hr
  revert hr
  split_ifs <;> intro hr <;> simp at hr
  exact ⟨I, by rw [← hr]⟩

/-- **The v5c contract's verdict is v5c's verifier's**: on the calldata of a statement and a proof, with the
deployed Keccak-256 and the circuit's commitment `index` in storage, and with what the block proves of declared
claim `k` the opening check `pcsOpen` with the proof's openings, the contract accepts exactly when
`PcsQuotient5.verify5` (`verifyWith5` at Keccak-f[1600]) does. -/
theorem evm_accepts_eq_verify (index : Commitment) (stmt : Statement) (proof : Proof5) (frame : UInt8)
    (cd : List UInt8) (h : calldata stmt proof.reduction frame = some cd) :
    accepts (pcsOpen proof.openings) (deployed index cd) = verify5 22 index stmt proof := by
  rw [accepts_calldata _ index stmt proof.reduction frame cd h, verify5_eq]
  rcases hr : reduce5 22 index stmt proof.reduction with _ | r
  · rfl
  · obtain ⟨I, hI⟩ := reduce_some h hr
    obtain ⟨l0, l1, l2⟩ := claims_lengths I
    simp only [checkPairs, Reduced.checks, List.map_cons, List.map_nil, allAttested, List.all_cons,
      List.all_nil]
    rw [pcsOpen_pcsClaimBytes _ _ _ _ (by rw [hI, l0]; norm_num) (by rw [hI, l0]; norm_num),
      pcsOpen_pcsClaimBytes _ _ _ _ (by rw [hI, l1]; norm_num) (by rw [hI, l1]; norm_num),
      pcsOpen_pcsClaimBytes _ _ _ _ (by rw [hI, l2]; norm_num) (by rw [hI, l2]; norm_num)]
    rfl

/-- **`evm_accepts_eq_verify`, with the Statement's `verifyWith5`** at `π = Keccak-f[1600]`. -/
theorem evm_accepts_iff_verifyWith (index : Commitment) (stmt : Statement) (proof : Proof5) (frame : UInt8)
    (cd : List UInt8) (h : calldata stmt proof.reduction frame = some cd) :
    accepts (pcsOpen proof.openings) (deployed index cd) = true ↔
      Id.run (verifyWith5 (m := Id) (fun s ↦ pure (keccakF1600 s)) 22 index stmt proof) = true := by
  rw [evm_accepts_eq_verify index stmt proof frame cd h]
  rfl

/-- **The degenerate-coin revert**: on the calldata of a proof whose challenges are degenerate (`degenerate5`: a zero
among the inverted denominators, `s` or `Z'(s)`), the contract reverts, whatever is attested. -/
theorem revert_of_degenerate (attest : ℕ → List UInt8 → Bool) (index : Commitment) (stmt : Statement)
    (p : V5zCore.ReductionProof5) (frame : UInt8) (cd : List UInt8) (h : calldata stmt p frame = some cd)
    (hd : degenerate5 23 (chainVals index stmt p).α (chainVals index stmt p).s (chainVals index stmt p).t p.nextU
      p.nextV = true) :
    run (deployed index cd) = none ∧ accepts attest (deployed index cd) = false := by
  obtain ⟨rw, rt, hw, ht, -⟩ := calldata_some h
  have hn : reduce5 22 index stmt p = none := by
    rw [reduce_eq index stmt p hw ht]
    set I := chainVals index stmt p
    rw [show claimsAt5 22 stmt I.α I.s I.t I.r p.vals p.nextU p.nextV =
        claimsAt5 22 I.stmt I.α I.s I.t I.r I.vals I.nU I.nV from rfl,
      Formula.claimsAt5_eq, if_pos (show degenerate5 23 I.α I.s I.t I.nU I.nV = true from hd)]
    rfl
  have hr := (run_none_iff index stmt p frame cd h).mpr hn
  refine ⟨hr, ?_⟩
  rw [accepts, hr]

/-! ## Over all calldata -/

/-- **Fail closed**: the contract reverts on calldata of another length than `297` bytes. -/
theorem accepts_of_not_wellFormed (attest : ℕ → List UInt8 → Bool) (index : Commitment) {cd : List UInt8}
    (h : ¬ WellFormed cd) : accepts attest (deployed index cd) = false := by
  have hr : run (deployed index cd) = none := if_neg h
  rw [accepts, hr]

/-- **Every well-formed calldata is a v5c proof's** (`v5z.rs`'s `parse` inverts its `calldata`). -/
theorem calldata_surjective {cd : List UInt8} (h : WellFormed cd) :
    ∃ stmt p frame, calldata stmt p frame = some cd := by
  have hl : cd.length = 297 := by rw [h]; rfl
  let y : Vector UInt8 32 := ⟨(cd.take 32).toArray, by simp; omega⟩
  let rt : Vector UInt8 32 := ⟨((cd.drop 32).take 32).toArray, by simp; omega⟩
  let R : ℕ → Digest := fun j => digestOf ((cd.drop (64 + 32 * j)).take 32)
  let X : ℕ → E := fun i => elementOf ((cd.drop (128 + 24 * i)).take 24)
  let p : V5zCore.ReductionProof5 :=
    ⟨⟨rootHalves (R 0), X 0⟩, ⟨rootHalves (R 1), X 1⟩, ![X 2, X 3, X 4], X 5, X 6⟩
  refine ⟨⟨y, rt⟩, p, cd.getD 296 0, ?_⟩
  have hR : ∀ j, j < 2 → digestBytes (R j) = (cd.drop (64 + 32 * j)).take 32 := fun j hj =>
    digestBytes_lanes _ (by simp; omega)
  have hX : ∀ i, i < 7 → elementBytes (X i) = (cd.drop (128 + 24 * i)).take 24 := fun i hi =>
    elementBytes_elementOf _ (by simp; omega)
  have hroots : [R 0, R 1].flatMap digestBytes = (cd.drop 64).take 64 := by
    have hc := chunks 32 2 ((cd.drop 64).take 64) (by simp; omega)
    rw [← hc]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.flatMap_append, List.append_nil]
    rw [slice_sub _ _ _ _ _ (by norm_num), slice_sub _ _ _ _ _ (by norm_num),
      hR 0 (by norm_num), hR 1 (by norm_num)]
  have hframe : cd.drop 296 = [cd.getD 296 0] := by
    apply List.ext_getElem (by simp; omega)
    intro k h1 h2
    have : k = 0 := by simp at h2; omega
    subst this
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 296 < cd.length by omega)]
  have hsc : scalarsOf p = (List.range 7).map X := by
    simp [scalarsOf, p, List.range_succ, List.ofFn_succ]
  have hscalars : (scalarsOf p).flatMap elementBytes = (cd.drop 128).take 168 := by
    have hc := chunks 24 7 ((cd.drop 128).take 168) (by simp; omega)
    rw [← hc, hsc, List.flatMap_map]
    refine List.flatMap_congr fun i hi => ?_
    have hi' := List.mem_range.mp hi
    rw [hX i hi', slice_sub _ _ _ _ _ (by omega)]
  simp only [calldata, p, rootOfHalves_rootHalves, Option.bind_eq_bind]
  show some _ = some cd
  congr 1
  rw [hroots, hscalars, ← hframe]
  show cd.take 32 ++ (cd.drop 32).take 32 ++
    ((cd.drop 64).take 64 ++ ((cd.drop 128).take 168 ++ cd.drop 296)) = cd
  rw [← take_drop_append' cd 128 168, ← take_drop_append' cd 64 64, List.append_assoc,
    ← take_drop_append' cd 32 32, List.take_append_drop]

/-- **On any calldata, the v5c contract accepts exactly the proofs v5c's verifier accepts**: with what the block
proves of declared claim `k` the opening check `pcsOpen` with the openings `o`, the deployed contract (v5z's graph,
the deployed Keccak-256, the circuit's commitment `index` in storage) accepts the calldata `cd` exactly when `cd` is
the calldata of a statement, a reduction proof and a frame's index such that, with the openings `o`,
`PcsQuotient5.verify5` (`verifyWith5` at Keccak-f[1600]) accepts. -/
theorem evm_accepts_iff_exists (index : Commitment) (o : Openings) (cd : List UInt8) :
    accepts (pcsOpen o) (deployed index cd) = true ↔
      ∃ stmt p frame, calldata stmt p frame = some cd ∧ verify5 22 index stmt ⟨p, o⟩ = true := by
  constructor
  · intro h
    by_cases hw : WellFormed cd
    · obtain ⟨stmt, p, frame, hcd⟩ := calldata_surjective hw
      refine ⟨stmt, p, frame, hcd, ?_⟩
      rw [← evm_accepts_eq_verify index stmt ⟨p, o⟩ frame cd hcd]
      exact h
    · rw [accepts_of_not_wellFormed _ _ hw] at h
      cases h
  · rintro ⟨stmt, p, frame, hcd, hv⟩
    rw [evm_accepts_eq_verify index stmt ⟨p, o⟩ frame cd hcd]
    exact hv

end Evm5
