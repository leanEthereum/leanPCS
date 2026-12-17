-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- `formal/Implementation/Verifier.lean` for v5z.
import Evm5.Leaves
import Implementation.Verifier

/-!
# The v5z contract's claims are the Statement's

`run_calldata`: on the calldata of a statement and a v5z proof (`calldata`), with the deployed Keccak-256 and the
circuit's commitment `index` in storage (`Implementation.deployed`), the contract reaches its checks of declared
claims exactly when v5z's reduction (`PcsQuotient5.reduce5`, over Keccak-f[1600]) accepts (it reverts on a
degenerate challenge exactly when `degenerate5` holds), and the three PCS claims it checks declared are then, byte
for byte, the EIP encodings (`PcsQuotient.pcsClaimBytes`) of the reduction's three claims on their commitments, in
the order of `Claims::on` (`Implementation.checkPairs`). `accepts_calldata`: so the contract accepts exactly when
every one of those claims is attested.
-/

set_option linter.unusedSectionVars false

namespace Evm5

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash PcsQuotient PcsQuotient.Transcript PcsQuotient5
  Implementation Evm5.Program Evm5.Emitted

local notation "W" => word limbsEquiv

/-! ## Claims from words -/

theorem getD_outputs_map (f : Word → ℕ) (hf : f (.const 0) = 0) (i : ℕ) :
    (outputs.map f).getD i 0 = f (outAt i) := by
  rw [outAt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases outputs[i]? <;> simp [hf]

theorem claimBytes_map (f : Word → ℕ) (hf : f (.const 0) = 0) (c : ℕ × ℕ × List ℕ × ℕ) :
    Implementation.claimBytes (outputs.map f) c = wordsBytes f (resolve c) := by
  simp only [Implementation.claimBytes, wordsBytes, resolve, List.length_map, getD_outputs_map f hf, List.flatMap_cons,
    List.flatMap_append, List.flatMap_map, List.flatMap_nil]

theorem node_word (e : Env) (k : ℕ) :
    beBytes 24 (wordOf e (values e) (.node k)) = elementBytes (val limbsEquiv e k) :=
  beBytes24_elem _

theorem nodes_words (e : Env) (pt : List ℕ) :
    (pt.map Word.node).flatMap (fun w => beBytes 24 (wordOf e (values e) w)) =
      (pt.map (val limbsEquiv e)).flatMap elementBytes := by
  simp only [List.flatMap_map]
  exact List.flatMap_congr fun k _ => node_word e k

/-! ## The value required nonzero -/

theorem checkId_some : checkId = some 169 := by decide +kernel

theorem nonzero_eq : nonzero = [169] := rfl

theorem node_169 : ∃ a b, nodes[169]? = some (.mul a b) := ⟨78, 168, by decide +kernel⟩

theorem values_169_lt (e : Env) : (values e).getD 169 0 < B192 := by
  obtain ⟨a, b, h⟩ := node_169
  rw [values_mul e h]
  exact mulE_lt _ _

theorem values_169_ne (e : Env) : (values e).getD 169 0 ≠ 0 ↔ val limbsEquiv e 169 ≠ 0 := by
  constructor
  · intro h hv
    apply h
    have := congrArg W hv
    rw [val, word_elem', Nat.mod_eq_of_lt (values_169_lt e), word_zero] at this
    exact this
  · intro h hv
    apply h
    rw [val, hv, elem_zero isF192_primitives]

/-! ## The contract on calldata -/

/-- **The v5z contract's claims on calldata**: on the calldata of a statement and a v5z proof, with the deployed
Keccak-256 and the circuit's commitment `index` in storage, the contract reaches its checks exactly when v5z's
reduction accepts, and then checks declared, in order, the EIP encodings of the reduction's three claims on their
commitments. -/
theorem run_calldata (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) (frame : UInt8)
    (cd : List UInt8) (h : calldata stmt p frame = some cd) :
    (run (deployed index cd)).map calls =
      (reduce5 22 index stmt p).map fun r => (checkPairs index r).map fun c => pcsClaimBytes c.1 c.2 := by
  obtain ⟨rw, rt, hw, ht, rfl⟩ := calldata_some h
  change (run (deployed index (cdOf stmt p frame rw rt))).map calls = _
  set e := deployed index (cdOf stmt p frame rw rt) with he
  set I := chainVals index stmt p with hIdef
  have hI : LeafOK e I := leafOK_calldata index stmt frame hw ht
  rw [reduce_eq index stmt p hw ht,
    show claimsAt5 22 stmt I.α I.s I.c0 I.c23 I.r p.vals p.nextU p.nextV =
      claimsAt5 22 I.stmt I.α I.s I.c0 I.c23 I.r I.vals I.nU I.nV from rfl,
    Formula.claimsAt5_eq]
  have h169 : val limbsEquiv e 169 = (Formula.den I).prod * I.s * Formula.z I :=
    checkId_spec (e := e) I hI 169 checkId_some
  have hrun : run e = if (values e).getD 169 0 != 0 then some (outputs.map (wordOf e (values e)))
      else none := by
    have hwf : WellFormed e.cd := wellFormed_CD stmt p frame rw rt
    rw [run, if_pos hwf, nonzero_eq]
    simp
  rw [hrun]
  by_cases hz : degenerate5 23 I.α I.s I.nU I.nV = true
  · have hv : (values e).getD 169 0 = 0 := by
      by_contra hne
      exact ((values_169_ne e).mp hne) (h169.trans ((Formula.degenerate_iff I).mp hz))
    rw [if_pos hz, hv]
    rfl
  · have hnz : (Formula.den I).prod * I.s * Formula.z I ≠ 0 := fun h0 => hz ((Formula.degenerate_iff I).mpr h0)
    have hden : (Formula.den I).prod ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
    have hv : (values e).getD 169 0 ≠ 0 := (values_169_ne e).mpr (h169 ▸ hnz)
    rw [if_neg hz, if_pos (by simpa using hv)]
    simp only [Option.map_some]
    congr 1
    -- the claims' words
    have hre := reduceIds_eq
    rw [chain_eq] at hre
    rcases ho : reduceIds with _ | o
    · rw [ho] at hre; cases hre
    rw [ho] at hre
    have hcw : claimWords leaves₀ o = claims.map resolve := by
      simpa using hre
    obtain ⟨hwP, hwV, hfP, hfV, hcP, hcV⟩ := reduceIds_spec (e := e) I hI hden o ho
    obtain ⟨o0, o1⟩ := oods_calldata index stmt frame hw ht
    have hf0 : wordOf e (values e) (.const 0) = 0 := rfl
    rw [calls, List.map_congr_left (fun c _ => claimBytes_map _ hf0 c),
      show (fun c => wordsBytes (wordOf e (values e)) (resolve c)) = wordsBytes (wordOf e (values e)) ∘ resolve
        from rfl, ← List.map_map, ← hcw]
    have hlen : ∀ (l : List ℕ) (P : List E), l.map (val limbsEquiv e) = P → (l.map Word.node).length = P.length :=
      fun l P h => by rw [← h]; simp
    have hpt : ∀ (l : List ℕ) (P : List E), l.map (val limbsEquiv e) = P →
        (l.map Word.node).flatMap (fun w => beBytes 24 (wordOf e (values e) w)) = P.flatMap elementBytes :=
      fun l P h => by rw [nodes_words, h]
    have hval : ∀ (k : ℕ) (x : E), val limbsEquiv e k = x → beBytes 24 (wordOf e (values e) (.node k)) =
        elementBytes x := fun k x h => by rw [node_word, h]
    simp only [claimWords, checkPairs, List.map_cons, List.map_nil]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl))
    · exact wordsBytes_eq (root_word index stmt p frame rw rt 0 (by norm_num)) (hval _ _ o0)
        (hlen _ _ hwP) (hpt _ _ hwP) (hval _ _ hwV)
    · exact wordsBytes_eq (beBytes32_digest index.root) (elementBytes_eq index.ood).symm
        (hlen _ _ hfP) (hpt _ _ hfP) (hval _ _ hfV)
    · exact wordsBytes_eq (root_word index stmt p frame rw rt 1 (by norm_num)) (hval _ _ o1)
        (hlen _ _ hcP) (hpt _ _ hcP) (hval _ _ hcV)

/-- **The v5z contract's verdict on calldata**: it accepts exactly when v5z's reduction accepts and claim `k` of
`checkPairs` (its EIP encoding) is attested, for every `k`. -/
theorem accepts_calldata (attest : ℕ → List UInt8 → Bool) (index : Commitment) (stmt : Statement)
    (p : V5zCore.ReductionProof5) (frame : UInt8) (cd : List UInt8) (h : calldata stmt p frame = some cd) :
    accepts attest (deployed index cd) =
      match reduce5 22 index stmt p with
      | none => false
      | some r => allAttested attest 0 ((checkPairs index r).map fun c => pcsClaimBytes c.1 c.2) := by
  have hr := run_calldata index stmt p frame cd h
  unfold accepts
  rcases hrun : run (deployed index cd) with _ | ws <;>
    rcases hred : reduce5 22 index stmt p with _ | r <;> rw [hrun, hred] at hr <;> simp at hr ⊢
  rw [hr]

/-- **The degenerate-coin revert**: on such calldata the contract reverts (writes nothing, accepts nothing) exactly
when v5z's reduction rejects; in particular on every degenerate challenge (`degenerate5`). -/
theorem run_none_iff (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) (frame : UInt8)
    (cd : List UInt8) (h : calldata stmt p frame = some cd) :
    run (deployed index cd) = none ↔ reduce5 22 index stmt p = none := by
  have hr := run_calldata index stmt p frame cd h
  constructor
  · intro hn
    rw [hn] at hr
    rcases hred : reduce5 22 index stmt p with _ | r
    · rfl
    · rw [hred] at hr; cases hr
  · intro hn
    rw [hn] at hr
    rcases hrun : run (deployed index cd) with _ | ws
    · rfl
    · rw [hrun] at hr; cases hr

end Evm5
