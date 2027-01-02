module

public import VerifierCircuit.Proof.ComposeRowLayout
public import VerifierCircuit.Proof.FinishRowCheck
public import VerifierCircuit.Proof.WalkChecks

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

private theorem scalar_nat {n : Nat} (h : n < 2^64) : kToNat ((eOfNat n).limb 0) = n := by
  change (UInt64.ofNat n).toNat = n
  exact UInt64.toNat_ofNat_of_lt' h

private theorem nat_scalar_base (n : Nat) : (eOfNat n).limb 1 = 0 ∧ (eOfNat n).limb 2 = 0 := ⟨rfl,rfl⟩

/-- Interpret the actual size checks on the announced memory, rows and rate at the stock interpreter. -/
theorem stock_announced {s : Shape} {code : List K} {l : Layout} (fixed : s.layout code = some l)
    (ns : List Nat) (len : ns.length = tables.length) (classes : rowHeights ns = s.tableLogHeights)
    {start finish : VerifierProgramState}
    (read : stockRun (VerifierProgram.readScalars (2 + tables.length)) start =
      some (eOfNat s.logMemory :: ns.map eOfNat ++ [eOfNat s.logInvRate],finish)) :
    stockRun (readAnnouncedSizes code) start = some ((withRows l ns,s.logInvRate),finish) := by
  obtain ⟨mem,_,_,smallHeights⟩ := fixed_rows_valid fixed
  obtain ⟨lo,hi,stackLo,stackHi⟩ := fixed_layout_limits fixed
  have built := layout_of_row_classes fixed ns len classes
  have rowsSmall : ∀ n ∈ ns, n < 2^64 := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hn
    have jf : j < tableLogFloors.length := (len.trans (by rfl : tables.length = tableLogFloors.length)) ▸ hj
    have jh : j < (rowHeights ns).length := by simp [rowHeights,hj,jf]
    have memh := List.getElem_mem (l := rowHeights ns) jh
    have limit (k : Nat) (hk : k ∈ rowHeights ns) := smallHeights k (classes ▸ hk)
    have h30 := limit _ memh
    simp only [rowHeights,List.getElem_zipWith] at h30
    exact Nat.lt_of_le_of_lt ((log2Ceil_le _ 30).mp (le_trans (le_max_left _ _) h30)) (by decide)
  let vals := eOfNat s.logMemory :: ns.map eOfNat ++ [eOfNat s.logInvRate]
  have allBase : vals.all (fun v => decide (v.limb 1 = 0 ∧ v.limb 2 = 0)) = true := by
    apply List.all_eq_true.mpr
    intro v hv
    have every : ∃ n, v = eOfNat n := by
      change v ∈ (eOfNat s.logMemory :: ns.map eOfNat) ++ [eOfNat s.logInvRate] at hv
      rcases List.mem_append.mp hv with left | right
      · rcases List.mem_cons.mp left with rfl | val
        · exact ⟨_,rfl⟩
        · obtain ⟨n,_,rfl⟩ := List.mem_map.mp val; exact ⟨n,rfl⟩
      · exact ⟨_,List.mem_singleton.mp right⟩
    obtain ⟨n,rfl⟩ := every
    exact decide_eq_true (nat_scalar_base _)
  have head : kToNat ((vals.headD 0).limb 0) = s.logMemory := scalar_nat mem
  have last : kToNat ((vals.getLastD 0).limb 0) = s.logInvRate := by
    change kToNat ((([eOfNat s.logMemory] ++ ns.map eOfNat ++ [eOfNat s.logInvRate]).getLastD 0).limb 0) = _
    rw [List.getLastD_eq_getLast?,List.getLast?_concat]; dsimp only [Option.getD_some]
    exact scalar_nat (Nat.lt_of_le_of_lt hi (by decide))
  have rows : ((vals.drop 1).take tables.length).map (fun v => kToNat (v.limb 0)) = ns := by
    change (((ns.map eOfNat ++ [eOfNat s.logInvRate]).take tables.length).map _) = _
    rw [← len,← List.length_map (f := eOfNat),List.take_left,List.map_map]
    exact (List.map_congr_left (g := id) (fun n hn => scalar_nat (rowsSmall _ hn))).trans (List.map_id _)
  unfold readAnnouncedSizes
  rw [stockRun_bind,read]
  change stockRun (do
    VerifierProgram.require (vals.all fun v => v.limb 1 = 0 ∧ v.limb 2 = 0)
    let rate := kToNat ((vals.getLastD 0).limb 0)
    VerifierProgram.require (1 ≤ rate ∧ rate ≤ 4)
    let layout ← liftOption (buildLayout code (kToNat ((vals.headD 0).limb 0))
        (((vals.drop 1).take tables.length).map (fun v => kToNat (v.limb 0))))
    VerifierProgram.require (Whir.minLogStack ≤ layout.stackLog ∧ layout.stackLog ≤ Whir.maxLogStack)
    pure (layout,rate)) finish = _
  rw [allBase,head,last,rows,built]
  simp only [VerifierProgram.require,lo,hi,and_self,ite_true,LeanVM.Protocol.Verifier.liftOption]
  change stockRun (do
    (if Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ Whir.maxLogStack then VerifierProgram.ret ()
      else VerifierProgram.fail)
    pure (withRows l ns,s.logInvRate)) finish = _
  rw [ite_eq_left ⟨stackLo,stackHi⟩]; rfl

end VerifierCircuit.Proof
