module

public import VerifierCircuit.Proof.KeccakUMask
public import VerifierCircuit.Proof.WalkSwitchSumcheck
public import Spec.VerifierCircuit.Universal.Bus

/-! # The lengths of the points of the claims of the bus and the table sumcheck

Each claim of the bus is at a point of at most the top of the memory one-hot or of at most the bytecode log
coordinates, where the memory one-hot has an entry (`verifyBusBalanceU_claimPoints`). Each run of the table sumcheck
gives each table a point with at most the top of a height one-hot of coordinates (`tableSumcheckU_pointLengths`). The
point of a table has at most one coordinate for each round, and the count of the rounds is the largest top. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem foldMax_mem (ns : List Nat) (a : Nat) : ∃ n ∈ a :: ns, ns.foldl max a ≤ n := by
  induction ns generalizing a with
  | nil => exact ⟨a, List.mem_cons_self .., Nat.le_refl a⟩
  | cons n ns ih =>
    obtain ⟨x, hx, h⟩ := ih (max a n)
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases Nat.le_total a n with hn | hn
      · exact ⟨n, by simp, h.trans (Nat.max_le.mpr ⟨hn, Nat.le_refl n⟩)⟩
      · exact ⟨a, by simp, h.trans (Nat.max_le.mpr ⟨Nat.le_refl a, hn⟩)⟩
    · exact ⟨x, by simp [hx], h⟩

/-- Each claim of the bus is at a point of at most the top of the memory one-hot or of at most the bytecode log
coordinates. The memory one-hot needs an entry, since the mask of a one-hot with no entry is one longer than its
top. -/
theorem verifyBusBalanceU_claimPoints (l : LeanVM.Protocol.Verifier.Layout) (counts : Universal.Counts)
    (placements : Universal.Placements) (rows : List (List Val)) (input : Digest)
    (memory : 0 < counts.memory.entries.length) :
    WalkReturns (Universal.verifyBusBalance l counts placements rows input)
      (fun bus => ∀ c ∈ bus.claims, c.point.length ≤ counts.memory.high ∨ c.point.length ≤ l.logBytecode) := by
  unfold Universal.verifyBusBalance
  iterate 4 refine WalkReturns.skip _ fun _ => ?_
  refine WalkReturns.skip _ fun ⟨_, _, _⟩ => WalkReturns.skip _ fun _ => ?_
  refine (mask_length _).liftWalk.bind fun mask hmask => ?_
  refine (BuildReturns.liftWalk (show BuildReturns (Universal.Bus.masked _ _) _ from
    ⟨fun run => mapM_run_length _ _ run⟩)).bind fun m hm => ?_
  have short : m.length ≤ counts.memory.high := by
    simp only [List.length_zip, OneHot.high] at hm ⊢
    omega
  repeat first
    | exact WalkReturns.pure fun c hc => by
        simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with ⟨_, _, rfl⟩ | rfl | rfl
        · exact .inl short
        · exact .inl short
        · exact .inr (List.length_take_le _ _)
    | refine WalkReturns.skip _ fun _ => ?_

/-- The point of each table of the table sumcheck has at most the top of a height one-hot of coordinates. -/
theorem tableSumcheckU_pointLengths (counts : Universal.Counts) (forms : Array (Array SymForm))
    (fp point : List Val) (target : Val) :
    WalkReturns (Universal.tableSumcheck LeanVM.Protocol.Verifier.tables counts forms fp point target)
      (fun ev => ∀ p ∈ ev, ∃ o ∈ counts.heights, p.1.length ≤ o.high) := by
  unfold Universal.tableSumcheck
  refine (BuildReturns.liftWalk ⟨fun run => mapM_run_length _ _ run⟩).bind fun below hbelow => ?_
  refine (BuildReturns.liftWalk ⟨fun run => mapM_run_length _ _ run⟩).bind fun active hactive => ?_
  refine WalkReturns.bind ⟨fun run => switchedSumcheck_length _ _ _ run⟩ fun res hres => ?_
  obtain ⟨challenges, claim⟩ := res
  dsimp only at hres ⊢
  simp only [List.length_map, List.length_reverse, List.length_range] at hres hactive
  have top (x) (hx : x ∈ LeanVM.Protocol.Verifier.tables.zip below) : ∃ o ∈ counts.heights, challenges.length ≤ o.high
      := by
    have pos := List.length_pos_of_mem (List.of_mem_zip hx).2
    obtain ⟨o₀, h₀⟩ := List.exists_mem_of_length_pos (show 0 < counts.heights.length by omega)
    obtain ⟨n, hn, le⟩ := foldMax_mem (counts.heights.map OneHot.high) 0
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨o₀, h₀, by omega⟩
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hn
      exact ⟨o, ho, by omega⟩
  refine WalkReturns.skip _ fun _ => ?_
  refine (WalkReturns.mapList (P := fun row : TableEvaluations => ∃ o ∈ counts.heights, row.1.length ≤ o.high) _
    fun x hx => (BuildReturns.liftWalk (show BuildReturns (Universal.Bus.masked _ _) _ from
      ⟨fun run => mapM_run_length _ _ run⟩)).bind fun masked hmasked =>
        WalkReturns.skip _ fun _ => WalkReturns.pure ?_).bind fun rows hrows => ?_
  · obtain ⟨o, ho, h⟩ := top x hx
    simp only [List.length_zip, List.length_reverse] at hmasked
    exact ⟨o, ho, show masked.length ≤ o.high by omega⟩
  · exact WalkReturns.skip _ fun _ => WalkReturns.skip _ fun _ => WalkReturns.pure hrows

end VerifierCircuit.Proof
