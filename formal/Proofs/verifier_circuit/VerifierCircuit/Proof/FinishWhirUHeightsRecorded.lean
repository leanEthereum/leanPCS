module

public import VerifierCircuit.Proof.FinishWhirUHeightsRows
public import VerifierCircuit.Proof.AsmUBase
import VerifierCircuit.Proof.AsmUPublic
import VerifierCircuit.Proof.FinishUReadyRuns
import VerifierCircuit.Proof.WhirLevelULadderOf
import VerifierCircuit.Proof.SerializeRow
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishWhirUProductRecorded

/-! # The row entries of the pool openings of a complete recording have compact addresses

In a recording of the walk of a range and of WHIR on the pool, the builder at the start of WHIR has a ready forest and
the entries of the level-0 row one-hot are allocated (`walkU_ready`). The ladder is a stock ladder, so level 0 opens at
least 56 query slots (`queryTable_levelZero`). So `RowsRead` holds at the end (`verifyWhirU_rows`), and each cell word
of each entry after entry 0 of the row one-hot of each opening of the closed pool has two gate readers that reach a
covered class, so it keeps a compact address (`recordedU_rowAddresses`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal (Range)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level)
open Security.Pi1 (Input)
attribute [local instance] growthInvariant

/-- The first level of a stock ladder opens at least 56 query slots. -/
private theorem ladder_head_queries {n r : Nat} {levels : List LeanVM.Parameters.Whir.Level} (h :
                                                                                               LeanVM.Parameters.Whir.ladder n r = some levels) : ∀ l ∈ levels.head?, 56 ≤ l.queries := by
  have table : ∀ q ∈ ((LeanVM.Parameters.Whir.queryTable.getD (r - 1) []).getD (n - LeanVM.Parameters.Whir.minLogStack)
                       []).head?, 56 ≤ q := by
    intro q hq
    simp only [List.getD_eq_getElem?_getD] at hq
    cases ht : LeanVM.Parameters.Whir.queryTable[r - 1]? with
    | none => simp [ht] at hq
    | some rates =>
      cases hrow : rates[n - LeanVM.Parameters.Whir.minLogStack]? with
      | none => simp [ht, hrow] at hq
      | some counts =>
        simp only [ht, hrow, Option.getD_some] at hq
        exact queryTable_levelZero rates (List.mem_of_getElem? ht) counts (List.mem_of_getElem? hrow) q hq
  simp only [LeanVM.Parameters.Whir.ladder] at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  revert table
  generalize (LeanVM.Parameters.Whir.queryTable.getD (r - 1) []).getD (n - LeanVM.Parameters.Whir.minLogStack) [] = qs
  intro table l hl
  cases qs with
  | nil => simp at hl
  | cons q qs =>
    cases hg : LeanVM.Parameters.Whir.ladderShape n r with
    | nil => simp [hg] at hl
    | cons g gs =>
      simp only [hg, List.zipWith_cons_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hl
      subst hl
      exact table q rfl

/-- Level 0 of a ladder of stock ladders opens at least 56 query slots. -/
private theorem levelZero_queries {ladder : Ladder} (shape : LadderShape ladder) :
    ∀ slot, ladder.levels[0]? = some slot → 56 ≤ slot.queries.length := by
  intro slot hslot
  obtain ⟨top, htop, len, -, -, -⟩ := shape.top
  have mem : top ∈ ladder.configs.flatten := by
    simp only [Ladder.top, Option.bind_eq_bind, Option.bind_eq_some_iff] at htop
    obtain ⟨row, hrow, htop⟩ := htop
    exact List.mem_flatten.mpr ⟨row, List.mem_of_getLast? hrow, List.mem_of_getLast? htop⟩
  have pos : 0 < top.folds.length := by
    obtain ⟨h0, -⟩ := List.getElem?_eq_some_iff.mp hslot
    omega
  have le := (shape.levels 0 slot hslot top mem pos).1
  obtain ⟨rate, -, stock⟩ := shape.stock top mem
  obtain ⟨l0, rest, e⟩ := List.exists_cons_of_length_pos (by simpa [Config.folds] using pos)
  have q56 := ladder_head_queries stock l0 (by simp [e])
  have : top.queries[0]! = l0.queries := by simp [Config.queries, e]
  omega

/-- Each cell word of each entry after entry 0 of the row one-hot of each opening of the closed pool of a complete
recording is allocated and keeps a compact address (the field `rowAddresses` of `PendingRecords`). -/
theorem recordedU_rowAddresses {code : List K} {cap : Nat} {r : Range} {l : LeanVM.Protocol.Verifier.Layout}
    (_hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) {i : Input} {u : Bytes}
    {f : FrontTraceU} {o : OpeningTraceU} (front : recordedFrontU l r code i u f) (opening : recordedOpeningU f o) :
    ∀ x ∈ o.pool.openings, ∀ v ∈ x.rowWords.entries.drop 1, ∀ c ∈ v.cells, ∀ j ∈ c.toList,
      j < o.builder.parent.size ∧ Addressable o.builder j := by
  change ((publicWords i).run {}).bind _ = _ at front
  obtain ⟨⟨ws, b⟩, pub, run⟩ := Option.bind_eq_some_iff.mp front
  obtain ⟨⟨t, a⟩, seed, walk⟩ := Option.bind_eq_some_iff.mp run
  have seedReady : FinishReady a ∧ SpongeBound t.sponge a := recorded_seed_ready pub seed
  obtain ⟨alloc, ready, inputs, -⟩ := initial_prefix pub seed rfl
  obtain ⟨-, -, -, -, ladder, -⟩ :=
    (walkU_ready l r a t inputs (keccakRunsU_of_layout hr)).run seedReady.1 seedReady.2 walk
  obtain ⟨counts, rows, t₁, a₁, sizes, same⟩ := walk_ladder walk
  obtain ⟨-, -, -, -, ⟨-, shape⟩, -⟩ := readAnnouncedU_stock ladderOf_ladderChecked hr alloc ready sizes
  rw [← same] at shape
  have G : RecordingGrowth {} f.builder := growthInvariant.trans ((show KeepsPorts _ from public_growth i).eq pub)
    (growthInvariant.trans ((show KeepsPorts _ from seed_growth u _ ws).eq seed) ((walkU_growth l r ws t).eq walk))
  have hs : ForestReady f.builder := G.forest initial_forest
  obtain ⟨G', reads⟩ := verifyWhirU_rows f.result.opening (walkU_basis_keeps (inv := growthInvariant) walk) hs
    ladder.2.2.1 (fun slot h => le_trans (by decide) (levelZero_queries shape slot h)) opening
  have he : ForestReady o.builder := G'.forest hs
  have size : o.builder.parent.size = o.builder.values.size := he.allocated.size
  intro x hx v hv c hc j hj
  obtain ⟨bound, _, emitted, _, emitted', other, read, read', out, out'⟩ := reads x hx v hv c hc j hj
  exact ⟨size ▸ bound, Reaches.address_of_two_operands he emitted emitted' other out out' read read' (size ▸ bound)⟩

end VerifierCircuit.Proof
