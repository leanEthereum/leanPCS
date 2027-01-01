module

public import VerifierCircuit.Proof.WhirOpeningUOpenEntries
public import VerifierCircuit.Proof.WhirOpeningURecords

/-! # The records of one universal Merkle opening

For any hints, the universal opening (`Universal.Merkle.open`, the entries and then the opening) records from an
allocated builder that caches the constant zero (`open_records`). The entries change the pool only in its nodes, so
the opening appends its records to the pool with the nodes of the end. The fold takes only leaves of `rowWords.high`
words (`opening_fold_congr`), so it needs to record only on these.
-/

@[expose] public section

namespace VerifierCircuit.Proof.LeafClaims

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Merkle (Plan prepare hashSelected hashPrefix leaf opening entries readPaths «open»)
/-- The universal opening records for any hints. It keeps the sponge and the constant zero, appends one opening to the
pool after the nodes that its entries read, and returns a value with offset zero for each query slot. -/
theorem open_records {s : Builder} {t : Transcript} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree) (queries : List Val) (rowWords : OneHot)
    (fold : List Word → Build Val)
    (hq : ListBound queries s) (hne : queries ≠ []) (hroot : Bounded tree.root s) (hactive : ValBound tree.active s)
    (hheight : OneHotBound tree.height s) (hrow : OneHotBound rowWords s) (kactive : InK tree.active)
    (kheight : ∀ x ∈ tree.height.entries, InK x) (hnumber : tree.number < 2 ^ 31) (hdepth : tree.height.entries ≠ [])
    (hhigh : tree.height.high < 64) (hvalue : tree.height.value ≤ 64) (hwords : 0 < rowWords.high)
    (hfold : ∀ ws q, Allocated q → s.values.size ≤ q.values.size → q.constants[(0 : UInt64)]? = some 0 →
      (∀ i ∈ ws, i < q.values.size) → ws.length = rowWords.high →
      Records q (fold ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0)) :
    ∃ r u b, ((«open» pool tree queries rowWords fold).run t).run s = some ((r, u), b) ∧
      Allocated b ∧ s.values.size ≤ b.values.size ∧ u.sponge = t.sponge ∧
      b.constants[(0 : UInt64)]? = some 0 ∧
      Appended { pool with nodes := r.2.nodes } r.2 tree rowWords queries queries.length b ∧
      ListBound r.1 b ∧ ZeroOffsets r.1 ∧ r.1.length = queries.length := by
  obtain ⟨⟨es, read⟩, u, entries⟩ := entries_runs pool tree queries rowWords.value t s hnumber hvalue
  obtain ⟨-, -, ⟨sponge, -, len, _, nodes⟩, -⟩ :=
    (entries_kept hs t pool tree queries rowWords.value).check entries
  dsimp only at len nodes
  let fold' : List Word → Build Val := fun ws => if ws.length = rowWords.high then fold ws else pure (.constant 0)
  have same : opening read tree queries es rowWords fold' =
      opening read tree queries es rowWords fold :=
    opening_fold_congr fun ws h => by simp [fold', h]
  have records := opening_records hs zero read tree queries es rowWords fold' hq hroot hactive hheight hrow
    kactive kheight len hne hnumber ⟨List.length_pos_iff.mpr hdepth, hhigh⟩ hwords
    fun ws q hq' sq zq hws => by
      simp only [fold']
      split
      · exact hfold ws q hq' sq zq hws (by assumption)
      · exact Records.pure hq' ⟨constant_bound 0 q, zq⟩
  rw [same] at records
  obtain ⟨r, b, opened, hb, sb, app, hr, hl, zb⟩ := records
  have run : ((«open» pool tree queries rowWords fold).run t).run s = some ((r, u), b) := by
    unfold «open»
    rw [StateT.run_bind, StateT.run_bind, entries]
    change (((liftM (opening read tree queries es rowWords fold) : Walk _).run u).run s) = _
    change ((opening read tree queries es rowWords fold).run s).bind _ = _
    rw [opened]
    rfl
  refine ⟨r, u, b, run, hb, sb, sponge, zb, ?_, hr, (open_offsets pool tree queries rowWords fold).run run,
    hl⟩
  rw [app.nodes, ← nodes, ← len]
  exact app

end VerifierCircuit.Proof.LeafClaims
