module

public import VerifierCircuit.Proof.WhirOpeningUOpenEntries
public import VerifierCircuit.Proof.WhirOpeningURecords

open LeanPCS

/-! # The records of one universal Merkle opening

For any hints, the universal opening (`Universal.Merkle.open`, the entries and then the opening) records from an
allocated builder that caches the constant zero (`open_records`). The entries change the pool only in its nodes, so
the opening appends its records to the pool with the nodes of the end. The fold takes only leaves of `leafWords`
words (`opening_fold_congr`), so it needs to record only on these.
-/

@[expose] public section

namespace VerifierCircuit.Proof.LeafClaims

open Spec.Field Spec.VerifierCircuit

/-- The universal opening records for any hints. It keeps the sponge and the constant zero, appends one opening to the
pool after the nodes that its entries read, and returns a value with offset zero for each query slot. -/
theorem open_records {s : Builder} {t : Transcript} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree) (queries : List Val) (rowWords : OneHot)
    (leafWords : Nat) (fold : List Word → Build Val)
    (hq : ListBound queries s) (hne : queries ≠ []) (hroot : Bounded tree.root s) (hactive : ValBound tree.active s)
    (hheight : OneHotBound tree.height s) (hrow : OneHotBound rowWords s) (kactive : InK tree.active)
    (kheight : ∀ x ∈ tree.height.entries, InK x) (hnumber : tree.number < 2 ^ 31) (hdepth : tree.height.entries ≠ [])
    (hhigh : tree.height.high < 64) (hvalue : tree.height.value ≤ 64) (hwords : 0 < rowWords.high)
    (hleaf : rowWords.high ≤ leafWords) (fits : rowWords.value ≤ leafWords)
    (hfold : ∀ ws q, Allocated q → s.values.size ≤ q.values.size → q.constants[(0 : UInt64)]? = some 0 →
      (∀ i ∈ ws, i < q.values.size) → ws.length = leafWords →
      Records q (fold ws) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0)) :
    ∃ r u b, ((Universal.Merkle.open pool tree queries rowWords leafWords fold).run t).run s = some ((r, u), b) ∧
      Allocated b ∧ s.values.size ≤ b.values.size ∧ u.sponge = t.sponge ∧
      b.constants[(0 : UInt64)]? = some 0 ∧
      Appended { pool with nodes := r.2.nodes } r.2 tree rowWords queries queries.length b ∧
      ListBound r.1 b ∧ ZeroOffsets r.1 ∧ r.1.length = queries.length := by
  obtain ⟨⟨es, read⟩, u, entries⟩ := entries_runs pool tree queries rowWords.value leafWords t s hnumber hvalue
  obtain ⟨-, -, ⟨sponge, -, len, leaves, nodes⟩, -⟩ :=
    (entries_kept hs t pool tree queries rowWords.value leafWords fits).check entries
  dsimp only at len leaves nodes
  let fold' : List Word → Build Val := fun ws => if ws.length = leafWords then fold ws else pure (.constant 0)
  have same : Universal.Merkle.opening read tree queries es rowWords leafWords fold' =
      Universal.Merkle.opening read tree queries es rowWords leafWords fold :=
    opening_fold_congr leaves fun ws h => by simp [fold', h]
  have records := opening_records hs zero read tree queries es rowWords leafWords fold' hq hroot hactive hheight hrow
    kactive kheight len hne hnumber ⟨List.length_pos_iff.mpr hdepth, hhigh⟩ ⟨hwords, hleaf⟩
    fun ws q hq' sq zq hws => by
      simp only [fold']
      split
      · exact hfold ws q hq' sq zq hws (by assumption)
      · exact Records.pure hq' ⟨constant_bound 0 q, zq⟩
  rw [same] at records
  obtain ⟨r, b, opening, hb, sb, app, hr, hl, zb⟩ := records
  have run : ((Universal.Merkle.open pool tree queries rowWords leafWords fold).run t).run s = some ((r, u), b) := by
    unfold Universal.Merkle.open
    rw [StateT.run_bind, StateT.run_bind, entries]
    change (((liftM (Universal.Merkle.opening read tree queries es rowWords leafWords fold) : Walk _).run u).run s) = _
    change ((Universal.Merkle.opening read tree queries es rowWords leafWords fold).run s).bind _ = _
    rw [opening]
    rfl
  refine ⟨r, u, b, run, hb, sb, sponge, zb, ?_, hr, (open_offsets pool tree queries rowWords leafWords fold).run run,
    hl⟩
  rw [app.nodes, ← nodes, ← len]
  exact app

end VerifierCircuit.Proof.LeafClaims
