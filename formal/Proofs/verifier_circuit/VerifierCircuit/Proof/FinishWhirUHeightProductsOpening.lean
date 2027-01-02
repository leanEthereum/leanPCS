module

public import VerifierCircuit.Proof.FinishWhirUHeightProductsSelect
public import VerifierCircuit.Proof.FinishWhirUHeightsOpening
import VerifierCircuit.Proof.PoolField

/-! # The height entries of an opening of the pool are read by scale gates that reach its first give record

`HeightProductsReach p b` states that each cell word of each entry after entry 0 of the height one-hot of each opening
of the pool `p` has a scale gate of `b` whose output reaches a word of a record that `p` gives or a covered word. One
opening keeps it, also for its own tree (`opening_heightProducts`). The level word of an entry after entry 0 has a
depth other than zero, so it is not one, and the selection by the height one-hot reads the entry by a scale gate
(`OneHot.select_scaledRead`). The selection feeds the leaf level, which reaches the first give record
(`opening_leafLevel`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Merkle
attribute [local instance] growthInvariant

/-- Each cell word of each height entry after entry 0 of each opening of the pool has a scale gate whose output reaches,
through the gates of `b`, a word of a record that the pool gives or a covered word. -/
def HeightProductsReach (p : Pool) (b : Builder) : Prop :=
  ∀ o ∈ p.openings, ∀ x ∈ o.tree.height.entries.drop 1, ∀ c ∈ x.cells, ∀ i ∈ c.toList,
    ScaledRead b (fun j => GiveWord p j ∨ CoveredWord b j) i

/-- A scale read into a give record or a covered word moves to a pool that keeps the records and to a builder that
extends the recording. -/
theorem ScaledRead.giveGrow {p q : Pool} {s t : Builder} {i : Word}
    (h : ScaledRead s (fun j => GiveWord p j ∨ CoveredWord s j) i) (g : RecordingGrowth s t)
    (gives : ∀ x ∈ p.gives, x ∈ q.gives) : ScaledRead t (fun j => GiveWord q j ∨ CoveredWord t j) i :=
  h.move g fun _ h => .here (h.imp (fun ⟨x, hx, rest⟩ => ⟨x, gives x hx, rest⟩) g.covered)

/-- `HeightProductsReach` moves to a pool with fewer openings that keeps the records and to a builder that extends the
recording. -/
theorem HeightProductsReach.grow {p q : Pool} {s t : Builder} (h : HeightProductsReach p s) (g : RecordingGrowth s t)
    (openings : ∀ o ∈ q.openings, o ∈ p.openings) (gives : ∀ x ∈ p.gives, x ∈ q.gives) : HeightProductsReach q t :=
  fun o ho x hx c hc i hi => (h o (openings o ho) x hx c hc i hi).giveGrow g gives

/-- The empty pool has no opening. -/
theorem HeightProductsReach.empty (b : Builder) : HeightProductsReach {} b := fun _ h => by simp at h

/-- The level word of a depth other than zero is not one. -/
private theorem level_ne_one {n d : Nat} (tree : n < 2 ^ 31) (depth : d < 64) (d0 : d ≠ 0) :
    (g ^ (2 ^ 32 * n + d)).lane ≠ 1 := by
  intro h
  have one : g ^ (2 ^ 32 * n + d) = g ^ (2 ^ 32 * 0 + 0) := by
    rw [Nat.mul_zero, Nat.add_zero, pow_zero]
    exact congrArg K.ofLane h
  exact d0 (Pool.levelWord_inj (by omega) (by omega) (by omega) (by omega) one).2

/-- One opening of an active tree keeps `HeightProductsReach`, also for its own tree, where the entries of its height
one-hot are allocated and the fold of a row extends the recording. -/
theorem opening_heightProducts {s t : Builder} {pool : Pool} {tree : Tree} {queries : List Val}
    {entries : List Entry} {rowWords : OneHot} {fold : List Word → Build Val}
    {out : List Val × Pool} (hf : ∀ ws, KeepsPorts (fold ws)) (active : tree.active ≠ .constant 0)
    (height : OneHotBound tree.height s) (h : HeightProductsReach pool s)
    (run : (opening pool tree queries entries rowWords fold).run s = some (out, t)) :
    HeightProductsReach out.2 t := by
  obtain ⟨levels, S, leafLevel, s₃, s₄, hlev, sel, mul, G, G₄, G', gives, ⟨cells, openings⟩, leaf⟩ :=
    opening_leafLevel hf run
  obtain ⟨levelsEq, bounds⟩ := levels_eq hlev
  have scaled : ∀ x ∈ tree.height.entries.drop 1, ∀ c ∈ x.cells, ∀ i ∈ c.toList,
      ScaledRead s₄ (fun j => ∃ d ∈ leafLevel.cells, j ∈ d.toList) i := by
    intro x hx c hc i hi
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have lengths : levels.length = tree.height.entries.length := by
      rw [levelsEq, List.length_map, List.length_range']
    simp only [List.length_drop] at hk
    obtain ⟨constants, nd⟩ := levels_distinct List.nodup_range' bounds
    rw [← levelsEq] at constants nd
    have at1 : k + 1 < (tree.height.entries.zip levels).length := by simp [lengths]; omega
    have pair := List.getElem_mem at1
    have depth : tree.height.low + (k + 1) ∈ List.range' tree.height.low tree.height.entries.length :=
      List.mem_range'_1.mpr ⟨by omega, by omega⟩
    obtain ⟨tb, db⟩ := bounds _ depth
    have l1 : (tree.height.entries.zip levels)[k + 1].2.offset.c0.lane ≠ 1 := by
      simp only [List.getElem_zip, levelsEq, List.getElem_map, List.getElem_range', Nat.one_mul]
      exact level_ne_one tb db (by omega)
    have entry : (tree.height.entries.zip levels)[k + 1].1 = (tree.height.entries.drop 1)[k] := by
      simp [List.getElem_zip]
    exact ((OneHot.select_scaledRead sel height constants nd (by omega) _ pair l1 c (entry ▸ hc) i hi).move
      G₄ fun _ h => .here h).feeds (Val.mul_feeds active mul)
  intro o ho
  rw [openings] at ho
  rcases Array.mem_push.mp ho with ho | rfl
  · exact fun x hx c hc i hi => (h o ho x hx c hc i hi).giveGrow G gives
  · intro x hx c hc i hi
    exact (scaled x hx c hc i hi).move G' fun j ⟨d, hd, hj⟩ => leaf d hd j hj

end VerifierCircuit.Proof
