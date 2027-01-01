module

public import VerifierCircuit.Proof.FinishWhirUHeightProductsSelect
public import VerifierCircuit.Proof.FinishWhirUHeightsOpening
import VerifierCircuit.Proof.PoolField

/-! # The height entries of an opening of the pool are read by scale gates that reach its first give record

`HeightProductsReach p b` states that each cell word of each entry after entry 0 of the height one-hot of each opening
of the pool `p` has a scale gate of `b` whose output reaches a word of a record that `p` gives or a covered word. One
opening keeps it, also for its own tree (`opening_heightProducts`). The level word of an entry after entry 0 has a
depth other than zero, so it is not one, and the selection by the height one-hot reads the entry by a scale gate
(`OneHot.select_scaledRead`). The selection feeds the leaf level, which reaches the first give record as in
`opening_heights`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Merkle
open Pins.Front (build_bind)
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
  have growth {a b c : Builder} (x : RecordingGrowth a b) (y : RecordingGrowth b c) : RecordingGrowth a c :=
    growthInvariant.trans x y
  dsimp only [opening] at run
  obtain ⟨_, s₁, g₀, r₁⟩ := build_bind run
  obtain ⟨⟨nonempty, len⟩, rfl⟩ := guard_run g₀
  obtain ⟨levels, s₂, hl, r₂⟩ := build_bind r₁
  obtain ⟨hlev, rfl⟩ := option_run hl
  obtain ⟨S, s₃, sel, G₃, r₃⟩ := grow_bind (OneHot.select_ports _ _) r₂
  obtain ⟨leafLevel, s₄, mul, G₄, r₄⟩ := grow_bind (KeepsPorts.mul _ _) r₃
  obtain ⟨repeats, sb, bools, Gb, rp⟩ := grow_bind (booleans_ports _) r₄
  obtain ⟨sched, s₅, planned, Gp, r₅⟩ := grow_bind (prepare_ports _) rp
  have G₅ := growthInvariant.trans Gb Gp
  obtain ⟨⟨pool₁, before, rows, cells⟩, s₆, folded, r₆⟩ := build_bind r₅
  clear run r₁ r₂ r₃ r₄ r₅
  dsimp only at r₆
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
  have post := foldlM_post
    (fun (a : Pool × (Val × Val) × List (Val × Val) × List (Word × List Word × Val)) b =>
      RecordingGrowth s₅ b ∧ (∀ r ∈ pool.gives, r ∈ a.1.gives) ∧ a.1.openings = pool.openings)
    (fun a b => ∀ c ∈ leafLevel.cells, ∀ i ∈ c.toList, Reaches b (fun j => GiveWord a.1 j ∨ CoveredWord b j) i)
    (fun x : Val × Entry => x.1 = .constant 0 ∨ ∃ w, x.1 = .ofWord w) ?step _ ?nonempty ?selectors
    ⟨growthInvariant.refl _, fun _ => id, rfl⟩ folded
  case step =>
    intro a x hx s' t' b' ⟨G, gives, openings⟩ step
    obtain ⟨index, a₁, -, G₁, step⟩ := grow_bind (KeepsPorts.free _) step
    obtain ⟨row, a₂, -, G₂, step⟩ := grow_bind (leaf_ports _ _) step
    obtain ⟨_, a₃, -, G₃, step⟩ := grow_bind (assertEqIf_ports _ _ _) step
    obtain ⟨_, a₄, -, G₄, step⟩ := grow_bind (hf _) step
    obtain ⟨value, a₅, -, G₅, step⟩ := grow_bind (mux_ports _ _ _) step
    obtain ⟨digest, a₆, -, G₆, step⟩ := grow_bind (hashPrefix_ports _ _) step
    obtain ⟨one, a₇, add, G₇, step⟩ := grow_bind (KeepsPorts.add _ _) step
    obtain ⟨lv, a₈, mul', G₈, step⟩ := grow_bind (KeepsPorts.mul _ _) step
    obtain ⟨q, a₉, give, G₉, step⟩ := grow_bind (Pool.give_ports _ _) step
    cases step
    obtain ⟨⟨r, rfl⟩, reach⟩ := Pool.give_reaches give
    have G' := growth G₁ (growth G₂ (growth G₃ (growth G₄ (growth G₅ (growth G₆ (growth G₇ (growth G₈ G₉)))))))
    refine ⟨⟨growth G G',
      fun y hy => Array.mem_push.mpr (.inl (gives y hy)), openings⟩, fun c hc i hi => ?_⟩
    exact ((Val.mul_feeds (one_add_ne hx add) mul') c hc i hi).move G₉.gates fun j ⟨d, hd, hj⟩ => reach d hd j hj
  case nonempty =>
    obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil (fun e => nonempty (List.length_eq_zero_iff.mp
      (len ▸ List.length_eq_zero_iff.mpr e)))
    exact List.cons_ne_nil _ _
  case selectors =>
    intro x hx
    rcases List.mem_cons.mp (List.of_mem_zip hx).1 with e | e
    · exact .inl e
    · exact .inr (booleans_words bools _ e)
  obtain ⟨⟨G₆, gives₆, openings₆⟩, reach₆⟩ := post
  obtain ⟨top, b₁, -, H₁, r₇⟩ := grow_bind (keepPorts_option _) r₆
  obtain ⟨_, b₂, -, H₂, r₈⟩ := grow_bind (KeepsPorts.mul _ _) r₇
  obtain ⟨pool₂, b₃, take, H₃, r₉⟩ := grow_bind (Pool.take_ports _ _) r₈
  obtain ⟨moved, b₄, -, H₄, r₁₀⟩ := grow_bind (shuffle_ports _ _) r₉
  obtain ⟨values, b₅, -, H₅, done⟩ := grow_bind (keepPorts_list (m := Build) _ fun _ =>
    KeepsPorts.bind (KeepsPorts.assertEq _ _) fun _ => KeepsPorts.pure _) r₁₀
  cases done
  unfold Pool.take at take
  obtain ⟨_, _, -, done⟩ := build_bind take
  cases done
  have H : RecordingGrowth s₆ t := growth H₁ (growth H₂ (growth H₃ (growth H₄ H₅)))
  intro o ho
  rcases Array.mem_push.mp ho with ho | rfl
  · exact fun x hx c hc i hi =>
      (h o (openings₆ ▸ ho) x hx c hc i hi).giveGrow (growth G₃ (growth G₄ (growth G₅ (growth G₆ H)))) gives₆
  · intro x hx c hc i hi
    exact ((scaled x hx c hc i hi).move (growth G₅ G₆) fun j ⟨d, hd, hj⟩ => reach₆ d hd j hj).giveGrow H
      fun _ => id

end VerifierCircuit.Proof
