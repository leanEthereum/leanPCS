module

public import Pi1.Proof.WitnessSetup
public import Pi1.Proof.Parts.Pi1
public import Pi1.Proof.PagesLayout

/-!
# The shape of π1's setup

A setup of `Setup.new` has four masks and four operands, the fifty raw lanes of `C1` after the tables, the columns of
the gate table and of the lanes outside `C2`, and copy blocks with the heights of the gate table and of the lanes
(**`setupShape`**).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The facts of a layout that π1's checks before the tail read. -/
structure SetupShape (L : Layout) : Prop where
  masks : L.masks.length = 4
  operands : L.operands.length = 4
  raw : ∀ l < 50, L.raw.getD l default =
    ⟨c1, L.packs.bWords + l * L.packs.calls, L.packs.log + 4⟩
  notInC2 : ∀ c ∈ L.operands.flatten ++ L.masks ++ L.lanes ++ L.raw, c.stack ≠ c2
  gateBlock : ∃ X ∈ L.blocks, X.vars = L.gateVars
  laneBlock : ∃ X ∈ L.blocks, X.vars = L.packs.log + 4

theorem stack_of_mem_place {st start : ℕ} {sizes : List ℕ} {c : Column} (h : c ∈ (place st start sizes).1) :
    c.stack = st := by
  obtain ⟨hlen, hk, -⟩ := place_spec st start sizes
  obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp h
  have := (hk k (hlen ▸ hk')).1
  rwa [getElem!_pos _ k hk'] at this

theorem stack_getElem!_place {st start : ℕ} (sizes : List ℕ) (hst : st ≠ c2) (k : ℕ) :
    (place st start sizes).1[k]!.stack ≠ c2 := by
  by_cases hk : k < (place st start sizes).1.length
  · rw [getElem!_pos _ k hk, stack_of_mem_place (List.getElem_mem hk)]
    exact hst
  · rw [getElem!_neg _ k hk]
    decide

theorem varsAt_blocksOf (c : Spec.VerifierCircuit.Circuit) (bytecode : List UInt64) {x : ℕ} (hx : x < 61) :
    ∃ X ∈ blocksOf c bytecode, X.vars = varsAt c x := by
  have hlen : (blockVars c).length = 61 := by
    simp only [blockVars, copyLists_length, List.map_take, List.length_take, List.length_map, allLists_length,
      Nat.reduceLeDiff, inf_of_le_left]
  refine ⟨_, List.mem_map_of_mem (List.mem_range.mpr (hlen ▸ hx)), ?_⟩
  show (blockVars c)[x]! = varsAt c x
  rw [blockVars, copyLists_length, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hx,
    allLists_getElem? c (by omega)]
  rfl

theorem SetupShape.raw_vars {L : Layout} (h : SetupShape L) (hlen : L.raw.length = 50) :
    ∀ c ∈ L.raw, c.vars = L.packs.log + 4 := fun c hc ↦ by
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hc
  have := h.raw l (hlen ▸ hl)
  rw [List.getD_eq_getElem _ _ hl] at this
  rw [this]

/-- **The shape of a setup of `Setup.new`.** -/
theorem setupShape {c : Spec.VerifierCircuit.Circuit} {bytecode : List UInt64} {shape root : Spec.Bytes} {s : Setup}
    (h : Setup.new c bytecode shape root = some s) : SetupShape s.layout := by
  obtain ⟨-, -, -, rfl⟩ := setup_new c bytecode h
  show SetupShape (layoutOf c bytecode root)
  have hc1 (x : Column) (hx : x ∈ (c1Placed c).1) : x.stack ≠ c2 := by
    rw [stack_of_mem_place hx]; decide
  refine ⟨by simp only [layoutOf, List.length_map, List.length_range], by
    simp only [layoutOf, List.length_map, List.length_range], fun l hl ↦ ?_, fun x hx ↦ ?_,
    ?_, ?_⟩
  rotate_left 2
  · simp only [layoutOf]
    obtain ⟨X, hX, hv⟩ := varsAt_blocksOf c bytecode (x := 0) (by norm_num)
    simp only [varsAt, Nat.ofNat_pos, ↓reduceIte] at hv
    exact ⟨X, hX, hv⟩
  · simp only [layoutOf]
    obtain ⟨X, hX, hv⟩ := varsAt_blocksOf c bytecode (x := 4) (by norm_num)
    simp only [varsAt, Nat.lt_irrefl, Nat.reduceLT, ↓reduceIte] at hv
    exact ⟨X, hX, hv⟩
  · simp only [layoutOf, rawOf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show l < Spec.Pi1.ports by simp only [Spec.Pi1.ports, Nat.reduceMul]; omega),
      Option.map_some, Option.getD_some]
    rw [Nat.shiftLeft_eq, Keccak.Packs.calls, Keccak.pack, show 16 = 2 ^ 4 by rfl, ← pow_add, add_comm 4]
  · simp only [layoutOf, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range, rawOf] at hx
    rcases hx with ((⟨_, ⟨k, -, rfl⟩, hx⟩ | ⟨k, -, rfl⟩) | hx) | ⟨l, -, rfl⟩
    · exact hc1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    · exact stack_getElem!_place _ (by decide) _
    · exact hc1 x (List.mem_of_mem_take hx)
    · exact Nat.zero_ne_one

/-- **An overflow table of a setup of `Setup.new` has a page of at least eight packs.** -/
theorem packs_log_of_new {c : Spec.VerifierCircuit.Circuit} {bytecode : List UInt64} {shape root : Spec.Bytes}
    {s : Setup} (h : Setup.new c bytecode shape root = some s) : s.layout.packs.overflow → 3 ≤ s.layout.packs.log := by
  obtain ⟨-, -, -, rfl⟩ := setup_new c bytecode h
  exact three_le_log_forCalls _

end Pi1.Proof

end
