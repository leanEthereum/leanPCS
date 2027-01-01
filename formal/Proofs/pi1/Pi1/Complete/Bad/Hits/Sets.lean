-- New here: the bad edges of π1's degenerate `β`, and their count.
module

public import Pi1.Complete.Bad.Hits.Window
public import Pi1.Complete.Bad.Defs
public import Pi1.Complete.Core.Rel.Bad
public import PcsUse.Rate.Fresh

/-!
# The bad edges of the degenerate `β`

The bus draw hashes one block (`104` bytes, below the `136`-byte rate: the state, the six counts, `C1`'s root): the
permutation's input is the block of the message (`blockOf`,
`spongeStateWith_single`). The output's rate holds the challenges (`chalsOfState`). The bad edges:

* **`BetaEdge bind program`**: the input is the block of a `104`-byte message (a bus message: the state, the six
  counts, `C1`'s root at bytes `64 … 104`), the trace the older edges bind to that root
  (`bind`, a parameter: what the binding argument provides) is `T`, and the output's first two challenges `[c, β]`
  make a pulled tuple's fingerprint of `T`, or the initial state's, vanish at `α = c, c², c⁴, c⁸` (`betaPairs`,
  `Core.badBeta_subset`); empty for a trace of more than `2^30` pulled tuples.

**`sparse_betaEdge`**: the `β` edges are sparse with `2^1438` (`2^1438` outputs an input; at most `2^960` inputs an
output). A state's capacity (`capOf`) is what absorbing a block keeps; the inputs whose capacity is one of `L` older
outputs' are at most `L · 2^1088` (`cardLe_capIn`).
-/

@[expose] public section

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

namespace Pi1.Complete.Bad

open LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanPcs.Protocol LeanPcs.Field LeanVM.Protocol
open LeanVM.Semantics (KeccakState)
open Spec.Pi1 Spec.Pi1.Prover PcsUse.Rate

/-! ## One block -/

/-- **The permutation's input on a message of one block** from the zero state (`absorbBlockWith` of its padded
block). -/
def blockOf (data : Spec.Bytes) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 17 then
    LeanVM.Semantics.Keccak.lane (Vector.replicate 25 0) i ^^^
      littleEndianLane (Spec.Chain.spongePadBlock Spec.Chain.chainDomain data) i
  else LeanVM.Semantics.Keccak.lane (Vector.replicate 25 0) i

/-- **A message of one block is hashed by one call**, on its block. -/
theorem spongeStateWith_single {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (data : Spec.Bytes)
    (h : data.length < rate) : Spec.Chain.spongeStateWith π Spec.Chain.chainDomain data = π (blockOf data) := by
  unfold Spec.Chain.spongeStateWith
  rw [Nat.div_eq_of_lt h]
  rfl

/-- The blocks of the messages of `n` bytes are at most `256^n`. -/
theorem cardLe_blockOf (n : ℕ) : CardLe (fun x ↦ ∃ data : Spec.Bytes, data.length = n ∧ x =
    blockOf data) (256 ^ n) := by
  classical
  intro s hs
  have hsub : s ⊆ (Finset.univ : Finset (Vector UInt8 n)).image fun v ↦ blockOf v.toList := by
    intro x hx
    obtain ⟨data, hl, rfl⟩ := hs x hx
    exact Finset.mem_image.mpr ⟨⟨data.toArray, by simp [hl]⟩, Finset.mem_univ _, by simp⟩
  calc s.card ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Vector UInt8 n)).card := Finset.card_image_le
    _ = 256 ^ n := by rw [Finset.card_univ, Common.card_vector_uInt8]

/-! ## The bad challenges -/

/-- The degenerate `β`s at a bus challenge `c` (`badBeta_subset`'s set). -/
def betaSet (trace : Trace) (program : Spec.KeccakVm.Program) (c : E) : Finset E :=
  ((Core.stateTuple 1 :: Core.pulledTuples trace program).map
    (Core.fingerprint (Spec.Pi1.Prover.eqTableE (busSquares c 4)) 0)).toFinset

/-- **The degenerate pairs `[c, β]`** of a trace, if it has at most `2^30` pulled tuples. -/
noncomputable def betaPairs (trace : Trace) (program : Spec.KeccakVm.Program) : Finset (List E) :=
  if (Core.pulledTuples trace program).length + 1 ≤ 2 ^ 30 then
    (Finset.univ : Finset E).biUnion fun c ↦ (betaSet trace program c).image fun β ↦ [c, β]
  else ∅

theorem card_betaPairs (trace : Trace) (program : Spec.KeccakVm.Program) :
    (betaPairs trace program).card ≤ 2 ^ 192 * 2 ^ 30 := by
  unfold betaPairs
  split
  next h =>
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ 30) fun c _ ↦ ?_).trans ?_
    · exact Finset.card_image_le.trans ((Core.badBeta_card trace program _).trans h)
    · rw [Finset.card_univ, LeanVM.Parameters.E.card, smul_eq_mul]
  · simp

/-- A degenerate `β` makes a degenerate pair. -/
theorem mem_betaPairs {trace : Trace} {program : Spec.KeccakVm.Program} {c β : E}
    (hs : (Core.pulledTuples trace program).length + 1 ≤ 2 ^ 30)
    (h : Core.BadBeta trace program (busSquares c 4) β) : [c, β] ∈ betaPairs trace program := by
  unfold betaPairs
  simp only [hs, ↓reduceIte]
  exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_image.mpr ⟨β, Core.badBeta_subset _ _ _ _ h, rfl⟩⟩

/-! ## The bad edges -/

/-- The first `n` bytes of a block (its rate's bytes, little-endian lanes): the message a block of `n ≤ 136` bytes
holds. -/
def blockData (n : ℕ) (x : KeccakState) : Spec.Bytes := (Spec.rateBytes x).take n

theorem length_blockData {n : ℕ} (hn : n ≤ 136) (x : KeccakState) : (blockData n x).length = n := by
  simp [blockData, hn]

/-- `C1`'s root in a bus message: its bytes `64 … 104` (after the state's `40` bytes and the six counts' `24`). -/
def busRoot (data : Spec.Bytes) : Spec.Bytes := (data.drop 64).take 40

/-- **A bad `β` edge**: the block of a `104`-byte message (its own first `104` bytes) whose output's `[c, β]` are
degenerate for the trace the older edges bind to the message (its root `busRoot`, its row counts). -/
def BetaEdge (bind : Common.PermutationEdges KeccakState → Spec.Bytes → Option Trace)
    (program : Spec.KeccakVm.Program) : EdgeBad := fun E x y ↦
  x = blockOf (blockData 104 x) ∧ ∃ trace, bind E (blockData 104 x) = some trace ∧
    chalsOfState 2 y ∈ betaPairs trace program

/-- **A state's capacity** (lanes `17 … 24`, on the kit's lanes): what absorbing a block keeps of the state before. -/
def capOf (x : KeccakState) : Common.KCap := (pcsKit.state x).2

/-- The blocks of `n`-byte messages, as `blockOf` of their own bytes, are at most `2^(8n)`. -/
theorem cardLe_block {n : ℕ} (hn : n ≤ 136) :
    CardLe (fun x ↦ x = blockOf (blockData n x)) (2 ^ (8 * n)) := by
  refine (CardLe.of_imp (cardLe_blockOf n) fun x hx ↦ ⟨blockData n x, length_blockData hn x, hx⟩).mono ?_
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- The bad `β` edges have at most `2^1438` bad points at each end. -/
theorem sparse_betaEdge (bind : Common.PermutationEdges KeccakState → Spec.Bytes → Option Trace)
    (program : Spec.KeccakVm.Program) : Sparse (BetaEdge bind program) (2 ^ 1438) := by
  constructor
  · intro E x
    by_cases hx : ∃ trace, bind E (blockData 104 x) = some trace
    · obtain ⟨trace, ht⟩ := hx
      refine CardLe.of_imp ((cardLe_chals (count := 2) (by norm_num) (betaPairs trace program)).mono ?_) ?_
      · calc (betaPairs trace program).card * 2 ^ (1600 - 192 * 2) ≤ 2 ^ 192 * 2 ^ 30 * 2 ^ 1216 :=
              Nat.mul_le_mul_right _ (card_betaPairs trace program)
          _ = 2 ^ 1438 := by rw [← pow_add, ← pow_add]
      · rintro y ⟨-, trace', ht', hy⟩
        rw [ht] at ht'
        cases ht'
        exact hy
    · exact cardLe_of_empty (fun y ⟨_, trace, ht, _⟩ ↦ hx ⟨trace, ht⟩) _
  · intro E y
    exact (CardLe.of_imp (cardLe_block (n := 104) (by norm_num)) fun x h ↦ h.1).mono
      (Nat.pow_le_pow_right (by norm_num) (by norm_num))

open Classical in
/-- **The inputs whose capacity is one of `L` older outputs'** are at most `L · 2^1088` (a rate block and one of the
capacities). -/
theorem cardLe_capIn (E : Common.PermutationEdges KeccakState) :
    CardLe (fun x ↦ ∃ e ∈ E, capOf x = capOf e.2) (E.length * 2 ^ 1088) := by
  intro s hs
  have hsub : s.map pcsKit.state.toEmbedding ⊆
      (Finset.univ : Finset RateAns) ×ˢ (E.map fun e ↦ capOf e.2).toFinset := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨e, he, hc⟩ := hs x hx
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, ?_⟩)⟩
    exact hc.symm
  calc s.card = (s.map pcsKit.state.toEmbedding).card := (Finset.card_map _).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ = 2 ^ 1088 * (E.map fun e ↦ capOf e.2).toFinset.card := by
        rw [Finset.card_product, Finset.card_univ, card_rateAns]
    _ ≤ 2 ^ 1088 * E.length :=
        Nat.mul_le_mul_left _ ((List.toFinset_card_le _).trans (by rw [List.length_map]))
    _ = E.length * 2 ^ 1088 := Nat.mul_comm _ _

/-- A larger count, edge count by edge count. -/
theorem SparseLen.mono {B : EdgeBad} {a b : ℕ → ℕ} (h : SparseLen B a) (hab : ∀ L, a L ≤ b L) : SparseLen B b :=
  ⟨fun E x ↦ (h.1 E x).mono (hab _), fun E y ↦ (h.2 E y).mono (hab _)⟩

end Pi1.Complete.Bad

end
