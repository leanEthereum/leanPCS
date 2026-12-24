-- New here: the bad edges of π1's degenerate challenges, and their counts.
module

public import Pi1.Complete.Bad.Hits.Window
public import Pi1.Complete.Bad.Defs
public import Pi1.Complete.Core.Rel.Bad
public import Pi1.Sound.Rate.Fresh

/-!
# The bad edges of the degenerate challenges

The bus draw hashes one block (`120` bytes, below the `136`-byte rate: the state, the six counts, `C1`'s root and
its out-of-domain answer): the permutation's input is the block of the message (`blockOf`,
`keccakStateWith_single`). The point draw hashes `1632` bytes (the state, Flock's `64` slices, `C2`'s root and its
out-of-domain answer), twelve blocks: its last call's input keeps the capacity of the call before, an older edge's
output. Each output's rate holds the challenges (`chalsOfState`). The bad edges:

* **`BetaEdge bind program`**: the input is the block of a `120`-byte message (a bus message: the state, the six
  counts, `C1`'s root at bytes `56 … 96`, its out-of-domain answer), the trace the older edges bind to that root
  (`bind`, a parameter: what the binding argument provides) is `T`, and the output's first two challenges `[c, β]`
  make a pulled tuple's fingerprint of `T`, or the initial state's, vanish at `α = c, c², c⁴, c⁸` (`betaPairs`,
  fork R's `Core.badBeta_subset`); empty for a trace of more than `2^30` pulled tuples;
* **`TEdge shape`**: the input's capacity is an older edge's output's (`capOf`: the last block of a sponge chain),
  and the output's first challenge `t` is a point of `V_R`, `R = tDigits shape` (fork R3's `Core.BadT`); empty
  when `R > 26`.

**`sparse_betaT`**: their union is sparse with `2^1439 + L · 2^1088`, `L` the older edges (`SparseLen`; `2^1438`
outputs for `β`, `2^1434` for `t`; at most `2^960` inputs for `β`, `L · 2^1088` for `t`: a rate block and one of
the `L` capacities), so `Pr_someBad_le_len` charges it `(Q + C) / 2^160` and `(Q + C)² · 2^1088 / 2^1599`.
-/

@[expose] public section

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

set_option exponentiation.threshold 2048

namespace Pi1.Complete.Bad

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs Pi1.Sound.Rate

/-! ## One block -/

/-- **The permutation's input on a message of one block** from the zero state (`absorbBlockWith` of its padded
block). -/
def blockOf (data : Spec.Bytes) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 17 then
    Keccak.lane (Vector.replicate 25 0) i ^^^ littleEndianLane (padBlock data) i
  else Keccak.lane (Vector.replicate 25 0) i

/-- **A message of one block is hashed by one call**, on its block. -/
theorem keccakStateWith_single {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (data : Spec.Bytes)
    (h : data.length < rate) : Spec.keccakStateWith π data = π (blockOf data) := by
  unfold Spec.keccakStateWith
  rw [Nat.div_eq_of_lt h]
  rfl

/-- The blocks of the messages of `n` bytes are at most `256^n`. -/
theorem cardLe_blockOf (n : ℕ) : CardLe (fun x ↦ ∃ data : Spec.Bytes, data.length = n ∧ x = blockOf data) (256 ^ n) := by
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

/-- The degenerate `β`s at a bus challenge `c` (fork R's `badBeta_subset`'s set). -/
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
  · rename_i h
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ 30) fun c _ ↦ ?_).trans ?_
    · exact Finset.card_image_le.trans ((Core.badBeta_card trace program _).trans h)
    · rw [Finset.card_univ, LeanVM.Protocol.card_E, smul_eq_mul]
  · simp

/-- A degenerate `β` makes a degenerate pair. -/
theorem mem_betaPairs {trace : Trace} {program : Spec.KeccakVm.Program} {c β : E}
    (hs : (Core.pulledTuples trace program).length + 1 ≤ 2 ^ 30)
    (h : Core.BadBeta trace program (busSquares c 4) β) : [c, β] ∈ betaPairs trace program := by
  unfold betaPairs
  simp only [hs, ↓reduceIte]
  exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_image.mpr ⟨β, Core.badBeta_subset _ _ _ _ h, rfl⟩⟩

/-- **The degenerate points `[t]`** of a shape, if `tDigits shape ≤ 26`. -/
def tPoints (shape : Spec.Pi1.Shape) : Finset (List E) :=
  if Core.tDigits shape ≤ 26 then
    ((Finset.range (2 ^ Core.tDigits shape)).image fun j ↦ ofK (Spec.Membership.point j)).image fun t ↦ [t]
  else ∅

theorem card_tPoints (shape : Spec.Pi1.Shape) : (tPoints shape).card ≤ 2 ^ 26 := by
  unfold tPoints
  split
  · rename_i h
    exact Finset.card_image_le.trans ((Core.badT_card shape).trans (Nat.pow_le_pow_right (by norm_num) h))
  · simp

theorem mem_tPoints {shape : Spec.Pi1.Shape} {t : E} (hs : Core.tDigits shape ≤ 26) (h : Core.BadT shape t) :
    [t] ∈ tPoints shape := by
  unfold tPoints
  simp only [hs, ↓reduceIte]
  exact Finset.mem_image.mpr ⟨t, Core.badT_subset shape t h, rfl⟩

/-! ## The bad edges -/

/-- The first `n` bytes of a block (its rate's bytes, little-endian lanes): the message a block of `n ≤ 136` bytes
holds. -/
def blockData (n : ℕ) (x : KeccakState) : Spec.Bytes := (Spec.rateBytes x).take n

theorem length_rateBytes' (s : KeccakState) : (Spec.rateBytes s).length = 136 := by
  simp [Spec.rateBytes, PcsUse.length_wordBytes]

theorem length_blockData {n : ℕ} (hn : n ≤ 136) (x : KeccakState) : (blockData n x).length = n := by
  simp [blockData, hn]

/-- `C1`'s root in a bus message: its bytes `56 … 96` (after the state's `32` bytes and the six counts' `24`). -/
def busRoot (data : Spec.Bytes) : Spec.Bytes := (data.drop 56).take 40

/-- **A bad `β` edge**: the block of a `120`-byte message (its own first `120` bytes) whose output's `[c, β]` are
degenerate for the trace the older edges bind to the message's root (`busRoot`). -/
def BetaEdge (bind : Common.PermutationEdges KeccakState → Spec.Bytes → Option Trace)
    (program : Spec.KeccakVm.Program) : EdgeBad := fun E x y ↦
  x = blockOf (blockData 120 x) ∧ ∃ trace, bind E (busRoot (blockData 120 x)) = some trace ∧
    chalsOfState 2 y ∈ betaPairs trace program

/-- **A state's capacity** (lanes `17 … 24`, on the kit's lanes): what absorbing a block keeps of the state before. -/
def capOf (x : KeccakState) : Common.KCap := (pcsKit.state x).2

/-- **A bad `t` edge**: an input whose capacity is an older edge's output's (the last block of a sponge chain), its
output's `t` degenerate for the shape. -/
def TEdge (shape : Spec.Pi1.Shape) : EdgeBad := fun E x y ↦
  (∃ e ∈ E, capOf x = capOf e.2) ∧ chalsOfState 1 y ∈ tPoints shape

/-- The bad edges of a deployment: `β`'s or `t`'s. -/
def BetaTEdge (bind : Common.PermutationEdges KeccakState → Spec.Bytes → Option Trace) (deployment : Deployment) :
    EdgeBad := fun E x y ↦ BetaEdge bind deployment.program E x y ∨ TEdge deployment.shape E x y

/-- The blocks of `n`-byte messages, as `blockOf` of their own bytes, are at most `2^(8n)`. -/
theorem cardLe_block {n : ℕ} (hn : n ≤ 136) :
    CardLe (fun x ↦ x = blockOf (blockData n x)) (2 ^ (8 * n)) := by
  refine (CardLe.of_imp (cardLe_blockOf n) fun x hx ↦ ⟨blockData n x, length_blockData hn x, hx⟩).mono ?_
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]

theorem sparse_betaEdge (bind : Common.PermutationEdges KeccakState → Spec.Bytes → Option Trace)
    (program : Spec.KeccakVm.Program) : Sparse (BetaEdge bind program) (2 ^ 1438) := by
  constructor
  · intro E x
    by_cases hx : ∃ trace, bind E (busRoot (blockData 120 x)) = some trace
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
    exact (CardLe.of_imp (cardLe_block (n := 120) (by norm_num)) fun x h ↦ h.1).mono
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

theorem sparse_tEdge (shape : Spec.Pi1.Shape) : SparseLen (TEdge shape) fun L ↦ 2 ^ 1434 + L * 2 ^ 1088 := by
  constructor
  · intro E x
    refine CardLe.of_imp ((cardLe_chals (count := 1) (by norm_num) (tPoints shape)).mono ?_) fun y h ↦ h.2
    calc (tPoints shape).card * 2 ^ (1600 - 192 * 1) ≤ 2 ^ 26 * 2 ^ 1408 :=
          Nat.mul_le_mul_right _ (card_tPoints shape)
      _ = 2 ^ 1434 := by rw [← pow_add]
      _ ≤ _ := Nat.le_add_right _ _
  · intro E y
    exact (CardLe.of_imp (cardLe_capIn E) fun x h ↦ h.1).mono (Nat.le_add_left _ _)

/-- A larger count, edge count by edge count. -/
theorem SparseLen.mono {B : EdgeBad} {a b : ℕ → ℕ} (h : SparseLen B a) (hab : ∀ L, a L ≤ b L) : SparseLen B b :=
  ⟨fun E x ↦ (h.1 E x).mono (hab _), fun E y ↦ (h.2 E y).mono (hab _)⟩

/-- **The bad `β` and `t` edges are sparse with `2^1439 + L · 2^1088`.** -/
theorem sparse_betaT (bind : Common.PermutationEdges KeccakState → Spec.Bytes → Option Trace)
    (deployment : Deployment) : SparseLen (BetaTEdge bind deployment) fun L ↦ 2 ^ 1439 + L * 2 ^ 1088 :=
  ((sparse_betaEdge bind deployment.program).len.or (sparse_tEdge deployment.shape)).mono fun L ↦ by
    have : (2 : ℕ) ^ 1438 + 2 ^ 1434 ≤ 2 ^ 1439 := by norm_num
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_right this _

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.sparse_betaT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.sparse_betaT

/-- info: 'Pi1.Complete.Bad.keccakStateWith_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.keccakStateWith_single
