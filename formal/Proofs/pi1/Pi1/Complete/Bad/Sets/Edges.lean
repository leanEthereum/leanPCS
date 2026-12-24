-- New here: π1's bad edges, and their counts.
module

public import Pi1.Complete.Bad.Sets.Window
public import Pi1.Complete.Bad.Sets.Block
public import Pi1.Complete.Bad.Sets.Pulled

/-!
# π1's bad edges

The degenerate challenges are decided by one call of the permutation each, on a single block with zero capacity
(`Block.lean`), its answer's lanes giving the challenges (`Window.lean`):

* **`BadTEdge T`**: the point draw's input (`96` bytes: the state, `C2`'s root and its out-of-domain answer) and an
  answer whose first challenge `t` lies in `T` (the degenerate `t` of the shape, `badTSet`, at most `2^30`);
* **`BadBetaEdge program traceOfRoot`**: the bus draw's input (`120` bytes: the state, the six counts, `C1`'s root
  and its out-of-domain answer), the trace `traceOfRoot` gives for the older edges and the root the input holds
  (`rootOfBlock`: the block's bytes `56 … 96`), fewer than `2^30` pulled tuples in it, and an answer whose challenges
  `c` (lanes `1 … 3`) and `β` (lanes `4 … 6`) make `β` degenerate for that trace at `α = c, c², c⁴, c⁸`
  (`Core.BadBeta`). `traceOfRoot` is any function of the older edges and the root: the count holds for each.

Each is sparse with `2^1438` (`sparse_badT`, `sparse_badBeta`): given the input, the answers with a bad challenge
are at most `|T| · 2^1408`, resp. `2^30 · 2^1408` (the other `22` lanes free, the challenge's three lanes one of
the bad values, `β`'s bad values fixed by `c`'s lanes); given the answer, the inputs are single blocks, at most
`2^768`, resp. `2^960`. Together (`sparse_degenerate`): `2^1439`, what `badBound_of_hits` takes.
-/

@[expose] public section

namespace Pi1.Complete.Bad

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1 Common

/-- The root a bus draw's block holds: its bytes `56 … 96` (after the state's `32` and the counts' `24`). -/
def rootOfBlock (x : KeccakState) : Bytes := ((rateBytes x).drop 56).take 40

/-- **The point draw's bad edges**: a `96`-byte block, its answer's `t` in `T`. -/
def BadTEdge (T : Finset E) : EdgeBad := fun _ x y ↦ BlockInput 96 x ∧ challengeAt (rateBytes y) 0 ∈ T

/-- **The bus draw's bad edges**: a `120`-byte block, the trace of its root (`traceOfRoot` of the older edges),
fewer than `2^30` pulled tuples in it, and its answer's `β` degenerate at its answer's `c`. -/
def BadBetaEdge (program : Spec.KeccakVm.Program)
    (traceOfRoot : PermutationEdges KeccakState → Bytes → Option Trace) : EdgeBad := fun E x y ↦
  BlockInput 120 x ∧ ∃ trace, traceOfRoot E (rootOfBlock x) = some trace ∧
    (Core.pulledTuples trace program).length + 1 ≤ 2 ^ 30 ∧
    Core.BadBeta trace program (busSquares (challengeAt (rateBytes y) 0) 4) (challengeAt (rateBytes y) 1)

/-- The lanes other than `t`'s: `0`, `4 … 24`. -/
def restT (y : KeccakState) : Fin 22 → UInt64 := fun i ↦ Keccak.lane y (if i.val = 0 then 0 else i.val + 3)

/-- The lanes other than `β`'s: `0 … 3`, `7 … 24`. -/
def restB (y : KeccakState) : Fin 22 → UInt64 := fun i ↦ Keccak.lane y (if i.val < 4 then i.val else i.val + 3)

theorem lane_restT {y y' : KeccakState} (h : restT y = restT y') {j : Nat} (hj : j < 25) (h0 : j = 0 ∨ 4 ≤ j) :
    Keccak.lane y j = Keccak.lane y' j := by
  rcases h0 with rfl | h4
  · exact congrFun h ⟨0, by norm_num⟩
  · have := congrFun h ⟨j - 3, by omega⟩
    simp only [restT, show j - 3 ≠ 0 by omega, ↓reduceIte, show j - 3 + 3 = j by omega] at this
    exact this

theorem lane_restB {y y' : KeccakState} (h : restB y = restB y') {j : Nat} (hj : j < 25) (h0 : j < 4 ∨ 7 ≤ j) :
    Keccak.lane y j = Keccak.lane y' j := by
  rcases h0 with h4 | h7
  · have := congrFun h ⟨j, by omega⟩
    simpa [restB, h4] using this
  · have := congrFun h ⟨j - 3, by omega⟩
    simp only [restB, show ¬ (j - 3 < 4) by omega, ↓reduceIte, show j - 3 + 3 = j by omega] at this
    exact this

/-- `t` and the other lanes determine the answer. -/
theorem eq_of_t {y y' : KeccakState} (ht : challengeAt (rateBytes y) 0 = challengeAt (rateBytes y') 0)
    (hr : restT y = restT y') : y = y' := by
  rw [challengeAt_zero, challengeAt_zero] at ht
  obtain ⟨h1, h2, h3⟩ := lanes_of_window (window_of_scalar ht)
  refine ext_lanes fun j hj ↦ ?_
  by_cases hm : j = 0 ∨ 4 ≤ j
  · exact lane_restT hr hj hm
  · have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    exacts [h1, h2, h3]

/-- `β` and the other lanes determine the answer. -/
theorem eq_of_beta {y y' : KeccakState} (hb : challengeAt (rateBytes y) 1 = challengeAt (rateBytes y') 1)
    (hr : restB y = restB y') : y = y' := by
  rw [challengeAt_one, challengeAt_one] at hb
  obtain ⟨h1, h2, h3⟩ := lanes_of_window (window_of_scalar hb)
  refine ext_lanes fun j hj ↦ ?_
  by_cases hm : j < 4 ∨ 7 ≤ j
  · exact lane_restB hr hj hm
  · have : j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases this with rfl | rfl | rfl
    exacts [h1, h2, h3]

/-- The other lanes of `β` fix `c`. -/
theorem c_of_restB {y y' : KeccakState} (hr : restB y = restB y') :
    challengeAt (rateBytes y) 0 = challengeAt (rateBytes y') 0 := by
  rw [challengeAt_zero, challengeAt_zero,
    window_congr (lane_restB hr (by norm_num) (by norm_num)) (lane_restB hr (by norm_num) (by norm_num))
      (lane_restB hr (by norm_num) (by norm_num))]

theorem pow_1438 : (2 : ℕ) ^ 1438 = 2 ^ 1408 * 2 ^ 30 := by rw [← pow_add]

set_option exponentiation.threshold 1600 in
/-- **The point draw's bad edges are sparse.** -/
theorem sparse_badT (T : Finset E) (hT : T.card ≤ 2 ^ 30) : Sparse (BadTEdge T) (2 ^ 1438) := by
  classical
  refine ⟨fun E x s hs ↦ ?_, fun E y ↦ ?_⟩
  · refine (card_le_of_fibers s (fun y ↦ challengeAt (rateBytes y) 0) restT
      (fun y _ y' _ ht hr ↦ eq_of_t ht hr) T.card fun _ ↦ ⟨T, le_rfl, fun y hy _ ↦ (hs y hy).2⟩).trans ?_
    rw [card_rest, pow_1438]
    exact Nat.mul_le_mul_left _ hT
  · exact ((cardLe_blockInput 96).of_imp fun x hx ↦ hx.1).mono (Nat.pow_le_pow_right (by norm_num) (by norm_num))

set_option exponentiation.threshold 1600 in
/-- **The bus draw's bad edges are sparse.** -/
theorem sparse_badBeta (program : Spec.KeccakVm.Program)
    (traceOfRoot : PermutationEdges KeccakState → Bytes → Option Trace) :
    Sparse (BadBetaEdge program traceOfRoot) (2 ^ 1438) := by
  classical
  refine ⟨fun E x s hs ↦ ?_, fun E y ↦ ?_⟩
  · refine (card_le_of_fibers s (fun y ↦ challengeAt (rateBytes y) 1) restB
      (fun y _ y' _ hb hr ↦ eq_of_beta hb hr) (2 ^ 30) fun ρ ↦ ?_).trans ?_
    · by_cases hρ : ∃ y0 ∈ s, restB y0 = ρ
      · obtain ⟨y0, hy0, hr0⟩ := hρ
        obtain ⟨-, trace, htr, hlen, -⟩ := hs y0 hy0
        refine ⟨((Core.stateTuple 1 :: Core.pulledTuples trace program).map
            (Core.fingerprint (eqTableE (busSquares (challengeAt (rateBytes y0) 0) 4)) 0)).toFinset,
          (Core.badBeta_card _ _ _).trans hlen, fun y hy hry ↦ ?_⟩
        obtain ⟨-, trace', htr', -, hbad⟩ := hs y hy
        rw [htr] at htr'
        cases htr'
        rw [c_of_restB (hry.trans hr0.symm)] at hbad
        exact Core.badBeta_subset _ _ _ _ hbad
      · exact ⟨∅, by simp, fun y hy hry ↦ (hρ ⟨y, hy, hry⟩).elim⟩
    · rw [card_rest, pow_1438]
  · exact ((cardLe_blockInput 120).of_imp fun x hx ↦ hx.1).mono (Nat.pow_le_pow_right (by norm_num) (by norm_num))

/-- **π1's degenerate challenges' bad edges**: the point draw's at a set `T` of at most `2^30` values, the bus
draw's; sparse with `2^1439`. -/
def DegenerateEdge (T : Finset E) (program : Spec.KeccakVm.Program)
    (traceOfRoot : PermutationEdges KeccakState → Bytes → Option Trace) : EdgeBad :=
  fun E x y ↦ BadTEdge T E x y ∨ BadBetaEdge program traceOfRoot E x y

set_option exponentiation.threshold 1600 in
theorem sparse_degenerate (T : Finset E) (hT : T.card ≤ 2 ^ 30) (program : Spec.KeccakVm.Program)
    (traceOfRoot : PermutationEdges KeccakState → Bytes → Option Trace) :
    Sparse (DegenerateEdge T program traceOfRoot) (2 ^ 1439) := by
  have h := sparse_or (sparse_badT T hT) (sparse_badBeta program traceOfRoot)
  rwa [← two_mul, ← pow_succ'] at h

/-- **At a deployed shape** with its degenerate `t` (`badTSet`). -/
theorem sparse_degenerate_shape {S : Shape} (hS : S ∈ shapes) (program : Spec.KeccakVm.Program)
    (traceOfRoot : PermutationEdges KeccakState → Bytes → Option Trace) :
    Sparse (DegenerateEdge (badTSet S) program traceOfRoot) (2 ^ 1439) :=
  sparse_degenerate _ (badT_card_le hS) program traceOfRoot

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.sparse_degenerate_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.sparse_degenerate_shape
