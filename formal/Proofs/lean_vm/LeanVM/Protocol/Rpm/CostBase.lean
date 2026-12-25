/-
  LeanVM.Protocol.Rpm.CostBase

  The permutation calls of a query (`hashBlocks`), short queries, and the sponge's and the grinding
  search's queries: the verifier-independent part of leanVM's `Rpm/Cost.lean` and `hashBlocks_eq` of
  its `LeanVMRpm.lean` (the rest of both not vendored).
-/

module

public import LeanVM.Protocol.WithHash
public import LeanVM.Protocol.KeccakHash
public import LeanVM.Protocol.Rpm.RomRelabel
public import Common.QueryCost
import Common.Lemmas
import VCVio.EvalDist.Monad.Basic

@[expose] public section

/-!
# The permutation calls of a query

A Keccak-256 hash of `n` bytes costs `⌊n / 136⌋ + 1` permutation calls, a permutation call one
(`hashBlocks`, the kit's count, `hashBlocks_eq`); a short query (`Short`) costs at most `2^30`.
The sponge's operations and the grinding search make only short queries. Read by `Generic.lean`
and leanPCS's completeness (`Pcs/Complete/Cost*.lean`, `ExpTools.lean`).
-/

namespace LeanVM.RpmVcv

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Prover (searchM findNonceBelow)
open OracleComp OracleSpec

/-- The permutation calls of a query: a Keccak-256 hash of `n` bytes costs `⌊n / 136⌋ + 1`
(one per block of the padded message), a permutation one. -/
def hashBlocks : KeccakCalls.Domain → ℕ
  | .inl x => x.length / 136 + 1
  | .inr _ => 1

/-- A short query: a hash of at most `2^37 + 9` bytes, or a permutation. -/
def Short : KeccakCalls.Domain → Prop
  | .inl x => x.length ≤ 2 ^ 37 + 9
  | .inr _ => True

/-- A short query costs at most `2^30` permutation calls. -/
theorem hashBlocks_le_of_short {t : KeccakCalls.Domain} (h : Short t) : hashBlocks t ≤ 2 ^ 30 := by
  rcases t with x | s
  · simp only [Short] at h
    simp only [hashBlocks]
    omega
  · simp [hashBlocks]

/-! ## Weights from counts -/

/-- **A count bound and a per-query weight bound give a weight bound.** -/
theorem isWeightBound_of_isTotalQueryBound {ι : Type} {spec : OracleSpec ι} {α : Type}
    (w : ι → ℕ) (B : ℕ) {X : OracleComp spec α} {N : ℕ} (hN : IsTotalQueryBound X N)
    (hX : AllQueriesSatisfy X fun t ↦ w t ≤ B) : Common.QueryCostAtMost X w (N * B) := by
  induction X using OracleComp.inductionOn generalizing N with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isTotalQueryBound_query_bind_iff] at hN
    rw [allQueriesSatisfy_query_bind_iff] at hX
    rw [Common.isWeightBound_query_bind_iff]
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have h1 := hX.1
    refine ⟨by rw [Nat.succ_mul]; omega, fun u ↦ (ih u (hN.2 u) (hX.2 u)).mono ?_⟩
    rw [Nat.succ_mul, Nat.add_sub_cancel]
    omega

/-! ## Short queries -/

theorem allQ_queryF (s : KeccakState) : AllQueriesSatisfy (callKeccakF1600 s) Short :=
  (allQueriesSatisfy_query_iff (spec := KeccakCalls) (.inr s) Short).mpr trivial

theorem allQ_queryH {x : Bytes} (hx : x.length ≤ 2 ^ 37 + 9) :
    AllQueriesSatisfy (callKeccak256 x) Short :=
  (allQueriesSatisfy_query_iff (spec := KeccakCalls) (.inl x) Short).mpr hx

theorem allQ_queryH₀ {x : Bytes} (hx : x.length ≤ 2 ^ 37) : AllQueriesSatisfy (callKeccak256 x) Short :=
  allQ_queryH (hx.trans (Nat.le_add_right _ _))

theorem allQ_pure {α : Type} (a : α) : AllQueriesSatisfy (pure a : OracleComp KeccakCalls α) Short :=
  allQueriesSatisfy_pure _ _

theorem flatMap_kBytes_length (l : List K) : (l.flatMap K.toBytes).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, kBytes_length, ih]; ring

theorem pair_length (a b : Digest256) : (digestBytes a ++ digestBytes b).length ≤ 2 ^ 37 := by
  simp [digestBytes_length]

/-- leanVM's count of a call's permutation calls is the kit's: a Keccak-256 hash of `n` bytes
pads to `⌊n / 136⌋ + 1` blocks. -/
theorem hashBlocks_eq : hashBlocks = keccakKit.blocks := by
  funext t
  rcases t with x | s
  · exact (Common.keccakPad_length x).symm
  · rfl

theorem allQ_duplex (sp : Sponge) : AllQueriesSatisfy (duplex callKeccakF1600 sp) Short :=
  allQueriesSatisfy_bind (allQ_queryF _) fun _ ↦ allQ_pure _

theorem allQ_absorb (sp : Sponge) (x : E) (tag : ℕ) :
    AllQueriesSatisfy (Compile.absorb callKeccakF1600 sp x tag) Short := by
  unfold Compile.absorb
  split
  · exact allQueriesSatisfy_bind (allQ_duplex sp) fun _ ↦ allQ_pure _
  · exact allQueriesSatisfy_bind (allQ_pure _) fun _ ↦ allQ_pure _

theorem allQ_squeeze (sp : Sponge) : AllQueriesSatisfy (squeeze callKeccakF1600 sp) Short := by
  unfold squeeze
  split
  · exact allQ_pure _
  · exact allQueriesSatisfy_bind (allQ_duplex sp) fun _ ↦ allQ_pure _

theorem allQ_absorbNonce (sp : Sponge) (n : E) :
    AllQueriesSatisfy (absorbNonce callKeccakF1600 sp n) Short :=
  allQueriesSatisfy_bind (allQ_absorb _ _ _) fun _ ↦
    allQueriesSatisfy_bind (allQ_duplex _) fun _ ↦ allQ_pure _

theorem allQ_searchM (bits : ℕ) (sp : Sponge) :
    ∀ (count n : ℕ), AllQueriesSatisfy (searchM callKeccakF1600 bits sp n count) Short
  | 0, _ => allQ_pure _
  | count + 1, n => by
    simp only [searchM]
    refine allQueriesSatisfy_bind (allQ_absorbNonce _ _) fun r ↦ ?_
    split
    · exact allQ_pure _
    · exact allQ_searchM bits sp count (n + 1)

theorem allQ_findNonceBelow (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    AllQueriesSatisfy (findNonceBelow callKeccakF1600 bits sp fuel) Short := by
  unfold findNonceBelow
  exact allQ_searchM _ _ _ _

end LeanVM.RpmVcv

end
