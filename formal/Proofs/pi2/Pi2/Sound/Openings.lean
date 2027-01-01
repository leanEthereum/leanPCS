module

public import Pi2.Sound.PcsSplit
import PcsUse.Honest
import PcsUse.Chain
import PcsUse.Games
public import PcsUse.Frame
import PcsUse.Basic
public import LeanPcs.Sound.Calls

/-!
# The openings' bound: the records and the calls

An honest commitment's log is its record (`always_recorded_honestCommitment`), a recorded computation keeps its
property (`always_recorded_fst`), and `gOut` reads a frame game's outcome. The calls: a sponge makes one call a block
(`spongeAbsorbWith_calls`, `chainRateWith_calls`, `chainStateWith_calls`), and π2's verifier in the model makes at most
its chain's calls (`reduceF_cost`). `OpeningsBrokenOut`: an accepted frame with one of its last three openings (π2's own
claims) not extracted.
-/

@[expose] public section

open Security

namespace Pi2.Sound

open Spec LeanVM.Parameters Spec.Pi2
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Security.Recursion (Setup Adversary)
open Spec LeanVM.Parameters Spec.Pi2
open Security.Recursion (Setup Adversary StreamCells deployments instanceAt)
open Security.Frame (recorded)
open PcsUse (Always)

/-- An honest commitment's log is its record. -/
theorem always_recorded_honestCommitment (shape : Spec.LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) :
    Always (recorded (Security.Frame.honestCommitment shape words)) fun p ↦ p.1.2 = p.2 := by
  unfold Security.Frame.honestCommitment
  rw [PcsUse.recorded_recorded]
  exact PcsUse.always_map ((always_true _).mono fun _ _ ↦ rfl)

/-- **A computation's property is its record's.** -/
theorem always_recorded_fst {α : Type} {P : α → Prop} :
    ∀ {c : Rpm.Comp α}, Always c P → Always (recorded c) fun p ↦ P p.1
  | .pure _, h => h
  | .query q k, h => by
    have e : Rpm.Free.query q k = Rpm.Free.ask q >>= k := rfl
    rw [e, PcsUse.recorded_ask_bind]
    exact fun r ↦ PcsUse.always_map (always_recorded_fst (h r))

/-- The experiment's outcome of the frame game's. -/
def gOut (z : (Option Setup × Security.Frame.Attempt) × Rpm.Log × Bool) : Security.Recursion.Outcome :=
  match z.1.1 with
  | none => ⟨default, [], false, default⟩
  | some st => ⟨z.1.2, z.2.1, z.2.2, st⟩

/-! ## Calls -/

export PcsUse.Chain (cost_mono cost_bind cost_pure cost_map cost_bind_always)

section Sponges

open Spec.Pi1 LeanVM.Protocol.KeccakHash
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Parameters (keccakRC keccakRho keccakPi)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open PcsUse (always_map)

/-- A computation's calls at most `n`. -/
abbrev Calls {α : Type} (c : Rpm.Comp α) (n : ℕ) : Prop := c.QueryCostAtMost Rpm.permutationCallCost n

/-- Mapping a computation's result does not change its call bound. -/
theorem calls_map_iff {α β : Type} (f : α → β) : ∀ (c : Rpm.Comp α) (n : ℕ), Calls (f <$> c) n ↔ Calls c n
  | .pure _, _ => Iff.rfl
  | .query _ k, _ => and_congr Iff.rfl (forall_congr' fun r ↦ calls_map_iff f (k r) _)

/-- The call bounds of a `bind` add. -/
theorem calls_bind {α β : Type} {c : Rpm.Comp α} {f : α → Rpm.Comp β} {a b : ℕ} (hc : Calls c a)
    (hf : ∀ x, Calls (f x) b) : Calls (c >>= f) (a + b) :=
  LeanPcs.Complete.free_bind _ hc hf

theorem spongeAbsorbWith_calls (t : UInt8) : ∀ (n : ℕ) (s : KeccakState) (d : Bytes),
    Calls (Spec.Chain.spongeAbsorbWith Rpm.queryPermutation t n s d) (n + 1)
  | 0, _, _ => ⟨le_rfl, fun _ ↦ trivial⟩
  | n + 1, s, d => by
    rw [show n + 1 + 1 = 1 + (n + 1) by omega]
    exact calls_bind ⟨le_rfl, fun _ ↦ trivial⟩ fun s' ↦ spongeAbsorbWith_calls t n s' _

/-- `chainRateWith` makes one call a block of the input. -/
theorem chainRateWith_calls (d : Bytes) :
    Calls (chainRateWith Rpm.queryPermutation d) (LeanPcs.Sound.Calls.blocks d.length) :=
  (calls_map_iff _ _ _).mpr (spongeAbsorbWith_calls _ _ _ _)

/-- `chainStateWith` makes one call a block of the input. -/
theorem chainStateWith_calls (d : Bytes) :
    Calls (chainStateWith Rpm.queryPermutation d) (LeanPcs.Sound.Calls.blocks d.length) :=
  (calls_map_iff _ _ _).mpr (chainRateWith_calls d)

/-- The chain's state has `stateBytes` bytes. -/
theorem always_chainStateWith_length (d : Bytes) :
    Always (chainStateWith Rpm.queryPermutation d) fun h ↦ h.length = stateBytes := by
  unfold chainStateWith chainRateWith
  rw [Functor.map_map]
  exact always_map ((PcsUse.always_true _).mono fun s _ ↦ by
    rw [List.length_take, PcsUse.length_rateBytes]
    rfl)

end Sponges

/-- **The chain's hash over the model's `π` makes one call a block.** -/
theorem chain_cost (d : Bytes) {n : ℕ} (h : d.length ≤ n) :
    (Spec.Chain.chainStateWith Rpm.queryPermutation d).QueryCostAtMost Rpm.permutationCallCost
      (LeanPcs.Sound.Calls.blocks n) :=
  cost_mono (chainStateWith_calls d) (LeanPcs.Sound.Calls.blocks_mono h)

/-- A slice has at most `b − a` bytes. -/
theorem length_slice_le (s : Bytes) (a b : Nat) : (slice s a b).length ≤ b - a := by
  unfold slice
  simp only [List.length_take]
  omega

/-- The segments of blocks of at most `M` bytes each, from the last challenge: at most `M` bytes each. -/
theorem segs_length {s : Bytes} {M : Nat} : ∀ {bl : List (List Nat)} (p : Nat), (∀ ns ∈ bl, ns.sum ≤ M) →
    ∀ seg ∈ segs s p p bl, seg.length ≤ M
  | [], _, _, seg, h => by simp [segs] at h
  | ns :: bl, p, hM, seg, h => by
    unfold segs at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact (length_slice_le _ _ _).trans (by have := hM ns List.mem_cons_self; omega)
      · exact segs_length _ (fun ns' h' ↦ hM ns' (List.mem_cons_of_mem _ h')) seg h
    · cases h

theorem length_segs_le {s : Bytes} : ∀ (bl : List (List Nat)) (a p : Nat), (segs s a p bl).length ≤ bl.length
  | [], _, _ => by simp [segs]
  | ns :: bl, a, p => by
    unfold segs
    split
    · simp only [List.length_cons]
      have := length_segs_le (s := s) bl (p + ns.sum) (p + ns.sum)
      omega
    · simp

/-- A chain hash's rate, run: one call a block of its input. -/
theorem rate_cost (d : Bytes) {n : ℕ} (h : d.length ≤ n) :
    (Spec.Chain.chainRateWith Rpm.queryPermutation d).QueryCostAtMost Rpm.permutationCallCost
      (LeanPcs.Sound.Calls.blocks n) :=
  cost_mono (chainRateWith_calls d) (LeanPcs.Sound.Calls.blocks_mono h)

/-- A chain hash's rate starts with a `40`-byte state. -/
theorem always_rate_take_length (d : Bytes) :
    Always (Spec.Chain.chainRateWith Rpm.queryPermutation d) fun r ↦
      (r.take Spec.Chain.stateBytes).length = Spec.Chain.stateBytes := by
  unfold Spec.Chain.chainRateWith
  exact PcsUse.always_map ((PcsUse.always_true _).mono fun s _ ↦ by
    rw [List.length_take, PcsUse.length_rateBytes]
    rfl)

/-- **A chain of chain hashes** from a 40-byte state over segments of at most `M` bytes. -/
theorem chainWith_cost {M : Nat} : ∀ (segs : List Bytes) (st : Bytes), st.length = Spec.Chain.stateBytes →
    (∀ seg ∈ segs, seg.length ≤ M) →
    (chainWith Rpm.queryPermutation st segs).QueryCostAtMost Rpm.permutationCallCost
      (segs.length * LeanPcs.Sound.Calls.blocks (Spec.Chain.stateBytes + M))
  | [], _, _, _ => trivial
  | seg :: segs, st, hst, hM => by
    unfold chainWith
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine cost_bind_always (rate_cost _ (by rw [List.length_append, hst]; have := hM seg List.mem_cons_self; omega))
      (always_rate_take_length _) fun r hr ↦ ?_
    rw [← Nat.add_zero (segs.length * _)]
    exact cost_bind (chainWith_cost segs _ hr fun s hs ↦ hM s (List.mem_cons_of_mem _ hs)) fun _ ↦ cost_pure _ 0

theorem blocks_le (fold : Fold) : ∀ ns ∈ blocksOf fold, ns.sum ≤ 384 := by
  cases fold <;> decide

/-- **π2's verifier in the model makes at most `2^6` calls.** -/
theorem reduceF_cost (fold : Fold) (inst : Instance) (input : Bytes) :
    (reduceF fold inst input).QueryCostAtMost Rpm.permutationCallCost (2 ^ 6) := by
  unfold reduceF
  split
  · exact trivial
  next P hP =>
    have hcl : (input.take claimBytesLen).length ≤ 66 := by simp [claimBytesLen, keyBytes, msgBytes]
    have hn : fold.name.length ≤ 26 := by cases fold <;> decide
    refine cost_mono (cost_bind_always (b := 13 * LeanPcs.Sound.Calls.blocks (Spec.Chain.stateBytes + 384))
      (chain_cost _ (n := 135) (by
        simp only [List.length_append, Instance.iv, PcsUse.length_chainState, Spec.Chain.stateBytes]; omega))
      (Pi2.Sound.always_chainStateWith_length _) fun seed hseed ↦ ?_) (by decide)
    rw [← Nat.add_zero (13 * _)]
    refine cost_bind (cost_mono (chainWith_cost _ seed hseed (segs_length 0 (blocks_le fold))) ?_)
      fun _ ↦ cost_pure _ 0
    refine Nat.mul_le_mul_right _ ((length_segs_le _ _ _).trans ?_)
    cases fold <;> decide

/-- An accepted frame with one of its last three openings whose claim leanPCS's extractor does not extract, on the
experiment's outcome. -/
def OpeningsBrokenOut (out : Security.Recursion.Outcome) : Prop :=
  out.accepted = true ∧ ∃ op ∈ out.attempt.openings.drop (out.attempt.openings.length - 3),
    ¬ PcsUse.ClaimExtracted LeanPcs.pcsExtractor out.log op.1

end Pi2.Sound

end
