module

public import Spec.Pi1.Prover.Tables
public import Pi1.Proof.CompleteTrace

/-!
# The Spec prover's Keccak words are the model's

The Spec prover keeps `θρπ` of each round's state on lanes (`Prover.rounds`, `LeanVM.Semantics.Keccak.linear`). Bit `z`
    of lane `l` of
`LeanVM.Semantics.Keccak.linear a` is the bit-level `ρπθ` of `a` (`linear_bits`), and the lanes after `j` rounds have
    the bits of
`stAfter` (`laneBits_foldl_round`). So each word of `B(j)` is the model's `honestB` (`rounds_bits`), and the last state
is `keccakF1600` (`rounds_snd`), and the Spec prover's trace is `honestTrace` (**`trace_getD`**).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Spec.Pi1.Keccak Base.Keccak
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- `Fast.Keccak`'s private `getElem_foldl_setIfInBounds`. -/
private theorem getElem_foldl_setIfInBounds {α : Type} {n : Nat} (π : Nat → Nat) (g : Nat → α) :
    ∀ (l : List Nat) (b : Vector α n) (p : Nat) (hp : p < n),
      (l.foldl (fun b i ↦ b.setIfInBounds (π i) (g i)) b)[p] =
        ((l.reverse.find? (π · = p)).map g).getD b[p]
  | [], b, p, hp => by simp
  | i :: l, b, p, hp => by
    rw [List.foldl_cons, getElem_foldl_setIfInBounds π g l _ p hp, List.reverse_cons,
      List.find?_append]
    cases h : l.reverse.find? (π · = p) with
    | none => by_cases hi : π i = p <;> simp [hi]
    | some k => simp

private theorem find_keccakPi : ∀ p < 25, (List.range 25).reverse.find? (keccakPi · = p) = some (piInv p) := by
  decide

/-- **The linear part of a round**, bit by bit, is `ρπθ`. -/
theorem linear_bits (a : KeccakState) {l z : ℕ} (hl : l < 25) (hz : z < 64) :
    (LeanVM.Semantics.Keccak.lane (LeanVM.Semantics.Keccak.linear a) l).toNat.testBit z = KeccakBits.rhoPi
        (KeccakBits.theta (laneBits a)) l z := by
  have hp := piInv_lt l hl
  have hr : rho (piInv l) < 64 := by
    have : ∀ j < 25, rho j < 64 := by decide
    exact this _ hp
  have h4 : (piInv l + 4) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have h1 : (piInv l + 1) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have e4 : (piInv l % 5 + 4) % 5 = (piInv l + 4) % 5 := by omega
  have e1 : (piInv l % 5 + 1) % 5 = (piInv l + 1) % 5 := by omega
  have ez : ∀ y : ℕ, (y % 64 + 64 - 1) % 64 = (y % 64 + 63) % 64 := fun _ ↦ rfl
  rw [testBit_toNat64]
  simp only [LeanVM.Semantics.Keccak.linear, LeanVM.Semantics.Keccak.lane, Array.getD_eq_getD_getElem?,
              Vector.getElem?_toArray, hl, getElem?_pos,
    Option.getD_some, getElem_foldl_setIfInBounds _ _ _ _ _ hl, find_keccakPi l hl, Option.map_some]
  rw [rho_eq _ hp, getLsbD_rot _ _ _ hr]
  simp only [hp, h4, h1, getElem?_pos, Option.getD_some, Vector.getElem_ofFn, UInt64.toBitVec_xor,
    BitVec.getLsbD_xor]
  rw [getLsbD_rot _ 1 _ (by norm_num)]
  simp only [KeccakBits.rhoPi, KeccakBits.theta, KeccakBits.thetaD, thetaC_eq, laneBits, LeanVM.Semantics.Keccak.lane,
    Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, hp, getElem?_pos, Option.getD_some, e4, e1, ez, hz,
    mod64_lt, decide_true, Bool.true_and, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
  exact Bool.xor_assoc _ _ _

/-- The fold of `Prover.rounds` from any start. -/
theorem foldl_rounds {step : Array KeccakState × KeccakState → UInt64 → Array KeccakState × KeccakState}
    (hstep : ∀ lin a rc, step (lin, a) rc = (lin.push (LeanVM.Semantics.Keccak.linear a), LeanVM.Semantics.Keccak.round
                                              a rc)) :
    ∀ (rcs : List UInt64) (lin : Array KeccakState) (a : KeccakState), rcs.foldl step (lin, a) =
      (lin ++ ((List.range rcs.length).map fun k ↦ LeanVM.Semantics.Keccak.linear ((rcs.take k).foldl
                                                                                    LeanVM.Semantics.Keccak.round
                                                                                        a)).toArray,
        rcs.foldl LeanVM.Semantics.Keccak.round a)
  | [], lin, a => by simp
  | rc :: rcs, lin, a => by
    rw [List.foldl_cons, hstep, foldl_rounds hstep rcs, List.length_cons, List.range_succ_eq_map]
    simp [Function.comp_def]

theorem laneBits_foldl_round : ∀ (rcs : List UInt64) (a : KeccakState),
    BitsEq (laneBits (rcs.foldl LeanVM.Semantics.Keccak.round a)) (rcs.foldl KeccakBits.round (laneBits a))
  | [], _ => BitsEq.refl _
  | rc :: rcs, a => by
    rw [List.foldl_cons, List.foldl_cons]
    exact (laneBits_foldl_round rcs (LeanVM.Semantics.Keccak.round a rc)).trans (foldl_round_congr rcs (round_bits a
                                                                                                         rc))

/-- `ρπθ` reads only the state's `25 × 64` bits. -/
theorem rhoPi_theta_congr {s s' : Bits} (h : BitsEq s s') {l z : ℕ} (hl : l < 25) :
    KeccakBits.rhoPi (KeccakBits.theta s) l z = KeccakBits.rhoPi (KeccakBits.theta s') l z := by
  have hC : ∀ x < 5, ∀ z < 64, KeccakBits.thetaC s x z = KeccakBits.thetaC s' x z := fun x hx z hz ↦ by
    rw [thetaC_eq, thetaC_eq, h x (by omega) z hz, h (x + 5) (by omega) z hz, h (x + 10) (by omega) z hz,
      h (x + 15) (by omega) z hz, h (x + 20) (by omega) z hz]
  have hp := piInv_lt l hl
  simp only [KeccakBits.rhoPi, KeccakBits.theta, KeccakBits.thetaD]
  rw [h _ hp _ (mod64_lt _), hC _ (by omega) _ (mod64_lt _), hC _ (by omega) _ (mod64_lt _)]

/-- **The word of round `j`** at lane `l`, bit `z` is `ρπθ` of the bits after `j` rounds. -/
theorem rounds_bits (input : KeccakState) {j l z : ℕ} (hj : j < 24) (hl : l < 25) (hz : z < 64) :
    (LeanVM.Semantics.Keccak.lane ((Prover.rounds input).1.getD j default) l).toNat.testBit z =
      KeccakBits.rhoPi (KeccakBits.theta (stAfter (laneBits input) j)) l z := by
  rw [Prover.rounds, foldl_rounds (fun _ _ _ ↦ rfl), Array.empty_append, Array.getD_eq_getD_getElem?,
    List.getElem?_toArray, List.getElem?_map, List.getElem?_range (keccakRC_length ▸ hj), Option.map_some,
    Option.getD_some, linear_bits _ hl hz]
  exact rhoPi_theta_congr (laneBits_foldl_round _ input) hl

theorem rounds_snd (input : KeccakState) : (Prover.rounds input).2 = keccakF1600 input := by
  rw [Prover.rounds, foldl_rounds (fun _ _ _ ↦ rfl)]
  rfl

theorem getD_ofFn {n : ℕ} (f : Fin n → K) (i : ℕ) : (Array.ofFn f).getD i 0 = if h : i < n then f ⟨i, h⟩ else 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split <;> rfl

theorem getD_ofFn_lt {α : Type} {n : ℕ} (f : Fin n → α) (d : α) {i : ℕ} (h : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, h]

theorem trace_getD (packs : Packs) (inputs : ℕ → KeccakState) (i : ℕ) :
    (Prover.trace packs inputs).getD i 0 = honestTrace packs inputs i := by
  simp only [Prover.trace]
  rw [getD_ofFn]
  by_cases hi : i < packs.bWords + 64 * packs.calls
  · simp only [hi, ↓reduceDIte, honestTrace]
    cases hf : packs.tables.find? (fun t ↦ t.start ≤ i ∧ i < t.start + 5 * 2 ^ t.rowVars) with
    | some t =>
      have ht := List.mem_of_find?_eq_some hf
      have hsome := List.find?_some hf
      simp only [decide_eq_true_eq] at hsome
      have hx : (i - t.start) / 2 ^ t.rowVars < 5 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
      have hp := word_pack_lt t (pageLog_le packs t ht)
        (Nat.mod_lt (i - t.start) (show 0 < 2 ^ t.rowVars by positivity))
      have hlt := first_add_count_le packs ht
      simp only [wordAt, honestB, wordOf]
      split_ifs with hj
      · refine embed_congr fun k hk ↦ ?_
        rw [getD_ofFn_lt _ _ (by rw [tableCalls_eq, pack]; omega),
          rounds_bits _ hj (by omega) (Nat.mod_lt _ (by norm_num))]
        rfl
      · rfl
    | none =>
      simp only [laneAt]
      split_ifs with hc
      · rfl
      · rw [getD_ofFn_lt _ _ hc, rounds_snd]
      · rfl
  · simp only [hi, ↓reduceDIte, honestTrace, find?_column_none packs (i := i) (by omega), ↓reduceIte]

end Pi1.Proof.Honest

end
