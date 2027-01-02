module

public import Pi1.Proof.Pi1
public import Pi1.Proof.WitnessShuffle

/-!
# The front of π1 at the extracted words

The extractor decodes the cells of `C1` with `witnessOf`. If these cells are not a witness of the circuit, the
copy constraints, the gate table, the lanes or a call fail (**`witness_fails_at`**), so few first five challenges are
good for any words of `C2` sent after them (**`pr_front_le`**).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Finset
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open scoped ENNReal

/-- **The witness of the cells is a witness** when the words of the stacks meet every relation that the identities
test. -/
theorem witnessOf_satisfied {c : Spec.VerifierCircuit.Circuit} {bytecode : List UInt64} {shape root : Spec.Bytes}
    {s : Setup} (hwf : WellFormed c) (hnew : Setup.new c bytecode shape root = some s) (W : ℕ → ℕ → K)
    (ports : List E) (σ : ℕ → ℕ) (hports : ports.length = s.layout.ports.length)
    (hfixed : ∀ x < s.fixed.size, W f x = s.fixed[x]!)
    (hlayout : CopyLayout s.layout (fun g x ↦ ofK (W g x)) σ)
    (hcopy : CopyHolds s.layout (fun g x ↦ ofK (W g x)) ports σ) (hgate : GateHolds s.layout (fun g x ↦ ofK (W g x)))
    (hlanes : LanesHold s.layout (fun g x ↦ ofK (W g x)))
    (hkeccak : ∀ call < s.layout.packs.tableCalls,
      output s.layout.packs (W c1) call = keccakF1600 (input s.layout.packs (W c1) call)) :
    c.Satisfied (witnessOf c s.layout W ports) (portWords ports) := by
  obtain ⟨h1, h2, h3, hs⟩ := setup_new c bytecode hnew
  have hroot : s.layout.fixed = root := by rw [hs]; rfl
  have heq : s.layout = layoutOf c bytecode s.layout.fixed := by rw [hroot, hs]; rfl
  have hpacks : s.layout.packs = packsOf c := by
    rw [heq]
    unfold layoutOf
    dsimp only
  have h : Tables c bytecode s.layout W ports σ :=
    { layoutEq := heq, wellFormed := hwf, bytecodeSize := h1, portsSize := h2, shufflesEqual := h3,
      portsLength := hports, fixedWords := by rw [hs] at hfixed; exact hfixed, copyLayout := hlayout,
      copyHolds := hcopy, gateHolds := hgate, lanesHold := hlanes, keccakHolds := hpacks ▸ hkeccak }
  refine ⟨Array.size_ofFn, fun i hi ↦ ?_, gates_hold h, permutations_hold h, shuffles_hold h, pins_hold h,
    ports_hold h⟩
  rw [witnessOf, Array.size_ofFn]
  exact hwf.1 i hi

/-- The gate table and the Keccak table have at most `2^36` rows, and the gate table is the higher. -/
theorem heights_le {c : Spec.VerifierCircuit.Circuit} {bytecode : List UInt64} {shape root : Spec.Bytes} {s : Setup}
    (hnew : Setup.new c bytecode shape root = some s) (hfits : SetupFits s) :
    s.layout.gateVars ≤ 36 ∧ s.layout.packs.log + 4 ≤ 36 ∧ s.layout.packs.log + 4 ≤ s.layout.gateVars := by
  have hshape := setupShape hnew
  obtain ⟨σ, hσ⟩ := hfits.copy
  have hcl : CopyLayout s.layout (baseStacks s fun _ ↦ 0) σ := hσ _ fun _ ↦ rfl
  have h36 (X : Block) (hX : X ∈ s.layout.blocks) : X.vars ≤ 36 := by
    have h := hcl.disjoint.2 _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun block ↦ (block.offset, block.offset + 2 ^ block.vars)) hX))
    have h2 : 2 ^ X.vars ≤ 2 ^ 36 := by dsimp only at h; omega
    exact (Nat.pow_le_pow_iff_right (show 1 < 2 by norm_num)).mp h2
  obtain ⟨XG, hXG, hvG⟩ := hshape.gateBlock
  obtain ⟨Xh, hXh, hvh⟩ := hshape.laneBlock
  refine ⟨hvG ▸ h36 XG hXG, hvh ▸ h36 Xh hXh, ?_⟩
  have h1 : 2 ^ (s.layout.packs.log + 4) ≤ (s.layout.packs.log + 2) * 2 ^ (s.layout.packs.log + 3) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (by have := hvh ▸ h36 Xh hXh; omega)
  exact ((Nat.pow_lt_pow_iff_right (by norm_num)).mp (h1.trans_lt hfits.lanes)).le

section Front

variable (s : Setup) (ports : List E) (W1 : ℕ → K)

/-- **The extracted cells fail.** If the witness of the cells of `W1` is not a witness, the copy constraints, the
gate table, the lanes or a call fail on `W1`. -/
theorem witness_fails_at {c : Spec.VerifierCircuit.Circuit} {bytecode : List UInt64} {shape root : Spec.Bytes}
    (hwf : WellFormed c) (hnew : Setup.new c bytecode shape root = some s)
    (hports : ports.length = s.layout.ports.length)
    (hnot : ¬ c.Satisfied (witnessOf c s.layout (baseWords s W1) ports) (portWords ports)) {σ : ℕ → ℕ}
    (hcl : CopyLayout s.layout (baseStacks s W1) σ) :
    ¬ CopyHolds s.layout (baseStacks s W1) ports σ ∨ ¬ GateHolds s.layout (baseStacks s W1) ∨
      ¬ LanesHold s.layout (baseStacks s W1) ∨
      ∃ call < s.layout.packs.tableCalls, output s.layout.packs W1 call ≠
        keccakF1600 (input s.layout.packs W1 call) := by
  by_contra hcon
  simp only [not_or, not_not, not_exists, not_and] at hcon
  obtain ⟨h1, h2, h3, h4⟩ := hcon
  refine hnot (witnessOf_satisfied hwf hnew (baseWords s W1) ports σ hports (fun x hx ↦ ?_) hcl h1 h2 h3 h4)
  show s.fixed.getD x 0 = s.fixed[x]!
  rw [Array.getElem!_eq_getD]
  rfl

/-- `Good` reads the words of `C2` at its challenges. -/
theorem good_congr {C2 C2' : List E → ℕ → K} {x : List E} (h : C2 x = C2' x) :
    Good s ports W1 C2 x ↔ Good s ports W1 C2' x := by
  have e : stacksAt s W1 C2 x = stacksAt s W1 C2' x := by
    funext g y
    simp only [stacksAt, wordsAt, h]
  simp only [Good, e]

/-- The numerator of the front's error, the copy argument with the shuffle, the gate table and the transition. -/
def frontError : ℕ :=
  3 + 2 * ((positions s.layout).card + 2 ^ (s.layout.records.vars + 1)) - 1 + 58 + (s.layout.packs.count - 1 + 39999)

open Classical in
/-- **The front at the extracted words.** If the witness of the cells of `W1` is not a witness, few first five
challenges are good for some words of `C2`. -/
theorem pr_front_le {c : Spec.VerifierCircuit.Circuit} {bytecode : List UInt64} {shape root : Spec.Bytes}
    (hwf : WellFormed c) (hnew : Setup.new c bytecode shape root = some s) (hfits : SetupFits s)
    (hports : ports.length = s.layout.ports.length)
    (hnot : ¬ c.Satisfied (witnessOf c s.layout (baseWords s W1) ports) (portWords ports)) :
    Pr{let x ← Pi1.Rounds.draws E 5}[∃ W2 : ℕ → K, Good s ports W1 (fun _ ↦ W2) x] ≤
      (frontError s : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
  have hshape := setupShape hnew
  obtain ⟨σ, hσ⟩ := hfits.copy
  have hcl : CopyLayout s.layout (baseStacks s W1) σ := hσ _ fun _ ↦ rfl
  obtain ⟨hG, hh, hhG⟩ := heights_le hnew hfits
  let C2 (x : List E) : ℕ → K := if h : ∃ W2 : ℕ → K, Good s ports W1 (fun _ ↦ W2) x then h.choose else fun _ ↦ 0
  have hC2 (x : List E) (h : ∃ W2 : ℕ → K, Good s ports W1 (fun _ ↦ W2) x) : Good s ports W1 C2 x :=
    (good_congr s ports W1 (show C2 x = (fun _ ↦ h.choose) x from dite_eq_left_of_eq_true (eq_true h))).mpr
      h.choose_spec
  refine (pr_mono _ _ _ fun x _ hx ↦ hC2 x hx).trans ?_
  rcases witness_fails_at s ports W1 hwf hnew hports hnot hcl with h | h | h | ⟨call, hcall, hne⟩
  · exact (pr_good_copy s ports W1 C2 σ hcl h).trans
      (ENNReal.div_le_div_right (Nat.cast_le.mpr (by unfold frontError; omega)) _)
  · exact (pr_good_gate s ports W1 C2 hfits hshape hG hh hhG (.inl h)).trans
      (ENNReal.div_le_div_right (Nat.cast_le.mpr (by unfold frontError; omega)) _)
  · exact (pr_good_gate s ports W1 C2 hfits hshape hG hh hhG (.inr h)).trans
      (ENNReal.div_le_div_right (Nat.cast_le.mpr (by unfold frontError; omega)) _)
  · have hp := packs_log_of_new hnew
    have hcall' := hcall.trans_le (tableCalls_le_calls _ hp)
    refine (pr_good_call s ports W1 C2 hp ⟨call, hcall, ?_⟩).trans
      (ENNReal.div_le_div_right (Nat.cast_le.mpr (by unfold frontError; omega)) _)
    rwa [output_traceOf s W1 hfits hshape hcall', input_traceOf s W1 hfits hshape hcall']

end Front

end Pi1.Proof

end
