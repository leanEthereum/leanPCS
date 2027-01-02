module

public import Pi1.Proof.Tail

/-!
# The tail's claim reads only the messages before its challenges

`Tail.Won` after the challenges `ch` reads the prover's messages before the last challenge of `ch` and no other
(**`won_congr`**).
-/

@[expose] public section

namespace Pi1.Proof.Tail

open LeanVM.Parameters Spec.Pi1.Keccak Pi1.Statement Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

variable (t : Tail) (ch : List E) {msg msg' : ℕ → List E}

theorem nuTarget_congr {n : ℕ} (h : ∀ k < n, msg (2 * k) = msg' (2 * k)) :
    nuTarget t ch msg n = nuTarget t ch msg' n := by
  unfold nuTarget
  exact List.foldl_ext _ _ _ fun _ k hk ↦ by rw [h k (List.mem_range.mp hk)]

theorem busTarget_congr {n : ℕ} (h : ∀ k < n, msg (2 * k) = msg' (2 * k)) :
    busTarget ch msg n = busTarget ch msg' n := by
  unfold busTarget
  exact List.foldl_ext _ _ _ fun _ k hk ↦ by rw [h k (List.mem_range.mp hk)]

theorem formAt_congr (h : msg 12 = msg' 12) : formAt t ch msg = formAt t ch msg' := by
  rw [formAt, formAt, h]

theorem startTarget_congr (h : ∀ k < 13, msg k = msg' k) : startTarget t ch msg = startTarget t ch msg' := by
  unfold startTarget
  rw [nuTarget_congr t ch fun k hk ↦ h _ (by omega), busTarget_congr ch fun k hk ↦ h _ (by omega),
    formAt_congr t ch (h 12 (by omega)), h 12 (by omega)]

theorem joint_congr (h : msg 12 = msg' 12) : joint t ch msg = joint t ch msg' := by
  rw [joint, joint, formAt_congr t ch h]

theorem rowsEnd_congr (hv : t.Valid) (h : ∀ k < 5 + t.packs.rowAt t.packs.rowVars, msg k = msg' k) :
    rowsEnd t ch msg = rowsEnd t ch msg' := by
  have h8 : 8 ≤ t.packs.rowAt t.packs.rowVars := by unfold Packs.rowAt; omega
  unfold rowsEnd
  rw [joint_congr t ch (h 12 (by omega)), startTarget_congr t ch fun k hk ↦ h k (by omega)]
  exact (joint t ch msg').rowState_congr (ch.drop 5) (fun c ↦ msg' (5 + c)) (startTarget t ch msg')
    (joint_fits t ch msg' hv) (x' := ch.drop 5) (sent' := fun c ↦ msg (5 + c)) _ le_rfl (fun _ _ ↦ rfl)
    fun c hc ↦ h _ (by change c < t.packs.rowAt t.packs.rowVars at hc; omega)

theorem slotTarget_congr (hv : t.Valid) {i : ℕ} (h : ∀ k < t.slotAt i, msg k = msg' k) :
    slotTarget t ch msg i = slotTarget t ch msg' i := by
  have hrow := rowAt_rowVars hv.packs
  unfold slotTarget
  rw [rowsEnd_congr t ch hv fun k hk ↦ h k (by unfold Tail.slotAt; omega)]
  exact List.foldl_ext _ _ _ fun _ k hk ↦ by
    rw [h _ (by have := List.mem_range.mp hk; unfold Tail.slotAt; omega)]

variable {ch}

/-- **`Won` reads only the messages before the last challenge.** -/
theorem won_congr (hv : t.Valid) {prover prover' : List E → List E}
    (h : ∀ i < ch.length, prover (ch.take i) = prover' (ch.take i)) :
    Won t ch prover ↔ Won t ch prover' := by
  have hm (i : ℕ) (hi : i < ch.length) : msgs ch prover i = msgs ch prover' i := h i hi
  have hrow := rowAt_rowVars hv.packs
  simp only [Won]
  split_ifs with h12 hd
  · simp only [BusWon]
    rw [nuTarget_congr t ch fun k hk ↦ hm _ (by omega), busTarget_congr ch fun k hk ↦ hm _ (by omega)]
  · rw [joint_congr t ch (hm 12 (by omega)), startTarget_congr t ch fun k hk ↦ hm k (by omega)]
    exact (joint t ch (msgs ch prover')).rowWon_congr _ _ _ (joint_fits t ch _ hv) fun c hc ↦ hm _ (by omega)
  · rw [slotTarget_congr t ch hv fun k hk ↦ hm k (by unfold Tail.slotAt at hk; omega),
      rowsEnd_congr t ch hv fun k hk ↦ hm k (by omega), joint_congr t ch (hm 12 (by omega)),
      formAt_congr t ch (hm 12 (by omega))]

end Pi1.Proof.Tail

end
