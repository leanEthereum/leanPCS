module

public import Pi1.Proof.Tail
public import Pi1.Proof.Complete
public import Pi1.Proof.KnowledgeWon

/-!
# π1's tail is complete

The honest tail prover (`Tail.honest`) sends the true message of each stage. In a bus round it is the true polynomial of
the pairs' sum and the fold's upper half, then `a = X̃(r_b, 0), X̃(r_b, 1)`, then the joint sum's honest messages
(the χ terms and the combined form's weights against the stacks, `JointSum.honestRow`, `JointSum.honestSlot`). From a
true start each message keeps the claim true at every challenge (`Tail.won_honest`), so the tail accepts the honest
prover at every challenge (**`tailComplete`**).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak Pi1.Statement Finset Polynomial Pi1.Rounds
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

namespace Tail

variable (t : Tail)

/-- The honest `a`, the left pair table's extensions at the bus point. -/
def honestA (pre : List E) : List E :=
  [Tail.pairValue t.X (chal pre (2 * ·) 6) 0, Tail.pairValue t.X (chal pre (2 * ·) 6) 1]

/-- The combined form at the bus point, the honest `a` and `ρ`. -/
def honestForm (pre : List E) : E × (ℕ → ℕ → E) := t.form (chal pre (2 * ·) 6) (honestA t pre) (pre.getD 12 0)

/-- The honest message after the challenges `pre`, from the messages `sent` before it. -/
noncomputable def honestMsg (pre : List E) (sent : ℕ → List E) : List E :=
  let n := pre.length
  let R := joint t pre sent
  if n < 12 then
    honestSent ((busSum t).H (chal pre (2 * ·) (n / 2))) 2 ++
      [upperHalf (2 ^ (5 - n / 2)) (foldsOf (bundle t.packs t.trace t.u t.v) (chal pre (2 * · + 1) (n / 2)))]
  else if n = 12 then honestA t pre
  else if n < 5 + t.packs.rowAt t.packs.rowVars then
    R.honestRow (pre.drop 5) (fun c ↦ sent (5 + c)) (startTarget t pre sent)
  else
    R.honestSlot (rowsEnd t pre sent).2 (rowPoint t.packs (pre.drop 5) t.packs.rowVars)
      (chal pre t.slotAt (n - t.slotAt 0))

/-- **The honest tail prover** sends the honest message after its own messages before it. -/
noncomputable def honest (pre : List E) : List E :=
  honestMsg t pre fun c ↦ if c < pre.length then honest (pre.take c) else []
termination_by pre.length
decreasing_by rw [List.length_take]; omega

variable {t} {pre : List E}

theorem chal_take {idx : ℕ → ℕ} {m i : ℕ} (h : ∀ k < i, idx k < m) : chal (pre.take m) idx i = chal pre idx i :=
  List.map_congr_left fun k hk ↦ by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h k (List.mem_range.mp hk), ↓reduceIte]

/-- A round of degree two reads only the first two values of the message. -/
theorem round_honestSent_append (H : Polynomial E) (l : List E) (claim x : E) :
    round claim (honestSent H 2 ++ l) 2 x = round claim (honestSent H 2) 2 x := rfl

variable (hv : t.Valid)
include hv

/-- The honest message reads only the messages before it. -/
theorem honestMsg_congr {sent sent' : ℕ → List E} (h : ∀ c < pre.length, sent' c = sent c) :
    honestMsg t pre sent' = honestMsg t pre sent := by
  have hrow := rowAt_rowVars hv.packs
  unfold honestMsg
  dsimp only
  split_ifs with h12 h12' hd
  · rfl
  · rfl
  · rw [joint_congr t pre (h 12 (by omega)), startTarget_congr t pre fun k hk ↦ h k (by omega)]
    exact JointSum.honestRow_congr (joint_fits t pre sent hv) fun c hc ↦
      h _ (by simp only [List.length_drop] at hc; omega)
  · rw [joint_congr t pre (h 12 (by omega)), rowsEnd_congr t pre hv fun k hk ↦ h k (by omega)]

theorem honest_msgs : honest t pre = honestMsg t pre (msgs pre (honest t)) := by
  rw [honest]
  exact honestMsg_congr hv fun c hc ↦ by simp only [hc, ↓reduceIte, msgs]

variable (t)

/-- The claim at the start is true. -/
theorem won_nil (hchi : transition t.packs t.trace t.u t.v = 0) (hbus : ∑ s ∈ range (2 ^ 7), t.X s * t.Y s = 0)
    (hbc : t.bytecodeValue = t.bytecode) : Won t [] (honest t) := by
  rw [won_bus t _ (Nat.zero_le _), BusWon]
  simp only [List.length_nil, Nat.zero_div, zero_add, Nat.reduceDiv, Nat.sub_zero, Nat.reducePow, chal_zero,
    nuTarget, busTarget, foldsOf, List.zip_nil_right, List.range_zero, List.foldl_nil]
  refine ⟨CharTwo.add_eq_zero.mp ?_, by rw [busSum_nil, hbus], hbc⟩
  rw [← frobeniusForm t.packs hv.packs t.trace t.u t.v, hchi]

theorem honest_r {n : ℕ} (hL : pre.length = 2 * n) (hn : n < 6) (hw : Won t pre (honest t)) (y : E) :
    Won t (pre ++ [y]) (honest t) := by
  rw [won_bus t _ (by omega), BusWon, hL, show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega] at hw
  rw [won_bus t _ (by simp; omega), BusWon]
  simp only [List.length_append, List.length_singleton, hL, show (2 * n + 1) / 2 = n by omega,
    show (2 * n + 1 + 1) / 2 = n + 1 by omega]
  rw [nuTarget_append t _ (by omega), chal_snoc (fun k hk ↦ by omega) (by omega),
    chal_append fun k hk ↦ by omega, busTarget_succ, busTarget_append _ (by omega),
    msgs_append _ (by omega), getD_snoc hL, ← ProdSum.eval_H]
  refine ⟨hw.1, ?_, hw.2.2⟩
  have hm : msgs pre (honest t) (2 * n) = honestSent ((busSum t).H (chal pre (2 * ·) n)) 2 ++
      [upperHalf (2 ^ (5 - n)) (foldsOf (bundle t.packs t.trace t.u t.v) (chal pre (2 * · + 1) n))] := by
    rw [← hL, msgs_self, honest_msgs hv]
    simp only [honestMsg, hL, show 2 * n < 12 by omega, show 2 * n / 2 = n by omega, ↓reduceIte]
  rw [hm, round_honestSent_append, hw.2.1, ProdSum.T_eq _ _ (by rw [chal_length]; show n < 7; omega)]
  exact round_honest _ 2 (Or.inl rfl) (ProdSum.deg_H _ _) y

omit hv in
theorem honest_lam {n : ℕ} (hL : pre.length = 2 * n + 1) (hn : n < 6) (hw : Won t pre (honest t)) (y : E) :
    Won t (pre ++ [y]) (honest t) := by
  rw [won_bus t _ (by omega), BusWon, hL, show (2 * n + 1) / 2 = n by omega,
    show (2 * n + 1 + 1) / 2 = n + 1 by omega, show 6 - n = 1 + (5 - n) by omega, pow_add, pow_one] at hw
  rw [won_bus t _ (by simp; omega), BusWon]
  simp only [List.length_append, List.length_singleton, hL, show (2 * n + 1 + 1) / 2 = n + 1 by omega,
    show (2 * n + 1 + 1 + 1) / 2 = n + 1 by omega, show 6 - (n + 1) = 5 - n by omega]
  rw [nuTarget_succ, nuTarget_append t _ (by omega), msgs_append _ (by omega), getD_snoc hL,
    chal_snoc (fun k hk ↦ by omega) (by omega), chal_append fun k hk ↦ by omega,
    busTarget_append _ (by omega), foldsOf_append _ _ _ (by rw [chal_length]; omega), chal_length,
    folds_getD hn]
  refine ⟨?_, hw.2⟩
  have hlen : (pre.take (2 * n)).length = 2 * n := by rw [List.length_take]; omega
  rw [msgs, honest]
  simp only [honestMsg, hlen, show 2 * n < 12 by omega, show 2 * n / 2 = n by omega,
    ↓reduceIte, honestSent, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
    chal_take (show ∀ k < n, 2 * k + 1 < 2 * n by omega)]
  rw [hw.1, foldClaim, claimOf_foldBundle _ (by interval_cases n <;> norm_num)]

theorem honest_rho (hL : pre.length = 12) (hw : Won t pre (honest t)) (ρ : E) :
    Won t (pre ++ [ρ]) (honest t) := by
  rw [won_bus t _ hL.le, BusWon, hL] at hw
  obtain ⟨hnu, hbus, hbc⟩ := hw
  have hrb : (chal pre (2 * ·) 6).length = 6 := chal_length _ _ _
  rw [show 12 / 2 = 6 from rfl, Nat.sub_self, pow_zero] at hnu
  simp only [claimOf, sum_range_one, psi, ↓reduceIte] at hnu
  rw [foldsEnd t.packs t.trace t.u t.v _ (chal_length _ _ _)] at hnu
  rw [show (12 + 1) / 2 = 6 from rfl, busSum_six t _ hrb] at hbus
  rw [won_rho t _ hv (by simp [hL])]
  rw [startTarget, formAt, nuTarget_append t _ (by omega), busTarget_append _ (by omega),
    msgs_append _ (by omega), chal_append fun k hk ↦ by omega, chal_append fun k hk ↦ by omega, getD_snoc hL,
    linSum_nil t hv]
  have hm : msgs pre (honest t) 12 = honestA t pre := by
    rw [← hL, msgs_self, honest_msgs hv]
    simp only [honestMsg, hL, lt_self_iff_false, ↓reduceIte]
  have hf := hv.form _ (honestA t pre) ρ hrb
  rw [hm]
  set F := t.form (chal pre (2 * ·) 6) (honestA t pre) ρ
  simp only [honestA, List.getD_cons_zero, List.getD_cons_succ] at hf ⊢
  linear_combination hnu + ρ ^ 3 * hbus + ρ ^ 4 * hbc - hf + F.1 * (CharTwo.two_eq_zero : (2 : E) = 0)

theorem honest_row (h13 : 13 ≤ pre.length) (hd : pre.length < 5 + t.packs.rowAt t.packs.rowVars)
    (hw : Won t pre (honest t)) (y : E) : Won t (pre ++ [y]) (honest t) := by
  rw [won_row t _ (by omega) hd.le] at hw
  have hlen : (pre.drop 5).length = pre.length - 5 := List.length_drop
  rw [← hlen] at hw
  rw [won_row t _ (by simp; omega) (by simp; omega), joint_append t _ h13, startTarget_append t _ h13,
    drop_append (by omega), List.length_append, List.length_singleton,
    show pre.length + 1 - 5 = (pre.drop 5).length + 1 by omega]
  refine (joint t pre (msgs pre (honest t))).rowWon_honest (joint_fits t pre _ hv) (by rw [hlen]; omega)
    (by rw [hlen, joint_packs]; omega) hw (fun c hc ↦ msgs_append _ (by omega)) ?_ y
  rw [show 5 + (pre.drop 5).length = pre.length by omega, msgs_append _ le_rfl, msgs_self, honest_msgs hv]
  simp only [honestMsg, show ¬pre.length < 12 by omega, show pre.length ≠ 12 by omega, hd, ↓reduceIte]

/-- In the slot rounds the claim is the slot weights' sum and the form's weights. -/
theorem slotWon_of_won (h1 : 5 + t.packs.rowAt t.packs.rowVars ≤ pre.length) (prover : List E → List E)
    (hw : Won t pre prover) :
    slotTarget t pre (msgs pre prover) (pre.length - t.slotAt 0) =
      ((joint t pre (msgs pre prover)).slots (rowsEnd t pre (msgs pre prover)).2
          (rowPoint t.packs (pre.drop 5) t.packs.rowVars)).T (chal pre t.slotAt (pre.length - t.slotAt 0)) +
        (joint t pre (msgs pre prover)).extra.T
          (rowPoint t.packs (pre.drop 5) t.packs.rowVars ++ chal pre t.slotAt (pre.length - t.slotAt 0)) := by
  have hrow := rowAt_rowVars hv.packs
  have hs0 : t.slotAt 0 = 5 + t.packs.rowAt t.packs.rowVars := by unfold Tail.slotAt; omega
  rcases h1.lt_or_eq with h1 | h1
  · exact (won_slot t prover h1).mp hw
  · set R := joint t pre (msgs pre prover)
    have h0 := (R.rowWon_at (pre.drop 5) (fun c ↦ msgs pre prover (5 + c)) (startTarget t pre (msgs pre prover))
      (joint_fits t pre _ hv) (i := t.packs.rowVars) le_rfl).mp
    have hc : ∀ r W, R.claim t.packs.rowVars r W = (R.slots W r).T [] + R.extra.T r :=
      R.claim_end (joint_fits t pre _ hv)
    rw [hc] at h0
    rw [won_row t prover (by omega) h1.ge, ← h1, Nat.add_sub_cancel_left] at hw
    rw [← h1, hs0, Nat.sub_self]
    simpa [slotTarget, chal, rowsEnd, R, joint_packs] using h0 hw

theorem honest_slot (h1 : 5 + t.packs.rowAt t.packs.rowVars ≤ pre.length)
    (h2 : pre.length < 5 + t.packs.rowAt t.packs.rowVars + t.slots) (hw : Won t pre (honest t)) (y : E) :
    Won t (pre ++ [y]) (honest t) := by
  have hrow := rowAt_rowVars hv.packs
  have hs0 : t.slotAt 0 = 5 + t.packs.rowAt t.packs.rowVars := by unfold Tail.slotAt; omega
  have h13 : 13 ≤ pre.length := by omega
  set j := pre.length - t.slotAt 0
  have hj : t.slotAt j = pre.length := by simp only [j, Tail.slotAt] at hs0 ⊢; omega
  set R := joint t pre (msgs pre (honest t))
  set r := rowPoint t.packs (pre.drop 5) t.packs.rowVars
  have hwj := slotWon_of_won t hv h1 _ hw
  have hmsg : honest t pre = R.honestSlot (rowsEnd t pre (msgs pre (honest t))).2 r (chal pre t.slotAt j) := by
    rw [honest_msgs hv]
    simp only [honestMsg, show ¬pre.length < 12 by omega, show pre.length ≠ 12 by omega,
      show ¬pre.length < 5 + t.packs.rowAt t.packs.rowVars by omega, ↓reduceIte]
    rfl
  have hrs : r.length + (chal pre t.slotAt j).length < R.vars := by
    simp only [r, R, joint, rowPoint_length, chal_length]
    omega
  rw [won_slot t _ (by simp; omega), List.length_append, List.length_singleton,
    show pre.length + 1 - t.slotAt 0 = j + 1 by omega, slotTarget_succ, slotTarget_append t _ hv hj.le,
    msgs_append _ hj.le, hj, getD_snoc rfl, chal_snoc (fun k hk ↦ by unfold Tail.slotAt at hj ⊢; omega) hj,
    joint_append t _ h13, rowsEnd_append t _ hv h1, rowPoint_drop_append t hv h1,
    formAt_append t _ h13, ← List.append_assoc, msgs_self, hwj, hmsg]
  exact R.slot_honest (joint_fits t pre _ hv) hrs y

/-- **The honest message keeps the claim true** at every challenge. -/
theorem won_honest (hlen : pre.length < t.challenges) (hw : Won t pre (honest t)) (y : E) :
    Won t (pre ++ [y]) (honest t) := by
  have hrow := rowAt_rowVars hv.packs
  rw [Tail.challenges] at hlen
  by_cases h12 : pre.length < 12
  · by_cases h2 : pre.length % 2 = 0
    · exact honest_r t hv (n := pre.length / 2) (by omega) (by omega) hw y
    · exact honest_lam t (n := pre.length / 2) (by omega) (by omega) hw y
  by_cases h12' : pre.length = 12
  · exact honest_rho t hv h12' hw y
  by_cases hd : pre.length < 5 + t.packs.rowAt t.packs.rowVars
  · exact honest_row t hv (by omega) hd hw y
  exact honest_slot t hv (by omega) (by omega) hw y

end Tail

/-- **π1's tail is complete.** From a true χ claim, a true bus claim and a true bytecode term, the tail accepts the
honest prover at every challenge. -/
theorem tailComplete (t : Tail) (hv : t.Valid) (hchi : transition t.packs t.trace t.u t.v = 0)
    (hbus : ∑ s ∈ range (2 ^ 7), t.X s * t.Y s = 0) (hbc : t.bytecodeValue = t.bytecode) (draws : List E)
    (hlen : draws.length = t.challenges) : t.accepts (Tail.honest t) draws := by
  have key : ∀ L ≤ draws.length, Tail.Won t (draws.take L) (Tail.honest t) := by
    intro L
    induction L with
    | zero => intro _; rw [List.take_zero]; exact Tail.won_nil t hv hchi hbus hbc
    | succ L ih =>
      intro hL
      rw [take_succ_getD (by omega)]
      exact Tail.won_honest t hv (by rw [List.length_take]; omega) (ih (by omega)) _
  rw [← Tail.won_iff_accepts t _ hv hlen, ← List.take_length (l := draws)]
  exact key _ le_rfl

end Pi1.Proof

end
