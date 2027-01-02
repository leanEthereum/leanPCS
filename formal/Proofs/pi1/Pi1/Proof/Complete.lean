module

public import Pi1.Proof.Sound
public import Pi1.Proof.CompleteTrace

/-!
# The packed χ argument is complete

The honest trace (`honestTrace`) leaves the weighted sum zero at every `(u, v)` (`polyV_honest`). The honest prover
sends the true fold messages, round polynomials and cover values, so the claim stays true after each challenge and the
verifier accepts (**`keccakComplete`**). The joint sum's honest messages (`JointSum.honestRow`, `JointSum.honestSlot`)
keep its claim true for any other part (`JointSum.rowWon_honest`, `JointSum.slot_honest`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak Pi1.Statement Finset Polynomial LeanPcs.Field
open Pi1.Rounds Base.Keccak
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.Pi1 (slotVars)

theorem msgs_self {pre : List E} (prover : List E → List E) : msgs pre prover pre.length = prover pre := by
  rw [msgs, List.take_length]

/-- The honest message of the sum of two round polynomials keeps the sum of their claims true. -/
theorem round_honest_add (H₁ H₂ : Polynomial E) (n : ℕ) (hn : n = 2 ∨ n = 3) (h₁ : H₁.natDegree ≤ n)
    (h₂ : H₂.natDegree ≤ n) (x : E) :
    round (H₁.eval 0 + H₁.eval 1 + (H₂.eval 0 + H₂.eval 1)) (honestSent (H₁ + H₂) n) n x =
      H₁.eval x + H₂.eval x := by
  rw [add_add_add_comm, ← eval_add, ← eval_add, ← eval_add]
  exact round_honest _ n hn (natDegree_add_le_of_degree_le h₁ h₂) x

/-- The cover's true values keep a true claim true. -/
theorem cover_honest (T : Terminal) (w : ℕ → E) (c K ξ : E)
    (h : c = K + (∑ x ∈ range 5, T.linear x * w x + ∑ x ∈ range 5, T.product x * w ((x + 1) % 5) * w ((x + 2) % 5))) :
    c + (cover T.linear T.product ([0, 2, 4].map w) ξ).2 =
      K + ∑ σ ∈ range 5, (cover T.linear T.product ([0, 2, 4].map w) ξ).1 σ * w σ := by
  rw [← sub_eq_zero, cover_sub, h]
  simp

/-! ## The stages of the rows -/

section Rows

variable {packs : Packs} (hv : packs.overflow → 3 ≤ packs.log)
include hv

theorem find?_rowAt {i : ℕ} (hi : i < packs.rowVars) :
    (List.range packs.rowVars).find? (packs.rowAt · = packs.rowAt i) = some i := by
  rw [List.find?_range_eq_some]
  exact ⟨by simp, List.mem_range.mpr hi, fun j hj ↦ by simpa using (rowAt_lt hv hj).ne⟩

theorem find?_rowAt_cover {i : ℕ} (hf : (packs.tables.find? (·.rowVars == i + 1)).isSome) :
    (List.range packs.rowVars).find? (packs.rowAt · = packs.rowAt i + 1) = none := by
  have hs := rowAt_succ hv i
  rw [List.find?_eq_none]
  intro j _
  have : packs.rowAt j ≠ packs.rowAt i + 1 := by
    rcases le_or_gt j i with h | h
    · have := rowAt_le hv h; omega
    · have := rowAt_le hv (show i + 1 ≤ j by omega); simp only [hf, ↓reduceIte] at hs; omega
  simpa using this

/-- A challenge of the rows is a row round's or the cover's after it. -/
theorem exists_row {L : ℕ} (h8 : 8 ≤ L) (hd : L < packs.rowAt packs.rowVars) : ∃ i < packs.rowVars,
    L = packs.rowAt i ∨ (L = packs.rowAt i + 1 ∧ (packs.tables.find? (·.rowVars == i + 1)).isSome) := by
  suffices ∀ k ≤ packs.rowVars, L < packs.rowAt k → ∃ i < k,
      L = packs.rowAt i ∨ (L = packs.rowAt i + 1 ∧ (packs.tables.find? (·.rowVars == i + 1)).isSome) by
    obtain ⟨i, hi, h⟩ := this _ le_rfl hd
    exact ⟨i, hi, h⟩
  intro k
  induction k with
  | zero => intro _ h; rw [rowAt_zero] at h; omega
  | succ k ih =>
    intro hk hL
    rcases Nat.lt_or_ge L (packs.rowAt k) with h | h
    · obtain ⟨i, hi, hc⟩ := ih (by omega) h
      exact ⟨i, by omega, hc⟩
    · have hs := rowAt_succ hv k
      refine ⟨k, by omega, ?_⟩
      split_ifs at hs with hf
      · rcases (show L = packs.rowAt k ∨ L = packs.rowAt k + 1 by omega) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hf⟩
      · exact Or.inl (by omega)

end Rows

/-! ## The joint sum's honest messages -/

namespace JointSum

variable (R : JointSum)

/-- The true values of the even slots `0, 2, 4` of the table that ends at row `i + 1`, at the row point. They are the
cover's message. -/
def evenAt (x : List E) (i : ℕ) : List E :=
  match R.packs.tables.find? (·.rowVars == i + 1) with
  | some t => [0, 2, 4].map fun σ ↦ foldAll R.word (rowPoint R.packs x (i + 1)) (t.start >>> (i + 1) + σ)
  | none => []

/-- **The honest message of the rows** at the challenges `x`, from the messages `sent` before it: the true round
polynomial at the verifier's slot weights, or the cover's true values. -/
noncomputable def honestRow (x : List E) (sent : ℕ → List E) (t0 : E) : List E :=
  match (List.range R.packs.rowVars).find? (R.packs.rowAt · = x.length) with
  | some i => honestSent (R.roundPoly (rowPoint R.packs x i) (R.rowState x sent t0 i).2) 3
  | none =>
    match (List.range R.packs.rowVars).find? (R.packs.rowAt · + 1 = x.length) with
    | some i => R.evenAt x i
    | none => []

/-- **The honest message of a slot round**, the true polynomial of the slots' sum and the other part. -/
noncomputable def honestSlot (W r s : List E) : List E := honestSent ((R.slots W r).H s + R.extra.H (r ++ s)) 2

variable {R} (hR : R.Fits)
include hR

/-- The honest message of the rows reads only the messages before it. -/
theorem honestRow_congr {x : List E} {sent sent' : ℕ → List E} {t0 : E} (h : ∀ c < x.length, sent' c = sent c) :
    R.honestRow x sent' t0 = R.honestRow x sent t0 := by
  unfold honestRow
  cases hf : (List.range R.packs.rowVars).find? (R.packs.rowAt · = x.length) with
  | none => rfl
  | some i =>
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hL : R.packs.rowAt i = x.length := by simpa using List.find?_some hf
    simp only
    rw [R.rowState_congr x sent t0 hR i hi.le (fun _ _ ↦ rfl) fun c hc ↦ h c (hL ▸ hc)]

/-- After a row round, the claim before the cover that follows it makes the claim true. -/
theorem rowWon_half {x : List E} {sent : ℕ → List E} {t0 : E} {i : ℕ} (hi : i < R.packs.rowVars)
    (hf : (R.packs.tables.find? (·.rowVars == i + 1)).isSome)
    (h : (R.half x sent t0 i).1 = R.claim i (rowPoint R.packs x (i + 1)) (R.half x sent t0 i).2) :
    R.RowWon x sent t0 (R.packs.rowAt i + 1) := by
  have hs := rowAt_succ hR.packs i
  simp only [hf, ↓reduceIte] at hs
  refine fun j _ ↦ ⟨fun hij ↦ absurd hij ?_, fun _ hij _ ↦ ?_⟩
  · rcases le_or_gt j i with h' | h'
    · have := rowAt_le hR.packs h'; omega
    · have := rowAt_le hR.packs (show i + 1 ≤ j by omega); omega
  · obtain rfl : j = i := by
      rcases lt_trichotomy j i with h' | h' | h'
      · have := rowAt_lt hR.packs h'; omega
      · exact h'
      · have := rowAt_lt hR.packs h'; omega
    exact h

/-- **The honest message of the rows keeps the claim true.** -/
theorem rowWon_honest {x : List E} {sent sent' : ℕ → List E} {t0 : E} (h8 : 8 ≤ x.length)
    (hd : x.length < R.packs.rowAt R.packs.rowVars) (hw : R.RowWon x sent t0 x.length)
    (hs : ∀ c < x.length, sent' c = sent c) (hm : sent' x.length = R.honestRow x sent t0) (y : E) :
    R.RowWon (x ++ [y]) sent' t0 (x.length + 1) := by
  have hv := hR.packs
  have hx {c : ℕ} (hc : c < x.length) : (x ++ [y]).getD c 0 = x.getD c 0 := getD_append_lt hc
  have hst {i : ℕ} (hi : i ≤ R.packs.rowVars) (hL : R.packs.rowAt i ≤ x.length) :
      R.rowState (x ++ [y]) sent' t0 i = R.rowState x sent t0 i :=
    R.rowState_congr x sent t0 hR i hi (fun c hc ↦ hx (by omega)) fun c hc ↦ hs c (by omega)
  obtain ⟨i, hi, hL | ⟨hL, hf⟩⟩ := exists_row hv h8 hd
  · have hrl := rowPoint_length R.packs x i
    obtain ⟨hdeg, h0, hev⟩ := R.claim_round hR (r := rowPoint R.packs x i) (W := (R.rowState x sent t0 i).2)
      (by rw [hrl]; exact hi) (fun h' ↦ by rw [hrl] at h' ⊢; exact (R.rowState_slots x sent t0 hR i hi.le).2 h')
    rw [hrl] at h0 hev
    have hmsg : sent' x.length = honestSent (R.roundPoly (rowPoint R.packs x i) (R.rowState x sent t0 i).2) 3 := by
      rw [hm, honestRow, hL, find?_rowAt hv hi]
    have hround : round (R.rowState x sent t0 i).1 (sent' x.length) 3 y =
        R.claim i (rowPoint R.packs x i ++ [y]) (fold (R.rowState x sent t0 i).2 y) := by
      rw [hmsg, (hw i hi.le).1 hL, h0, round_honest _ 3 (Or.inr rfl) hdeg, hev]
    have hpt : rowPoint R.packs (x ++ [y]) (i + 1) = rowPoint R.packs x i ++ [y] := by
      rw [rowPoint_succ, rowPoint_append _ hv hL.symm.le, ← hL, getD_append_self]
    have hhalf : R.half (x ++ [y]) sent' t0 i = roundStep (sent' x.length) y (R.rowState x sent t0 i) := by
      rw [half, hst hi.le hL.symm.le, ← hL, getD_append_self]
    cases hfi : R.packs.tables.find? (·.rowVars == i + 1) with
    | none =>
      have hs1 : R.packs.rowAt (i + 1) = x.length + 1 := by rw [rowAt_succ hv, hfi, ← hL]; rfl
      rw [← hs1, R.rowWon_at _ _ _ hR hi, rowState_succ, rowStep_eq]
      simp only [hfi]
      rw [show roundStep _ _ _ = R.half (x ++ [y]) sent' t0 i from rfl, hhalf, hpt, R.claim_succ hR hfi]
      exact hround
    | some t =>
      rw [hL]
      refine R.rowWon_half hR hi (by rw [hfi]; rfl) ?_
      rw [hhalf, hpt]
      exact hround
  · obtain ⟨t, hft⟩ := Option.isSome_iff_exists.mp hf
    have htm : t ∈ R.packs.tables := List.mem_of_find?_eq_some hft
    have htr : t.rowVars = i + 1 := by simpa using List.find?_some hft
    have hs1 : R.packs.rowAt (i + 1) = x.length + 1 := by rw [rowAt_succ hv, hft, ← hL]; rfl
    set r := rowPoint R.packs x (i + 1)
    have hrl : r.length = i + 1 := rowPoint_length _ _ _
    have hwh : (R.half x sent t0 i).1 = R.claim i r (R.half x sent t0 i).2 := (hw i hi.le).2 hi hL hf
    have hpt : rowPoint R.packs (x ++ [y]) (i + 1) = r := by
      rw [rowPoint_succ, rowPoint_append _ hv (by omega), hx (by omega), ← rowPoint_succ]
    set w : ℕ → E := fun σ ↦ foldAll R.word r (t.start >>> (i + 1) + σ)
    have hmsg : sent' x.length = [0, 2, 4].map w := by
      rw [hm, honestRow, hL, find?_rowAt_cover hv hf,
        show (List.range R.packs.rowVars).find? (R.packs.rowAt · + 1 = R.packs.rowAt i + 1) = some i by
          simpa using find?_rowAt hv hi]
      simp only [evenAt, hft]
      rfl
    have hhalf : roundStep (sent' (R.packs.rowAt i)) ((x ++ [y]).getD (R.packs.rowAt i) 0)
        (R.rowState (x ++ [y]) sent' t0 i) = R.half x sent t0 i := by
      rw [hst hi.le (by omega), hs _ (by omega), hx (by omega)]
      rfl
    rw [← hs1, R.rowWon_at _ _ _ hR hi, rowState_succ, rowStep_eq]
    simp only [hft]
    rw [hhalf, point_take _ _ hi, hpt, ← hL, hmsg, getD_append_self]
    obtain ⟨hb, ha⟩ := R.claim_cover_eq hR htm (hrl.trans htr.symm) (st := R.half x sent t0 i)
      (fun h' ↦ (R.half_slots x sent t0 hR hi).1 (hrl ▸ h'))
      (fun h' ↦ hrl ▸ (R.half_slots x sent t0 hR hi).2 (hrl ▸ h')) ([0, 2, 4].map w)
    rw [hrl, Nat.add_sub_cancel] at hb
    rw [hrl] at ha
    have h1 : (R.coverStep t (i + 1) r ([0, 2, 4].map w) y (R.half x sent t0 i)).1 = (R.half x sent t0 i).1 +
        (cover (terminal t R.u R.v R.f r).linear (terminal t R.u R.v R.f r).product ([0, 2, 4].map w) y).2 :=
      rfl
    rw [ha y, h1]
    exact cover_honest _ _ _ _ _ (hwh.trans hb)

/-- **The honest message of a slot round keeps the claim true.** -/
theorem slot_honest {W r s : List E} (hrs : r.length + s.length < R.vars) (y : E) :
    round ((R.slots W r).T s + R.extra.T (r ++ s)) (R.honestSlot W r s) 2 y =
      (R.slots W r).T (s ++ [y]) + R.extra.T (r ++ s ++ [y]) := by
  rw [(R.slots W r).T_eq s (by simp only [slots]; omega),
    R.extra.T_eq (r ++ s) (by rw [hR.extra, List.length_append]; exact hrs), honestSlot,
    round_honest_add _ _ 2 (Or.inl rfl) (ProdSum.deg_H _ _) (ProdSum.deg_H _ _), ProdSum.eval_H, ProdSum.eval_H]

end JointSum

/-! ## The honest prover of the packed χ argument -/

variable (packs : Packs) (c1 : Trace)

/-- The honest message after the challenges `pre`, from the messages `sent` before it: the fold's upper half, then the
joint sum's honest messages. -/
noncomputable def honestMsg (pre : List E) (sent : ℕ → List E) : List E :=
  let R := jointOf packs pre c1
  if pre.length < 2 then []
  else if pre.length < 8 then
    [upperHalf (2 ^ (5 - (pre.length - 2)))
      (foldsOf (bundle packs c1 (pre.getD 0 0) (pre.getD 1 0)) (lamsOf pre (pre.length - 2)))]
  else if pre.length < packs.rowAt packs.rowVars then R.honestRow pre sent (foldTarget packs pre sent 6)
  else
    R.honestSlot (rowsEnd packs pre sent c1).2 (rowPoint packs pre packs.rowVars)
      (slotPt packs pre (pre.length - slotAt packs 0))

/-- **The honest prover** sends the honest message after its own messages before it. -/
noncomputable def honestProver (pre : List E) : List E :=
  honestMsg packs c1 pre fun c ↦ if c < pre.length then honestProver (pre.take c) else []
termination_by pre.length
decreasing_by rw [List.length_take]; omega

variable {packs c1} {pre : List E} {y : E}

theorem foldTarget_congr {sent sent' : ℕ → List E} (h : ∀ c < 8, sent' c = sent c) :
    foldTarget packs pre sent' 6 = foldTarget packs pre sent 6 := by
  unfold foldTarget
  exact List.foldl_ext _ _ _ fun t k hk ↦ by rw [h _ (by simp only [List.mem_range] at hk; omega)]

variable (hv : packs.overflow → 3 ≤ packs.log)
include hv

/-- The honest message reads only the messages before it. -/
theorem honestMsg_congr {sent sent' : ℕ → List E} (h : ∀ c < pre.length, sent' c = sent c) :
    honestMsg packs c1 pre sent' = honestMsg packs c1 pre sent := by
  have hR := jointOf_fits packs pre c1 hv
  unfold honestMsg
  split_ifs with h2 h8 hd
  · rfl
  · rfl
  · rw [foldTarget_congr fun c hc ↦ h c (by omega)]
    exact JointSum.honestRow_congr hR h
  · have hrow := rowAt_rowVars hv
    unfold rowsEnd
    rw [foldTarget_congr fun c hc ↦ h c (by omega),
      (jointOf packs pre c1).rowState_congr pre sent _ hR packs.rowVars le_rfl (fun _ _ ↦ rfl) fun c hc ↦ h c (by
        simp only [jointOf_packs] at hc; omega)]

theorem honestProver_msgs : honestProver packs c1 pre = honestMsg packs c1 pre (msgs pre (honestProver packs c1)) := by
  rw [honestProver]
  exact honestMsg_congr hv fun c hc ↦ by simp only [hc, ↓reduceIte, msgs]

/-- In the slot rounds the claim is the slot weights' sum. -/
theorem slotWon_of_won (h1 : packs.rowAt packs.rowVars ≤ pre.length) (prover : List E → List E)
    (hw : Won packs pre c1 prover) :
    slotTarget packs pre (msgs pre prover) c1 (pre.length - slotAt packs 0) =
      ((jointOf packs pre c1).slots (rowsEnd packs pre (msgs pre prover) c1).2 (rowPoint packs pre packs.rowVars)).T
        (slotPt packs pre (pre.length - slotAt packs 0)) := by
  have hrow := rowAt_rowVars hv
  have hs0 : slotAt packs 0 = packs.rowAt packs.rowVars := by unfold slotAt; omega
  rcases h1.lt_or_eq with h1 | h1
  · exact (won_slot packs c1 prover h1).mp hw
  · have hR := jointOf_fits packs pre c1 hv
    have h0 := ((jointOf packs pre c1).rowWon_at pre (msgs pre prover) (foldTarget packs pre (msgs pre prover) 6) hR
      (i := packs.rowVars) le_rfl).mp
    have hc := (jointOf packs pre c1).claim_end hR
    simp only [jointOf_packs] at hc h0
    rw [hc, extra_jointOf, add_zero, h1] at h0
    have hD : 10 ≤ packs.rowVars := by
      obtain ⟨t, ht, hc⟩ := exists_cut hv
      have := (bWords_fits hv).2.2
      have := (mem_tables hv ht).2.1
      simp only [Packs.callVars] at *
      omega
    rw [← h1, hs0, Nat.sub_self]
    exact h0 ((won_row packs c1 prover (by omega) h1.ge).mp hw)

/-! ## The honest messages keep the claim true -/

theorem won_fold_honest (h2 : 2 ≤ pre.length) (h8 : pre.length < 8) (hw : Won packs pre c1 (honestProver packs c1)) :
    Won packs (pre ++ [y]) c1 (honestProver packs c1) := by
  obtain ⟨n, hn6, hL⟩ : ∃ n, n < 6 ∧ pre.length = 2 + n := ⟨pre.length - 2, by omega, by omega⟩
  rw [won_fold_pre packs c1 _ hL hn6] at hw
  rw [won_fold_snoc packs c1 _ hL hn6, ← hL, msgs_self, hw, honestProver_msgs hv]
  simp only [honestMsg, show ¬pre.length < 2 by omega, h8, ↓reduceIte, show pre.length - 2 = n by omega]
  rw [claimOf_foldBundle _ (by interval_cases n <;> norm_num)]
  rfl

theorem won_row_honest (h8 : 8 ≤ pre.length) (hd : pre.length < packs.rowAt packs.rowVars)
    (hw : Won packs pre c1 (honestProver packs c1)) : Won packs (pre ++ [y]) c1 (honestProver packs c1) := by
  set hp := honestProver packs c1
  have hrw : (jointOf packs pre c1).RowWon pre (msgs pre hp) (foldTarget packs pre (msgs pre hp) 6) pre.length := by
    rcases h8.lt_or_eq with h8 | h8
    · exact (won_row packs c1 hp h8 hd.le).mp hw
    · exact (won_eight packs c1 hp hv h8.symm).mp hw
  rw [won_row packs c1 hp (by simp; omega) (by simp; omega), jointOf_append packs c1 h8,
    foldTarget_append packs hp (by omega), List.length_append, List.length_singleton]
  refine (jointOf packs pre c1).rowWon_honest (jointOf_fits packs pre c1 hv) h8 hd hrw
    (fun c hc ↦ msgs_append hp hc.le) ?_ y
  rw [msgs_append hp le_rfl, msgs_self, show hp pre = honestMsg packs c1 pre (msgs pre hp) from honestProver_msgs hv]
  simp only [honestMsg, show ¬pre.length < 2 by omega, show ¬pre.length < 8 by omega, hd, ↓reduceIte]

theorem won_slot_honest (h1 : packs.rowAt packs.rowVars ≤ pre.length)
    (h2 : pre.length < packs.rowAt packs.rowVars + slotVars)
    (hw : Won packs pre c1 (honestProver packs c1)) : Won packs (pre ++ [y]) c1 (honestProver packs c1) := by
  set hp := honestProver packs c1
  have hrow := rowAt_rowVars hv
  have h8 : 8 ≤ pre.length := by omega
  set R := jointOf packs pre c1
  have hs0 : slotAt packs 0 = packs.rowAt packs.rowVars := by unfold slotAt; omega
  set j := pre.length - slotAt packs 0
  have hj : slotAt packs j = pre.length := by simp only [j, slotAt] at hs0 ⊢; omega
  have hwj := slotWon_of_won hv h1 hp hw
  set W := (rowsEnd packs pre (msgs pre hp) c1).2
  set r := rowPoint packs pre packs.rowVars
  have hmsg : hp pre = R.honestSlot W r (slotPt packs pre j) := by
    rw [show hp pre = honestMsg packs c1 pre (msgs pre hp) from honestProver_msgs hv]
    simp only [honestMsg, show ¬pre.length < 2 by omega, show ¬pre.length < 8 by omega,
      show ¬pre.length < packs.rowAt packs.rowVars by omega, ↓reduceIte]
    rfl
  have hrs : r.length + (slotPt packs pre j).length < R.vars := by
    simp only [r, R, jointOf, slotPt, rowPoint_length, List.length_map, List.length_range, slotVars]
    simp only [slotVars] at h2
    omega
  have hs := R.slot_honest (jointOf_fits packs pre c1 hv) (W := W) hrs y
  rw [extra_jointOf, extra_jointOf, add_zero, add_zero] at hs
  rw [won_slot packs c1 hp (by simp; omega), List.length_append, List.length_singleton,
    show pre.length + 1 - slotAt packs 0 = j + 1 by omega, slotTarget_succ,
    slotTarget_append packs c1 hp hv hj.le, msgs_append hp hj.le, hj, getD_append_self,
    slotPt_snoc packs hj, jointOf_append packs c1 h8, rowsEnd_append packs c1 hp hv h1,
    rowPoint_append packs hv h1, msgs_self, hwj, hmsg]
  exact hs

omit hv in
private theorem add_eq_zero_iff_eq'' (a b : E) : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

/-- **The honest messages keep the claim true.** -/
theorem won_snoc_honest (inputs : ℕ → KeccakState) (hpre : pre.length < packs.rowAt packs.rowVars + slotVars)
    (hwon : 2 ≤ pre.length → Won packs pre (honestTrace packs inputs) (honestProver packs (honestTrace packs inputs)))
    (y : E) : Won packs (pre ++ [y]) (honestTrace packs inputs) (honestProver packs (honestTrace packs inputs)) := by
  set c1 := honestTrace packs inputs
  set hp := honestProver packs c1
  rcases Nat.lt_or_ge pre.length 2 with h2 | h2
  · rcases Nat.lt_or_ge pre.length 1 with h1 | h1
    · obtain rfl := List.length_eq_zero_iff.mp (show pre.length = 0 by omega)
      rw [won_one packs c1 hp (by simp)]
      exact polyV_honest packs inputs hv _
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (show pre.length = 1 by omega)
      rw [won_fold packs c1 hp (by simp) (by simp)]
      have h := frobeniusForm packs hv c1 a y
      rw [← eval_polyV, polyV_honest packs inputs hv, eval_zero, eq_comm, add_eq_zero_iff_eq''] at h
      simpa [foldTarget, lamsOf, foldsOf] using h
  have hw := hwon h2
  rcases Nat.lt_or_ge pre.length 8 with h8 | h8
  · exact won_fold_honest hv h2 h8 hw
  rcases Nat.lt_or_ge pre.length (packs.rowAt packs.rowVars) with hd | hd
  · exact won_row_honest hv h8 hd hw
  · exact won_slot_honest hv hd hpre hw

omit hv

/-- **The packed χ argument is complete.** -/
theorem keccakComplete : KeccakComplete := by
  intro packs hv inputs
  refine ⟨honestTrace packs inputs, fun c hc ↦ ⟨input_honest packs inputs hv hc, output_honest packs inputs hv hc⟩,
    honestProver packs (honestTrace packs inputs), fun draws hlen ↦ ?_⟩
  have hc : draws.length = packs.rowAt packs.rowVars + slotVars := by
    rw [hlen, Packs.challenges, rowAt_rowVars hv]; simp [slotVars]; omega
  have key : ∀ L, 1 ≤ L → L ≤ draws.length →
      Won packs (draws.take L) (honestTrace packs inputs) (honestProver packs (honestTrace packs inputs)) := by
    intro L
    induction L with
    | zero => intro h; omega
    | succ L ih =>
      intro _ hL
      rw [take_succ_getD (by omega)]
      refine won_snoc_honest hv inputs (by rw [List.length_take]; omega)
        (fun h2 ↦ ih (by simp at h2; omega) (by omega)) _
  have h1 : 1 ≤ draws.length := by rw [hc]; simp [slotVars]
  rw [← won_iff_accepts packs _ _ hv hlen, ← List.take_length (l := draws)]
  exact key _ h1 le_rfl

end Pi1.Proof

end
