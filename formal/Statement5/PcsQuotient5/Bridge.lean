-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the executable layouts of `Layout.lean` against `formal/V5zCore`'s (`haLayout`, `kerLayout`).
import PcsQuotient5.Reduction
import V5zCore.Protocol5
import Kc5.Protocol

/-!
# The executable layouts are `V5zCore`'s

`V5zCore` states the layouts as selection maps (`selectLin`): `haLayout n` (`W`) and `kerLayout` (`T`), each table
`dataOf D + maskOf r` with the mask coordinates `r` in an order of its own. The transcription (`Layout.lean`) fills
the tables as the Rust does, from a `RunCoins` read at table positions. Here:

* `RunCoins.ofCoins5`: the `RunCoins` of `V5zCore.Coins5` (each mask word the mask coordinate the selection puts
  there), so the prover can be run on the abstract coins;
* `MaskHA.embed_eq_table` (every `n ≥ 8`): `MaskHA.embed` with those masks is `(haLayout n).table`, word for word;
* `MaskKer.embed_eq_table`: `MaskKer.embed 24` is `kerLayout.table` (`T` at `2^28`), the data the `TData`'s words;
* `MaskHA.embedPoint_ofFn`, `MaskKer.point_ofFn`: the claim points are `haPoint`, `kerPoint`.

The Rust draws the masks in another order (`Random.lean`): a bijection of the coordinates, which uniform coins do
not see.
-/

namespace PcsQuotient5

open LeanVM.Parameters PcsQuotient V5zCore

/-! ### The coins -/

/-- `W`'s mask word at position `i` of a table of `2^n` words, from the mask coordinates `r` of `haLayout n`. -/
def haMaskWord (n : ℕ) (r : Fin (3 * 2 ^ (n - 2)) → K) (i : ℕ) : K :=
  if h : i < 2 ^ n then (haMaskSel n ⟨i, h⟩).elim 0 r else 0

/-- `T`'s `μ` at `(g, x)` from the mask coordinates of `kerLayout`: coordinate `5 · place`. -/
def kerMu (r : Fin (5 * kerSupportCard) → K) (g x : ℕ) : K := (finOpt _ (5 * kerPlace g x)).elim 0 r

/-- `T`'s `a = 1` word of slot `f` at `(g, x)`: coordinate `5 · place + 1 + f`. -/
def kerFree (r : Fin (5 * kerSupportCard) → K) (g f x : ℕ) : K := (finOpt _ (5 * kerPlace g x + 1 + f)).elim 0 r

/-- **The executable prover's coins of `V5zCore.Coins5`** (the deployed sizes: `2^26`-word `W`, `T` at `m = 24`). -/
def RunCoins.ofCoins5 (c : V5zCore.Coins5) : RunCoins where
  pad k := if h : k < padRows then c.pad ⟨k, h⟩ else (0, 0, 0)
  maskW := haMaskWord 26 c.maskW
  muT := kerMu c.maskT
  freeT := kerFree c.maskT

/-! ### Arithmetic -/

theorem finOpt_elim_getD (a : Array K) (k j : ℕ) (hk : a.size = k) :
    (finOpt k j).elim 0 (fun j ↦ a.getD j.val 0) = a.getD j 0 := by
  unfold finOpt
  split
  · rfl
  · simp only [Option.elim_none]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    rfl

/-! ### `W` -/

theorem MaskHA.embed_getD (data : Array K) (mw : ℕ → K) (v : ℕ) (hv : v < 4 * data.size) :
    (MaskHA.embed data mw).getD v 0 =
      if MaskHA.isData (Nat.log2 data.size + 2) v then data.getD (MaskHA.dataOf (Nat.log2 data.size + 2) v) 0
      else mw v := by
  unfold MaskHA.embed
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hv]

theorem MaskHA.embed_eq_table (n : ℕ) (hn : 8 ≤ n) (data : Array K) (hsize : data.size = 2 ^ (n - 2))
    (r : Fin (3 * 2 ^ (n - 2)) → K) (i : Fin (2 ^ n)) :
    (MaskHA.embed data (haMaskWord n r)).getD i.val 0 =
      (haLayout n).table (fun j ↦ data.getD j.val 0) r i := by
  have hlog : Nat.log2 data.size + 2 = n := by
    rw [hsize, Nat.log2_two_pow]; omega
  have hsz : 4 * data.size = 2 ^ n := by
    rw [hsize, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
  have hi : i.val < 4 * data.size := by rw [hsz]; exact i.isLt
  rw [MaskHA.embed_getD data _ _ hi, hlog]
  show _ = (haDataSel n i).elim 0 (fun j ↦ data.getD j.val 0) + (haMaskSel n i).elim 0 r
  have hmw : haMaskWord n r i.val = (haMaskSel n i).elim 0 r := by simp [haMaskWord, i.isLt]
  rw [hmw]
  have hA : 2 ^ (n - 6) = 2 ^ (n - 6 - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  have hA' : 2 ^ (n - 6 + 1) = 2 ^ (n - 6 - 1) * 2 * 2 := by rw [pow_succ, hA]
  have hpos : 0 < 2 ^ (n - 6 - 1) := by positivity
  have e1 : MaskHA.inLane n = n - 6 := rfl
  unfold MaskHA.isData MaskHA.dataOf haDataSel haMaskSel
  simp only [e1, hA, hA']
  generalize 2 ^ (n - 6 - 1) = A at hpos ⊢
  generalize i.val = v
  have k1 : v % (A * 2) / A % 2 = v / A % 2 := by rw [Nat.mod_mul_right_div_self, Nat.mod_mod]
  have k2 : v % (A * 2) % A = v % A := Nat.mod_mul_right_mod v A 2
  have k3 : v / (A * 2) / 2 = v / (A * 2 * 2) := Nat.div_div_eq_div_mul _ _ _
  simp only [k1, k2, k3]
  by_cases h1 : v / A % 2 = 1 <;> by_cases h2 : v / (A * 2) % 2 = 0 <;> simp [h1, h2]
  rw [Nat.mul_comm (v / (A * 2 * 2)) A]
  unfold finOpt
  split
  · rfl
  · simp only [Option.elim_none]
    rw [Array.getElem?_eq_none (by omega)]
    rfl

/-- The witness claim's point is `haPoint`. -/
theorem MaskHA.embedPoint_ofFn (n : ℕ) (hn : 8 ≤ n) (p : Fin (n - 2) → E) :
    MaskHA.embedPoint (List.ofFn p) = List.ofFn (haPoint n p) := by
  apply List.ext_getElem
  · simp [MaskHA.embedPoint, MaskHA.inLane, laneFold]; omega
  · intro k h1 h2
    simp only [List.length_ofFn] at h2
    have e1 : MaskHA.inLane ((List.ofFn p).length + 2) - 1 = n - 7 := by
      simp only [MaskHA.inLane, laneFold, List.length_ofFn]; omega
    simp only [MaskHA.embedPoint, e1, List.getElem_ofFn, haPoint]
    by_cases ha : k < n - 7
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp [ha]
    · rw [dif_neg ha]
      by_cases hb : k < n - 7 + 2
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.length_take, List.length_ofFn]
        have : min (n - 7) (n - 2) = n - 7 := by omega
        simp only [this]
        by_cases hc : k = n - 7
        · subst hc; simp
        · have hk : k = n - 6 := by omega
          subst hk
          simp [show n - 6 ≠ n - 7 by omega, show n - 6 - (n - 7) = 1 by omega]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_take, List.length_ofFn, List.length_cons,
          List.length_nil, List.getElem_drop, List.getElem_ofFn]
        have : min (n - 7) (n - 2) = n - 7 := by omega
        simp only [this, show k ≠ n - 7 by omega, show k ≠ n - 6 by omega, if_false,
          show k - 2 < n - 2 by omega, dite_true]
        congr 1; ext; simp; omega

/-! ### `T` -/

/-- `T`'s data vector (`kerLayout.dataDim = 3 · 2^25`) of a `TData`: coordinate `3 e + l` limb `l` of element
`e = x + 2^20 g`. -/
def MaskKer.TData.vec (dt : MaskKer.TData) : Fin (3 * 2 ^ 25) → K :=
  fun j ↦ dt.word 24 (j.val % 3) (j.val / 3 / 2 ^ 20) (j.val / 3 % 2 ^ 20)

/-- The `RunCoins` of `T`'s mask coordinates (only `muT`, `freeT` are read by `MaskKer.embed`). -/
def RunCoins.ofMaskT (r : Fin (5 * kerSupportCard) → K) : RunCoins :=
  ⟨fun _ ↦ (0, 0, 0), fun _ ↦ 0, kerMu r, kerFree r⟩

theorem MaskKer.embed_eq_table (dt : MaskKer.TData) (r : Fin (5 * kerSupportCard) → K) (i : Fin (2 ^ 28)) :
    (MaskKer.embed 24 dt (RunCoins.ofMaskT r)).getD i.val 0 = kerLayout.table dt.vec r i := by
  have hi : i.val < 2 ^ (24 + 4) := i.isLt
  have lhs : (MaskKer.embed 24 dt (RunCoins.ofMaskT r)).getD i.val 0 =
      (let x := i.val % 2 ^ 20
       let f := i.val / 2 ^ 20 % 4
       let a := i.val / 2 ^ 22 % 2
       let g := i.val / 2 ^ 22 / 2
       let on := MaskKer.masked 24 g x
       if a = 1 then (if on then kerFree r g f x else 0)
       else
         let mu := if on then kerMu r g x else 0
         if f = 3 then mu else dt.word 24 (MaskKer.slotLimb f) g x + (if f = 1 then 0 else mu)) := by
    unfold MaskKer.embed
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos hi]
    rfl
  rw [lhs]
  show _ = (kerDataSel i).elim 0 dt.vec + (kerMaskSel i).elim 0 r
  unfold kerDataSel kerMaskSel MaskKer.masked MaskKer.maskGroups MaskKer.maskRun MaskKer.kernelBits kerMu kerFree
  have hv := i.isLt
  generalize i.val = v at hv ⊢
  norm_num only at hv ⊢
  obtain ⟨x, f, a, g, hx, hf, ha, hg, rfl⟩ : ∃ x f a g, x < 1048576 ∧ f < 4 ∧ a < 2 ∧ g < 32 ∧
      v = x + 1048576 * f + 4194304 * a + 8388608 * g :=
    ⟨v % 1048576, v / 1048576 % 4, v / 4194304 % 2, v / 8388608, by omega, by omega, by omega, by omega,
      by omega⟩
  have q1 : (x + 1048576 * f + 4194304 * a + 8388608 * g) % 1048576 = x := by omega
  have q2 : (x + 1048576 * f + 4194304 * a + 8388608 * g) / 1048576 % 4 = f := by omega
  have q3 : (x + 1048576 * f + 4194304 * a + 8388608 * g) / 4194304 % 2 = a := by omega
  have q4 : (x + 1048576 * f + 4194304 * a + 8388608 * g) / 4194304 / 2 = g := by omega
  have q5 : (x + 1048576 * f + 4194304 * a + 8388608 * g) / 8388608 = g := by omega
  simp only [q1, q2, q3, q4, q5]
  have hvec : ∀ l (hl : l < 3), dt.vec ⟨l + 3 * (x + 1048576 * g), by norm_num; omega⟩ = dt.word 24 l g x := by
    intro l hl
    have p20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    have e1 : (l + 3 * (x + 1048576 * g)) % 3 = l := by omega
    have e2 : (l + 3 * (x + 1048576 * g)) / 3 / 1048576 = g := by omega
    have e3 : (l + 3 * (x + 1048576 * g)) / 3 % 1048576 = x := by omega
    unfold MaskKer.TData.vec
    simp only [p20, e1, e2, e3]
  have hfin : ∀ l (hl : l < 3), finOpt (3 * 2 ^ 25) (l + 3 * (x + 1048576 * g)) =
      some ⟨l + 3 * (x + 1048576 * g), by norm_num; omega⟩ := by
    intro l hl; unfold finOpt; rw [dif_pos]
  have hfin0 := hfin 0 (by decide)
  have hvec0 := hvec 0 (by decide)
  simp only [Nat.zero_add] at hfin0 hvec0
  interval_cases a <;> interval_cases f <;>
    simp (config := { decide := true }) only [kerLimbOfSlot, MaskKer.slotLimb, Option.bind, ite_true, ite_false,
      Option.elim, hfin0, hvec0, hfin 1 (by decide), hfin 2 (by decide), hvec 1 (by decide),
      hvec 2 (by decide), Bool.or_eq_true, decide_eq_true_eq, add_zero, zero_add,
      show min (2048 : ℕ) 1048576 = 2048 from rfl] <;>
    split_ifs <;> first | rfl | exact (add_zero _).symm

/-- The copy claim's point is `kerPoint` (`T` at `2^28`): `s`'s 23 coefficient coordinates, then the digit and kind
coordinates, around the fixed limb and `a` coordinates. -/
theorem MaskKer.point_ofFn (p : Fin 25 → E) :
    MaskKer.point 24 (List.ofFn fun k : Fin 23 ↦ p (Fin.castLE (by omega) k)) limbCoordinates.1.1
      limbCoordinates.1.2 (p 23) (p 24) = List.ofFn (kerPoint p) := by
  have e0 : limbCoordinates.1.1 = Y ^ 2 / (1 + Y ^ 2) := by
    simp only [limbCoordinates, div_eq_mul_inv, sq]; rfl
  have e1 : limbCoordinates.1.2 = Y / (1 + Y) := by
    simp only [limbCoordinates, div_eq_mul_inv]; rfl
  rw [e0, e1]
  apply List.ext_getElem
  · simp [MaskKer.point, MaskKer.kernelBits]
  · intro k h1 h2
    simp only [List.length_ofFn] at h2
    simp only [List.getElem_ofFn, kerPoint]
    simp only [MaskKer.point, MaskKer.kernelBits, show (24 : ℕ) - 4 = 20 from rfl]
    interval_cases k <;> simp

/-- **The claims at a challenge that is not degenerate**, in `Kc5`'s terms: what `reduce` leaves, written out
(`claimsAt5` unfolded), for the bridge to `Kc5.Accepts5`. -/
theorem claimsAt5_eq (logRows : ℕ) (stmt : Statement) (α s c0 c23 r : E) (vals : Fin 4 → E) (nU nV : E)
    (hd : degenerate5 (cellVars logRows - 1) α s nU nV = false) :
    claimsAt5 logRows stmt α s c0 c23 r vals nU nV =
      let h := cellVars logRows - 1
      let z := wAt5 s h h
      let zeta := z * s
      let gamma : E := ofK (Domain.point (2 ^ h))
      let dd := (α + s) * (α + nU) * ((α + s + gamma) * (α + nV))
      let p := coords5 s h
      some
        { witness := ⟨MaskHA.embedPoint ([c0] ++ (p.drop 1).take (h - 1) ++ [c23]),
            normRest5 s h * wRead5 c0 c23 s vals⟩
          wiring := ⟨p ++ [r], normAll5 s h * ((1 + r) * nU + r * nV)⟩
          copy := ⟨MaskKer.point (cellVars logRows) p limbCoordinates.1.1 limbCoordinates.1.2
              (zeta * (1 + zeta)⁻¹) (dd * (zeta + dd)⁻¹),
            limbCoordinates.2 * normAll5 s h * (1 + zeta)⁻¹ * s *
              restAt5 y3 α s gamma nU nV (z * pinnedAt5 stmt s (vals 0)) (rowsNextAt5 s h) vals *
              (zeta + dd)⁻¹⟩ } := by
  unfold claimsAt5
  rw [if_neg (by simp [hd])]

/-- `wRead5` is `Kc5.wRead`. -/
theorem wRead5_eq (c0 c23 s : E) (x : Fin 4 → E) : wRead5 c0 c23 s x = Kc5.wRead c0 c23 s x := rfl

/-- The stream of a proof reads back as the proof. -/
theorem ofStream5_stream5 (p : V5zCore.ReductionProof5) : ofStream5 (stream5 p) = some p := by
  obtain ⟨⟨⟨w0, w1⟩, wo⟩, ⟨⟨t0, t1⟩, tz⟩, vals, nu, nv⟩ := p
  simp only [stream5, CommitmentScalars.stream, List.ofFn_succ, List.ofFn_zero, ofStream5,
    List.cons_append, List.nil_append, Option.some.injEq]
  congr 1
  funext i
  fin_cases i <;> rfl

end PcsQuotient5
