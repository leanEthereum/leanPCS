-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Read
import Pi1.Sound.Code.Link

@[expose] public section

/-!
# The last link: Flock's transcript in a completed run

A completed transcript of π1-rec4's rounds (`rec4Rounds n0 κ nV np`) cuts into round `0`, Flock's rounds between,
`C2`'s round, the values' round and the batch's (`rec4_cut`). Flock's transcript in it (`fdD κ done`, π1-rec3's
Flock rounds) is completed (`doneFits_fdD`), and its zero, the structured terminal, is the one the run requires in
`C2`'s round (`zerosVanish_fdD`).
-/

namespace Pi1.Ids

open LeanVM.Parameters Pi1.Rounds Spec Spec.Pi1 Pi1.Sound.Code Pi1.Piop

theorem doneFits_append_split : ∀ (a b : List Pi1.Rounds.RoundSpec) (d : Done), DoneFits (a ++ b) d →
    ∃ d1 d2, d = d1 ++ d2 ∧ DoneFits a d1 ∧ DoneFits b d2
  | [], b, d, h => ⟨[], d, rfl, trivial, h⟩
  | s :: a, b, [], h => by simp [DoneFits] at h
  | s :: a, b, x :: d, h => by
    simp only [List.cons_append, DoneFits] at h
    obtain ⟨d1, d2, rfl, h1, h2⟩ := doneFits_append_split a b d h.2.2
    exact ⟨x :: d1, d2, rfl, ⟨h.1, h.2.1, h1⟩, h2⟩

theorem doneFits_append : ∀ (a b : List Pi1.Rounds.RoundSpec) (d1 d2 : Done), DoneFits a d1 → DoneFits b d2 →
    DoneFits (a ++ b) (d1 ++ d2)
  | [], _, [], _, _, h => h
  | _ :: a, b, (_, _) :: d1, d2, h1, h2 => ⟨h1.1, h1.2.1, doneFits_append a b d1 d2 h1.2.2 h2⟩
  | [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, h, _ => h.elim

/-- Rounds without a root fit their messages with the roots dropped. -/
theorem doneFits_strip : ∀ (rs : List Pi1.Rounds.RoundSpec) (d : Done), (∀ r ∈ rs, r.root = false) → DoneFits rs d →
    DoneFits rs (d.map fun y ↦ ((none, y.1.2), y.2))
  | [], [], _, _ => trivial
  | r :: rs, y :: d, hr, h => by
    simp only [DoneFits, List.map_cons] at h ⊢
    refine ⟨⟨?_, h.1.2⟩, h.2.1, doneFits_strip rs d (fun r' hr' ↦ hr r' (by simp [hr'])) h.2.2⟩
    simp [hr r (by simp)]
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

/-- Rounds without a root have messages without a root. -/
theorem strip_eq : ∀ (rs : List Pi1.Rounds.RoundSpec) (d : Done), (∀ r ∈ rs, r.root = false) → DoneFits rs d →
    d.map (fun y ↦ ((none, y.1.2), y.2)) = d
  | [], [], _, _ => rfl
  | r :: rs, (m, c) :: d, hr, h => by
    simp only [DoneFits] at h
    have hm : m.1 = none := by
      have := h.1.1
      rw [hr r (by simp)] at this
      simpa using this
    simp only [List.map_cons, strip_eq rs d (fun r' hr' ↦ hr r' (by simp [hr'])) h.2.2]
    rw [← hm]
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem root_kRoundsMid (κ : ℕ) : ∀ r ∈ kRoundsMid κ, r.root = false := by
  intro r hr
  simp only [kRoundsMid, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hr
  rcases hr with ((h | ⟨-, h⟩) | h) | ⟨-, h⟩ <;> subst h <;> rfl

/-- **A completed transcript of π1-rec4's rounds, cut** into round `0` (`x0`), Flock's rounds (`M`), `C2`'s round
(`y`), the values' round (`v`) and the batch's rounds (`B`): what each part fits. -/
structure Rec4Cut (n0 κ nV np : ℕ) (x0 : UMsg × List E) (M : Done) (y v : UMsg × List E) (B : Done) : Prop where
  flock_length : M.length = 27 + κ
  zero_fits : x0.1.Fits ⟨true, n0, 3⟩
  zero_chals : x0.2.length = 4
  flock_fits : DoneFits (kRoundsMid κ) M
  c2_fits : y.1.Fits ⟨true, 65, 4⟩
  c2_chals : y.2.length = 5
  values_fits : v.1.Fits ⟨false, nV, 3⟩
  values_chals : v.2.length = 4
  batch_fits : DoneFits (List.replicate np ⟨false, 8, 0⟩ ++ [⟨false, 2, 0⟩]) B

/-- **A completed transcript of π1-rec4's rounds, cut** (`Rec4Cut`). -/
theorem rec4_cut {n0 κ nV np : ℕ} (done : Done) (hd : DoneFits (rec4Rounds n0 κ nV np) done) :
    ∃ x0 M y v B, done = x0 :: (M ++ y :: v :: B) ∧ Rec4Cut n0 κ nV np x0 M y v B := by
  have e : rec4Rounds n0 κ nV np = ⟨true, n0, 3⟩ :: (kRoundsMid κ ++
      (⟨true, 65, 4⟩ :: ⟨false, nV, 3⟩ :: (List.replicate np ⟨false, 8, 0⟩ ++ [⟨false, 2, 0⟩]))) := by
    simp [rec4Rounds]
  rw [e] at hd
  rcases done with _ | ⟨⟨m0, c0⟩, rest⟩
  · exact hd.elim
  obtain ⟨h0, h0c, hr⟩ := hd
  obtain ⟨M, R, rfl, hM, hR⟩ := doneFits_append_split _ _ _ hr
  rcases R with _ | ⟨⟨my, cy⟩, _ | ⟨⟨mv, cv⟩, B⟩⟩
  · exact hR.elim
  · exact hR.2.2.elim
  obtain ⟨hy, hyc, hv, hvc, hB⟩ := hR
  refine ⟨(m0, c0), M, (my, cy), (mv, cv), B, rfl, ⟨?_, h0, h0c, hM, hy, hyc, hv, hvc, hB⟩⟩
  rw [DoneFits.length_eq hM, length_kRoundsMid]

section Cut

variable {κ : ℕ} (x0 : UMsg × List E) (M : Done) (y v : UMsg × List E) (B : Done) (hM : M.length = 27 + κ)
include hM

theorem roundAt_cut_c2 : roundAt (x0 :: (M ++ y :: v :: B)) (flockEnd κ) = y := by
  rw [roundAt, show flockEnd κ = (27 + κ) + 1 by omega, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega), hM, Nat.sub_self]
  rfl

theorem roundAt_cut_v : roundAt (x0 :: (M ++ y :: v :: B)) (29 + κ) = v := by
  rw [roundAt, show 29 + κ = (27 + κ) + 1 + 1 by omega, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega), hM, show 27 + κ + 1 - (27 + κ) = 1 by omega]
  rfl

theorem drop_cut : (x0 :: (M ++ y :: v :: B)).drop (30 + κ) = B := by
  rw [show 30 + κ = (M.length + 2) + 1 by omega, List.drop_succ_cons, List.drop_append,
    List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
  rfl

theorem take_cut : ((x0 :: (M ++ y :: v :: B)).drop 1).take (27 + κ) = M := by
  rw [List.drop_one, List.tail_cons, List.take_left' hM]

end Cut

/-! ## Flock's transcript is completed -/

/-- **Flock's transcript in a completed run is completed.** -/
theorem doneFits_fdD {n0 κ nV np : ℕ} (done : Done) (hd : DoneFits (rec4Rounds n0 κ nV np) done) :
    DoneFits (Pi1.Flock.Keccak.kProg3 κ).rounds (fdD κ done) := by
  obtain ⟨x0, M, y, v, B, rfl, hc⟩ := rec4_cut done hd
  have hM := hc.flock_length
  have e : (Pi1.Flock.Keccak.kProg3 κ).rounds = (Pi1.Flock.Keccak.r0Rec3 :: kRoundsMid κ) ++
      [⟨false, 64, 5⟩] := rfl
  rw [e]
  unfold fdD vFrontD lastD
  rw [take_cut x0 M y v B hM, roundAt_cut_c2 x0 M y v B hM, roundAt_cut_v x0 M y v B hM]
  refine doneFits_append _ _ _ _ ⟨⟨rfl, rfl⟩, rfl, doneFits_strip _ _ (root_kRoundsMid κ) hc.flock_fits⟩ ?_
  refine ⟨⟨rfl, ?_⟩, ?_, trivial⟩
  · have h65 : y.1.2.length = 65 := hc.c2_fits.2
    simp only [List.length_take, h65]
    rfl
  · simp only [List.length_append, List.length_drop, hc.c2_chals, hc.values_chals]

/-- Flock's front in a completed run: its first round, then the rounds `1 … 27 + κ` as they are. -/
theorem vFrontD_eq {n0 κ nV np : ℕ} (done : Done) (hd : DoneFits (rec4Rounds n0 κ nV np) done) :
    vFrontD κ done = vFront4 κ done := by
  obtain ⟨x0, M, y, v, B, rfl, hc⟩ := rec4_cut done hd
  unfold vFrontD vFront4
  rw [take_cut x0 M y v B hc.flock_length, strip_eq _ _ (root_kRoundsMid κ) hc.flock_fits]

theorem length_vFrontD (κ : ℕ) (done : Done) (h : flockEnd κ ≤ done.length) : (vFrontD κ done).length = flockEnd κ := by
  simp only [vFrontD, List.length_cons, List.length_map, List.length_take, List.length_drop]
  omega

/-! ## Flock's zero -/

theorem kProg3_zeros (κ : ℕ) (d : Done) (msg : UMsg) :
    (Pi1.Flock.Keccak.kProg3 κ).zeros d msg =
      if d.length = flockEnd κ then [Pi1.Flock.Keccak.kTerm κ (Pi1.Flock.Keccak.sampRec3 κ) d msg.2] else [] := rfl

/-- **Flock's zero in a completed run vanishes**: π1-rec3's Flock zero on `fdD` is the run's `C2`-round zero. -/
theorem zerosVanish_fdD (S : Shape) (pw : List E) (done : Done) (tl : List E) {np nV : ℕ}
    (hd : DoneFits (rec4Rounds 7 (kappa S) nV np) done) (hz : (prog S pw).ZerosVanish done tl) :
    (Pi1.Flock.Keccak.kProg3 (kappa S)).ZerosVanish (fdD (kappa S) done) [] := by
  set κ := kappa S with hκ
  have hl := DoneFits.length_eq hd
  rw [length_rec4Rounds] at hl
  have hvl : (vFrontD κ done).length = flockEnd κ := length_vFrontD κ done (by omega)
  refine ⟨fun j hj z hzj ↦ ?_, fun z hz' ↦ absurd (show z ∈ ([] : List E) from hz') List.not_mem_nil⟩
  rw [kProg3_zeros] at hzj
  have hjl : ((fdD κ done).take j).length = j := by rw [List.length_take]; omega
  rw [hjl] at hzj
  split_ifs at hzj with hj28
  · subst hj28
    have ht : (fdD κ done).take (flockEnd κ) = vFrontD κ done := by
      rw [fdD, List.take_left' hvl]
    have hg : ((fdD κ done)[flockEnd κ]'hj) = lastD κ done := by
      simp only [fdD]
      rw [List.getElem_append_right (by omega)]
      simp [hvl]
    rw [ht, hg, List.mem_singleton] at hzj
    have h := hz.1 (flockEnd κ) (by omega)
    have hlen : (done.take (flockEnd κ)).length = c2Round S := by
      rw [List.length_take, c2Round_eq]; omega
    have hpz : (prog S pw).zeros (done.take (flockEnd κ)) (done[flockEnd κ]'(by omega)).1 =
        [flockZeroE κ (done.take (flockEnd κ)) ((done[flockEnd κ]'(by omega)).1.2.take Spec.Pi1.kBits)] := by
      show (if (done.take (flockEnd κ)).length = 0 then _ else if (done.take (flockEnd κ)).length = c2Round S then _
        else []) = _
      rw [ite_eq_right (by rw [hlen, c2Round_eq]; omega), ite_eq_left hlen]
    rw [hpz] at h
    refine (h _ (List.mem_singleton_self _)).symm ▸ ?_
    rw [hzj]
    unfold flockZeroE lastD
    have hv4 : vFront4 κ (done.take (flockEnd κ)) = vFront4 κ done := by
      unfold vFront4 roundAt
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
        List.drop_take, List.take_take]
      congr 3
      omega
    have hr : roundAt done (flockEnd κ) = done[flockEnd κ]'(by omega) := by
      rw [roundAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    rw [hv4, ← vFrontD_eq done hd, hr]
    rfl
  · exact absurd hzj List.not_mem_nil

end Pi1.Ids

end
