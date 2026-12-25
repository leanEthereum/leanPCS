-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Piop.Sound3

@[expose] public section

/-!
# π1-rec4's rounds and its opened transcript read as π1-rec3's

**`rec4Rounds κ nV np`**: round `0` (`C1`'s root, then its values; `c, β, γ` and the zerocheck's first coordinate
`c'`: four challenges); Flock's rounds between (**`kRoundsMid κ`**: the skip's, the zerocheck's `14 + κ`, `v_a, v_b`
and `α`, the lincheck's `11`); `C2`'s round (the `64` slices and the out-of-domain answer; `t` and the ring map's
`f_0 … f_3`); the values' round (`ρ`, `λ`, `f_4`, `f_5`); the batch's `np` pair rounds and its last plain round. Round
`0`'s number of values `n0` is a parameter (`7` in `Spec.Pi1`: the six row counts and the answer).

**The opened transcript as π1-rec3's** (`opT κ q`): round `0` split in two (`c, β, γ`; Flock's first round `c'`),
`C2`'s and the values' rounds split into Flock's last round (the slices, `f_0 … f_5`) and π1-rec3's two.
-/

namespace Pi1.Piop

open LeanVM.Parameters Pi1.Rounds Pi1.Flock Finset

/-- **Flock's rounds between round `0`'s draw and `C2`'s**. -/
def kRoundsMid (κ : ℕ) : List Pi1.Rounds.RoundSpec :=
  [⟨false, 8, 0⟩] ++ List.replicate (14 + κ) ⟨false, 2, 0⟩ ++ [⟨false, 2, 0⟩] ++ List.replicate 11 ⟨false, 2, 0⟩

theorem kRoundsPre_eq (κ : ℕ) (r0 : Pi1.Rounds.RoundSpec) : Keccak.kRoundsPre κ r0 = r0 :: kRoundsMid κ := rfl

/-- `kRoundsMid` has `27 + κ` rounds. -/
theorem length_kRoundsMid (κ : ℕ) : (kRoundsMid κ).length = 27 + κ := by
  simp only [kRoundsMid, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

/-- **π1-rec4's rounds**, round `0` with `n0` values. -/
def rec4Rounds (n0 κ nV np : ℕ) : List Pi1.Rounds.RoundSpec :=
  [⟨true, n0, 3⟩] ++ kRoundsMid κ ++ [⟨true, 65, 4⟩, ⟨false, nV, 3⟩] ++ List.replicate np ⟨false, 8, 0⟩ ++
    [⟨false, 2, 0⟩]

/-- `rec4Rounds` has `31 + κ + np` rounds. -/
theorem length_rec4Rounds (n0 κ nV np : ℕ) : (rec4Rounds n0 κ nV np).length = 31 + κ + np := by
  simp only [rec4Rounds, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    length_kRoundsMid]
  omega

/-- A transcript fitting `rs₁ ++ rs₂` has a prefix that fits `rs₁`. -/
theorem doneFits_append_take : ∀ (rs₁ rs₂ : List Pi1.Rounds.RoundSpec) (d : Done),
    DoneFits (rs₁ ++ rs₂) d → DoneFits rs₁ (d.take rs₁.length)
  | [], _, _, _ => by simp [DoneFits]
  | r :: rs₁, rs₂, [], h => by simp [DoneFits] at h
  | r :: rs₁, rs₂, x :: d, h => by
    simp only [List.cons_append, DoneFits] at h
    simp only [List.length_cons, List.take_succ_cons, DoneFits]
    exact ⟨h.1, h.2.1, doneFits_append_take rs₁ rs₂ d h.2.2⟩

section Op

variable {M : Type} (κ : ℕ)

/-- Round `0` as π1-rec3's: `c, β, γ`. -/
def r0Op (q : Op M) : (Option M × List E) × List E := ((rd q 0).1, (rd q 0).2.take 3)

/-- Flock's first round: `c'`. -/
def vr0Op (q : Op M) : (Option M × List E) × List E := ((none, []), [(rd q 0).2.getD 3 0])

/-- Flock's last round: the slices, the map. -/
def lastOp (q : Op M) : (Option M × List E) × List E :=
  ((none, (rd q (flockEnd κ)).1.2.take 64), (rd q (flockEnd κ)).2.drop 1 ++ (rd q (29 + κ)).2.drop 2)

/-- **π1-rec4's opened transcript as π1-rec3's.** -/
def opT (q : Op M) : Op M :=
  if q.length ≤ flockEnd κ then [r0Op q, vr0Op q] ++ q.drop 1
  else [r0Op q, vr0Op q] ++ (q.drop 1).take (27 + κ) ++
    [lastOp κ q, (((rd q (flockEnd κ)).1.1, (rd q (flockEnd κ)).1.2.drop 64), (rd q (flockEnd κ)).2.take 1),
      ((rd q (29 + κ)).1, (rd q (29 + κ)).2.take 2)] ++ q.drop (30 + κ)

/-- **Flock's front in π1-rec4's opened transcript**: its first round, then the rounds `1 … 27 + κ`. -/
def vFrontO (q : Op M) : Done :=
  ((none, []), [(rd q 0).2.getD 3 0]) :: ((q.drop 1).take (27 + κ)).map fun x => ((none, x.1.2), x.2)

variable {κ}

/-- Round `0` of `opT` is `r0Op`. -/
theorem rd_opT_zero (q : Op M) : rd (opT κ q) 0 = r0Op q := by
  unfold opT
  split_ifs <;> rfl

/-- Up to `28 + κ` rounds, `opT` adds one round. -/
theorem length_opT_le (q : Op M) (h1 : 1 ≤ q.length) (h2 : q.length ≤ flockEnd κ) :
    (opT κ q).length = q.length + 1 := by
  rw [opT, ite_eq_left h2]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop]
  omega

/-- Below `28 + κ` rounds, `opT` commutes with appending a round. -/
theorem opT_append_le (p : Op M) (x : (Option M × List E) × List E) (h1 : 1 ≤ p.length)
    (h2 : p.length + 1 ≤ flockEnd κ) : opT κ (p ++ [x]) = opT κ p ++ [x] := by
  have hr : rd (p ++ [x]) 0 = rd p 0 := rd_append_lt _ _ 0 (by omega)
  rw [opT, ite_eq_left (by simp; omega), opT, ite_eq_left (by omega)]
  simp only [r0Op, vr0Op, hr, List.drop_append_of_le_length h1, List.append_assoc]

/-- Up to `28 + κ` rounds, Flock's rounds in `opT` are `vFrontO`. -/
theorem fdOf_opT_le (q : Op M) (_h1 : 1 ≤ q.length) (h2 : q.length ≤ flockEnd κ) :
    fdOf (29 + κ) (opT κ q) = vFrontO κ q := by
  rw [opT, ite_eq_left h2, vFrontO, fdOf]
  have ht : (q.drop 1).take (27 + κ) = q.drop 1 := List.take_of_length_le (by simp; omega)
  have ht2 : (q.drop 1).take (flockEnd κ) = q.drop 1 := List.take_of_length_le (by simp; omega)
  simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, ht,
    show 29 + κ = (flockEnd κ) + 1 by omega, List.take_succ_cons, ht2, List.map_cons, vr0Op]

/-- `vFrontO` has `28 + κ` rounds once `q` does. -/
theorem length_vFrontO (q : Op M) (h : flockEnd κ ≤ q.length) : (vFrontO κ q).length = flockEnd κ := by
  simp only [vFrontO, List.length_cons, List.length_map, List.length_take, List.length_drop]
  omega

/-- From `30 + κ` rounds on, `opT` adds two rounds. -/
theorem length_opT_ge (q : Op M) (h : 30 + κ ≤ q.length) : (opT κ q).length = q.length + 2 := by
  rw [opT, ite_eq_right (by omega)]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]
  omega

/-- Round `30 + κ` of `opT` is `C2`'s round without the slices, with challenge `t` only. -/
theorem rd_opT_c2 (q : Op M) (h : 30 + κ ≤ q.length) :
    rd (opT κ q) (30 + κ) = (((rd q (flockEnd κ)).1.1, (rd q (flockEnd κ)).1.2.drop 64), (rd q (flockEnd κ)).2.take 1) := by
  rw [opT, ite_eq_right (by omega)]
  have hl : ([r0Op q, vr0Op q] ++ (q.drop 1).take (27 + κ)).length = 29 + κ := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]
    omega
  unfold rd
  rw [List.getD_eq_getElem?_getD, List.append_assoc ([r0Op q, vr0Op q] ++ (q.drop 1).take (27 + κ)),
    List.getElem?_append_right (by omega), hl, show 30 + κ - (29 + κ) = 1 by omega]
  rfl

/-- Round `31 + κ` of `opT` is the values' round with its first two challenges. -/
theorem rd_opT_v (q : Op M) (h : 30 + κ ≤ q.length) :
    rd (opT κ q) (31 + κ) = ((rd q (29 + κ)).1, (rd q (29 + κ)).2.take 2) := by
  rw [opT, ite_eq_right (by omega)]
  have hl : ([r0Op q, vr0Op q] ++ (q.drop 1).take (27 + κ)).length = 29 + κ := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]
    omega
  unfold rd
  rw [List.getD_eq_getElem?_getD, List.append_assoc ([r0Op q, vr0Op q] ++ (q.drop 1).take (27 + κ)),
    List.getElem?_append_right (by omega), hl, show 31 + κ - (29 + κ) = 2 by omega]
  rfl

/-- Flock's rounds in `opT` are `vFrontO` followed by the last round `lastOp`. -/
theorem fdOf_opT_ge (q : Op M) (h : 30 + κ ≤ q.length) :
    fdOf (29 + κ) (opT κ q) = vFrontO κ q ++ [((none, (lastOp κ q).1.2), (lastOp κ q).2)] := by
  have hl : ((q.drop 1).take (27 + κ)).length = 27 + κ := by simp; omega
  rw [opT, ite_eq_right (by omega), vFrontO, fdOf]
  simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.append_assoc,
    show 29 + κ = (flockEnd κ) + 1 by omega, List.take_succ_cons, List.map_cons, vr0Op, List.take_append, hl,
    List.take_of_length_le (show ((q.drop 1).take (27 + κ)).length ≤ flockEnd κ by omega),
    show flockEnd κ - (27 + κ) = 1 by omega, List.take_succ_cons, List.take_zero, List.map_append, List.map_cons,
    List.map_nil]

/-- The batch's rounds in `opT` are those of `q`. -/
theorem brOf_opT (q : Op M) (h : 30 + κ ≤ q.length) : brOf (29 + κ) (opT κ q) = brOf (27 + κ) q := by
  rw [opT, ite_eq_right (by omega), brOf, brOf]
  have hl : ([r0Op q, vr0Op q] ++ (q.drop 1).take (27 + κ) ++
      [lastOp κ q, (((rd q (flockEnd κ)).1.1, (rd q (flockEnd κ)).1.2.drop 64), (rd q (flockEnd κ)).2.take 1),
        ((rd q (29 + κ)).1, (rd q (29 + κ)).2.take 2)]).length = 29 + κ + 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]
    omega
  rw [List.drop_left' hl, show 27 + κ + 3 = 30 + κ by omega]

/-- Past `30 + κ` rounds, `opT` commutes with appending a round. -/
theorem opT_append_ge (p : Op M) (x : (Option M × List E) × List E) (h : 30 + κ ≤ p.length) :
    opT κ (p ++ [x]) = opT κ p ++ [x] := by
  have hr : ∀ j, j < p.length → rd (p ++ [x]) j = rd p j := fun j hj => rd_append_lt _ _ j hj
  rw [opT, ite_eq_right (by simp; omega), opT, ite_eq_right (by omega)]
  simp only [r0Op, vr0Op, lastOp, hr 0 (by omega), hr (flockEnd κ) (by omega), hr (29 + κ) (by omega),
    List.drop_append_of_le_length (by omega : 1 ≤ p.length),
    List.drop_append_of_le_length (by omega : 30 + κ ≤ p.length),
    List.take_append_of_le_length (by simp; omega : 27 + κ ≤ (p.drop 1).length), List.append_assoc]

end Op

end Pi1.Piop

end
