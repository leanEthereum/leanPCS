-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Build
public import Pi1.Piop.Narrow4

@[expose] public section

/-!
# π1-rec4's PIOP on the chain's words, its errors and its counts

**`piop D hT B P br hr hP : RbrPiop (Code.rounds D.shape) Spec.Bytes Words`**: π1-rec4's round-by-round PIOP
(`Pi1.Piop.uniPiopK4`) for its identity model `ids4 D hT B P br`, the batch `pairBatchRec3 np`, on the code link's
rounds (`hr : Code.rounds D.shape = rec4Rounds 7 κ valuesCount np`), read on the chain's words and statements
(`RbrPiop.onWords`: the statement the public input and round `0`'s six row counts as read). Its first state is round
`0`'s relation (`piop_pre_nil`).

**Its errors** (`piop_err`): round `j`'s is at most `errNum j / |E|`, `errNum` explicit (`errNum_*`): round `0` the
bus's `16 N + ncv − 1` and Flock's first challenge's `2^(7 + κ) − 1`; Flock's rounds the sizes of their bad sets;
`C2`'s `degSum + degBad + 60`; the values' `nRel + 1 + 30`; a pair round `8 · 2^32`, the last `2 · 2^32`.
**Its counts** (`piop_count`): the rate answers turning round `j` number at most `errNum j · 2^896`, its challenges
read off the rate as the layout draws them (`chalsOfDraw`: wide `n`, plain `1`, narrow the first cut).

`hP`: the identities as polynomials read Flock's transcript but its last round (the map), as `zb` does
(`zb_front`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound UniStatement Spec Spec.Pi1 Pi1.Sound.Code Pi1.Piop Pi1.Sound.Rate Finset
open scoped ENNReal

/-! ## Flock's point does not read its last round -/

theorem kOutT_fst_append (κ : ℕ) (d : Done) (hd : d.length = 28 + κ) (x y : UMsg × List E) :
    (UniKeccakSound.KF.kOutT κ (UniKeccakSound.KF.sampRec3 κ) (d ++ [x])).1 =
      (UniKeccakSound.KF.kOutT κ (UniKeccakSound.KF.sampRec3 κ) (d ++ [y])).1 := by
  have e0 : ∀ x : UMsg × List E,
      UniKeccakSound.KF.sampRec3 κ (d ++ [x]) = squares ((FlockSound.Uni.rd d 0).2.headD 0) (7 + κ) := fun x => by
    rw [UniKeccakSound.KF.sampRec3, FlockSound.Uni.rd_append_left (by omega)]
  have e1 : ∀ x : UMsg × List E, FlockSound.Uni.rd (d ++ [x]) 1 = FlockSound.Uni.rd d 1 := fun x =>
    FlockSound.Uni.rd_append_left (by omega)
  have e2 : ∀ x : UMsg × List E, ((d ++ [x]).drop 2).take (14 + κ) = (d.drop 2).take (14 + κ) := fun x => by
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  have e3 : ∀ x : UMsg × List E, FlockSound.Uni.rd ((d ++ [x]).drop (16 + κ)) 0 =
      FlockSound.Uni.rd (d.drop (16 + κ)) 0 := fun x => by
    rw [FlockSound.Uni.rd_drop, FlockSound.Uni.rd_drop, FlockSound.Uni.rd_append_left (by omega)]
  have e4 : ∀ x : UMsg × List E, ((d ++ [x]).drop (17 + κ)).take 11 = (d.drop (17 + κ)).take 11 := fun x => by
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  simp only [UniKeccakSound.KF.kOutT, UniKeccakSound.KF.kOutOf, e0, e1, e2, e3, e4]

/-- **The merge polynomial reads Flock's front only.** -/
theorem zb_front (D : Dep) (fd : Done) (x y : UMsg × List E) (hd : fd.length = 28 + D.κ) :
    zb D (fd ++ [x]) = zb D (fd ++ [y]) := by
  unfold zb flockPointAt
  rw [kOutT_fst_append D.κ fd hd x y]

/-! ## The PIOP -/

variable {F : _root_.KeccakVm.KeccakFlockSpec} (D : Dep) (hT : UniKeccakSound.KF.TerminalSpecK F)
  {rel : St4 → Stk → Prop} {inst : St4 → Lv42.Protocol.M3Instance}
  {stack : (s : St4) → Stk → LeanVM.Protocol.Column (inst s).μ} {input : (s : St4) → (inst s).Stmt}
  (B : BusModelG inst stack input) (P : St4 → Stk → List E → Done → Stk → List (Polynomial E))
  {d n degBad np : ℕ} (br : Bridges4 D hT rel B P d n degBad np)
  (hr : rounds D.shape = rec4Rounds 7 D.κ valuesCount np)
  (hP : ∀ (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (x y : UMsg × List E) (c2 : Stk),
    fd.length = 28 + D.κ → P s c1 ch (fd ++ [x]) c2 = P s c1 ch (fd ++ [y]) c2)

/-- **π1-rec4's PIOP on the chain's words**: the statement the public input, round `0`'s row counts read off its
values. -/
noncomputable def piop : RbrPiop (rounds D.shape) Spec.Bytes Pi1.Sound.Chain.Words :=
  RbrPiop.onWords (RbrPiop.cast hr.symm
    (uniPiopK4 hT (ids4 D hT B P br) (pairBatchRec3 np) (fun fd x y h ↦ zb_front D fd x y h) hP 7))
    (fun vals ↦ vals.take 6)

/-- **The first state is round `0`'s relation** on `C1`'s words, at the row counts the message carries. -/
theorem piop_pre_nil (pi : Spec.Bytes) (w : Pi1.Sound.Chain.Words) (vals : List E)
    (h : (piop D hT B P br hr hP).pre pi [] (some w, vals)) : rel (pi, vals.take 6) (stk w) := by
  change uniPreK4 hT (ids4 D hT B P br) (pairBatchRec3 np) (pi, vals.take 6) [] (some (stk w), vals) at h
  unfold uniPreK4 at h
  rw [ite_eq_left (List.length_nil : ([] : Op Stk).length = 0)] at h
  obtain ⟨c', hc', hr'⟩ := h
  cases hc'
  exact hr'

end Pi1.Ids

end

/-- info: 'Pi1.Ids.piop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.piop
