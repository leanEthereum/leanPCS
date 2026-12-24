-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The last link is legacy
-- `b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/Rec4/Final4.lean`'s (`uniFinalK4`), on the code link's chain program.
module

public import Pi1.Ids.FinalBatch

@[expose] public section

/-!
# The last link of π1-rec4

**`last_link`**: on a completed run of the code link's chain program (`Pi1.Sound.Code.prog`, its rounds
`rec4Rounds 7 κ valuesCount np`) whose zeros vanish and whose three openings hold of the commitments' words (`C1`'s
`w1`, `C2`'s `w2`, the setup's), the opened transcript (`Link.openedOf (wsOf κ w1 w2) done`) ends in `piop`'s last
state — given the row counts in range (`CountsFit`), Flock's result of its shape (`FlockGood`), the batch's challenges
narrow, and the bridges `FinalBridges`.

**`lostWon`**: with round `0`'s relation false of `C1`'s words, that transcript is lost at the start and won at the
end (`RbrPiop.LostWon`), the chain's `LostWonIn` at π1's instance.
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound UniStatement Spec Spec.Pi1 Pi1.Sound.Code Pi1.Piop

variable {F : _root_.KeccakVm.KeccakFlockSpec} (D : Dep) (hT : UniKeccakSound.KF.TerminalSpecK F)
  {rel : St4 → Stk → Prop} {inst : St4 → Lv42.Protocol.M3Instance}
  {stack : (s : St4) → Stk → LeanVM.Protocol.Column (inst s).μ} {input : (s : St4) → (inst s).Stmt}
  (B : BusModelG inst stack input) (P : St4 → Stk → List E → Done → Stk → List (Polynomial E))
  {d n degBad np : ℕ} (br : Bridges4 D hT rel B P d n degBad np)
  (hr : rounds D.shape = rec4Rounds 7 D.κ valuesCount np)
  (hP : ∀ (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (x y : UMsg × List E) (c2 : Stk),
    fd.length = 28 + D.κ → P s c1 ch (fd ++ [x]) c2 = P s c1 ch (fd ++ [y]) c2)

/-- **The last link of π1-rec4.** -/
theorem last_link (fb : FinalBridges D) (pi : Spec.Bytes) (done : Done) (tl : List E)
    (w1 w2 : Pi1.Sound.Chain.Words) (hd : DoneFits (rounds D.shape) done) (htl : tl.length = 3)
    (hz : (prog D.shape (publicWords pi)).ZerosVanish done tl)
    (hcf : CountsFit D.shape ((roundAt done 0).1.2.take 6)) (hfg : FlockGood D.κ (fdD D.κ done)) (h6 : D.shape.heights.length = 6)
    (hnar : ∀ x ∈ done.drop (30 + D.κ), ∃ z, x.2 = [narrowE z])
    (hclaims : ∀ op ∈ ((prog D.shape (publicWords pi)).out done tl).openings,
      HoldsW (wordsFor D w1 w2 op.1) op.2.1 op.2.2) :
    ∃ p m c, Pi1.Sound.Link.openedOf (wsOf D.κ w1 w2) done = p ++ [(m, c)] ∧
      (piop D hT B P br hr hP).post pi p m c := by
  rw [hr] at hd
  have hl := FlockSound.Uni.doneFits_length hd
  rw [length_rec4Rounds] at hl
  set Q := Pi1.Sound.Link.openedOf (wsOf D.κ w1 w2) done with hQ
  have hQl : Q.length = done.length := by simp [hQ, Pi1.Sound.Link.openedOf]
  have hne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨Q.dropLast, (Q.getLast hne).1, (Q.getLast hne).2, (List.dropLast_append_getLast hne).symm, ?_⟩
  have hq0 : ∀ x, vals0 Q x = (roundAt done 0).1.2 := by
    intro x
    rcases hdn : done with _ | ⟨d0, rest⟩
    · rw [hdn, List.length_nil] at hl; omega
    · simp [hQ, hdn, Pi1.Sound.Link.openedOf, vals0, roundAt]
  have hv0 : vals0 Q.dropLast (Q.getLast hne).1 = (roundAt done 0).1.2 := by
    rw [← vals0_append Q.dropLast (Q.getLast hne).1 (Q.getLast hne).2 (Q.getLast hne).1,
      show Q.dropLast ++ [((Q.getLast hne).1, (Q.getLast hne).2)] = Q from List.dropLast_append_getLast hne]
    exact hq0 _
  change uniPostK4 hT (ids4 D hT B P br) (pairBatchRec3 np) (pi, (vals0 Q.dropLast (Q.getLast hne).1).take 6)
    (mapOp Q.dropLast) (mapMsg (Q.getLast hne).1) (Q.getLast hne).2
  rw [hv0]
  unfold uniPostK4
  rw [show mapOp Q.dropLast ++ [(mapMsg (Q.getLast hne).1, (Q.getLast hne).2)] = mapOp Q by
    conv_rhs => rw [← List.dropLast_append_getLast hne]
    rw [mapOp_append]
    rfl]
  have hlen : (mapOp Q).length = done.length := by rw [length_mapOp, hQl]
  rw [uniSK4_ne hT _ _ _ _ (by omega), uniSK3_ge hT _ _ _ _ (by rw [length_opT_ge _ (by omega)]; omega)]
  refine ⟨stk w1, ?_, stk w2, ?_, ?_, ?_, ?_⟩
  · rw [rd_opT_zero, r0Op, rd_open _ _ 0 (by omega), wsOf_zero]
    rfl
  · rw [rd_opT_c2 _ (by omega), rd_open _ _ (28 + D.κ) (by omega), wsOf_c2]
    rfl
  · rw [fdOf_opT_open _ _ _ (by omega)]
    exact doneFits_fdD done hd
  · rw [fdOf_opT_open _ _ _ (by omega)]
    exact zerosVanish_fdD D.shape (publicWords pi) done tl hd hz
  · have r2 := rd_open (wsOf D.κ w1 w2) done (28 + D.κ) (by omega)
    have rv := rd_open (wsOf D.κ w1 w2) done (29 + D.κ) (by omega)
    have r0 := rd_open (wsOf D.κ w1 w2) done 0 (by omega)
    rw [← hQ] at r2 rv r0
    rw [rd_opT_c2 _ (by omega), rd_opT_v _ (by omega), rd_opT_zero, r0Op, fdOf_opT_open _ _ _ (by omega),
      brOf_opT_open _ _ _ (by omega), r2, rv, r0]
    by_cases hzb : (zb D (fdD D.κ done)).eval (tOf D done) = 0
    · exact Or.inl hzb
    · right
      have he := finalE_eq_end D pi done tl hd h6
      have hzero : (endOf D pi done tl).2 = 0 := by
        rw [← he.1]
        exact hz.2 _ (List.mem_singleton_self _)
      have hcl : ∀ op ∈ (endOf D pi done tl).1, HoldsW (wordsFor D w1 w2 op.1) op.2.1 op.2.2 := by
        rw [← he.2]
        exact hclaims
      have hvals : ValsFit (valsOf D done) := by
        obtain ⟨x0, M, y, v, B, hdn, hM, -, -, -, -, -, ⟨-, hvl⟩, -, -⟩ := rec4_cut done hd
        unfold ValsFit valsOf
        have hvl' : v.1.2.length = valuesCount := hvl
        rw [hdn, roundAt_cut_v x0 M y v B hM, hvl']
        unfold valuesCount
        omega
      exact batch_state D fb br.vars pi done tl w1 w2 hd ⟨hcf, hfg, hvals⟩ hzb hnar htl hzero hcl

/-- **The opened transcript of a completed run is lost at the start and won at the end**, when round `0`'s relation
is false of `C1`'s words at the row counts the run carries. -/
theorem lostWon (fb : FinalBridges D) (pi : Spec.Bytes) (done : Done) (tl : List E)
    (w1 w2 : Pi1.Sound.Chain.Words) (hd : DoneFits (rounds D.shape) done) (htl : tl.length = 3)
    (hz : (prog D.shape (publicWords pi)).ZerosVanish done tl)
    (hcf : CountsFit D.shape ((roundAt done 0).1.2.take 6)) (hfg : FlockGood D.κ (fdD D.κ done))
    (h6 : D.shape.heights.length = 6) (hnar : ∀ x ∈ done.drop (30 + D.κ), ∃ z, x.2 = [narrowE z])
    (hclaims : ∀ op ∈ ((prog D.shape (publicWords pi)).out done tl).openings,
      HoldsW (wordsFor D w1 w2 op.1) op.2.1 op.2.2)
    (hrel : ¬ rel (pi, (roundAt done 0).1.2.take 6) (stk w1)) :
    (piop D hT B P br hr hP).LostWon pi (Pi1.Sound.Link.openedOf (wsOf D.κ w1 w2) done) := by
  obtain ⟨p, m, c, he, hpost⟩ := last_link D hT B P br hr hP fb pi done tl w1 w2 hd htl hz hcf hfg h6 hnar hclaims
  have hl := FlockSound.Uni.doneFits_length hd
  rw [hr, length_rec4Rounds] at hl
  obtain ⟨d0, rest, hdn⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega) : done ≠ [])
  have hQ : Pi1.Sound.Link.openedOf (wsOf D.κ w1 w2) done =
      ((some w1, d0.1.2), d0.2) :: (Pi1.Sound.Link.openedOf (wsOf D.κ w1 w2) done).tail := by
    rw [hdn]
    unfold Pi1.Sound.Link.openedOf
    rw [List.zipIdx_cons, List.map_cons]
    simp only [wsOf_zero]
    rfl
  rw [hQ]
  refine ⟨fun hpre ↦ hrel ?_, p, m, c, by rw [← hQ, he], hpost⟩
  have := piop_pre_nil D hT B P br hr hP pi w1 d0.1.2 hpre
  simpa [hdn, roundAt] using this

end Pi1.Ids

end

/-- info: 'Pi1.Ids.last_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.last_link

/-- info: 'Pi1.Ids.lostWon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.lostWon
