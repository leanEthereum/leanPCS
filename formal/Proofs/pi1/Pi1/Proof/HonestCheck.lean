module

public import Pi1.Proof.HonestPi1
public import Pi1.Proof.HonestSync
public import Pi1.Proof.KnowledgeEnd
public import Pi1.Proof.KnowledgeWon

/-!
# The last check holds on the honest transcript

A transcript whose tail rounds carry the honest tail prover's messages at their challenges (round `k` answers the
challenges of the rounds before it) passes the last check of π1's verifier as a chain program, if its first five
challenges are good and the bytecode's value is true (**`check_honest`**). The honest prover's message at the
challenges `l` is its message at the challenges of the rounds before `l`'s round (`honest_take_chalsBefore`), so the
round messages are the tail prover's at every challenge, and `Tail.Won` carries over (`won_congr`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Pi1.Statement Finset Pi1.Proof.FiatShamir Pi1.Proof.Knowledge
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- **The honest message of a round's challenges.** The honest tail prover's message after `l` is its message after
the challenges of the rounds before `l`'s round. -/
theorem honest_take_chalsBefore (t : Tail) (l : List E) :
    Tail.honest t (l.take (chalsBefore (tailRound l.length))) = Tail.honest t l := by
  by_cases h : l.length < 12
  · have hr : chalsBefore (tailRound l.length) = 2 * (l.length / 2) := by
      unfold chalsBefore tailRound
      split_ifs <;> omega
    have hlen : (l.take (2 * (l.length / 2))).length = 2 * (l.length / 2) := by rw [List.length_take]; omega
    rw [hr, Tail.honest.eq_1 t (l.take _), Tail.honest.eq_1 t l]
    simp only [Tail.honestMsg, hlen, h, show 2 * (l.length / 2) < 12 by omega,
      show 2 * (l.length / 2) / 2 = l.length / 2
      by omega, ↓reduceIte, Tail.chal_take (show ∀ k < l.length / 2, 2 * k < 2 * (l.length / 2) by omega),
      Tail.chal_take (show ∀ k < l.length / 2, 2 * k + 1 < 2 * (l.length / 2) by omega)]
  · have hr : chalsBefore (tailRound l.length) = l.length := by
      unfold chalsBefore tailRound
      split_ifs <;> omega
    rw [hr, List.take_length]

/-- **The honest message of the rows has three values** at each row challenge and each cover. -/
theorem _root_.Pi1.Proof.JointSum.length_honestRow (R : JointSum) (hv : R.packs.overflow → 3 ≤ R.packs.log)
    {x : List E}
    {sent : ℕ → List E} {t0 : E} (h8 : 8 ≤ x.length) (hd : x.length < R.packs.rowAt R.packs.rowVars) :
    (R.honestRow x sent t0).length = 3 := by
  obtain ⟨i, hi, hL | ⟨hL, hf⟩⟩ := exists_row hv h8 hd
  · unfold JointSum.honestRow
    rw [hL, find?_rowAt hv hi]
    rfl
  · have hcover : (List.range R.packs.rowVars).find? (R.packs.rowAt · + 1 = R.packs.rowAt i + 1) = some i := by
      rw [List.find?_range_eq_some]
      exact ⟨by simp, List.mem_range.mpr hi, fun j hj ↦ by simpa using (rowAt_lt hv hj).ne⟩
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hf
    unfold JointSum.honestRow
    rw [hL, find?_rowAt_cover hv hf, hcover]
    simp only [JointSum.evenAt, hT, List.length_map, List.length_cons, List.length_nil]

/-- The honest message of the rows has at most three values. -/
theorem _root_.Pi1.Proof.JointSum.length_honestRow_le (R : JointSum) (x : List E) (sent : ℕ → List E) (t0 : E) :
    (R.honestRow x sent t0).length ≤ 3 := by
  unfold JointSum.honestRow JointSum.evenAt
  split
  · exact le_rfl
  · split
    · split <;> simp
    · simp

theorem sum_tailCount (k : ℕ) : ∑ j ∈ range k, tailCount j = chalsBefore k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, ih, chalsBefore_succ]

/-- The rounds' challenges of the chain's layout. -/
theorem drawsFit_length {D : Done} (hfit : DrawsFit chainLayout D) {k : ℕ} (hk : k < D.length) :
    (D[k]).2.length = if k = 0 then 5 else if k < 8 then 2 else 1 := by
  rw [hfit k hk]
  unfold chainLayout
  dsimp only
  split_ifs <;> rfl

/-- The tail's challenges before round `k` are `chalsBefore k`. -/
theorem length_tailChalsOf_take {D : Done} (hfit : DrawsFit chainLayout D) {k : ℕ} (hk : k + 2 ≤ D.length) :
    (tailChalsOf (D.take (k + 2))).length = chalsBefore k := by
  rw [tailChalsOf, show (D.take (k + 2)).drop 2 = (D.drop 2).take k by simp [List.drop_take], length_flatMap_snd,
    List.length_take, List.length_drop, min_eq_left (by omega), ← sum_tailCount]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
    drawsFit_length hfit (by omega), tailCount]
  split_ifs <;> omega

/-- **The tail's challenges before a round** are the first challenges of the transcript's tail. -/
theorem tailChalsOf_take {D : Done} (hfit : DrawsFit chainLayout D) {k : ℕ} (hk : k + 2 ≤ D.length) :
    tailChalsOf (D.take (k + 2)) = (tailChalsOf D).take (chalsBefore k) := by
  have hsplit : tailChalsOf D = tailChalsOf (D.take (k + 2)) ++ ((D.drop (k + 2)).flatMap (·.2)) := by
    rw [tailChalsOf, tailChalsOf, ← List.flatMap_append, ← List.drop_append_of_le_length (by simp; omega),
      List.take_append_drop]
  rw [hsplit, List.take_left' (length_tailChalsOf_take hfit hk)]

/-- **The honest message has its round's values.** After the challenges before tail round `k`, the honest tail
prover sends the values of π1's round `k + 2`. -/
theorem length_honest {L : Layout} (t : Tail) (hv : t.Valid) (ht : t.packs = L.packs) {l : List E} {k : ℕ}
    (hl : l.length = chalsBefore k) :
    (Tail.honest t l).length = (roundAt L (k + 2)).nv := by
  have hS2 (H : Polynomial E) : (honestSent H 2).length = 2 := rfl
  have hS3 (H : Polynomial E) : (honestSent H 3).length = 3 := rfl
  have hrow := rowAt_rowVars hv.packs
  rw [Tail.honest.eq_1, Tail.honestMsg, hl]
  rcases Nat.lt_or_ge k 6 with hk | hk
  · have hn : chalsBefore k = 2 * k := by unfold chalsBefore; split_ifs <;> omega
    have hr : roundAt L (k + 2) = ⟨false, 3, 1⟩ := by unfold roundAt; split_ifs <;> first | rfl | omega | contradiction
    simp only [hn, hr, show 2 * k < 12 by omega, ↓reduceIte, List.length_append, hS2, List.length_singleton]
  rcases Nat.lt_or_ge k 7 with hk' | hk'
  · have hn : chalsBefore k = 12 := by unfold chalsBefore; split_ifs <;> omega
    have hr : roundAt L (k + 2) = ⟨false, 2, 0⟩ := by unfold roundAt; split_ifs <;> first | rfl | omega | contradiction
    simp only [hn, hr, lt_self_iff_false, ↓reduceIte, Tail.honestA, List.length_cons, List.length_nil]
  have hn : chalsBefore k = k + 6 := by unfold chalsBefore; split_ifs <;> omega
  simp only [hn, show ¬ k + 6 < 12 by omega, show k + 6 ≠ 12 by omega, ↓reduceIte]
  have hrows : L.rows = t.packs.rowVars := by rw [ht]; rfl
  have htables : L.packs.tables.length = t.packs.tables.length := by rw [ht]
  split_ifs with hd
  · have hr : roundAt L (k + 2) = ⟨false, 3, 0⟩ := by
      unfold roundAt; split_ifs <;> first | rfl | omega | contradiction
    rw [JointSum.length_honestRow _ hv.packs (by simp only [List.length_drop]; omega)
      (by show _ < t.packs.rowAt t.packs.rowVars; simp only [List.length_drop]; omega), hr]
  · have hr : roundAt L (k + 2) = ⟨false, 2, 0⟩ := by
      unfold roundAt; split_ifs <;> first | rfl | omega | contradiction
    rw [hr]
    rfl

variable {s : Setup} (W1 : ℕ → K) (C2 : List E → ℕ → K)

/-- **The last check holds on the honest transcript.** If round `0` sends the ports past the input and its five
challenges are good, the bytecode's value is true, and each tail round sends the honest tail prover's message at the
challenges before it, the last check holds with the stacks' true values at the point. -/
theorem check_honest (hfits : SetupFits s) (hp : s.layout.packs.overflow → 3 ≤ s.layout.packs.log)
    (hf : s.layout.bytecode.stack = f) {pw ports : List E}
    (hpw : ports.take inputPorts = pw) (hbc : Knowledge.BytecodeTrue s ports) {D : Done}
    (hlen : D.length = 9 + s.layout.rows + s.layout.packs.tables.length +
      s.layout.slots) (hfit : DrawsFit chainLayout D)
    (h0 : (D.getD 0 default).1.2 = ports.drop inputPorts) (hgood : Good s ports W1 C2 (D.getD 0 default).2)
    (hmsg : ∀ k (h : k < D.length), 2 ≤ k → (D[k]).1.2 =
      Tail.honest (tailAt s ports W1 C2 ((D.getD 0 default).2 ++ (D.getD 1 default).2)) (tailChalsOf (D.take k))) :
    let t := tailAt s ports W1 C2 ((D.getD 0 default).2 ++ (D.getD 1 default).2)
    check s pw D ((List.range 3).map fun g ↦ rowValue (t.stack g) ((t.point (tailChalsOf D)).take (t.vars g))) =
      true := by
  intro t
  set x := (D.getD 0 default).2
  set z := x ++ (D.getD 1 default).2
  set chals := tailChalsOf D
  have hx : x.length = 5 := by
    show (D.getD 0 default).2.length = 5
    rw [List.getD_eq_getElem _ _ (by omega), drawsFit_length hfit (by omega)]
    rfl
  have hz5 : z.take 5 = x := List.take_left' hx
  have hcl : chals.length = 13 + s.layout.rows + s.layout.packs.tables.length + s.layout.slots := by
    rw [length_tailChalsOf (n := 1 + s.layout.rows + s.layout.packs.tables.length + s.layout.slots)
      (by omega) fun k hk ↦ drawsFit_length hfit hk]
    omega
  have hlenC : chals.length = tailChallenges s := by rw [hcl, tailChallenges, Layout.rows]
  have hvalid : t.Valid := tailOf_valid s ports hfits hp _ _
  have hlenT : chals.length = t.challenges := hlenC
  have hacc := tailAt_accepts_honest s ports W1 C2 hfits hp hf hbc (z := z) (by rw [hz5]; exact hgood) chals hlenC
  set ms := (D.drop 2).map (·.1.2)
  have hagree : ∀ i < chals.length, Tail.honest t (chals.take i) = proverOf ms (chals.take i) := fun i hi ↦ by
    have hi' : (chals.take i).length = i := by rw [List.length_take]; omega
    have hround : 2 + tailRound i < D.length := by
      unfold tailRound
      split_ifs <;> omega
    have hbefore : chalsBefore (tailRound i) ≤ i := by
      unfold chalsBefore tailRound
      split_ifs <;> omega
    have e : proverOf ms (chals.take i) = Tail.honest t (chals.take (chalsBefore (tailRound i))) := by
      rw [proverOf, getD_msgs, hi', List.getD_eq_getElem _ _ hround, hmsg _ hround (by omega), add_comm,
        tailChalsOf_take hfit (by omega)]
    rw [e, ← honest_take_chalsBefore t (chals.take i), hi', List.take_take, min_eq_left hbefore]
  have hwon := (Tail.won_iff_accepts t _ hvalid hlenT).mpr hacc
  rw [Tail.won_congr t hvalid hagree] at hwon
  have hacc' := (Tail.won_iff_accepts t _ hvalid hlenT).mp hwon
  have hports : Knowledge.portsOf pw D = ports := by
    rw [Knowledge.portsOf, h0, ← hpw, List.take_append_drop]
  unfold Tail.accepts at hacc'
  unfold check modelOf
  rw [hports, verify_words s ports _ (wordsAt s W1 C2 (z.take 5)) z]
  have hsent : (fun i ↦ tailMsg D ((tailChalsOf D).take i).length) = fun i ↦ proverOf ms (chals.take i) :=
    funext fun i ↦ (getD_msgs D _).symm
  rw [hsent]
  refine (verify_values _ _ _ fun g hg ↦ ?_).trans hacc'
  rw [List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map, List.getElem_range]

end Pi1.Proof.Honest

end
