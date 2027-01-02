module

public import Pi1.Proof.KnowledgePure
public import Pi1.Proof.Tail
public import Pi1.Proof.KnowledgeProg

/-!
# The transcript that π1's verifier reads

`doneOf` is π1's transcript from the values that the verifier reads, round by round. On it the tail's challenges
(`chals_*`) and messages (`msg_*`) are those values. The verifier's folds over the rounds are the tail's targets
(`busFold_eq`, `foldl_range_eq` with `roundVal_eq`).
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Pi1.Proof.FiatShamir Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- **π1's transcript** from the values that the verifier reads. -/
def doneOf (first second : E × E) (vals drawn drawn' : List E) (busRs : List (List E × List E)) (a : List E)
    (rho : E) (rowRs slotRs : List (List E × E)) : Done :=
  [((some first, vals), drawn), ((some second, []), drawn')] ++ busRs.map (fun p ↦ (((none, p.1) : UMsg), p.2)) ++
    [((none, a), [rho])] ++ rowRs.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) ++
    slotRs.map (fun p ↦ (((none, p.1) : UMsg), [p.2]))

/-- The tail's message before challenge `i`, as `check` reads it. -/
def msgOf (done : Done) (i : ℕ) : List E := tailMsg done ((tailChalsOf done).take i).length

/-- A bus round of the verifier on its read values. -/
def busStep (x : E × E × List E × List E) (n : ℕ) (p : List E × List E) : E × E × List E × List E :=
  (x.1 + (psi p.1[2]! n + p.2[1]! * p.1[2]!),
    Pi1.Sound.Code.polyEvalE [p.1[0]!, x.2.1 + p.1[1]!, p.1[1]!] p.2[0]!, x.2.2.1 ++ [p.2[0]!], x.2.2.2 ++ [p.2[1]!])

/-- A sumcheck round of the verifier on its sent values and its challenge. -/
def roundVal (target : E) (sent : List E) (x : E) : E :=
  Pi1.Sound.Code.polyEvalE ([sent[0]!, target + KeccakVmProofs.UniStatement.esum (sent.drop 1)] ++ sent.drop 1) x

/-! ## Lists -/

theorem getD_flatMap_two {α : Type} (rest : List E) : ∀ (l : List (α × List E)), (∀ p ∈ l, p.2.length = 2) →
    ∀ n (hn : n < l.length) j, j < 2 → (l.flatMap (·.2) ++ rest).getD (2 * n + j) 0 = l[n].2.getD j 0
  | [], _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | p :: l, h, n, hn, j, hj => by
    have hp := h p List.mem_cons_self
    rw [List.flatMap_cons, List.append_assoc]
    rcases n with _ | n
    · rw [List.getD_append _ _ _ _ (by omega)]
      simp
    · rw [List.getD_append_right _ _ _ _ (by omega), hp, show 2 * (n + 1) + j - 2 = 2 * n + j by omega]
      exact getD_flatMap_two rest l (fun q hq ↦ h q (List.mem_cons_of_mem p hq)) n (by simpa using hn) j hj

theorem length_flatMap_two {α : Type} : ∀ (l : List (α × List E)), (∀ p ∈ l, p.2.length = 2) →
    (l.flatMap (·.2)).length = 2 * l.length
  | [], _ => rfl
  | p :: l, h => by
    rw [List.flatMap_cons, List.length_append, h p List.mem_cons_self,
      length_flatMap_two l fun q hq ↦ h q (List.mem_cons_of_mem p hq), List.length_cons]
    ring

theorem getD_append_length {α : Type} (l l' : List α) (d : α) (i : ℕ) :
    (l ++ l').getD (l.length + i) d = l'.getD i d := by
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (d : β) {i : ℕ} (h : i < l.length) :
    (l.map f).getD i d = f l[i] := by
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]

/-- A fold over `range l.length` that reads `l` at each index is the fold over `l`. -/
theorem foldl_range_eq {α β : Type} (F : α → ℕ → α) (G : α → β → α) :
    ∀ (l : List β), (∀ k (hk : k < l.length) b, F b k = G b l[k]) →
      ∀ b, (List.range l.length).foldl F b = l.foldl G b := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _ _; rfl
  | append_singleton l x ih =>
    intro h b
    rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append, List.foldl_append,
      ih (fun k hk b ↦ by rw [h k (by simp; omega) b, List.getElem_append_left hk]) b, List.foldl_cons,
      List.foldl_nil, List.foldl_cons, List.foldl_nil, h _ (by simp) _, List.getElem_append_right (by omega)]
    simp

theorem foldl_mul_one_add : ∀ (l : List E) (v : E),
    l.foldl (fun a x ↦ a * (1 + x)) v = v * ∏ i ∈ range l.length, (1 + l.getD i 0)
  | [], v => by simp
  | x :: l, v => by
    rw [List.foldl_cons, foldl_mul_one_add l, List.length_cons, prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- `extend` of a value over the variables of `r` from `k` on. -/
theorem foldl_drop (r : List E) (k : ℕ) (v : E) :
    (r.drop k).foldl (fun a x ↦ a * (1 + x)) v = v * ∏ i ∈ Ico k r.length, (1 + r.getD i 0) := by
  rw [foldl_mul_one_add, List.length_drop, prod_Ico_eq_prod_range]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem rowValue_mask (w : ℕ → E) (r : List E) (v : ℕ) (h : ∀ i, 2 ^ v ≤ i → w i = 0) :
    rowValue (fun i ↦ if i < 2 ^ v then w i else 0) r = rowValue w r := by
  refine sum_congr rfl fun i _ ↦ ?_
  dsimp only
  split_ifs with hi
  · rfl
  · rw [h i (not_lt.mp hi)]

/-- A form whose reads lie in their stacks puts no weight past the end of a stack. -/
theorem formWeight_eq_zero (b : Bus E) (form : Aff E) (L : Layout)
    (h : ∀ jk ∈ form.terms, Pi1.Proof.Fits L b.reads[jk.1]!.column) (g x : ℕ) (hx : 2 ^ L.stacks.getD g 0 ≤ x) :
    formWeight b form g x = 0 := by
  refine List.sum_eq_zero fun y hy ↦ ?_
  obtain ⟨⟨j, k⟩, hjk, rfl⟩ := List.mem_map.mp hy
  have hf := (h _ hjk).2
  dsimp only at hf ⊢
  split_ifs with hc
  · obtain ⟨hs, -, hlt⟩ := hc
    rw [hs] at hf
    omega
  · rfl

theorem foldl_round (rs : List (List E × E)) : ∀ (t : E) (r : List E),
    rs.foldl (fun x p ↦ (roundVal x.1 p.1 p.2, x.2 ++ [p.2])) (t, r) =
      (rs.foldl (fun t p ↦ roundVal t p.1 p.2) t, r ++ rs.map (·.2)) := by
  induction rs with
  | nil => simp
  | cons p rs ih => intro t r; simp [ih]

theorem factors_ne_nil (lams : List E) : factors lams ≠ [] := by
  suffices h : ∀ (l : List E) (w : List E), w ≠ [] →
      l.foldl (fun w lam ↦ w ++ (List.range w.length).map fun i ↦ w.getD i 0 * phi lam i) w ≠ [] from
    h _ _ (List.cons_ne_nil 1 [])
  intro l
  induction l with
  | nil => exact fun _ h ↦ h
  | cons lam l ih => exact fun w hw ↦ ih _ (by simp [hw])

theorem roundVal_eq (target : E) {sent : List E} {n : ℕ} (h : sent.length = n) (x : E) :
    roundVal target sent x = round target sent n x := by
  unfold Keccak.round
  rw [show (List.range n).map (sent.getD · 0) = sent from pad_of_length h]
  simp only [roundVal, Pi1.Sound.Code.polyEvalE, List.foldl_reverse, Generic.getElem!_eq_getD,
    KeccakVmProofs.UniStatement.esum, List.cons_append, List.nil_append, List.getD_eq_getElem?_getD]

theorem busRound_eq (delta : E) (msg : List E) (x : E) :
    Pi1.Sound.Code.polyEvalE [msg[0]!, delta + msg[1]!, msg[1]!] x = round delta msg 2 x := by
  simp [Pi1.Sound.Code.polyEvalE, Keccak.round, List.range_succ, Pi1.Flock.default_E]

theorem chal_succ (ch : List E) (idx : ℕ → ℕ) (k : ℕ) :
    Tail.chal ch idx (k + 1) = Tail.chal ch idx k ++ [ch.getD (idx k) 0] := by
  simp [Tail.chal, List.range_succ]

/-- **The verifier's bus rounds are the tail's folds** of the χ claim and the bus claim, with the points `r_b` and
`λ`. -/
theorem busFold_eq (t : Tail) (msg : ℕ → List E) (ch : List E) (busRs : List (List E × List E))
    (hb6 : busRs.length = 6) (hmsg : ∀ n (hn : n < 6), msg (2 * n) = (busRs[n]'(by omega)).1)
    (hch : ∀ n (hn : n < 6) j, j < 2 → ch.getD (2 * n + j) 0 = (busRs[n]'(by omega)).2.getD j 0) :
    (folds.zip busRs).foldl (fun s ar ↦ busStep s ar.1 ar.2) (roundConstants t.packs t.u t.v, 0, [], []) =
      (Tail.nuTarget t ch msg 6, Tail.busTarget ch msg 6, Tail.chal ch (2 * ·) 6, Tail.chal ch (2 * · + 1) 6) := by
  have hz : (folds.zip busRs).length = 6 := by rw [List.length_zip, hb6]; rfl
  suffices h : ∀ k ≤ 6, ((folds.zip busRs).take k).foldl (fun s ar ↦ busStep s ar.1 ar.2)
      (roundConstants t.packs t.u t.v, 0, [], []) =
        (Tail.nuTarget t ch msg k, Tail.busTarget ch msg k, Tail.chal ch (2 * ·) k, Tail.chal ch (2 * · + 1) k) by
    rw [← h 6 le_rfl, List.take_of_length_le hz.le]
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < 6 := by omega
    rw [List.take_add_one, List.foldl_append, ih (by omega), List.getElem?_eq_getElem (by omega), Option.toList_some,
      List.foldl_cons, List.foldl_nil, List.getElem_zip, Tail.nuTarget_succ, Tail.busTarget_succ, chal_succ,
      chal_succ, hmsg k hk', ← add_zero (2 * k), hch k hk' 0 (by norm_num), add_zero, hch k hk' 1 (by norm_num)]
    simp only [busStep, busRound_eq]
    simp only [foldClaim, Generic.getElem!_eq_getD, add_assoc,
      List.getD_eq_getElem folds 0 (show k < folds.length from hk')]

/-! ## The tail's challenges and messages on the transcript -/

section Transcript

variable {first second : E × E} {vals drawn drawn' : List E} {busRs : List (List E × List E)} {a : List E} {rho : E}
  {rowRs slotRs : List (List E × E)}

theorem doneOf_eq : doneOf first second vals drawn drawn' busRs a rho rowRs slotRs =
    ((some first, vals), drawn) :: ((some second, []), drawn') :: (busRs.map (fun p ↦ (((none, p.1) : UMsg), p.2)) ++
      ((none, a), [rho]) :: (rowRs.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) ++
        slotRs.map (fun p ↦ (((none, p.1) : UMsg), [p.2])))) := by
  simp [doneOf]

theorem tailChalsOf_doneOf : tailChalsOf (doneOf first second vals drawn drawn' busRs a rho rowRs slotRs) =
    busRs.flatMap (·.2) ++ rho :: (rowRs.map (·.2) ++ slotRs.map (·.2)) := by
  rw [tailChalsOf, doneOf_eq]
  simp [List.flatMap_append, List.flatMap_map, ← List.map_eq_flatMap]

variable (hb6 : busRs.length = 6) (hb2 : ∀ p ∈ busRs, p.2.length = 2)
include hb6 hb2

theorem length_chals : (busRs.flatMap (·.2) ++ rho :: (rowRs.map (·.2) ++ slotRs.map (·.2))).length =
    13 + rowRs.length + slotRs.length := by
  simp only [List.length_append, length_flatMap_two _ hb2, hb6, List.length_cons, List.length_map]
  omega

theorem chals_bus {n : ℕ} (hn : n < 6) {j : ℕ} (hj : j < 2) :
    (busRs.flatMap (·.2) ++ rho :: (rowRs.map (·.2) ++ slotRs.map (·.2))).getD (2 * n + j) 0 =
      (busRs[n]'(by omega)).2.getD j 0 :=
  getD_flatMap_two _ busRs hb2 n (by omega) j hj

theorem chals_rest (i : ℕ) :
    (busRs.flatMap (·.2) ++ rho :: (rowRs.map (·.2) ++ slotRs.map (·.2))).getD (12 + i) 0 =
      (rho :: (rowRs.map (·.2) ++ slotRs.map (·.2))).getD i 0 := by
  rw [show 12 = (busRs.flatMap (·.2)).length by rw [length_flatMap_two _ hb2, hb6]]
  exact getD_append_length _ _ _ _

theorem chals_rho : (busRs.flatMap (·.2) ++ rho :: (rowRs.map (·.2) ++ slotRs.map (·.2))).getD 12 0 = rho := by
  rw [show 12 = 12 + 0 from rfl, chals_rest hb6 hb2]
  rfl

theorem chals_row {k : ℕ} (hk : k < rowRs.length) :
    (busRs.flatMap (·.2) ++ rho :: (rowRs.map (·.2) ++ slotRs.map (·.2))).getD (13 + k) 0 =
      (rowRs.map (·.2)).getD k 0 := by
  rw [show 13 + k = 12 + (k + 1) by omega, chals_rest hb6 hb2, List.getD_cons_succ,
    List.getD_append _ _ _ _ (by rwa [List.length_map])]

theorem chals_slot (k : ℕ) :
    (busRs.flatMap (·.2) ++ rho :: (rowRs.map (·.2) ++ slotRs.map (·.2))).getD (13 + rowRs.length + k) 0 =
      (slotRs.map (·.2)).getD k 0 := by
  rw [show 13 + rowRs.length + k = 12 + ((rowRs.map (·.2)).length + k + 1) by rw [List.length_map]; omega,
    chals_rest hb6 hb2, List.getD_cons_succ, getD_append_length]

theorem msgOf_eq {i : ℕ} (hi : i ≤ 13 + rowRs.length + slotRs.length) :
    msgOf (doneOf first second vals drawn drawn' busRs a rho rowRs slotRs) i =
      ((doneOf first second vals drawn drawn' busRs a rho rowRs slotRs).getD (2 + tailRound i)
        default).1.2 := by
  rw [msgOf, tailChalsOf_doneOf, List.length_take, length_chals hb6 hb2, Nat.min_eq_left hi]
  rfl

omit hb2 in
theorem getD_doneOf (i : ℕ) (d : (Option (E × E) × List E) × List E) :
    (doneOf first second vals drawn drawn' busRs a rho rowRs slotRs).getD (2 + 6 + i) d =
      (((none, a), [rho]) :: (rowRs.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) ++
        slotRs.map (fun p ↦ (((none, p.1) : UMsg), [p.2])))).getD i d := by
  rw [doneOf_eq, show 2 + 6 + i = (busRs.map (fun p ↦ (((none, p.1) : UMsg), p.2))).length + i + 1 + 1 by
    rw [List.length_map, hb6]; omega, List.getD_cons_succ, List.getD_cons_succ, getD_append_length]

theorem msg_bus {n : ℕ} (hn : n < 6) :
    msgOf (doneOf first second vals drawn drawn' busRs a rho rowRs slotRs) (2 * n) =
      (busRs[n]'(by omega)).1 := by
  rw [msgOf_eq hb6 hb2 (by omega), show tailRound (2 * n) = n by unfold tailRound; split_ifs <;> omega, doneOf_eq,
    show 2 + n = n + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
    List.getD_append _ _ _ _ (by rw [List.length_map]; omega), getD_map_lt _ _ _ (by omega)]

theorem msg_a : msgOf (doneOf first second vals drawn drawn' busRs a rho rowRs slotRs) 12 = a := by
  rw [msgOf_eq hb6 hb2 (by omega), show 2 + tailRound 12 = 2 + 6 + 0 from rfl, getD_doneOf hb6]
  rfl

theorem msg_row {k : ℕ} (hk : k < rowRs.length) :
    msgOf (doneOf first second vals drawn drawn' busRs a rho rowRs slotRs) (13 + k) = rowRs[k].1 := by
  rw [msgOf_eq hb6 hb2 (by omega),
    show 2 + tailRound (13 + k) = 2 + 6 + (k + 1) by unfold tailRound; split_ifs <;> omega, getD_doneOf hb6,
    List.getD_cons_succ, List.getD_append _ _ _ _ (by rwa [List.length_map]), getD_map_lt _ _ _ hk]

theorem msg_slot {k : ℕ} (hk : k < slotRs.length) :
    msgOf (doneOf first second vals drawn drawn' busRs a rho rowRs slotRs) (13 + rowRs.length + k) =
      slotRs[k].1 := by
  rw [msgOf_eq hb6 hb2 (by omega), show 2 + tailRound (13 + rowRs.length + k) = 2 + 6 + (rowRs.length + k + 1) by
      unfold tailRound; split_ifs <;> omega,
    getD_doneOf hb6, List.getD_cons_succ, show rowRs.length + k =
      (rowRs.map (fun p ↦ (((none, p.1) : UMsg), [p.2]))).length + k by rw [List.length_map],
    getD_append_length, getD_map_lt _ _ _ hk]

end Transcript

end Pi1.Proof.Knowledge

end
