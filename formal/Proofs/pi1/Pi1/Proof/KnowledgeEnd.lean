module

public import Pi1.Proof.KnowledgeLink
public import Pi1.Proof.KnowledgeProg

/-!
# A won end

The tail's verifier does not read the stacks' words (`verify_words`) and reads the values of the three stacks only
(`verify_values`). So where the last check of the chain program holds at the setup of a root, and the values are the
stacks' row values at the point, the tail of the reference setup accepts, and its claim after all the challenges is
won (`won_of_check`).
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Finset Pi1.Proof.FiatShamir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem verify_congr {t t' : Tail} (h1 : t.packs = t'.packs) (h2 : t.slots = t'.slots) (h3 : t.vars = t'.vars)
    (h4 : t.u = t'.u) (h5 : t.v = t'.v) (h6 : t.bytecodeValue = t'.bytecodeValue) (h7 : t.form = t'.form) :
    t.verify = t'.verify := by
  cases t
  cases t'
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  subst h1 h2 h3 h4 h5 h6 h7
  rfl

theorem verify_words (s : Setup) (ports : List E) (W W' : ℕ → ℕ → K) (draws : List E) :
    (tailOf s ports W draws).verify = (tailOf s ports W' draws).verify :=
  verify_congr rfl rfl rfl rfl rfl rfl rfl

theorem verify_values (t : Tail) (sent : ℕ → List E) (draws : List E) {values values' : ℕ → E}
    (h : ∀ g < 3, values g = values' g) : t.verify sent draws values = t.verify sent draws values' := by
  unfold Tail.verify
  dsimp only
  congr 2
  refine sum_congr rfl fun g hg ↦ ?_
  rw [h g (mem_range.mp hg)]

theorem length_flatMap_snd : ∀ l : Done, (l.flatMap (·.2)).length = ∑ k ∈ range l.length, (l.getD k default).2.length
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_snd l, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem length_tailChalsOf {done : Done} {n : ℕ} (hlen : done.length = 8 + n)
    (hch : ∀ k (hk : k < done.length), (done[k]).2.length = if k = 0 then 5 else if k < 8 then 2 else 1) :
    (tailChalsOf done).length = 12 + n := by
  rw [tailChalsOf, length_flatMap_snd, List.length_drop, hlen, show 8 + n - 2 = 6 + n by omega, sum_range_add]
  have hk (k : ℕ) (hk : k < 6 + n) : ((done.drop 2).getD k default).2.length = if k < 6 then 2 else 1 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_drop, hch _ (by omega)]
    split_ifs <;> omega
  rw [sum_congr rfl fun k hk' ↦ (hk k (by simp at hk'; omega)).trans
      (ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hk'))),
    sum_congr rfl fun k hk' ↦ (hk (6 + k) (by simp at hk'; omega)).trans
      (ite_eq_right_of_eq_false _ _ (eq_false (by omega)))]
  simp only [sum_const, card_range, smul_eq_mul]
  omega

theorem getD_msgs (done : Done) (j : ℕ) :
    ((done.drop 2).map (·.1.2)).getD j [] = (done.getD (2 + j) default).1.2 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop]
  cases done[2 + j]? <;> rfl

/-- **A won end.** If the last check of the chain program holds at the setup `s` of a root, and the stacks' values are
their row values at the point, the tail of the reference setup `s₀` is won after all the challenges. -/
theorem won_of_check {s s₀ : Setup} {x : Spec.Bytes} (hroot : s.layout = { s₀.layout with fixed := x })
    (hfits : SetupFits s₀) (hp : s₀.layout.packs.overflow → 3 ≤ s₀.layout.packs.log) (st : Spec.Bytes) {done : Done}
    {W1 W2 : ℕ → K} {tl : List E} (hlen : done.length = 9 + s₀.layout.rows +
      s₀.layout.packs.tables.length + s₀.layout.slots)
    (hch : ∀ k (hk : k < done.length), (done[k]).2.length = if k = 0 then 5 else if k < 8 then 2 else 1)
    (hv0 : (done.getD 0 default).1.2.length = s₀.layout.bytecode.vars + 1)
    (hcheck : check s (Spec.Record.publicWords st) done tl = true)
    (hvalues : ∀ g < 3, tl.getD g 0 = rowValue (fun y ↦ ofK (wordsAt s₀ W1 (fun _ ↦ W2) [] g y))
      (((modelOf s (Spec.Record.publicWords st) done).point (tailChalsOf done)).take (s₀.layout.stacks.getD g 0))) :
    Tail.Won (tailAt s₀ (portsAt s₀ st (done.getD 0 default).1.2) W1 (fun _ ↦ W2)
      ((done.getD 0 default).2 ++ (done.getD 1 default).2)) (tailChalsOf done)
      (proverOf ((done.drop 2).map (·.1.2))) := by
  have hports : portsOf (Spec.Record.publicWords st) done = portsAt s₀ st (done.getD 0 default).1.2 := by
    rw [portsOf, portsAt, pad_of_length hv0]
  have hmodel : modelOf s (Spec.Record.publicWords st) done = tailOf s₀ (portsAt s₀ st (done.getD 0 default).1.2)
      (fun _ _ ↦ 0) ((done.getD 0 default).2 ++ (done.getD 1 default).2) := by
    rw [modelOf, hports, tailOf_fixed hroot]
  have hvalid : (tailAt s₀ (portsAt s₀ st (done.getD 0 default).1.2) W1 (fun _ ↦ W2)
      ((done.getD 0 default).2 ++ (done.getD 1 default).2)).Valid :=
    tailOf_valid s₀ (portsAt s₀ st (done.getD 0 default).1.2) hfits hp _ _
  have hlenC : (tailChalsOf done).length = (tailAt s₀ (portsAt s₀ st (done.getD 0 default).1.2) W1 (fun _ ↦ W2)
      ((done.getD 0 default).2 ++ (done.getD 1 default).2)).challenges := by
    rw [length_tailChalsOf (n := 1 + s₀.layout.rows + s₀.layout.packs.tables.length + s₀.layout.slots)
      (by rw [hlen]; omega) hch]
    show _ = 13 + s₀.layout.packs.rowVars + s₀.layout.packs.tables.length + s₀.layout.slots
    rw [Layout.rows]
    omega
  rw [Tail.won_iff_accepts _ (proverOf ((done.drop 2).map (·.1.2))) hvalid hlenC]
  unfold Tail.accepts
  unfold check at hcheck
  rw [hmodel, verify_words s₀ _ _ (wordsAt s₀ W1 (fun _ ↦ W2)
    (((done.getD 0 default).2 ++ (done.getD 1 default).2).take 5))] at hcheck
  have hsent : (fun i ↦ proverOf ((done.drop 2).map (·.1.2)) ((tailChalsOf done).take i)) =
      fun i ↦ tailMsg done ((tailChalsOf done).take i).length := funext fun i ↦ getD_msgs done _
  rw [hsent]
  refine (verify_values _ _ _ fun g hg ↦ ?_).trans hcheck
  rw [hvalues g hg, hmodel, rowValue, rowValue]
  have hvars := hvalid.vars g hg
  refine sum_congr rfl fun y hy ↦ ?_
  rw [mem_range] at hy
  congr 1
  show (if y < 2 ^ s₀.layout.stacks.getD g 0 then _ else _) = _
  rw [ite_eq_left_of_eq_true _ _ (eq_true (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num)
    (List.length_take_le _ _))))]
  rfl

end Pi1.Proof.Knowledge

end
