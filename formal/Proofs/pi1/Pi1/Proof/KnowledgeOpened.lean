module

public import Pi1.Proof.KnowledgeClaims

/-!
# The opened transcript at its end

The opened transcript keeps the run's messages and challenges (`map_snd_openedOf`, `map_msg_openedOf`). Split at its
last round, the tail after the rounds before is the tail of the run's first two rounds, the tail's challenges are the
run's, and the tail's prover sends the run's messages (`last_facts`).
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open LeanVM.Parameters Spec.Pi1 Pi1.Statement Pi1.Proof.FiatShamir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Pi2.Rounds (Op)
open Pi2.Chain (Words)

theorem map_snd_openedOf (ws : List (Option Words)) (done : Done) :
    (openedOf ws done).map (·.2) = done.map (·.2) :=
  List.ext_getElem (by simp [openedOf]) fun k _ _ ↦ by simp [openedOf]

theorem map_msg_openedOf (ws : List (Option Words)) (done : Done) :
    (openedOf ws done).map (·.1.2) = done.map (·.1.2) :=
  List.ext_getElem (by simp [openedOf]) fun k _ _ ↦ by simp [openedOf]

theorem flatMap_pad : ∀ (q : Op Words) (n : ℕ), (∀ k (hk : k < q.length), (q[k]).2.length = tailCount (n + k)) →
    (q.zipIdx n).flatMap (fun (r, k) ↦ pad (tailCount k) r.2) = q.flatMap (·.2)
  | [], _, _ => rfl
  | x :: q, n, h => by
    simp only [List.zipIdx_cons, List.flatMap_cons]
    rw [flatMap_pad q (n + 1) fun k hk ↦ by
      have := h (k + 1) (Nat.succ_lt_succ hk)
      rwa [show n + (k + 1) = n + 1 + k by omega] at this,
      pad_of_length (n := tailCount n) (c := x.2) (h 0 (Nat.zero_lt_succ _))]

/-- **The opened transcript at its last round.** -/
theorem last_facts (s₀ : Setup) (st : Spec.Bytes) (ws : List (Option Words)) {done : Done} (hlen : 3 ≤ done.length)
    (hch : ∀ k (hk : k < done.length), (done[k]).2.length = if k = 0 then 5 else if k < 8 then 2 else 1) :
    ∃ p x, openedOf ws done = p ++ [x] ∧ 2 ≤ p.length ∧
      tailAfter s₀ st p x.1 = tailAt s₀ (portsAt s₀ st (done.getD 0 default).1.2) (wordsOf (ws.getD 0 none))
        (fun _ ↦ wordsOf (ws.getD 1 none)) ((done.getD 0 default).2 ++ (done.getD 1 default).2) ∧
      tailChals (p.drop 2) ++ pad (tailCount (p.length - 2)) x.2 = tailChalsOf done ∧
      proverAfter p x.1 = proverOf ((done.drop 2).map (·.1.2)) := by
  have hO : openedOf ws done ≠ [] := List.ne_nil_of_length_pos (by rw [length_openedOf]; omega)
  have hpl : (openedOf ws done).dropLast.length = done.length - 1 := by rw [List.length_dropLast, length_openedOf]
  have hget (k : ℕ) (hk : k < done.length - 1) (d : (Option Words × List E) × List E) :
      (openedOf ws done).dropLast.getD k d = ((ws.getD k none, (done[k]).1.2), (done[k]).2) := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast, ← List.getD_eq_getElem _ default,
      getD_openedOf ws (by omega)]
  have hdrop : (openedOf ws done).drop 2 = (openedOf ws done).dropLast.drop 2 ++ [(openedOf ws done).getLast hO] := by
    conv_lhs => rw [← List.dropLast_concat_getLast hO]
    exact drop_two_snoc (by omega) _
  refine ⟨_, _, (List.dropLast_concat_getLast hO).symm, by omega, ?_, ?_, ?_⟩
  · have hc0 := hch 0 (by omega)
    have hc1 := hch 1 (by omega)
    simp only [↓reduceIte, one_ne_zero, Nat.one_lt_ofNat] at hc0 hc1
    rw [tailAfter, firstOf, frontOf, List.headD_eq_getD, hget 0 (by omega), hget 0 (by omega), hget 1 (by omega),
      pad_of_length hc0, pad_of_length hc1, List.getD_eq_getElem done default (by omega),
      List.getD_eq_getElem done default (by omega)]
  · rw [show (openedOf ws done).dropLast.length - 2 = ((openedOf ws done).dropLast.drop 2).length by simp,
      ← tailChals_snoc, ← hdrop, tailChals, flatMap_pad _ 0 fun k hk ↦ ?_, tailChalsOf, List.flatMap_def,
      List.flatMap_def, List.map_drop, List.map_drop, map_snd_openedOf]
    rw [List.length_drop, length_openedOf] at hk
    rw [List.getElem_drop, ← List.getD_eq_getElem _ default, getD_openedOf ws (by omega), hch _ (by omega),
      tailCount]
    split_ifs <;> omega
  · rw [proverAfter, show ((openedOf ws done).dropLast.drop 2).map (·.1.2) ++ [((openedOf ws done).getLast hO).1.2] =
        (((openedOf ws done).dropLast.drop 2) ++ [(openedOf ws done).getLast hO]).map (·.1.2) by simp, ← hdrop,
      List.map_drop, map_msg_openedOf, ← List.map_drop]

end Pi1.Proof.Knowledge

end
