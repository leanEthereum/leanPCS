module

public import Pi1.Proof.HonestStream

/-!
# The Spec prover's loops as written rounds

The Spec prover writes a stage of rounds as a loop over its own state (`List.foldlM`). The model writes the same rounds
with `writeRounds`, each message a function of the transcript. A draw's continuation matters only at challenge lists of
the draw's length (`drawWith_bind_congr`). So a loop whose state is a function of the stage's draws, and whose step
writes the model's message and draws as the layout does, is the model's rounds (**`foldlM_bind_writeRounds`**). The
tail's challenges of a transcript are those of its first rounds, then the draws of the next rounds
(`tailChalsOf_append`), read at their positions (`chal_flatten`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Pi1.Proof.FiatShamir
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.Transcript (KeccakChannel)
open Pi1.Proof.Knowledge (tailChalsOf)

section Loop

variable {m : Type → Type} [Monad m] [LawfulMonad m] (fs : KeccakState → m KeccakState)

theorem writeRounds_add (L : ChainLayout) (msg : Done → List E) (a b : ℕ) : ∀ (d : Done) (c : KeccakChannel),
    writeRounds fs L msg (a + b) d c = writeRounds fs L msg a d c >>= fun x ↦ writeRounds fs L msg b x.1 x.2 := by
  induction a with
  | zero => intro d c; simp only [Nat.zero_add, writeRounds, pure_bind]
  | succ a ih =>
    intro d c
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [writeRounds, bind_assoc]
    exact bind_congr fun x ↦ ih _ _

/-- A draw's continuation matters only at challenge lists of the draw's length. -/
theorem drawWith_bind_congr {β : Type} (d : Draw) (c : KeccakChannel) {f g : List E × KeccakChannel → m β}
    (h : ∀ chs c', chs.length = d.count → f (chs, c') = g (chs, c')) :
    drawWith fs d c >>= f = drawWith fs d c >>= g := by
  cases d with
  | plain =>
    simp only [drawWith, KeccakChannel.sampleWith, map_bind, map_pure, bind_assoc, pure_bind]
    exact bind_congr fun _ ↦ h _ _ rfl
  | wide n =>
    simp only [drawWith, KeccakChannel.sampleWideWith, bind_assoc, pure_bind]
    exact bind_congr fun _ ↦ h _ _ (by simp [Draw.count])

/-- **A loop of the Spec prover is the model's rounds.** The loop's state after the stage's rounds `D` is `S D`. Each
step writes the model's message of the transcript and draws as the layout, `w` challenges a round. -/
theorem foldlM_bind_writeRounds {α τ β : Type} (L : ChainLayout) (msg : Done → List E) (d₀ : Done) (w N : ℕ)
    (S : Done → KeccakChannel → τ) (step : τ → α → m τ) (K' : τ → m β) (K : Done × KeccakChannel → m β)
    (hdraw : ∀ k < N, (L.draw (d₀.length + k)).count = w)
    (hstep : ∀ (D : Done) (c : KeccakChannel) (a : α) (K'' : τ → m β), D.length < N → (∀ x ∈ D, x.2.length = w) →
      step (S D c) a >>= K'' = writeRound fs [] (msg (d₀ ++ D)) (L.draw (d₀ ++ D).length) c >>= fun x ↦
        K'' (S (D ++ [((none, msg (d₀ ++ D)), x.1)]) x.2))
    (hK : ∀ (D : Done) (c : KeccakChannel), D.length = N → (∀ x ∈ D, x.2.length = w) → K' (S D c) = K (d₀ ++ D, c))
    (l : List α) (hl : l.length = N) (c : KeccakChannel) :
    l.foldlM step (S [] c) >>= K' = writeRounds fs L msg N d₀ c >>= K := by
  have key : ∀ (l : List α) (D : Done) (c : KeccakChannel), l.length + D.length = N → (∀ x ∈ D, x.2.length = w) →
      l.foldlM step (S D c) >>= K' = writeRounds fs L msg l.length (d₀ ++ D) c >>= K := by
    intro l
    induction l with
    | nil =>
      intro D c hD hw
      simp only [List.foldlM_nil, pure_bind, List.length_nil, writeRounds]
      exact hK D c (by simpa using hD) hw
    | cons a l ih =>
      intro D c hD hw
      rw [List.length_cons] at hD
      rw [List.foldlM_cons, bind_assoc, hstep D c a _ (by omega) hw]
      simp only [List.length_cons, writeRounds, bind_assoc]
      refine drawWith_bind_congr fs _ _ fun chs c' hlen ↦ ?_
      have hD' : ∀ x ∈ D ++ [((none, msg (d₀ ++ D)), chs)], x.2.length = w := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hw x hx
        · rw [List.mem_singleton.mp hx, hlen, List.length_append, ← hdraw D.length (by omega)]
      have hlen' : l.length + (D ++ [((none, msg (d₀ ++ D)), chs)]).length = N := by simp; omega
      simpa only [List.append_assoc] using ih (D ++ [((none, msg (d₀ ++ D)), chs)]) c' hlen' hD'
  subst hl
  simpa using key l [] c (by simp) (by simp)

theorem writeRounds_succ_bind {β : Type} (L : ChainLayout) (msg : Done → List E) (n : ℕ) (d : Done)
    (c : KeccakChannel) (K : Done × KeccakChannel → m β) :
    writeRounds fs L msg (n + 1) d c >>= K = writeRound fs [] (msg d) (L.draw d.length) c >>= fun x ↦
      writeRounds fs L msg n (d ++ [((none, msg d), x.1)]) x.2 >>= K := by
  simp only [writeRounds, bind_assoc]

end Loop

/-! ## The tail's challenges -/

theorem tailChalsOf_append {d₀ : Done} (h : 2 ≤ d₀.length) (D : Done) :
    tailChalsOf (d₀ ++ D) = tailChalsOf d₀ ++ (D.map Prod.snd).flatten := by
  simp [tailChalsOf, List.drop_append_of_le_length h, List.flatMap_def]

theorem getD_flatten {w : ℕ} : ∀ (R : List (List E)), (∀ r ∈ R, r.length = w) → ∀ {i j : ℕ}, i < R.length → j < w →
    R.flatten.getD (w * i + j) 0 = (R.getD i []).getD j 0
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | r :: R, hR, i, j, hi, hj => by
    have hr := hR r List.mem_cons_self
    rw [List.flatten_cons]
    cases i with
    | zero => rw [Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ (by omega)]; rfl
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by rw [hr]; nlinarith), hr,
        show w * (i + 1) + j - w = w * i + j by rw [Nat.mul_succ]; omega,
        getD_flatten R (fun r hr ↦ hR r (List.mem_cons_of_mem _ hr)) (by simpa using hi) hj]
      rfl

/-- **The draws of rounds of `w` challenges**, read at their positions after the challenges `A`. -/
theorem chal_flatten (A : List E) (R : List (List E)) {w j : ℕ} (hR : ∀ r ∈ R, r.length = w) (hj : j < w)
    {idx : ℕ → ℕ} (hidx : ∀ i, idx i = A.length + (w * i + j)) :
    Tail.chal (A ++ R.flatten) idx R.length = R.map (·.getD j 0) := by
  refine List.ext_getElem (by simp [Tail.chal]) fun i h₁ h₂ ↦ ?_
  have hi : i < R.length := by simpa using h₂
  simp only [Tail.chal, List.getElem_map, List.getElem_range, hidx]
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, getD_flatten R hR hi hj,
    List.getD_eq_getElem _ _ hi]

end Pi1.Proof.Honest

end
