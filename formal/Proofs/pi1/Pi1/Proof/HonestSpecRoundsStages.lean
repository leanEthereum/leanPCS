module

public import Pi1.Proof.HonestSpecRoundsLoop
public import Spec.Pi1.Prover

/-!
# The Spec prover's stages as written rounds

Each stage of the Spec prover's tail is a loop or one round. Its message, as a function of the stage's draws, is the
model's message (`hmsg`), so the stage writes the model's rounds. This holds for the bus rounds (`foldRounds_bind`),
the row rounds (`foldlM_bind_writeRounds_inv`, a loop of one or two rounds an iteration), the slot rounds
(`slotRounds_bind`) and one round with one challenge (`plainRound_bind`). Each is in continuation form, the
continuations equal at each transcript that the stage can write.
-/

@[expose] public section

namespace Pi1.Proof.Honest

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Pi1.Proof.FiatShamir
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.Transcript (KeccakChannel)
open Pi1.Proof.Knowledge (chainLayout)

/-- Challenge `j` of each round of the transcript `D`. -/
def chalsAt (j : ℕ) (D : Done) : List E := D.map (·.2.getD j 0)

theorem chalsAt_append (j : ℕ) (D : Done) (x : UMsg × List E) :
    chalsAt j (D ++ [x]) = chalsAt j D ++ [x.2.getD j 0] := by
  simp [chalsAt]

theorem chalsAt_length (j : ℕ) (D : Done) : (chalsAt j D).length = D.length := List.length_map _

theorem chainLayout_wide {k : ℕ} (h0 : k ≠ 0) (h8 : k < 8) : chainLayout.draw k = .wide 2 := by
  simp [chainLayout, h0, h8]

theorem chainLayout_plain {k : ℕ} (h8 : 8 ≤ k) : chainLayout.draw k = .plain := by
  simp [chainLayout, show k ≠ 0 by omega, show ¬k < 8 by omega]

variable {m : Type → Type} [Monad m] (fs : KeccakState → m KeccakState)

theorem writeRound_wide (vals : List E) (n : ℕ) (c : KeccakChannel) :
    writeRound fs [] vals (.wide n) c = (Prover.send c vals).sampleWideWith fs n := rfl

theorem writeRound_plain (vals : List E) (c : KeccakChannel) :
    writeRound fs [] vals .plain c = (fun x ↦ ([x.1], x.2)) <$> (Prover.send c vals).sampleWith fs := rfl

variable [LawfulMonad m]

/-- **The bus rounds** are the model's six rounds of two challenges. -/
theorem foldRounds_bind {β : Type} (msg : Done → List E) (d₀ : Done) (hd₀ : d₀.length = 2) (X₀ Y₀ T₀ : Array E)
    (hmsg : ∀ D : Done, D.length < 6 → (∀ x ∈ D, x.2.length = 2) →
      msg (d₀ ++ D) = [(Prover.pairMessage ((chalsAt 0 D).foldl Prover.fold X₀) ((chalsAt 0 D).foldl Prover.fold Y₀)).1,
        (Prover.pairMessage ((chalsAt 0 D).foldl Prover.fold X₀) ((chalsAt 0 D).foldl Prover.fold Y₀)).2,
        Prover.upper ((chalsAt 1 D).foldl Prover.halve T₀)])
    (K' : Array E × List E × List E × KeccakChannel → m β) (K : Done × KeccakChannel → m β)
    (hK : ∀ (D : Done) (c : KeccakChannel), D.length = 6 → (∀ x ∈ D, x.2.length = 2) →
      K' ((chalsAt 0 D).foldl Prover.fold X₀, chalsAt 0 D, chalsAt 1 D, c) = K (d₀ ++ D, c))
    (c : KeccakChannel) :
    Prover.foldRounds fs (X₀, Y₀) T₀ c >>= K' = writeRounds fs chainLayout msg 6 d₀ c >>= K := by
  unfold Prover.foldRounds
  rw [bind_assoc]
  refine foldlM_bind_writeRounds fs chainLayout msg d₀ 2 6 (fun D c ↦ ((chalsAt 1 D).foldl Prover.halve T₀,
      ((chalsAt 0 D).foldl Prover.fold X₀, (chalsAt 0 D).foldl Prover.fold Y₀), chalsAt 0 D, chalsAt 1 D, c))
    _ _ K (fun k hk ↦ ?_) (fun D c a K'' hD hw ↦ ?_) (fun D c hD hw ↦ ?_) Keccak.folds rfl c
  · rw [hd₀, chainLayout_wide (by omega) (by omega)]
    rfl
  · rw [hmsg D hD hw, List.length_append, hd₀, chainLayout_wide (by omega) (by omega), writeRound_wide]
    dsimp only
    rcases Prover.pairMessage ((chalsAt 0 D).foldl Prover.fold X₀) ((chalsAt 0 D).foldl Prover.fold Y₀)
      with ⟨c0, c2⟩
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun x ↦ ?_
    simp only [chalsAt_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  · simp only [pure_bind]
    exact hK D c hD hw

/-- **A loop of the Spec prover whose iteration `i` writes the model's rounds `pos i … pos (i + 1)`.** The loop's state
after the rounds `D` meets `Inv i D`, and each iteration, from a state that meets it, writes the model's rounds and
gives a state that meets it again. -/
theorem foldlM_bind_writeRounds_inv {α τ β : Type} (L : ChainLayout) (msg : Done → List E) (d₀ : Done) (pos : ℕ → ℕ)
    (hpos : Monotone pos) (chan : τ → KeccakChannel) (Inv : ℕ → Done → τ → Prop) (step : τ → α → m τ)
    (K' : τ → m β) (K : Done × KeccakChannel → m β) (N : ℕ)
    (hstep : ∀ i < N, ∀ (D : Done) (st : τ) (a : α) (K'' : τ → m β) (G : Done × KeccakChannel → m β), Inv i D st →
      (∀ D' st', Inv (i + 1) (D ++ D') st' → K'' st' = G (d₀ ++ D ++ D', chan st')) →
      step st a >>= K'' = writeRounds fs L msg (pos (i + 1) - pos i) (d₀ ++ D) (chan st) >>= G)
    (hK : ∀ D st, Inv N D st → K' st = K (d₀ ++ D, chan st)) (l : List α) (hl : l.length = N) (st : τ)
    (h0 : Inv 0 [] st) :
    l.foldlM step st >>= K' = writeRounds fs L msg (pos N - pos 0) d₀ (chan st) >>= K := by
  have key : ∀ (l : List α) (i : ℕ) (D : Done) (st : τ), i + l.length = N → Inv i D st →
      l.foldlM step st >>= K' = writeRounds fs L msg (pos N - pos i) (d₀ ++ D) (chan st) >>= K := by
    intro l
    induction l with
    | nil =>
      intro i D st hi h
      obtain rfl : i = N := by simpa using hi
      simp only [List.foldlM_nil, pure_bind, Nat.sub_self, writeRounds]
      exact hK D st h
    | cons a l ih =>
      intro i D st hi h
      rw [List.length_cons] at hi
      have h1 := hpos (show i ≤ i + 1 by omega)
      have h2 := hpos (show i + 1 ≤ N by omega)
      rw [List.foldlM_cons, bind_assoc, hstep i (by omega) D st a _
          (fun x ↦ writeRounds fs L msg (pos N - pos (i + 1)) x.1 x.2 >>= K) h
          fun D' st' h' ↦ by rw [ih (i + 1) (D ++ D') st' (by omega) h', List.append_assoc],
        show pos N - pos i = (pos (i + 1) - pos i) + (pos N - pos (i + 1)) by omega, writeRounds_add, bind_assoc]
  simpa using key l 0 [] st (by omega) h0

/-- **The slot rounds** are the model's rounds of one challenge, the message `c_0, c_2`. -/
theorem slotRounds_bind {β : Type} (msg : Done → List E) (d₀ : Done) (hd₀ : 8 ≤ d₀.length) (n : ℕ)
    (J₀ : Prover.Joint)
    (hmsg : ∀ D : Done, D.length < n → (∀ x ∈ D, x.2.length = 1) →
      msg (d₀ ++ D) = [((chalsAt 0 D).foldl Prover.Joint.bind J₀).message.1,
        ((chalsAt 0 D).foldl Prover.Joint.bind J₀).message.2.1])
    (K' : List E × KeccakChannel → m β) (K : Done × KeccakChannel → m β)
    (hK : ∀ (D : Done) (c : KeccakChannel), D.length = n → (∀ x ∈ D, x.2.length = 1) →
      K' (chalsAt 0 D, c) = K (d₀ ++ D, c))
    (c : KeccakChannel) :
    Prover.slotRounds fs n J₀ c >>= K' = writeRounds fs chainLayout msg n d₀ c >>= K := by
  unfold Prover.slotRounds
  rw [bind_assoc]
  refine foldlM_bind_writeRounds fs chainLayout msg d₀ 1 n
    (fun D c ↦ ((chalsAt 0 D).foldl Prover.Joint.bind J₀, chalsAt 0 D, c)) _ _ K (fun k hk ↦ ?_)
    (fun D c a K'' hD hw ↦ ?_) (fun D c hD hw ↦ ?_) _ List.length_range c
  · rw [chainLayout_plain (by omega)]
    rfl
  · rw [hmsg D hD hw, chainLayout_plain (by simp; omega), writeRound_plain, bind_map_left]
    dsimp only
    rcases ((chalsAt 0 D).foldl Prover.Joint.bind J₀).message with ⟨c0, c2, c3⟩
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun x ↦ ?_
    simp only [chalsAt_append, List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_cons_zero]
  · simp only [pure_bind]
    exact hK D c hD hw

/-- **One round of one challenge** is the model's round. -/
theorem plainRound_bind {β : Type} (msg : Done → List E) (d : Done) (hd : 8 ≤ d.length) (n : ℕ) (vals : List E)
    (hv : msg d = vals) (K' : E × KeccakChannel → m β) (K : Done × KeccakChannel → m β)
    (hK : ∀ x c', K' (x, c') = writeRounds fs chainLayout msg n (d ++ [((none, msg d), [x])]) c' >>= K)
    (c : KeccakChannel) :
    (Prover.send c vals).sampleWith fs >>= K' = writeRounds fs chainLayout msg (n + 1) d c >>= K := by
  rw [writeRounds_succ_bind, chainLayout_plain hd, hv, writeRound_plain, bind_map_left]
  exact bind_congr fun x ↦ by rw [hK, hv]

end Pi1.Proof.Honest

end
