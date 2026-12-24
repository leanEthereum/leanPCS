-- New here: Flock's verifier on the honest prover's stream.
module

public import Pi1.Complete.Core.Flock.Rounds
public import Pi1.Sound.Code.FlockLink
public import Pi1.Complete.Core.Flock.Defs
public import Pi1.Rounds.BusSq

/-!
# Flock's verifier on the honest prover's stream: the statements and the parts

`Spec.Pi1.verifyWalked (17 + κ) 3 c'` on the stream `Spec.Pi1.Prover.flockProve` writes: the zerocheck's and the
lincheck's rounds are synchronised (`Rounds.lean`); the zerocheck's rounds return the tables' values at their
challenges (`zcRounds_out`); the sizes the rounds need (`zFold_size`, `hatOf_size`, `cosetValues_length`,
`foldTops_size`, `zcR_length`); the verifier's eq point is the prover's (`powSquares_eq`). The verifier's one required
zero vanishes given three algebraic facts about the honest prover's tables, stated here:

* `ZcInit`: the skip's coset values interpolate, at every skip challenge, to the zerocheck's sum of the tables
  `â`, `b̂`, `ĉ` (`A₀ z`, `B₀ z`, `z` extended in the skip's variables) at the eq point;
* `LinInit`: the lincheck's sum (`columnMarginal`, `zFold`) is `v_a + α v_b + α² v_c + α³` for the zerocheck's
  last values at its point;
* `TermEq`: the structured terminal is the column marginal folded at the lincheck's challenges against the slices.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.FlockProver Finset UniSound

/-! ## The honest prover's values -/

/-- A table folded at the challenges, low variable first: its value at the point. -/
def lowAt (t : Array E) (chi : List E) : E := (chi.foldl foldLow t)[0]!

/-- **The skip's interpolation**: at every skip challenge, the coset values interpolate to the zerocheck's sum. -/
def ZcInit (κ : Nat) (c' : E) (words : Array UInt64) : Prop :=
  ∀ zSkip : E, UniStatement.dot (UniStatement.Flock.lagrangeWeights 16 zSkip)
      (List.replicate 8 0 ++ cosetValues (14 + κ) (zcR (14 + κ) c') (FlockBlock.abWords words).1
        (FlockBlock.abWords words).2 words) =
    zcSum (zcR (14 + κ) c') (hatOf zSkip (14 + κ) (FlockBlock.abWords words).1)
      (hatOf zSkip (14 + κ) (FlockBlock.abWords words).2) (hatOf zSkip (14 + κ) words)

/-- **The lincheck's first claim**: at every skip challenge, zerocheck point (`14 + κ` coordinates) and `α`, the
lincheck's sum is `v_a + α v_b + α² v_c + α³`. -/
def LinInit (κ : Nat) (words : Array UInt64) : Prop :=
  ∀ (zSkip alpha : E) (chi : List E), chi.length = 14 + κ →
    linSum (columnMarginal alpha (rowWeights zSkip chi))
        (zFold words (eqTable (chiRest chi))) =
      lowAt (hatOf zSkip (14 + κ) (FlockBlock.abWords words).1) chi +
        alpha * lowAt (hatOf zSkip (14 + κ) (FlockBlock.abWords words).2) chi +
        Pi1.Sound.Code.powE alpha 2 * lowAt (hatOf zSkip (14 + κ) words) chi + Pi1.Sound.Code.powE alpha 3

/-- **The structured terminal**: at every skip challenge, zerocheck point, `α` and lincheck challenges, against
every table of `2^17` entries folded at them, the structured terminal is the column marginal folded at them against
it. -/
def TermEq : Prop :=
  ∀ (zSkip alpha : E) (chi new : List E) (v : Array E), new.length = Keccak.logSize - packing →
    v.size = 2 ^ Keccak.logSize →
    KeccakFlock.Terminal.structuredTerminal (some zSkip) (chi.take (packing - 3))
        ((chi.drop (packing - 3)).take (Keccak.logSize - packing)) new.reverse (new.foldl foldTop v).toList alpha =
      linSum (new.foldl foldTop (columnMarginal alpha (rowWeights zSkip chi))) (new.foldl foldTop v)

variable (g : KeccakState → KeccakState)

/-! ## Sizes and lengths -/

theorem foldl_size_eq {α : Type} (f : Array E → α → Array E) (hf : ∀ x a, (f x a).size = x.size) :
    ∀ (l : List α) (x : Array E), (l.foldl f x).size = x.size
  | [], _ => rfl
  | a :: l, x => by rw [List.foldl_cons, foldl_size_eq f hf l, hf]

theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl

theorem id_map {α β : Type} (f : α → β) (x : Id α) : (f <$> x : Id β) = f x := rfl

/-- An invariant of a loop in `Id`. -/
theorem forIn_inv {α σ : Type} (P : σ → Prop) (l : List α) (init : σ) (f : α → σ → Id (ForInStep σ))
    (h0 : P init) (hf : ∀ a s, P s → P (Id.run (f a s)).value) : P (Id.run (forIn l init f)) := by
  induction l generalizing init with
  | nil => exact h0
  | cons a l ih =>
    rw [List.forIn_cons]
    have hfa := hf a init h0
    revert hfa
    cases f a init with
    | done b => intro hb; exact hb
    | yield b => intro hb; exact ih b hb

/-- An invariant of a fold in `Id`. -/
theorem foldlM_inv {α σ : Type} (P : σ → Prop) (l : List α) (init : σ) (f : σ → α → Id σ)
    (h0 : P init) (hf : ∀ s a, P s → P (Id.run (f s a))) : P (Id.run (l.foldlM f init)) := by
  induction l generalizing init with
  | nil => exact h0
  | cons a l ih => rw [List.foldlM_cons]; exact ih _ (hf init a h0)

theorem zFold_size (z : Array UInt64) (eqOuter : Array E) : (zFold z eqOuter).size = 2 ^ Keccak.logSize := by
  unfold zFold
  generalize (2 : ℕ) ^ Keccak.logSize = N
  simp [foldl_size_eq, Array.size_modify]
  apply foldlM_inv (fun x : Array E ↦ x.size = N)
  · simp
  intro s a hs
  refine forIn_inv (fun x : Array E ↦ x.size = N) _ _ _ hs fun w s' hs' ↦ ?_
  split_ifs
  · exact hs'
  · refine forIn_inv (fun x : Array E ↦ x.size = N) _ _ _ hs' fun bit s'' hs'' ↦ ?_
    split_ifs
    · simp only [Id.run, id_pure, ForInStep.value, Array.size_modify, hs'']
    · exact hs''

theorem hatOf_size (zSkip : E) (n : Nat) (t : Array UInt64) : (hatOf zSkip n t).size = 2 ^ n := by
  simp [hatOf]

theorem cosetValues_length (n : Nat) (r : List E) (a b c : Array UInt64) : (cosetValues n r a b c).length = 8 := by
  unfold cosetValues
  simp only [Id.run]
  have key : ∀ X : Id (Array E), (do let s ← X; pure s.toList : Id (List E)).length = (Id.run X).size :=
    fun X ↦ Array.length_toList
  rw [key]
  apply forIn_inv (fun x : Array E ↦ x.size = 8)
  · simp
  intro w s hs
  split_ifs
  · simp only [Id.run, id_bind, id_pure, id_map]
    apply forIn_inv (fun x : Array E ↦ x.size = 8)
    · exact hs
    · intro i acc hacc
      simp only [Id.run, ForInStep.value, Array.size_set!, hacc]
  · exact hs

theorem foldTops_size : ∀ (new : List E) (v : Array E), (new.foldl foldTop v).size = v.size / 2 ^ new.length
  | [], v => by simp
  | x :: new, v => by
    rw [List.foldl_cons, foldTops_size new, foldTop_size, List.length_cons, pow_succ, Nat.div_div_eq_div_mul,
      mul_comm]

theorem sq_iter (c : E) : ∀ k, (List.range k).foldl (fun x _ ↦ x * x) c = c ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, sq_iter c k, List.foldl_cons, List.foldl_nil, pow_succ, pow_mul, sq]

theorem powSquares_eq (c : E) (n : Nat) : powSquares c n = Pi1.Sound.Code.squaresE c n := by
  rw [Pi1.Sound.Code.squaresE_eq, UniSound.squares_eq_ofFn]
  apply List.ext_getElem (by simp [powSquares])
  intro i h1 h2
  simp [powSquares, sq_iter, FlockSound.sqPt]

theorem zcR_length (n : Nat) (c' : E) (h : nFixedChallenges ≤ n) : (zcR n c').length = n := by
  simp [zcR, powSquares, fixedChallenges, nFixedChallenges] at h ⊢
  omega

/-! ## The zerocheck's rounds' output -/

/-- The prover's zerocheck rounds return their challenges and the tables' values at them. -/
theorem zcRounds_out (g : KeccakState → KeccakState) : ∀ (r chis : List E) (a b c : Array E) (c0 : KeccakChannel),
    ∃ new : List E, (wrun (zcRounds (pg g) r chis a b c) c0).1 =
      (chis.reverse ++ new, lowAt a new, lowAt b new, lowAt c new)
  | [], chis, a, b, c, c0 => ⟨[], by simp [zcRounds, wrun, lowAt]⟩
  | r0 :: rest, chis, a, b, c, c0 => by
    rw [wrun_zcRounds_cons]
    set q := (Id.run ((c0.write ([(roundMessage a b c (eqTable rest)).1 + (roundMessage a b c (eqTable rest)).2.1 +
      (roundMessage a b c (eqTable rest)).2.2, (roundMessage a b c (eqTable rest)).2.2].flatMap
        scalarBytes)).sampleWith (pg g))) with hq
    obtain ⟨new, hnew⟩ := zcRounds_out g rest (q.1 :: chis) (foldLow a q.1) (foldLow b q.1) (foldLow c q.1) q.2
    exact ⟨q.1 :: new, by rw [hnew]; simp [lowAt]⟩

theorem logN_sub (κ : Nat) : keccakR1csLogSize + κ - 3 = 14 + κ := by
  simp only [keccakR1csLogSize]; omega

variable (g : KeccakState → KeccakState)

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.zcRounds_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.zcRounds_out

/-- info: 'Pi1.Complete.FlockCore.zFold_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.zFold_size

/-- info: 'Pi1.Complete.FlockCore.cosetValues_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.cosetValues_length

/-- info: 'Pi1.Complete.FlockCore.powSquares_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.powSquares_eq
