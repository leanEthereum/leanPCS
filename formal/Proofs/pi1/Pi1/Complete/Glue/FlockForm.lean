-- New here: the form of Flock's prover's output, whatever its first claims.
module

public import Pi1.Complete.Core.Flock.End

/-!
# Flock's point and slices, in form

Whenever Flock's prover (`flockProve`) returns its slices' point and values, the point is the lincheck's challenges,
last first, then the zerocheck's last `κ` coordinates (`chiRest`), `11 + κ` coordinates in all, and the slices are the
lincheck's last fold of `q_flock`'s eq-weighted table (`flockProve_form`, from `wrun_flockProve` and the lincheck's
rounds in form, `linRounds_form`). Nothing of the zerocheck's or the lincheck's claims is needed.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.FlockProver Spec.Pi1.Prover Finset UniSound

variable (g : KeccakState → KeccakState)

/-- **The lincheck's rounds, in form**: their challenges are appended to the ones given, and both tables are folded at
them, one a round. -/
theorem linRounds_form : ∀ (count : ℕ) (rs : List E) (u v : Array E) (c0 : KeccakChannel),
    ∃ new : List E, (wrun (linRounds (pg g) count rs u v) c0).1.1 = rs.reverse ++ new ∧
      (wrun (linRounds (pg g) count rs u v) c0).1.2 = new.foldl foldTop v ∧ new.length = count
  | 0, rs, u, v, c0 => ⟨[], by simp [linRounds, wrun], by simp [linRounds, wrun], rfl⟩
  | count + 1, rs, u, v, c0 => by
    rw [wrun_linRounds_succ]
    generalize Id.run ((c0.write ([(topMessage u v).1, (topMessage u v).2.2].flatMap scalarBytes)).sampleWith
      (pg g)) = p
    obtain ⟨new, h1, h2, h3⟩ := linRounds_form count (p.1 :: rs) (foldTop u p.1) (foldTop v p.1) p.2
    exact ⟨p.1 :: new, by rw [h1]; simp, by rw [h2]; rfl, by simp [h3]⟩

/-- **Flock's point and slices, in form**: a point of `11` lincheck challenges, last first, then `κ` coordinates `c`,
and the slices the lincheck's fold of `q_flock`'s table weighted by `c`'s eq table. -/
theorem flockProve_form (κ : ℕ) (c' : E) (z : Array K) (c : KeccakChannel) {point slices : List E}
    {c'' : KeccakChannel}
    (h : wrun (flockProve (pg g) (keccakR1csLogSize + κ) c' z) c = (some (point, slices), c'')) :
    ∃ new chi : List E, new.length = 11 ∧ chi.length = κ ∧ point = new.reverse ++ chi ∧
      slices = (new.foldl foldTop (zFold (z.map (·.lane)) (FlockProver.eqTable chi))).toList := by
  have hcond : ¬ (z.size ≠ 2 ^ (keccakR1csLogSize + κ - packing) ∨
      keccakR1csLogSize + κ < Keccak.logSize + 3) := by
    intro hc
    unfold flockProve at h
    simp only [hc, ↓reduceIte] at h
    have h1 := congrArg Prod.fst h
    simp [wrun] at h1
  have hz : z.size = 2 ^ (keccakR1csLogSize + κ - packing) := by
    by_contra hne; exact hcond (Or.inl hne)
  have hκ : 3 ≤ κ := by
    have : ¬ keccakR1csLogSize + κ < Keccak.logSize + 3 := fun hl ↦ hcond (Or.inr hl)
    simp only [keccakR1csLogSize, Keccak.logSize] at this
    omega
  obtain ⟨words, hw⟩ : ∃ w : Array UInt64, w = z.map (·.lane) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ a, a = (FlockBlock.abWords words).1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ b, b = (FlockBlock.abWords words).2 := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = c.write ((cosetValues (14 + κ) (zcR (14 + κ) c') A B words).flatMap scalarBytes) :=
    ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p2, p2 = Id.run (c1.sampleWith (pg g)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = wrun (zcRounds (pg g) (zcR (14 + κ) c') [] (hatOf p2.1 (14 + κ) A)
      (hatOf p2.1 (14 + κ) B) (hatOf p2.1 (14 + κ) words)) p2.2 := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ c4, c4 = W.2.write ([W.1.2.1, W.1.2.2.1].flatMap scalarBytes) := ⟨_, rfl⟩
  obtain ⟨p5, hp5⟩ : ∃ p5, p5 = Id.run (c4.sampleWith (pg g)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ u, u = columnMarginal p5.1 (rowWeights p2.1 W.1.1) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ v, v = zFold words (FlockProver.eqTable (chiRest W.1.1)) := ⟨_, rfl⟩
  obtain ⟨L, hL'⟩ : ∃ l, l = wrun (linRounds (pg g) (Keccak.logSize - packing) [] U V) p5.2 := ⟨_, rfl⟩
  have hrun := wrun_flockProve g κ hκ c' z hz c c1 c4 p2 p5 W L (by rw [hc1, hA, hB, hw]) hp2
    (by rw [hW, hA, hB, hw]) hc4 hp5 (by rw [hL', hU, hV, hw])
  rw [hrun] at h
  have h1 := congrArg Prod.fst h
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨hpoint, hslices⟩ := h1
  obtain ⟨new, hrs, hvs, hlen⟩ := linRounds_form g (Keccak.logSize - packing) [] U V p5.2
  rw [← hL'] at hrs hvs
  have hrlen : (zcR (14 + κ) c').length = 14 + κ := zcR_length (14 + κ) c' (by simp only [nFixedChallenges]; omega)
  have hchi : W.1.1.length = 14 + κ := by rw [hW, zcRounds_length]; simp [hrlen]
  refine ⟨new, chiRest W.1.1, by rw [hlen]; rfl, ?_, ?_, ?_⟩
  · simp only [chiRest, List.length_drop, hchi, packing, Keccak.logSize]
    omega
  · rw [← hpoint, hrs]
    simp
  · rw [← hslices, hvs, hV, hw]

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.linRounds_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.linRounds_form

/-- info: 'Pi1.Complete.FlockCore.flockProve_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.flockProve_form
