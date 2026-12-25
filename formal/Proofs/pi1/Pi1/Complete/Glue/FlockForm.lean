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

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.FlockProver Spec.Pi1.Prover Finset UniSound

variable (g : KeccakState → KeccakState)

/-- **The lincheck's rounds, in form**: their challenges are appended to the ones given, and both tables are folded at
them, one a round. -/
theorem linRounds_form : ∀ (count : ℕ) (rs : List E) (u v : Array E) (c0 : KeccakChannel),
    ∃ new : List E, (wrun (linRounds (permOf g) count rs u v) c0).1.1 = rs.reverse ++ new ∧
      (wrun (linRounds (permOf g) count rs u v) c0).1.2 = new.foldl foldTop v ∧ new.length = count
  | 0, rs, u, v, c0 => ⟨[], by simp [linRounds, wrun], by simp [linRounds, wrun], rfl⟩
  | count + 1, rs, u, v, c0 => by
    rw [wrun_linRounds_succ]
    generalize Id.run ((c0.write ([(topMessage u v).1, (topMessage u v).2.2].flatMap scalarBytes)).sampleWith
      (permOf g)) = p
    obtain ⟨new, h1, h2, h3⟩ := linRounds_form count (p.1 :: rs) (foldTop u p.1) (foldTop v p.1) p.2
    exact ⟨p.1 :: new, by rw [h1]; simp, by rw [h2]; rfl, by simp [h3]⟩

/-- **Flock's point and slices, in form**: a point of `11` lincheck challenges, last first, then `κ` coordinates `c`,
and the slices the lincheck's fold of `q_flock`'s table weighted by `c`'s eq table. -/
theorem flockProve_form (κ : ℕ) (c' : E) (z : Array K) (c : KeccakChannel) {point slices : List E}
    {c'' : KeccakChannel}
    (h : wrun (flockProve (permOf g) (keccakR1csLogSize + κ) c' z) c = (some (point, slices), c'')) :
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
  obtain ⟨words, _, _, _, _, _, p5, W, U, V, L, hw, _, _, _, _, hW, _, _, hU, hV, hL', hrun⟩ :=
    flockProve_stages g κ hκ c' z hz c
  rw [hrun] at h
  have h1 := congrArg Prod.fst h
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨hpoint, hslices⟩ := h1
  obtain ⟨new, hrs, hvs, hlen⟩ := linRounds_form g (Keccak.logSize - packing) [] U V p5.2
  rw [← hL'] at hrs hvs
  have hchi := (zcStage_out g hW).1
  refine ⟨new, chiRest W.1.1, by rw [hlen]; rfl, ?_, ?_, ?_⟩
  · simp only [chiRest, List.length_drop, hchi, packing, Keccak.logSize]
    omega
  · rw [← hpoint, hrs]
    simp
  · rw [← hslices, hvs, hV, hw]

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.linRounds_form' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.linRounds_form

/-- info: 'Pi1.Complete.FlockCore.flockProve_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.flockProve_form
