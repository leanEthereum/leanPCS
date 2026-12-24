-- New here: Flock's point's first coordinate is the challenge of the channel's state after Flock.
module

public import Pi1.Complete.Bad.Chain.Pending

/-!
# Flock's point's first coordinate, from the channel's state

Flock's prover's point starts with the lincheck's last challenge (`lincheckProve`: the rounds' challenges, last first),
and after that draw it only sends (its `64` slices): so at a function, the point's first coordinate is the challenge
of the channel's state after Flock (`challengeOf`), a `32`-byte digest (**`flockProve_last`**).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Bad

open LeanVM.Semantics LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.Pi1.FlockProver

variable (g : KeccakState → KeccakState)

/-- A Keccak-256 digest's bytes are `32`. -/
theorem length_digestBytes' (d : Vector UInt64 4) : (LeanVM.Protocol.KeccakHash.digestBytes d).length = 32 := by
  unfold LeanVM.Protocol.KeccakHash.digestBytes
  rw [List.length_flatMap]
  simp [PcsUse.length_wordBytes]

/-- A Keccak-256 digest at a function is `32` bytes. -/
theorem length_keccak256With_id (data : Bytes) : (Id.run (keccak256With (permOf g) data)).length = 32 :=
  length_digestBytes' _

theorem linRounds_zero (rs : List E) (u v : Array E) (c : KeccakChannel) :
    (linRounds (permOf g) 0 rs u v).run c = ((rs.reverse, v), c) := rfl

/-- **The lincheck's rounds at `g`**: their last challenge is the challenge of the channel's state after them, a
`32`-byte digest. -/
theorem linRounds_last (count : Nat) (hc : count ≠ 0) : ∀ (rs : List E) (u v : Array E) (c : KeccakChannel),
    ((linRounds (permOf g) count rs u v).run c).1.1.reverse.head? =
        some (challengeOf ((linRounds (permOf g) count rs u v).run c).2.state) ∧
      ((linRounds (permOf g) count rs u v).run c).2.state.length = 32 := by
  induction count with
  | zero => exact absurd rfl hc
  | succ count ih =>
    intro rs u v c
    rcases hm : topMessage u v with ⟨e0, e1, eInf⟩
    have e : (linRounds (permOf g) (count + 1) rs u v).run c =
        (linRounds (permOf g) count (((sampleW (permOf g)).run ((c.write (scalarBytes e0)).write
          (scalarBytes eInf))).1 :: rs) (foldTop u ((sampleW (permOf g)).run ((c.write (scalarBytes e0)).write
          (scalarBytes eInf))).1) (foldTop v ((sampleW (permOf g)).run ((c.write (scalarBytes e0)).write
          (scalarBytes eInf))).1)).run ((sampleW (permOf g)).run ((c.write (scalarBytes e0)).write
          (scalarBytes eInf))).2 := by
      rw [linRounds, hm]
      rfl
    rw [e]
    generalize hP : (sampleW (permOf g)).run ((c.write (scalarBytes e0)).write (scalarBytes eInf)) = P
    have hP1 : P.1 = challengeOf P.2.state := by rw [← hP, sampleW_run_id]
    have hP2 : P.2.state.length = 32 := by rw [← hP, sampleW_run_id]; exact length_keccak256With_id g _
    rcases count with _ | count
    · rw [linRounds_zero]
      simp only [List.reverse_reverse, List.head?_cons, hP1]
      exact ⟨trivial, hP2⟩
    · exact ih (by omega) _ _ _ P.2

/-- **The lincheck at `g`**: its point's first coordinate is the challenge of the channel's state after it. -/
theorem lincheckProve_last (zSkip : E) (chi : List E) (z : Array UInt64) (c : KeccakChannel) :
    ((lincheckProve (permOf g) zSkip chi z).run c).1.1.head? =
        some (challengeOf ((lincheckProve (permOf g) zSkip chi z).run c).2.state) ∧
      ((lincheckProve (permOf g) zSkip chi z).run c).2.state.length = 32 := by
  unfold lincheckProve
  have e : ∀ {α β : Type} (p : WriterM Id α) (f : α → WriterM Id β) (c : KeccakChannel),
      (p >>= f).run c = (f (p.run c).1).run (p.run c).2 := fun _ _ _ ↦ rfl
  rw [e]
  generalize (sampleW (permOf g)).run c = s
  rw [e]
  obtain ⟨hh, hl⟩ := linRounds_last g (Keccak.logSize - packing) (by decide) [] _ _ s.2
  generalize (linRounds (permOf g) _ [] _ _).run s.2 = L at hh hl
  obtain ⟨⟨rounds, slices⟩, c2⟩ := L
  rw [e, sendAll_run]
  refine ⟨?_, hl⟩
  change (rounds.reverse ++ List.drop (Keccak.logSize - packing) (List.drop (packing - 3) chi)).head? =
    some (challengeOf (c2.write (scalarsBytes slices.toList)).state)
  rw [List.head?_append, hh]
  rfl

/-- **Flock's prover at `g`, when it proves**: its point's first coordinate is the challenge of the channel's state
after it, a `32`-byte digest. -/
theorem flockProve_last (logN : Nat) (eqFirst : E) (z : Array K) (c : KeccakChannel) {point slices : List E}
    {c' : KeccakChannel} (hrun : (flockProve (permOf g) logN eqFirst z).run c = (some (point, slices), c')) :
    point.head? = some (challengeOf c'.state) ∧ c'.state.length = 32 := by
  unfold flockProve at hrun
  split at hrun
  · cases hrun
  · have e : ∀ {α β : Type} (p : WriterM Id α) (f : α → WriterM Id β) (c : KeccakChannel),
        (p >>= f).run c = (f (p.run c).1).run (p.run c).2 := fun _ _ _ ↦ rfl
    rw [e] at hrun
    generalize (zerocheckProve (permOf g) logN eqFirst (z.map (·.lane))).run c = s at hrun
    obtain ⟨⟨zSkip, chi, x3, x4, x5⟩, c1⟩ := s
    have hm : ((some <$> lincheckProve (permOf g) zSkip chi (z.map (·.lane)) : WriterM Id _).run c1) =
        (some ((lincheckProve (permOf g) zSkip chi (z.map (·.lane))).run c1).1,
          ((lincheckProve (permOf g) zSkip chi (z.map (·.lane))).run c1).2) := by
      rw [StateT.run_map]; rfl
    have hrun' : ((some <$> lincheckProve (permOf g) zSkip chi (z.map (·.lane)) : WriterM Id _).run c1) =
        (some (point, slices), c') := hrun
    rw [hm, Prod.mk.injEq, Option.some.injEq] at hrun'
    obtain ⟨h1, h2⟩ := hrun'
    obtain ⟨hh, hl⟩ := lincheckProve_last g zSkip chi (z.map (·.lane)) c1
    rw [h1, h2] at hh
    rw [h2] at hl
    exact ⟨hh, hl⟩

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.flockProve_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.flockProve_last
