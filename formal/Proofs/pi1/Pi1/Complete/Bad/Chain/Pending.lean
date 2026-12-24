-- New here: the point draw absorbs more than a block (Flock's slices and `C2`'s commitment since the last draw).
module

public import Pi1.Complete.Glue.Writer
public import Pi1.Complete.Phase.Flock

/-!
# The point draw absorbs more than a block

The writer's last draw before the point draw is Flock's lincheck's last challenge; after it Flock's prover sends its
`64` slices (`1536` bytes) and the writer after `C2`'s commitment its root and out-of-domain answer (`64` bytes). So, at
a function `g`, the writer before `C2`'s commitment ends with at least `1536` bytes not absorbed (**`front_tailed`**),
and the point draw hashes at least `136` bytes (**`absorbing_length_ge`**): more than one block of Keccak-256's rate.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Bad

open LeanVM.Semantics LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.Pi1.FlockProver
open Glue (Ext ext_pure ext_bind ext_send ext_sendAll)

/-- **At least `1536` bytes written since the last draw**, the stream written. -/
def Tailed (c : KeccakChannel) : Prop := Written c ∧ c.absorbed + 1536 ≤ c.cursor

variable (g : KeccakState → KeccakState)

/-- A draw at `g`: the absorbed count is the cursor. -/
theorem sampleW_run_id (c : KeccakChannel) :
    (sampleW (permOf g)).run c = (challengeOf (Id.run (keccak256With (permOf g) c.absorbing)),
      { c with absorbed := c.cursor, state := Id.run (keccak256With (permOf g) c.absorbing) }) := by
  have e := sampleW_run (permOf g) c
  rw [sampleWith_eq] at e
  exact e

theorem ext_sampleW : Ext (sampleW (permOf g) : WriterM Id E) := fun c h ↦ by
  rw [sampleW_run_id]
  exact ⟨h.update _ _, [], by simp⟩

theorem ext_map {α β : Type} (f : α → β) {p : WriterM Id α} (hp : Ext p) : Ext (f <$> p) := by
  rw [map_eq_bind_pure_comp]
  exact ext_bind hp fun _ ↦ ext_pure _

/-- The zerocheck's rounds keep the stream written. -/
theorem ext_zcRounds : ∀ (l chis : List E) (a b c : Array E), Ext (zcRounds (permOf g) l chis a b c)
  | [], _, _, _, _ => ext_pure _
  | _ :: rest, chis, a, b, c => by
    unfold zcRounds
    split
    exact ext_bind (ext_send _) fun _ ↦ ext_bind (ext_send _) fun _ ↦ ext_bind (ext_sampleW g) fun _ ↦
      ext_zcRounds rest _ _ _ _

attribute [local irreducible] FlockBlock.abWords FlockProver.cosetValues FlockProver.lagrange FlockProver.byteValue
  FlockProver.byteOf FlockProver.roundMessage FlockProver.eqTable FlockProver.foldLow FlockProver.powSquares

/-- The zerocheck keeps the stream written. -/
theorem ext_zerocheckProve (logN : Nat) (eqFirst : E) (z : Array UInt64) :
    Ext (zerocheckProve (permOf g) logN eqFirst z) := by
  unfold zerocheckProve
  split
  refine ext_bind (ext_sendAll _) fun _ ↦ ext_bind (ext_sampleW g) fun _ ↦
    ext_bind (ext_zcRounds g _ _ _ _ _) fun x ↦ ?_
  split
  exact ext_bind (ext_send _) fun _ ↦ ext_bind (ext_send _) fun _ ↦ ext_pure _

/-- **The lincheck's rounds at `g`**: the stream written, `z` folded once a round, and the last round's draw the last
step (the absorbed count the cursor). -/
theorem linRounds_spec : ∀ (count : Nat) (rs : List E) (u v : Array E) (c : KeccakChannel), Written c →
    Written ((linRounds (permOf g) count rs u v).run c).2 ∧
      ((linRounds (permOf g) count rs u v).run c).1.2.size = v.size / 2 ^ count ∧
      (count ≠ 0 → ((linRounds (permOf g) count rs u v).run c).2.absorbed =
        ((linRounds (permOf g) count rs u v).run c).2.cursor)
  | 0, rs, u, v, c, h => ⟨h, by simp [linRounds]; rfl, fun h0 ↦ absurd rfl h0⟩
  | count + 1, rs, u, v, c, h => by
    rcases hm : topMessage u v with ⟨e0, e1, eInf⟩
    have e : (linRounds (permOf g) (count + 1) rs u v).run c =
        (linRounds (permOf g) count (((sampleW (permOf g)).run ((c.write (scalarBytes e0)).write
          (scalarBytes eInf))).1 :: rs) (foldTop u ((sampleW (permOf g)).run ((c.write (scalarBytes e0)).write
          (scalarBytes eInf))).1) (foldTop v ((sampleW (permOf g)).run ((c.write (scalarBytes e0)).write
          (scalarBytes eInf))).1)).run ((sampleW (permOf g)).run ((c.write (scalarBytes e0)).write
          (scalarBytes eInf))).2 := by
      rw [linRounds, hm]
      rfl
    have hW1 : Written ((c.write (scalarBytes e0)).write (scalarBytes eInf)) := (h.write _).write _
    have hW2 : Written ((sampleW (permOf g)).run ((c.write (scalarBytes e0)).write (scalarBytes eInf))).2 := by
      rw [sampleW_run_id]
      exact hW1.update _ _
    obtain ⟨hw, hs, ha⟩ := linRounds_spec count _ _ _ _ hW2
    rw [e]
    refine ⟨hw, ?_, fun _ ↦ ?_⟩
    · rw [hs, foldTop_size, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    · rcases count with _ | count
      · show ((sampleW (permOf g)).run ((c.write (scalarBytes e0)).write (scalarBytes eInf))).2.absorbed =
          ((sampleW (permOf g)).run ((c.write (scalarBytes e0)).write (scalarBytes eInf))).2.cursor
        rw [sampleW_run_id]
      · exact ha (by omega)

/-- After a run that ends with a draw, the scalars sent leave `24` bytes each unabsorbed. -/
theorem tailed_sendAll {c : KeccakChannel} (h : Written c) (ha : c.absorbed = c.cursor) (xs : List E)
    (hxs : 64 ≤ xs.length) : Tailed ((sendAll xs : WriterM Id Unit).run c).2 := by
  have e : ((sendAll xs : WriterM Id Unit).run c).2 = c.write (scalarsBytes xs) := by
    rw [sendAll_run]; rfl
  rw [e]
  refine ⟨h.write _, ?_⟩
  have hl : (scalarsBytes xs).length = 24 * xs.length := by
    unfold scalarsBytes
    rw [List.length_flatMap]
    simp [length_scalarBytes, Nat.mul_comm]
  simp only [KeccakChannel.write, hl]
  omega

/-- **The lincheck at `g` ends with `1536` bytes not absorbed**: its `64` slices after its last round's draw. -/
theorem lincheckProve_tailed (zSkip : E) (chi : List E) (z : Array UInt64) (c : KeccakChannel) (h : Written c) :
    Tailed ((lincheckProve (permOf g) zSkip chi z).run c).2 := by
  unfold lincheckProve
  have e : ∀ {α β : Type} (p : WriterM Id α) (f : α → WriterM Id β) (c : KeccakChannel),
      (p >>= f).run c = (f (p.run c).1).run (p.run c).2 := fun _ _ _ ↦ rfl
  rw [e]
  have hW : Written ((sampleW (permOf g)).run c).2 := (ext_sampleW g c h).1
  generalize (sampleW (permOf g)).run c = s at hW
  rw [e]
  obtain ⟨hw, hs, ha⟩ := linRounds_spec g _ [] _ _ _ hW
  generalize hL : (linRounds (permOf g) _ [] _ _).run s.2 = L at hw hs ha
  obtain ⟨⟨rounds, slices⟩, c2⟩ := L
  rw [e]
  refine tailed_sendAll hw (ha (by decide)) _ ?_
  simp only [Array.length_toList] at hs ⊢
  rw [hs, zFold_size]
  decide

theorem run_map_snd {α β : Type} (f : α → β) (p : WriterM Id α) (c : KeccakChannel) :
    ((f <$> p).run c).2 = (p.run c).2 := by
  rw [StateT.run_map]; rfl

/-- **Flock's prover at `g`, when it proves, ends with `1536` bytes not absorbed.** -/
theorem flockProve_tailed (logN : Nat) (eqFirst : E) (z : Array K) (c : KeccakChannel) (h : Written c)
    {v : List E × List E} {c' : KeccakChannel} (hrun : (flockProve (permOf g) logN eqFirst z).run c = (some v, c')) :
    Tailed c' := by
  unfold flockProve at hrun
  split at hrun
  · cases hrun
  · have e : ∀ {α β : Type} (p : WriterM Id α) (f : α → WriterM Id β) (c : KeccakChannel),
        (p >>= f).run c = (f (p.run c).1).run (p.run c).2 := fun _ _ _ ↦ rfl
    rw [e] at hrun
    have hW := (ext_zerocheckProve g logN eqFirst (z.map (·.lane)) c h).1
    generalize (zerocheckProve (permOf g) logN eqFirst (z.map (·.lane))).run c = s at hW hrun
    obtain ⟨⟨zSkip, chi, x3, x4, x5⟩, c1⟩ := s
    have hm := run_map_snd some (lincheckProve (permOf g) zSkip chi (z.map (·.lane))) c1
    have hc' : c' = ((some <$> lincheckProve (permOf g) zSkip chi (z.map (·.lane)) : WriterM Id _).run c1).2 := by
      rw [hrun]
    rw [hc', hm]
    exact lincheckProve_tailed g zSkip chi _ c1 hW

/-- **The writer before `C2`'s commitment at `g`, when it makes `C2`, ends with `1536` bytes not absorbed.** -/
theorem front_tailed (shape : Shape) (program : Spec.KeccakVm.Program) (trace : Trace) (z : Array K)
    (c1 : LeanPcs.Commitment) (seed : Bytes) {v : C2Data × List E × E} {cF : KeccakChannel}
    (hrun : (front (permOf g) shape program trace z c1).run (KeccakChannel.writer seed) = (some v, cF)) :
    Tailed cF := by
  rw [Glue.front_eq] at hrun
  have e : ∀ {α β : Type} (p : WriterM Id α) (f : α → WriterM Id β) (c : KeccakChannel),
      (p >>= f).run c = (f (p.run c).1).run (p.run c).2 := fun _ _ _ ↦ rfl
  rw [e, e] at hrun
  have hA := (Glue.ext_frontA g trace c1 (KeccakChannel.writer seed) (Written.writer seed)).1
  generalize (Glue.frontA (permOf g) trace c1).run (KeccakChannel.writer seed) = A at hA hrun
  generalize hF : (flockProve (permOf g) (keccakR1csLogSize + shape.heights.getD KeccakVm.opSha3 0) (A.1.getD 3 0)
    z).run A.2 = F at hrun
  obtain ⟨o, cO⟩ := F
  rcases o with _ | p
  · cases hrun
  · have hcO : cF = cO := by
      dsimp only at hrun
      split at hrun
      · cases hrun; rfl
      · cases hrun
    rw [hcO]
    exact flockProve_tailed g _ _ z A.2 hA hF

/-- **The point draw hashes more than a block**: from a channel with `1536` bytes not absorbed, after `C2`'s root
(`40` bytes) and its out-of-domain answer (`24`), the absorbed bytes are at least `136`. -/
theorem absorbing_length_ge {c : KeccakChannel} (hc : Tailed c) (r o : Bytes) :
    136 ≤ ((c.write r).write o).absorbing.length := by
  obtain ⟨hw, hle⟩ := hc
  have hw' : c.cursor = c.stream.size := hw
  unfold KeccakChannel.absorbing
  simp only [KeccakChannel.write, List.length_append, Array.length_toList, Array.size_extract, Array.size_append,
    List.size_toArray]
  omega

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.front_tailed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.front_tailed

/-- info: 'Pi1.Complete.Bad.absorbing_length_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.absorbing_length_ge
