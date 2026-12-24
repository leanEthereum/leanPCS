-- New here: a degenerate point draw for the slots leaves a bad edge.
module

public import Pi1.Complete.Bad.Y.Sponge
public import Pi1.Complete.Bad.Y.Last
public import Pi1.Complete.Bad.Chain.Point
public import Pi1.Complete.Glue.Pieces
public import Pi1.Complete.Glue.Prefix.Run
public import Pi1.Complete.Core.Rel.QuotHonest

/-!
# A degenerate point draw for the slots leaves a bad edge

On every outcome of the simulated experiment, at the final edges' function `g`, an honest run (`Glue.Stages`) whose
point draw is degenerate for the slots (`Glue.Stages.BadY`: `t` a root of `Z_bad` at `p_0`) leaves a bad edge
(**`hitsY`**). The point draw hashes the channel after Flock and `C2`'s root and answer, at least `136` bytes: a chain
of recorded calls `x_0 … x_n` (`keccakStateWith_chain_hd`, `pointSponge_mem_tail`, `tail_recorded`), its first input
`firstIn` of the message, which starts with the channel's state after Flock, whose challenge is Flock's point's first
coordinate `p_0` (`flockProve_last`): so `p_0 = p0Of x_0` (`challengeOf_prefix`, `p0Of_firstIn`). The chain is walked
back to `x_0` from its last call among the older edges, or an edge broke it (`chain_start_or_bad`); the last call is
then a bad edge (`YEdge`), `Z_bad` nonzero of degree at most `2^25` at the deployed shapes (`Glue.zBad_ne_zero`,
`deployed_shape_facts`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Bad

open OracleComp OracleSpec LeanVM.Semantics LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1
open Membership.Completeness (fwdF)

/-- `Z_bad` depends on the shape's heights only. -/
theorem zBad_congr {S S' : Spec.Pi1.Shape} (h : S.heights = S'.heights) (p : E) :
    Pi1.Ids.zBad S p = Pi1.Ids.zBad S' p := by
  unfold Pi1.Ids.zBad
  rw [h]

/-- **A message starting with a `32`-byte state**: its bytes `8 … 32` read as a scalar are the state's challenge. -/
theorem challengeOf_prefix {st : Bytes} (h : st.length = 32) (rest : Bytes) :
    scalarOfBytes (((st ++ rest).drop 8).take 24) = challengeOf st := by
  unfold challengeOf
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h])]

/-- The bytes a challenge hashes after two writes: the channel's state, then the bytes not absorbed. -/
theorem absorbing_write_write (c : KeccakChannel) (a b : Bytes) :
    ((c.write a).write b).absorbing = c.state ++ (((c.write a).write b).stream.extract
      ((c.write a).write b).absorbed ((c.write a).write b).cursor).toList := rfl

/-- A list's first element by `getD 0`. -/
theorem getD_zero_of_head? {α : Type} {l : List α} {a d : α} (h : l.head? = some a) : l.getD 0 d = a := by
  cases l with
  | nil => cases h
  | cons b l => simpa using h

/-- **A degenerate point draw for the slots leaves a bad edge**: `YEdge`, or a broken capacity chain. -/
theorem hitsY : HitsD Glue.BadYAt YCol := by
  intro deployment hd adversary Q hQ hQs r hr _ hbad
  obtain ⟨cs, -, -, tape, hrec⟩ := tail_recorded deployment hd adversary Q hQ hQs r hr
  set g := LeanPcs.Complete.gOf r.2 with hg
  obtain ⟨s, hbad⟩ := hbad
  -- the writer before `C2`'s commitment
  have hfront : (front (permOf g) deployment.shape deployment.program s.trace (qflockOf s.trace)
      s.c1.commitment).run (KeccakChannel.writer s.seed) =
        (some (s.c2, busSquares (s.bus.getD 0 0) 4, s.bus.getD 1 0), s.cF) := by
    rw [Glue.front_eq]
    simp only [StateT.run_bind, s.hA, s.hF, s.hc2, pure_bind]
    rfl
  have hseed : Id.run (seedOf (m := Id) (fun x ↦ pure (g x)) deployment.shape deployment.programIv
      r.1.choice.publicInput s.f.commitment) = s.seed := s.hseed
  have hr' : Id.run ((front (m := Id) (fun x ↦ pure (g x)) deployment.shape deployment.program s.trace
      (qflockOf s.trace) s.c1.commitment).run (KeccakChannel.writer (Id.run (seedOf (m := Id) (fun x ↦ pure (g x))
        deployment.shape deployment.programIv r.1.choice.publicInput s.f.commitment)))) =
        (some (s.c2, busSquares (s.bus.getD 0 0) 4, s.bus.getD 1 0), s.cF) := by
    rw [hseed]
    exact hfront
  -- the point draw's message and its chain of recorded calls
  set W := (s.cF.write (LeanPcs.digestBytes s.c2c.commitment.root)).write (scalarBytes s.c2c.commitment.oodValue)
    with hW
  have hlen : 136 ≤ W.absorbing.length := absorbing_length_ge (front_tailed g _ _ _ _ _ _ hfront) _ _
  obtain ⟨n, x, hn, hmem, h0, hstep, hend, hx0⟩ := keccakStateWith_chain_hd g W.absorbing hlen tape
  have hrec' : ∀ i ≤ n, (x i, g (x i)) ∈ r.2 := fun i hi ↦
    hrec _ (pointSponge_mem_tail g deployment cs.commitment r.1.choice s.htrace s.hc1 s.hf hr' s.hc2c tape
      (hmem i hi))
  -- `p_0` is the chain's first input's challenge
  obtain ⟨hpt, hst⟩ := flockProve_last g (keccakR1csLogSize + deployment.shape.heights.getD Spec.KeccakVm.opSha3 0)
    (s.bus.getD 3 0) (qflockOf s.trace) s.cA (point := s.point) (slices := s.slices) (c' := s.cF) s.hF
  have hp0 : s.point.getD 0 0 = p0Of (x 0) := by
    rw [getD_zero_of_head? hpt, hx0, p0Of_firstIn hlen, hW, absorbing_write_write]
    exact (challengeOf_prefix hst _).symm
  -- `t` is the chain's last output's first challenge
  have ht : s.pointDraw.getD 0 0 = (chalsOfState 1 (g (x n))).headD 0 := by
    have hP := s.hP
    rw [Glue.backPre_run] at hP
    have hpd : s.pointDraw = (Glue.drawW g W 5).1 := (congrArg (·.1.1) hP).symm
    rw [hpd]
    show List.getD ((List.range 5).map
      (challengeAt (Spec.rateBytes (Id.run (Spec.keccakStateWith (permOf g) W.absorbing))))) 0 0 = _
    rw [show Id.run (Spec.keccakStateWith (permOf g) W.absorbing) = g (x n) from hend]
    simp [chalsOfState]
  -- `Z_bad` at the deployed shape
  have hzb : Pi1.Ids.zBad s.trace.shape = Pi1.Ids.zBad deployment.shape :=
    funext (zBad_congr (traceOf_shape s.htrace).2.2)
  obtain ⟨hne, hdeg⟩ := Glue.zBad_ne_zero deployment.shape hd (p0Of (x 0))
  have h24 : deployment.shape.heights.getD Spec.KeccakVm.opSha3 0 ≤ 24 :=
    (Core.QuotHonest.deployed_shape_facts hd).2.1 _ (by decide)
  have hdeg' : (Pi1.Ids.zBad deployment.shape (p0Of (x 0))).natDegree ≤ 2 ^ 25 := by
    refine hdeg.trans ?_
    calc 2 * 2 ^ deployment.shape.heights.getD Spec.KeccakVm.opSha3 0 ≤ 2 * 2 ^ 24 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h24)
      _ = 2 ^ 25 := by norm_num
  have heval : (Pi1.Ids.zBad deployment.shape (p0Of (x 0))).eval ((chalsOfState 1 (g (x n))).headD 0) = 0 := by
    have hb : (Pi1.Ids.zBad s.trace.shape (s.point.getD 0 0)).eval (s.pointDraw.getD 0 0) = 0 := hbad
    rwa [hzb, hp0, ht] at hb
  -- the chain walked back, or broken
  rcases chain_start_or_bad r.2 x (fun i ↦ g (x i)) n hn hrec' h0 hstep with hc | ⟨A, E', hF, hcap, hstart⟩
  · exact SomeBad.mono (fun _ _ _ h ↦ Or.inr h) hc
  · rw [hF]
    exact someBad_of_split A (Or.inl ⟨Or.inl hcap, x 0, hstart, hne, hdeg', heval⟩)

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.hitsY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.hitsY
