module

public import VerifierCircuit.Proof.WalkHornerWires

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem challengeAfter {s : Builder} (hs : Allocated s) (p : Sponge) (hp : SpongeBound p s) :
    Replay s p.challenge (fun v b => ValBound v b ∧ WiresAfter s.values.size v ∧ v.offset=0) := by
  obtain ⟨v,b,raw,hb,sb,hv⟩ := challenge_replay hs hp
  refine ⟨v,b,raw,hb,sb,hv,?_,?_⟩
  · let x : Ext := #v[p.state[0],p.state[1],p.state[2]]
    let y : Ext := #v[p.state[3],p.state[3],0]
    change ((Val.fromLimbs x).add (.fromLimbs y)).run s=_ at raw
    by_cases eq : x=y
    · simp only [Val.add,Val.fromLimbs,eq,beq_self_eq_true,ite_true,pure_bind] at raw
      cases raw
      exact fun _ h => by cases h
    · simp only [Val.add,Val.fromLimbs,beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,ite_false,
        ← bind_pure_comp,bind_assoc,pure_bind] at raw
      obtain ⟨⟨d,e⟩,gate,rest⟩ := Option.bind_eq_some_iff.mp raw
      cases rest
      intro d' eq
      cases eq
      exact (gate_first gate).ge
  · have off := (add_offset _ _).run raw
    exact off.trans (zero_add 0)

theorem sample_after_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) :
    Stage s t Transcript.sample (fun v b => ValBound v b ∧ WiresAfter s.values.size v ∧ v.offset=0) := by
  have squeeze : Replay s t.sponge.sample (fun (v,p) b => SpongeBound p b ∧ p.ground=none ∧ ValBound v b ∧
      WiresAfter s.values.size v ∧ v.offset=0) := by
    simp only [Sponge.sample,ht.2]
    apply (duplex_replay hs ht.1).bind
    intro p b hb sb ⟨hp,ground⟩
    apply (challengeAfter hb p hp).bind
    intro v d hd bd ⟨hv,after,zero⟩
    exact Replay.pure hd ⟨hp.lift bd,ground.trans ht.2,hv,fun x h => sb.size.trans (after x h),zero⟩
  unfold Stage
  simp only [Transcript.sample,StateT.run_bind,StateT.run_pure,StateT.run_get,StateT.run_set,StateT.run_monadLift,
      bind_assoc,pure_bind]
  apply squeeze.bind
  rintro ⟨v,p⟩ b hb _ ⟨hp,hg,hv,new,zero⟩
  exact Replay.pure hb ⟨⟨hp,hg⟩,hv,new,zero⟩

private theorem plainHead (n : Nat) (a : Val) :
    WalkReturns (Transcript.sumcheckRoundPoly n a none) (fun xs => ∃ v vs, xs=v::vs ∧ v.cells.isSome) := by
  apply nextScalar_wire.bind
  intro c h
  iterate 3 (apply WalkReturns.skip; intro _)
  exact WalkReturns.pure ⟨_,_,rfl,h.1⟩

private theorem polynomialStage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (xs : List Val)
    (hx : ListBound xs s) (head : ∃ v vs, xs=v::vs ∧ v.cells.isSome) :
    Stage s t (do let r ← Transcript.sample; let val ← polyEval xs r; pure (r,val))
      (fun (r,v) b => ValBound r b ∧ ValBound v b ∧ v.cells.isSome) := by
  obtain ⟨c,cs,rfl,hc⟩ := head
  apply (sample_after_stage hs ht).bind
  intro r u b hb sb hu ⟨hr,new,off⟩
  have bound := hx c (by simp)
  have low (d) (e : c.cells=some d) : d[0]<s.values.size := bound d e _ (by simp)
  apply (Stage.liftBuild hu (polyEval_wire hb c cs r (bound.lift sb) (fun x h => (hx x (by simp [h])).lift sb)
    hr hc _ sb.size low new off)).bind
  intro v z d hd bd hz ⟨hv,wire⟩
  exact Stage.pure hd hz ⟨hr.lift bd,hv,wire⟩

private theorem nonemptyPlain {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (n m : Nat) (a : Val) (ha : ValBound a s) :
    Stage s t (sumcheck a n (List.replicate (m+1) none))
      (fun (pt,v) b => ListBound pt b ∧ ValBound v b ∧ v.cells.isSome) := by
  induction m generalizing s t a with
  | zero =>
    rw [List.replicate_succ,sumcheck_cons]
    apply ((sumcheckRoundPoly_stage hs ht n a ha none (by simp)).withResult (plainHead n a)).bind
    intro xs u b hb _ hu ⟨hx,head⟩
    have law : Stage b u ((do let r ← Transcript.sample; let v ← polyEval xs r; pure (r,v)) >>= fun (r,v) =>
        pure ([r],v))
        (fun (pt,v) b => ListBound pt b ∧ ValBound v b ∧ v.cells.isSome) := by
      apply (polynomialStage hb hu xs hx head).bind
      rintro ⟨r,v⟩ tr d hd _ htr ⟨hr,hv,wire⟩
      exact Stage.pure hd htr ⟨by simpa [ListBound] using hr,hv,wire⟩
    have empty (v : Val) : sumcheck v n [] = pure ([],v) := rfl
    simpa only [List.replicate_zero,empty,bind_assoc,pure_bind] using law
  | succ m ih =>
    rw [List.replicate_succ,sumcheck_cons]
    apply ((sumcheckRoundPoly_stage hs ht n a ha none (by simp)).withResult (plainHead n a)).bind
    intro xs u b hb _ hu ⟨hx,head⟩
    have stage := polynomialStage hb hu xs hx head
    let tail := fun (pair : Val × Val) => do
      let (pt,v) ← sumcheck pair.2 n (List.replicate (m+1) none)
      pure (pair.1::pt,v)
    have law : Stage b u ((do let r ← Transcript.sample; let v ← polyEval xs r; pure (r,v)) >>= tail)
        (fun (pt,v) b => ListBound pt b ∧ ValBound v b ∧ v.cells.isSome) := by
      apply stage.bind
      rintro ⟨r,v⟩ x d hd _ htr ⟨hr,hv,_⟩
      apply (ih hd htr v hv).bind
      rintro ⟨pt,v'⟩ z e he de hz ⟨hpt,hv',wire⟩
      exact Stage.pure he hz ⟨fun a h => (List.mem_cons.mp h).elim (fun eq => eq ▸ hr.lift de) (hpt a),hv',wire⟩
    simpa only [tail,bind_assoc,pure_bind] using law

theorem plainSumcheck_wire_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (n m : Nat) (positive : 0<m) (a : Val) (ha : ValBound a s) :
    Stage s t (sumcheck a n (List.replicate m none))
    (fun (pt,v) b => ListBound pt b ∧ ValBound v b ∧ v.cells.isSome) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  exact nonemptyPlain hs ht n k a ha

end VerifierCircuit.Proof
