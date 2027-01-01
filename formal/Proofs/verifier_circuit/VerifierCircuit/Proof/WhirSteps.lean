module

public import VerifierCircuit.Proof.MerkleRun
public import VerifierCircuit.Proof.WalkGrind
public import VerifierCircuit.Proof.WalkDigest

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier Spec.Verifier.Compile

theorem grindCheck_checked {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (n : Nat) :
    Checked s ((Transcript.grindCheck n).run t) (fun r b => SpongeBound r.2.sponge b)
      (fun w r => FrontRun w t r.2 (VerifierProgram.grindProofOfWork n) ()) := by
  constructor
  rintro ⟨⟨⟩,u⟩ b he
  suffices alloc : Allocated b ∧ s.values.size ≤ b.values.size ∧ SpongeBound u.sponge b from
    ⟨alloc.1,alloc.2.1,alloc.2.2,fun w base hw => grindCheck_stock n hs ht w base he hw⟩
  by_cases hn : n = 0
  · subst n
    simp [Transcript.grindCheck] at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨hs,Nat.le_refl _,ht.1⟩
  obtain ⟨⟨v,q⟩,c,hv,hc,sc,bv,hq,_⟩ := next_replay hs t
  have hg : q.sponge.ground = none := by rw [hq]; exact ht.2
  have hps : SpongeBound q.sponge c := by rw [hq]; exact ht.1.lift sc
  obtain ⟨⟨i,p⟩,d,hi,hd,cd,bi,hp⟩ := nonce_replay hc hps bv hg
  simp only [Transcript.grindCheck,hn,ite_false,StateT.run_bind,
    StateT.run_get,StateT.run_set,StateT.run_monadLift,pure_bind,bind_assoc] at he
  simp [hv,hi,discard] at he
  change ((((fun _ : List Val => ()) <$> (liftM (bits i n) : Walk _)).run {q with sponge := p}).run d) = _ at he
  simp only [StateT.run_map,StateT.run_monadLift,StateT.run_bind,StateT.run_pure] at he
  cases hbits : (bits i n).run d with
  | none => simp [hbits] at he
  | some pair =>
    simp [hbits] at he
    obtain ⟨rfl,rfl⟩ := he
    obtain ⟨_,e,run,_,laws⟩ := bits_spec hd i bi n (bits_start_le hbits)
    rw [hbits] at run
    cases run
    have grow := laws.size
    exact ⟨laws.allocated,sc.size.trans (cd.size.trans grow),⟨fun x hx => Nat.lt_of_lt_of_le (hp.state x hx) grow,
      fun x hx => valBound_grow (hp.pending x hx) grow,fun x hx => valBound_grow (hp.ground x hx) grow⟩⟩

private theorem word_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) :
    Stage s t Transcript.word (fun i b => i < b.values.size) :=
  (word_replay hs t).imp fun _ _ _ e ⟨hi,hp,_⟩ => ⟨by rw [Ready,hp]; exact ht.lift e,hi⟩

private theorem observe_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    {x : Val} (hx : ValBound x s) : Stage s t (Transcript.observe x) (fun _ _ => True) := by
  unfold Stage
  simp only [Transcript.observe,StateT.run_bind,StateT.run_get,StateT.run_monadLift,StateT.run_set,
    pure_bind,bind_assoc]
  exact (absorb_replay hs ht.1 hx 1 ht.2).bind fun _ _ hb _ hp => Replay.pure hb ⟨hp,trivial⟩

theorem nextDigest_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) :
    Stage s t Transcript.nextDigest Bounded := by
  refine (word_stage hs ht).bind fun i u b hb e hu hi => ?_
  refine (word_stage hb hu).bind fun j u c hc f hu hj => ?_
  refine (word_stage hc hu).bind fun k u d hd g hu hk => ?_
  refine (word_stage hd hu).bind fun n u q hq l hu hn => ?_
  have bound : Bounded #v[i,j,k,n] q := by
    simp only [Bounded,Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨Nat.lt_of_lt_of_le hi (f.size.trans (g.size.trans l.size)),
      Nat.lt_of_lt_of_le hj (g.size.trans l.size),Nat.lt_of_lt_of_le hk l.size,hn⟩
  have half (a b : Word) (ha : a < q.values.size) (hb : b < q.values.size) :
      ValBound (Val.fromLimbs #v[a,b,0]) q := by
    rintro _ ⟨⟩
    simp only [Bounded,Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨ha,hb,Nat.lt_trans Nat.zero_lt_one hq.base⟩
  refine (observe_stage hq hu (half _ _ (bound _ (by simp)) (bound _ (by simp)))).bind
    fun _ u r hr m hu _ => ?_
  refine (observe_stage hr hu ((half _ _ (bound _ (by simp)) (bound _ (by simp))).lift m)).bind
    fun _ u z hz o hu _ => ?_
  exact Stage.pure hz hu ((bound.lift m).lift o)

theorem nextDigest_checked {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) :
    Checked s (Transcript.nextDigest.run t) (fun r b => Ready r.2 b ∧ Bounded r.1 b)
      (fun w r => r.2.front.toList = t.front.toList ++ r.1.toList ∧ ∀ h width row rest roots log, ∃ log',
        stockRun (VerifierProgram.readCommitment h width row)
          (stockState w t (frontBytes w r.1.toList ++ rest) roots log) =
          some ((), stockState w r.2 rest (roots ++ [(r.1.map w, h, width, row)]) log')) := by
  refine Checked.ofReplay (nextDigest_stage hs ht) fun w base => ⟨fun he hw => ?_⟩
  have stock h width row := (nextDigest_stock w base.zero base.oneExt t h width row).read he hw
  exact ⟨(stock 0 0 0).1,(stock 0 0 0).2.1,fun h width row rest roots log => ⟨_,(stock h width row).2.2 rest roots log⟩⟩

end VerifierCircuit.Proof
