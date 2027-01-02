module

public import VerifierCircuit.Proof.ComposePinsUCore
public import VerifierCircuit.Proof.ComposePinsFrontKeccak
import LeanPcs.Field
import Batteries.Control.Lemmas

/-! # Pins of the Keccak reduction at a KECCAK height that is data

The claims on the output and input words of the KECCAK table are marked where the words are. The round selectors of
the Keccak reduction are the mask of the height and constants, so they are fenced where the entries of the height are.
A layer keeps the reach and a claim of fenced values with an alone value, and the reduction returns a fenced point and
fenced slices. The ring switch performs no join.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (switchedSumcheck)

section
variable {ok : Builder → Prop} {G : Builder → Ext → Prop} {s : Builder} {tr : Transcript}

/-- The weights and the claims on the output and input words of the KECCAK table are marked where the words are. -/
theorem keccakClaims_marked (M : Mark ok G) {out input : List Val} (ho : Marks G s out) (hi : Marks G s input) :
    WEnds ok s tr (keccakClaims out input) fun t r =>
      Marks G t r.1.1 ∧ Marked G t r.1.2 ∧ Marks G t r.2.1 ∧ Marked G t r.2.2 := by
  unfold keccakClaims KeccakGkr.outputWeights
  refine WEnds.bind M Transcript.sample_quiet (sample_scaler M) fun u1 tr1 r q1 hr => ?_
  refine WEnds.bind M (by repeat quiet_step) (WEnds.lift (powers_marked M hr.2 _)) fun u2 tr2 ws q2 hw => ?_
  simp only [List.splitAt_eq]
  have hA : Marks G u2 (ws.take LeanVM.Protocol.Verifier.keccakOutputWords) := fun v m => hw v (List.mem_of_mem_take m)
  have hI : Marks G u2 (ws.drop LeanVM.Protocol.Verifier.keccakOutputWords) := fun v m => hw v (List.mem_of_mem_drop m)
  refine WEnds.bind M (by repeat quiet_step) (WEnds.lift (weightsOf_marked M _ hA _)) fun u3 tr3 o q3 hm => ?_
  have q13 := (q1.trans q2).trans q3
  refine WEnds.bind M (by repeat quiet_step) (WEnds.lift (dot_marked M (hA.quiet M q3) (ho.quiet M q13)))
    fun u4 tr4 ov q4 hov => ?_
  refine WEnds.bind M (by repeat quiet_step)
    (WEnds.lift (dot_marked M (hI.quiet M (q3.trans q4)) (hi.quiet M (q13.trans q4)))) fun u5 tr5 iv q5 hiv => ?_
  exact WEnds.pure ⟨hm.quiet M (q4.trans q5),hov.quiet M q5,hI.quiet M ((q3.trans q4).trans q5),hiv⟩

/-- The round selectors of the Keccak reduction are the mask of the height from `start` and constants. They are marked
where the entries of the height are. -/
theorem KeccakGkr.activeRounds_marked (M : Mark ok G) {height : OneHot} (h : Marks G s height.entries)
    (start tail : Nat) : Ends ok s (Universal.KeccakGkr.activeRounds height start tail) fun t vs =>
      Marks G t vs ∧ ∃ mask : List Val, vs = mask.drop start ++ List.replicate tail (.constant 1) := by
  unfold Universal.KeccakGkr.activeRounds
  refine Ends.bind M (OneHot.mask_quiet _) (OneHot.mask_marked M h) fun u mask q hm => Ends.pure ⟨fun v mv => ?_,
    mask,rfl⟩
  rcases List.mem_append.mp mv with mv | mv
  · exact hm v (List.mem_of_mem_drop mv)
  · exact Marks.constants _ _ v mv

end

/-- A guard keeps a transcript without a held challenge. -/
theorem Calm.guard (p : Prop) [Decidable p] : Calm (guard p : Walk Unit) := by
  unfold _root_.guard; split
  · exact Calm.pure ()
  · exact ⟨WalkQuietly.fail,fun _ _ _ _ _ run => by simp at run⟩

/-- A Keccak claim of fenced values whose value is alone. -/
def ClaimOkU (old : List Word) (n : Nat) (s : Builder) (c : KeccakGkr.Claim) : Prop :=
  AloneVal s c.value ∧ Marked (Fenced old n) s c.value ∧ Marks (Fenced old n) s c.mu ∧
    Marks (Fenced old n) s c.point ∧ WMarked (Fenced old n) s c.weights

section
variable {old : List Word} {s₀ s : Builder} {tr : Transcript}

/-- A Keccak layer at a KECCAK height that is data keeps the reach from `s₀` and a claim of fenced values with an
alone value, where the entries of the height are fenced. -/
theorem keccakLayerU_steps (height : OneHot) (h step : Nat) {c : KeccakGkr.Claim}
    (hh : Marks (Fenced old s₀.parent.size) s height.entries) (hc : ClaimOkU old s₀.parent.size s c) :
    Steps old s₀ s tr (Universal.KeccakGkr.verifyLayer height h step c) fun t c' =>
      ClaimOkU old s₀.parent.size t c' := by
  unfold Universal.KeccakGkr.verifyLayer
  have F := fenced_mark old s₀.parent.size
  have o : ∀ u : Builder, s₀.parent.size ≤ u.parent.size → FencedOk old s₀.parent.size u := fencedOk old
  obtain ⟨al,hv,hmu,hpt,hw⟩ := hc
  refine Steps.bind (Steps.markQ (Transcript.nextScalars_quiet _) o (nextScalars_marked F _))
    fun u1 tr1 prod le1 ⟨q1,hprod⟩ => ?_
  refine Steps.bind (Steps.markQ (by repeat calm_step : Calm _).quiet o (WEnds.loop F
      (R := fun t (v : Val) => Marked (Fenced old s₀.parent.size) t v) (fun _ _ => (by repeat calm_step : Calm _).quiet)
      (Marked.constant 0) fun u tr' ⟨v,k⟩ b m q hb => ?_)) fun u2 tr2 projected le2 ⟨q2,hproj⟩ => ?_
  · dsimp only
    refine WEnds.bind F (WalkQuietly.lift (sum_quiet _)) (WEnds.lift (sum_marked F (Marks.filterMap
      (fun p mp => (hmu.quiet F (q1.trans q)) p.1 (List.of_mem_zip mp).1) fun ⟨p,b⟩ v e => by
        simp at e; exact e.2.symm))) fun u3 tr3 f q3 hf => ?_
    refine WEnds.bind F (WalkQuietly.lift (Val.mul_quiet _ _)) (WEnds.lift (Ends.mul F hf
      ((hprod v (List.fst_mem_of_mem_zipIdx m)).quiet F (q.trans q3)))) fun u4 tr4 d q4 hd => ?_
    exact WEnds.bind F (WalkQuietly.lift (Val.add_quiet _ _)) (WEnds.lift (Ends.add F (hb.quiet F (q3.trans q4)) hd))
      fun u5 tr5 e q5 he => WEnds.pure he
  refine Steps.bind (Steps.lift (BSteps.markQ (eqKernel_quiet _) o (eqKernel_marked F (fun v mv =>
    (hpt.quiet F (q1.trans q2)) v (List.mem_of_mem_drop mv))))) fun u3 tr3 seg le3 ⟨q3,hseg⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (KeccakGkr.Weights.row_quiet _ _) o (row_marked F
    (hw.quiet F ((q1.trans q2).trans q3)) ?_))) fun u4 tr4 lane le4 ⟨q4,hlane⟩ => ?_
  · intro v mv
    simp only [List.mem_cons,List.mem_replicate] at mv
    rcases mv with rfl | ⟨_,rfl⟩ <;> exact Marked.constant _
  refine Steps.bind (Steps.markQ (by repeat calm_step : Calm _).quiet o (WEnds.loop F
      (R := fun t (v : Val) => Marked (Fenced old s₀.parent.size) t v) (fun _ _ => (by repeat calm_step : Calm _).quiet)
      (Marked.constant 0) fun u tr' ⟨w,j⟩ b m q hb => ?_)) fun u5 tr5 iota le5 ⟨q5,hiota⟩ => ?_
  · dsimp only
    refine WEnds.bind F (WalkQuietly.lift (sum_quiet _)) (WEnds.lift (sum_marked F (Marks.filterMap
      (fun p mp => (hlane.quiet F q) p.1 (List.fst_mem_of_mem_zipIdx mp)) fun ⟨p,b⟩ v e => by
        simp at e; exact e.2.symm))) fun u6 tr6 f q6 hf => ?_
    refine WEnds.bind F (WalkQuietly.lift (Val.mul_quiet _ _)) (WEnds.lift (Ends.mul F
      ((hseg w (List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx m))).quiet F ((q4.trans q).trans q6)) hf))
      fun u7 tr7 d q7 hd => ?_
    exact WEnds.bind F (WalkQuietly.lift (Val.add_quiet _ _)) (WEnds.lift (Ends.add F (hb.quiet F (q6.trans q7)) hd))
      fun u8 tr8 e q8 he => WEnds.pure he
  have q15 := (((q1.trans q2).trans q3).trans q4).trans q5
  refine Steps.bind (Steps.lift (BSteps.markQ (sum_quiet _) o (sum_marked F (hmu.quiet F q15))))
    fun u6 tr6 smu le6 ⟨q6,hsmu⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (Val.mul_quiet _ _) o (Ends.mul F (hiota.quiet F q6) hsmu)))
    fun u7 tr7 im le7 ⟨q7,him⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (Val.add_quiet _ _) o (Ends.add F
    (hproj.quiet F ((((q3.trans q4).trans q5).trans q6).trans q7)) him))) fun u8 tr8 lhs le8 ⟨q8,hlhs⟩ => ?_
  have qk := (q15.trans q6).trans (q7.trans q8)
  refine Steps.bind (Steps.lift (assert_fenced (.inr (.inl (al.quiet qk))) hlhs (hv.quiet F qk)))
    fun u9 tr9 _ le9 _ => ?_
  have g9 : u1.parent.size ≤ u9.parent.size := (((q2.trans q3).trans (q4.trans q5)).trans
    ((q6.trans q7).trans q8)).size.trans le9
  have hprod9 := Marks.fenced_grow hprod g9
  have hpt9 := Marks.fenced_grow hpt (le1.trans g9)
  refine Steps.bind (Steps.markQ Transcript.sample_quiet o (sample_scaler F)) fun u10 tr10 r0 le10 ⟨_,hr0⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (KeccakGkr.layerPoint_quiet _) o (layerPoint_marked F hr0.2)))
    fun u11 tr11 sp le11 ⟨_,hsp⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (KeccakGkr.instanceWeights_quiet _) o (instanceWeights_marked F hsp)))
    fun u12 tr12 mu le12 ⟨_,hmu'⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (sum_quiet _) o (sum_marked F hmu')))
    fun u13 tr13 kappa le13 ⟨_,hkappa⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (polyEval_quiet _ _) o (polyEval_marked F
    (Marks.fenced_grow hprod9 (le10.trans (le11.trans (le12.trans le13)))) (hsp.fenced_grow (le12.trans le13)))))
    fun u14 tr14 pe le14 ⟨_,hpe⟩ => ?_
  have g14 : s.parent.size ≤ u14.parent.size := le1.trans (g9.trans (le10.trans (le11.trans (le12.trans
    (le13.trans le14)))))
  refine Steps.bind (Steps.lift (BSteps.markQ (KeccakGkr.activeRounds_quiet _ _ _) o
    (KeccakGkr.activeRounds_marked F (Marks.fenced_grow hh g14) _ _))) fun u15 tr15 sels le15 ⟨q15,hsels,_⟩ => ?_
  refine Steps.bind (Steps.markQ (switchedSumcheck_quiet _ _ _) o (switchedSumcheck_marked F (hpe.quiet F q15)
    fun r mr => ?_)) fun u16 tr16 ⟨pt,target1⟩ le16 ⟨_,hpt1⟩ => ?_
  · obtain ⟨ms,me⟩ := List.of_mem_zip mr
    refine ⟨hsels _ ms,fun e he => ?_⟩
    obtain ⟨p,mp,ep⟩ := List.mem_map.mp (he ▸ me)
    cases Option.some.inj ep
    exact (hpt9 _ mp).fenced_grow (le10.trans (le11.trans (le12.trans (le13.trans (le14.trans le15)))))
  dsimp only at hpt1 ⊢
  refine Steps.bind (Steps.with (R' := fun t (p : List Val × Val) => AloneVal t p.2)
      (Steps.markQ (sumcheck_quiet _ _ _) o (sumcheck_marked F hpt1.2 fun e me r hr => ?_)) fun x tr' t run st g =>
        (sumcheck_fresh run st g (by decide) fun z hz => (hpt1.2 z hz).2).1)
    fun u17 tr17 ⟨localPt,target⟩ le17 ⟨⟨_,hlp,htg⟩,hta⟩ => ?_
  · simp only [List.mem_replicate] at me; rw [me.2] at hr; cases hr
  dsimp only at hlp htg hta ⊢
  refine Steps.bind (Steps.with (R' := fun t (vs : List Val) => ∃ n0 n1 n2, vs = [three n0, three n1, three n2] ∧
        0 < n0 ∧ u17.parent.size ≤ n0 ∧ n0 + 3 ≤ n1 ∧ n1 + 3 ≤ n2 ∧ n2 + 3 ≤ t.parent.size ∧ AloneCells t (trip n0) ∧
        AloneCells t (trip n1))
      (Steps.markQ (Transcript.nextScalars_quiet _) o (nextScalars_marked F _)) fun x tr' t run st g => ?_)
    fun u18 tr18 ts le18 ⟨⟨q18,hts⟩,n0,n1,n2,ets,pos0,lo0,h01,h12,hi2,al0,al1⟩ => ?_
  · obtain ⟨ns,rfl,len,pw,hb,_⟩ := nextScalars_run run st
    simp only [List.length_range] at len
    obtain ⟨n0,n1,n2,rfl⟩ := List.length_eq_three.mp len
    obtain ⟨p0,pw⟩ := List.pairwise_cons.mp pw
    obtain ⟨p1,_⟩ := List.pairwise_cons.mp pw
    exact ⟨n0,n1,n2,rfl,Nat.lt_of_lt_of_le (Nat.lt_trans Nat.zero_lt_one st.base) (hb n0 (by simp)).1,
      (hb n0 (by simp)).1,p0 n1 (by simp),p1 n2 (by simp),(hb n2 (by simp)).2.1,
      (hb n0 (by simp)).2.2,(hb n1 (by simp)).2.2⟩
  subst ets
  have g17 : u13.parent.size ≤ u17.parent.size := le14.trans (le15.trans (le16.trans le17))
  refine Steps.bind (Steps.lift (BSteps.markQ (eqKernel_quiet _) o (eqKernel_marked F fun v mv =>
    (hlp v (List.mem_of_mem_take mv)).quiet F q18))) fun u19 tr19 zEq le19 ⟨q19,hz⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (eqKernel_quiet _) o (eqKernel_marked F fun v mv =>
    (hlp v (List.mem_of_mem_drop mv)).quiet F (q18.trans q19)))) fun u20 tr20 laneEq le20 ⟨q20,hle⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.calm (KeccakGkr.Weights.atPoint_quiet _ _ _ _)))
    fun u21 tr21 w le21 q21 => ?_
  have q1821 := (q18.trans q19).trans (q20.trans q21)
  have hk21 : Marked (Fenced old s₀.parent.size) u21 kappa := hkappa.fenced_grow (g17.trans q1821.size)
  have q1921 := (q19.trans q20).trans q21
  have ht0 : Marked (Fenced old s₀.parent.size) u21 (three n0) := (hts _ (by simp)).quiet F q1921
  have ht1 : Marked (Fenced old s₀.parent.size) u21 (three n1) := (hts _ (by simp)).quiet F q1921
  have ht2 : Marked (Fenced old s₀.parent.size) u21 (three n2) := (hts _ (by simp)).quiet F q1921
  simp only [List.getElem!_cons_zero,List.getElem!_cons_succ]
  refine Steps.bind (Steps.lift (BSteps.markQ (Val.mul_quiet _ _) o (Ends.mul F hk21 ht0)))
    fun u22 tr22 k0 le22 ⟨q22,hk0⟩ => ?_
  refine Steps.bind (Steps.lift ((BSteps.markQ (Val.add_quiet _ _) o
      (Ends.add F (hk21.quiet F q22) (ht1.quiet F q22))).with
      fun x t run st => (add_alone_right run st rfl (al1.quiet (q1921.trans q22)) fun x hx e => ?_).1))
    fun u23 tr23 a1 le23 ⟨⟨q23,ha1⟩,ala1⟩ => ?_
  · have b := (hkappa x hx).2 0
    rw [e,trip_get] at b
    simp only [Fin.val_zero,Nat.add_zero] at b
    have := g17; word_omega
  obtain ⟨xa,hxa,_⟩ := ala1
  refine Steps.bind (Steps.lift ((BSteps.markQ (Val.mul_quiet _ _) o
      (Ends.mul F ha1 (ht2.quiet F (q22.trans q23)))).with
      fun x t run st => mul_gate run st hxa (rfl : (three n2).cells = some (trip n2))))
    fun u24 tr24 g le24 ⟨⟨q24,hg⟩,gg⟩ => ?_
  obtain ⟨d,hd,ald,lod,nwd⟩ := gg
  refine Steps.bind (Steps.lift ((BSteps.markQ (Val.add_quiet _ _) o (Ends.add F (hk0.quiet F (q23.trans q24)) hg)).with
      fun x t run st => add_alone_right run st hd ald fun x hx e => ?_)) fun u25 tr25 y le25 ⟨⟨q25,hy⟩,aly,ny⟩ => ?_
  · rw [e] at hx
    have b := (hk0 _ hx).2 0
    simp only [Fin.getElem_fin,Fin.val_zero] at b
    have := q23.size; word_omega
  have g1825 : u18.parent.size ≤ u25.parent.size := (q1921.trans ((q22.trans q23).trans (q24.trans q25))).size
  have K := F.and (off_mark fun w => w = 0 ∨ u18.parent.size ≤ w)
  have hyK : Scaler (fun s x => Fenced old s₀.parent.size s x ∧ Off (fun w => w = 0 ∨ u18.parent.size ≤ w) s x)
      u25 y := by
    obtain ⟨xy,hxy,_⟩ := aly
    refine ⟨fun hn => (by rw [hxy] at hn; cases hn),fun x hx => ⟨hy x hx,fun i => ?_⟩⟩
    rcases ny with e | nw
    · rw [e] at hx; cases hx
      exact (nwd i).imp_right fun le => Nat.le_trans ((q19.trans q20).trans (q21.trans (q22.trans q23))).size le
    · exact (nw x hx i).imp_right fun le => Nat.le_trans
        ((q19.trans q20).trans (q21.trans (q22.trans (q23.trans q24)))).size le
  refine Steps.bind (Steps.lift (BSteps.okQ (ok := fun u => FencedOk old s₀.parent.size u ∧
      Up (fun w => w = 0 ∨ u18.parent.size ≤ w) u) (Val.mul_quiet _ _) (fun le => ⟨o _ le,newer_up g1825⟩) fun x t
          run st o => mul_scaled_right K run st o hyK))
    fun u26 tr26 lhs le26 ⟨q26,hl⟩ => ?_
  have q1826 := ((q1921.trans q22).trans (q23.trans q24)).trans (q25.trans q26)
  refine Steps.bind (Steps.lift ((assert_fenced (.inr (.inl (hta.quiet (q18.trans q1826))))
      (fun x hx => (hl x hx).1) (htg.quiet F (q18.trans q1826))).with
      fun x t run st => AloneCells.assert (al0.quiet q1826) run st ?_ ?_)) fun u27 tr27 _ le27 ⟨_,al27⟩ => ?_
  · intro x hx i nz
    refine Ext.not_mem fun j e => ?_
    rcases (hl x hx).2 j with z | big
    · exact nz (e ▸ z)
    · rw [e,trip_get] at big
      have := i.isLt; word_omega
  · intro x hx i nz
    refine Ext.not_mem fun j e => ?_
    have b := (htg x hx).2 j
    rw [e,trip_get] at b
    word_omega
  have up : ∀ u : Builder, u18.parent.size ≤ u.parent.size → Up (· ≠ (trip n0)[0]) u := fun u le =>
    ⟨fun e => by rw [trip_zero] at e; word_omega,fun w hw e => by rw [trip_zero] at e; subst e; word_omega⟩
  have O := F.and (off_mark (· ≠ (trip n0)[0]))
  refine Steps.bind (Steps.okQ (ok := fun u => FencedOk old s₀.parent.size u ∧ Up (· ≠ (trip n0)[0]) u)
      Transcript.sample_quiet (fun le => ⟨o _ le,up _ (by have := q1826.size; omega)⟩) (sample_scaler O))
    fun u28 tr28 beta le28 ⟨q28,hbeta⟩ => ?_
  simp only [liftM,monadLift_self]
  have g28 : u20.parent.size ≤ u28.parent.size := by have := q1826.size; have := q21.size; omega
  refine Steps.bind (Steps.markQ (WalkQuietly.list _ fun _ => (by repeat calm_step : Calm _).quiet) o
      (WEnds.list F (fun q h => h.quiet F q) (fun _ => (by repeat calm_step : Calm _).quiet) fun u tr' l _ q =>
        combine_marked F (hbeta.2.left.quiet F q) ((Marks.fenced_grow hle (g28.trans q.size)).get _)
          ((Marks.fenced_grow hle (g28.trans q.size)).get _) ((Marks.fenced_grow hle (g28.trans q.size)).get _)))
    fun u29 tr29 lanes le29 ⟨q29,hlanes⟩ => ?_
  have g29 : u21.parent.size ≤ u29.parent.size := by have := q1826.size; have := q21.size; omega
  refine Steps.bind ((Steps.markQ (by repeat calm_step : Calm _).quiet o (combine_marked F (hbeta.2.left.quiet F q29)
      (ht0.fenced_grow g29) (ht1.fenced_grow g29) (ht2.fenced_grow g29))).with (R' := fun t v => AloneVal t v)
        fun x tr' t run st _ => combine_alone run st rfl (al27.quiet (q28.trans q29)) (up _ (by
          have := q1826.size; omega)) ((hbeta.2.right).quiet (off_mark _) q29) (three_off h01) (three_off (by omega)))
    fun u30 tr30 v le30 ⟨⟨q30,hvl⟩,alv⟩ => ?_
  have := q1826.size; have := q21.size
  exact Steps.pure ⟨alv,hvl,Marks.fenced_grow hmu' (by omega),Marks.fenced_grow hpt1.1 (by omega),
    Marks.fenced_grow hlanes (by omega),
    fun v mv => (hlp v (List.mem_of_mem_take mv)).fenced_grow (by omega),Marks.fenced_grow hz (by omega)⟩

/-- The Keccak reduction at a KECCAK height that is data keeps the reach from `s₀` and returns a fenced point and
fenced slices, where the entries of the height and the inputs are fenced. -/
theorem keccakU_steps (height : OneHot) (h : Nat) {inst out inputs : List Val} {ov iv : Val}
    (hh : Marks (Fenced old s₀.parent.size) s height.entries) (hi : Marks (Fenced old s₀.parent.size) s inst)
    (ho : Marks (Fenced old s₀.parent.size) s out) (hov : Marked (Fenced old s₀.parent.size) s ov)
    (hiv : Marked (Fenced old s₀.parent.size) s iv) :
    Steps old s₀ s tr (Universal.KeccakGkr.verifyKeccak height h inst out ov inputs iv) fun t r =>
      Marks (Fenced old s₀.parent.size) t r.1 ∧ Marks (Fenced old s₀.parent.size) t r.2 := by
  unfold Universal.KeccakGkr.verifyKeccak
  have F := fenced_mark old s₀.parent.size
  have o : ∀ u : Builder, s₀.parent.size ≤ u.parent.size → FencedOk old s₀.parent.size u := fencedOk old
  refine Steps.bind (Steps.calm (Calm.guard _)) fun u0 tr0 _ le0 q0 => ?_
  refine Steps.bind (Steps.markQ (Transcript.samples_quiet _) o (samples_scaler F _))
    fun u1 tr1 segment le1 ⟨q1,hsg⟩ => ?_
  refine Steps.bind (Steps.with (R' := fun t v => v = three u1.parent.size ∧ u1.parent.size + 3 ≤ t.parent.size ∧
      AloneCells t (trip u1.parent.size) ∧ 1 < u1.parent.size)
      (Steps.markQ Transcript.nextScalar_quiet o (nextScalar_marked F)) fun x tr' t run st _ =>
        let ⟨e,lo,al,_⟩ := nextScalar_run run st; ⟨e,lo,al,st.base⟩)
    fun u2 tr2 committed le2 ⟨⟨q2,hcm⟩,ecm,lo2,alc,base⟩ => ?_
  subst ecm
  have C := F.and (off_mark (· ≠ (trip u1.parent.size)[0]))
  have up : ∀ u : Builder, u2.parent.size ≤ u.parent.size → Up (· ≠ (trip u1.parent.size)[0]) u := fun u le =>
    ⟨fun e => by rw [trip_zero] at e; word_omega,fun w hw e => by rw [trip_zero] at e; subst e; word_omega⟩
  have off1 {v : Val} (hv : Marked (Fenced old s₀.parent.size) u1 v) :
      Marked (fun s x => Fenced old s₀.parent.size s x ∧ Off (· ≠ (trip u1.parent.size)[0]) s x) u2 v :=
    fun x hx => ⟨F.quiet q2 (hv x hx),fun i e => by
      have b := (hv x hx).2 i; rw [e,trip_zero] at b; word_omega⟩
  refine Steps.bind (Steps.lift (BSteps.okQ (ok := fun u => FencedOk old s₀.parent.size u ∧
      Up (· ≠ (trip u1.parent.size)[0]) u)
      (eqKernel_quiet _) (fun le => ⟨o _ le,up _ (Nat.le_refl _)⟩)
      (eqKernel_marked C fun v mv => off1 (hsg v mv).2))) fun u3 tr3 seg le3 ⟨q3,hseg⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.okQ (ok := fun u => FencedOk old s₀.parent.size u ∧
      Up (· ≠ (trip u1.parent.size)[0]) u)
      (Val.mul_quiet _ _) (fun le => ⟨o _ le,up _ q3.size⟩)
      (Ends.mul C (Marks.get hseg _) ((off1 (hov.fenced_grow (le0.trans le1))).quiet C q3))))
    fun u4 tr4 sv le4 ⟨q4,hsv⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.runs (R := fun t v => Marked (Fenced old s₀.parent.size) t v ∧ AloneVal t v)
      (Val.add_quiet _ _) fun x t run st le => ⟨add_marked F run st (o _ le) (hcm.quiet F (q3.trans q4)) hsv.left,
        (add_alone_left run st rfl (alc.quiet (q3.trans q4)) fun x hx => Off.ne (hsv.right x hx)).1⟩))
    fun u5 tr5 v le5 ⟨q5,hv,alv⟩ => ?_
  have g5 : s.parent.size ≤ u5.parent.size := by have := q3.size; have := q4.size; omega
  refine Steps.bind (Steps.lift (BSteps.markQ (eqKernel_quiet _) o (eqKernel_marked F fun x mx =>
    (hi x (List.mem_of_mem_take mx)).fenced_grow g5))) fun u6 tr6 mu le6 ⟨q6,hmu⟩ => ?_
  have g6 : s.parent.size ≤ u6.parent.size := g5.trans q6.size
  refine Steps.bind (Steps.fold (R := fun t c => ClaimOkU old s₀.parent.size t c) ⟨alv.quiet q6,hv.quiet F q6,hmu,
      fun x mx => ?_,Marks.fenced_grow ho g6⟩
    fun u tr' b x _ le hb => keccakLayerU_steps height h x (Marks.fenced_grow hh (g6.trans le)) hb)
    fun u7 tr7 c le7 hc => ?_
  · rcases List.mem_append.mp mx with mx | mx
    · exact (hi x (List.mem_of_mem_drop mx)).fenced_grow g6
    · exact (hsg x mx).2.fenced_grow (by have := q3.size; have := q4.size; have := q6.size; omega)
  refine Steps.bind (Steps.markQ Transcript.sample_quiet o (sample_scaler F)) fun u8 tr8 gamma le8 ⟨_,hg⟩ => ?_
  have g8 : u2.parent.size ≤ u8.parent.size := by
    have := q3.size; have := q4.size; have := q5.size; have := q6.size; omega
  refine Steps.bind (Steps.lift (BSteps.markQ (Val.mul_quiet _ _) o (Ends.mul F hg.2 (hiv.fenced_grow (by omega)))))
    fun u9 tr9 d1 le9 ⟨_,hd1⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (Val.add_quiet _ _) o (Ends.add F (hcm.fenced_grow (by omega)) hd1)))
    fun u10 tr10 d2 le10 ⟨_,hd2⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (Val.mul_quiet _ _) o (Ends.mul F (hg.2.fenced_grow (le9.trans le10))
    hd2))) fun u11 tr11 d3 le11 ⟨_,hd3⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (Val.add_quiet _ _) o (Ends.add F (hc.2.1.fenced_grow (by omega)) hd3)))
    fun u12 tr12 value le12 ⟨_,hvalue⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (KeccakGkr.activeRounds_quiet _ _ _) o
    (KeccakGkr.activeRounds_marked F (Marks.fenced_grow hh (by omega)) _ _)))
    fun u13 tr13 sels le13 ⟨q13,hsels,mask,esels⟩ => ?_
  have hr : ∀ r ∈ sels.map fun sel => (sel,(none : Option Val)),
      Marked (Fenced old s₀.parent.size) u13 r.1 ∧ ∀ e, r.2 = some e → Marked (Fenced old s₀.parent.size) u13 e := by
    intro r mr
    obtain ⟨sel,ms,rfl⟩ := List.mem_map.mp mr
    exact ⟨hsels sel ms,fun _ e => by cases e⟩
  have last : (sels.map fun sel => (sel,(none : Option Val))).getLast? = some (.constant 1,none) := by
    rw [esels,List.map_append,List.getLast?_append,List.map_replicate,List.getLast?_replicate]; rfl
  refine Steps.bind (Steps.with (R' := fun t (p : List Val × Val) => AloneVal t p.2)
      (Steps.markQ (switchedSumcheck_quiet _ _ _) o (switchedSumcheck_marked F (hvalue.quiet F q13) hr))
      fun x tr' t run st g => (switchedSumcheck_fresh run st g last (Ne.symm constant_one_ne_zero)
        (fun z hz => (hvalue.quiet F q13 z hz).2) fun r mr => ⟨fun z hz => ((hr r mr).1 z hz).2,
          fun e he z hz => ((hr r mr).2 e he z hz).2⟩).alone)
    fun u14 tr14 ⟨pt,target⟩ le14 ⟨⟨_,hpt,htg⟩,hta⟩ => ?_
  refine Steps.bind (Steps.markQ (Transcript.nextScalars_quiet _) o (WEnds.and (nextScalars_marked F _)
    (nextScalars_cells _))) fun u15 tr15 slices le15 ⟨q15,hsl,_,hcl⟩ => ?_
  dsimp only at hta ⊢
  refine Steps.bind (Steps.lift (BSteps.calm (eqKernel_quiet _))) fun u16 tr16 slots le16 q16 => ?_
  refine Steps.bind (Steps.lift (BSteps.calm (multilinearEval_quiet _ _))) fun u17 tr17 m1 le17 q17 => ?_
  refine Steps.bind (Steps.lift (BSteps.calm (eqEval_quiet _ _))) fun u18 tr18 m2 le18 q18 => ?_
  refine Steps.bind (Steps.lift (BSteps.calm (Val.mul_quiet _ _))) fun u19 tr19 onInputs le19 q19 => ?_
  refine Steps.bind (Steps.lift (BSteps.calm (eqEval_quiet _ _))) fun u20 tr20 onInstance le20 q20 => ?_
  refine Steps.bind (Steps.lift (BSteps.calm (KeccakGkr.slotRow_quiet _ _ _ _ _))) fun u21 tr21 a le21 q21 => ?_
  refine Steps.bind (Steps.lift (BSteps.calm (KeccakGkr.slotRow_quiet _ _ _ _ _))) fun u22 tr22 b le22 q22 => ?_
  refine Steps.bind (Steps.lift (BSteps.calm (KeccakGkr.weightsOf_quiet _ _ _))) fun u23 tr23 w le23 q23 => ?_
  refine Steps.bind (Steps.lift (BSteps.calm (KeccakGkr.Weights.row_quiet _ _))) fun u24 tr24 ws le24 q24 => ?_
  refine Steps.bind (Steps.calm (by repeat calm_step)) fun u25 tr25 weights le25 q25 => ?_
  have q := ((((q16.trans q17).trans (q18.trans q19)).trans ((q20.trans q21).trans (q22.trans q23))).trans
    (q24.trans q25))
  refine Steps.bind (Steps.lift (BSteps.markQ (dot_quiet _ _) o (dot_scaled_right F fun x mx =>
    ⟨fun hn => absurd hn (hcl x mx),(hsl x mx).quiet F q⟩))) fun u26 tr26 lhs le26 ⟨q26,hlhs⟩ => ?_
  have q1526 := (q15.trans q).trans q26
  refine Steps.bind (Steps.lift (assert_fenced (.inr (.inl (hta.quiet q1526))) hlhs (htg.quiet F q1526)))
    fun u27 tr27 _ le27 _ => Steps.pure ⟨Marks.fenced_grow hpt (q1526.size.trans le27),
      Marks.fenced_grow (Marks.quiet F hsl (q.trans q26)) le27⟩

end

/-- The ring switch performs no join and keeps a transcript without a held challenge. -/
theorem ringSwitchU_calm (point sl : List Val) (height : OneHot) : Calm (Universal.ringSwitch point sl height) := by
  unfold Universal.ringSwitch Transcript.samples
  repeat calm_step

end VerifierCircuit.Proof.Pins.Front
