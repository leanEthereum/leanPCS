module

public import VerifierCircuit.Proof.WalkForward
import LeanPcs.Protocol.Rpm.Lanes
import LeanVM.Protocol.OpenPruned

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

theorem scalar_read_bytes {bs rest : Bytes} {x : E} (cut : takeScalar bs=some (x,rest)) :
    bs=x.toBytes ++ rest := by
  have word {a b : Bytes} {k : K} (cut : takeWord a=some (k,b)) : a=k.toBytes ++ b := by
    cases e : takeBytes 8 a with
    | none => simp [takeWord,e] at cut
    | some pair =>
      obtain ⟨pre,tail⟩ := pair
      obtain ⟨len,src⟩ := LeanVM.Protocol.Compile.takeBytes_eq_some e
      simp only [takeWord,e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at cut
      obtain ⟨rfl,rfl⟩ := cut
      rw [src]
      congr 1
      have lanes := LeanVM.RpmVcv.lanesBytes_ofFn_leLane pre 1 len
      simpa [List.ofFn_succ,LeanVM.RpmVcv.lanesBytes,K.toBytes] using lanes.symm
  simp only [takeScalar,bind,Option.bind_eq_some_iff] at cut
  obtain ⟨⟨a,as⟩,ha,⟨b,bs'⟩,hb,⟨c,cs⟩,hc,last⟩ := cut
  change some (_,_) = some (_,_) at last
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
  change takeWord as=some (b,bs') at hb
  change takeWord bs'=some (c,cs) at hc
  rw [word ha,word hb,word hc]
  simp [E.toBytes,E.limb,List.append_assoc]

theorem ScalarPrefix.bytes {xs : List E} {bs rest : Bytes} (cut : ScalarPrefix xs bs rest) :
    bs=xs.flatMap E.toBytes ++ rest := by
  induction cut with
  | nil => rfl
  | cons h _ ih => rw [scalar_read_bytes h,ih]; simp

private theorem base_of_agrees {s : Builder} (hs : Allocated s) {w : Word → UInt64} (hw : Agrees w s) :
    BaseWords w := ⟨(hw 1 hs.base).trans hs.one,(hw 0 (by have := hs.base; omega)).trans hs.zero⟩

/-- Match the suffix and the sponge using the existing stock interpretation of the emitted front. -/
theorem Forward.ofReads {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {B : α → Builder → Prop} (value : (Word → UInt64) → α → β)
    (reads : ∀ w, BaseWords w → WalkReads w f p (value w))
    (produce : ∀ {q q' y}, Synchronized s t q → stockRun p q=some (y,q') →
      ∃ a u b, (f.run t).run s=some ((a,u),b) ∧ Allocated b ∧ Honest b ∧ Ready u b ∧
        u.cursor.exhausted=false ∧ B a b ∧ ForwardPrefix s t b u) :
    Forward s t f p B (fun w a y => value w a=y) := by
  constructor
  intro q q' y sync actual
  obtain ⟨a,u,b,re,hb,hon,ready,live,ha,pref⟩ := produce sync actual
  have eq (w : Word →
      UInt64) (hw : Agrees w b) : value w a=y ∧ u.cursor.proof=q'.proof ∧ readSponge w u.sponge=q'.sponge := by
    obtain ⟨_,fs,sc,cells,go⟩ := (reads w (base_of_agrees hb hw) t).read re (hon w hw).1
    obtain ⟨xs,hxs,bs⟩ := pref.bytes
    have same := List.append_cancel_left (cells.symm.trans hxs)
    subst xs
    have input : stockState w t (frontBytes w fs ++ u.cursor.proof) q.roots q.read = q := by
      rw [← bs w hw,← sync.proof]
      have state := sync.sponge w (pref.agrees w hw)
      cases q
      simp only [stockState,← state]
    have ok := go u.cursor.proof q.roots q.read
    rw [input,actual] at ok
    cases ok
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨a,u,b,re,pref,⟨hb,ready,hon,(eq (hints b) (fun _ _ => rfl)).2.1.symm,live,
    fun w hw => (eq w hw).2.2.symm⟩,ha,fun w hw => (eq w hw).1⟩

theorem nextScalars_forward (s : Builder) (t : Transcript) (n : Nat) :
    Forward s t (Transcript.nextScalars n) (VerifierProgram.readScalars n) ListBound
    (fun w a y => a.map (eval w)=y) := by
  apply Forward.ofReads (fun w => List.map (eval w)) (fun w h => nextScalars_stock w h n)
  intro q q' xs sync actual
  obtain ⟨len,pre⟩ := stock_scalar_prefix actual
  rw [sync.proof] at pre
  obtain ⟨⟨vs,u⟩,b,re,hb,e,ready,bound,cu,vsEq⟩ := scalar_prefix_replay sync.allocated sync.ready pre
  rw [len] at re
  have hon := e.honest sync.honest
  let cells := u.front.toList.drop t.front.size
  refine ⟨vs,u,b,re,hb,hon,ready,by simpa [cu] using sync.live,bound,e.size,fun _ h => e.agrees h,cells,?_,?_⟩
  · obtain ⟨_,fs,_,front,_⟩ := (nextScalars_stock (hints b) (base_of_agrees hb (fun _ _ => rfl)) n t).read re (hon _
      (fun _ _ => rfl)).1
    simp [cells,front]
  intro w hw
  obtain ⟨_,fs,sc,hfs,go⟩ := (nextScalars_stock w (base_of_agrees hb hw) n t).read re (hon w hw).1
  have eq : cells=fs := by simp [cells,hfs]
  obtain ⟨_,canonical⟩ := stock_scalar_prefix (go [] [] {})
  change ScalarPrefix (vs.map (eval w)) (frontBytes w fs ++ []) [] at canonical
  have emitted := canonical.bytes
  simp only [List.append_nil,vsEq w hw] at emitted
  simpa only [eq,cu,emitted] using pre.bytes

theorem sample_forward (s : Builder) (t : Transcript) :
    Forward s t Transcript.sample VerifierProgram.sampleChallenge ValBound (fun w a y => eval w a=y) := by
  apply Forward.ofReads eval (fun w h => sample_stock w h.zero h.one)
  intro q q' y sync _
  obtain ⟨⟨v,u⟩,b,re,hb,e,ready,bound⟩ := sample_stage sync.allocated sync.ready.1
  have geo : u.cursor=t.cursor ∧ u.front=t.front := by
    simp only [Transcript.sample,StateT.run_bind,StateT.run_pure,StateT.run_get,StateT.run_set,StateT.run_monadLift,
        pure_bind,bind_assoc] at re
    change ((t.sponge.sample.run s).bind _) = _ at re
    obtain ⟨⟨⟨_,_⟩,_⟩,_,same⟩ := Option.bind_eq_some_iff.mp re
    cases same
    exact ⟨rfl,rfl⟩
  refine ⟨v,u,b,re,hb,e.honest sync.honest,ready,geo.1 ▸ sync.live,bound,e.size,fun _ h => e.agrees h,[],
      by simp [geo.2],?_⟩
  intro _ _
  simp [frontBytes,geo.1]

theorem nextScalar_forward (s : Builder) (t : Transcript) :
    Forward s t Transcript.nextScalar VerifierProgram.readScalar ValBound (fun w a y => eval w a=y) := by
  constructor
  intro q q' y sync actual
  have singleton : stockRun (VerifierProgram.readScalars 1) q=some ([y],q') := by
    rw [VerifierProgram.readScalars,stockRun_bind,actual]
    rfl
  obtain ⟨vs,u,b,re,pre,output,bounds,values⟩ := (nextScalars_forward s t 1).replay sync singleton
  have eq : Transcript.nextScalars 1 = (do let a ← Transcript.nextScalar; pure [a]) := by
    simp [Transcript.nextScalars,List.range_succ_eq_map]
  rw [eq] at re
  change (((Transcript.nextScalar.run t).run s).bind _) = _ at re
  obtain ⟨⟨⟨v,tr⟩,d⟩,step,last⟩ := Option.bind_eq_some_iff.mp re
  change some (([v],tr),d)=_ at last
  cases last
  exact ⟨v,u,b,step,pre,output,bounds v (by simp),fun w hw => List.cons.inj (values w hw) |>.1⟩

theorem samples_forward (s : Builder) (t : Transcript) (n : Nat) :
    Forward s t (Transcript.samples n) (VerifierProgram.sampleChallenges n) ListBound
    (fun w a y => a.map (eval w)=y) := by
  induction n generalizing s t with
  | zero => exact Forward.pure [] [] (by simp [ListBound]) (fun _ _ => rfl)
  | succ n ih =>
    simp only [Transcript.samples,List.range_succ_eq_map,List.mapM_cons,List.mapM_map,VerifierProgram.sampleChallenges]
    apply (sample_forward s t).bind
    intro a u b x _ ha eq
    apply (ih b u).bind
    intro vs z d ys pref hvs vals
    apply Forward.pure (a::vs) (x::ys)
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact fun ext h i hi => (ha ext h i hi).trans_le pref.size
      · exact hvs v hv
    · intro w hw; simp [eq w (pref.agrees w hw),vals w hw]

end VerifierCircuit.Proof
