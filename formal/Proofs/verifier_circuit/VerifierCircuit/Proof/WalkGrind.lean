module

public import VerifierCircuit.Proof.WalkReplay
import LeanVM.Protocol.OpenPruned
public import VerifierCircuit.Proof.FinishWindow
import Batteries.Control.Lemmas
import Mathlib.Data.Option.Basic
public import VerifierCircuit.Proof.WalkAlgebra
public import VerifierCircuit.Proof.WalkTranscript

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

private theorem grind_window {s b : Builder} {i n : Nat} {xs : List Val} (hs : Allocated s) (hi : i < s.values.size)
    (he : (bits i n).run s = some (xs,b)) {w : Spec.VerifierCircuit.Word → UInt64} (base : BaseWords w)
    (hb : Holds w b) : Holds w s ∧ powOk n (w i) = true := by
  by_cases hn : n ≤ 64
  · obtain ⟨ids,t,run,_,laws⟩ := bits_spec hs i hi n hn
    rw [he] at run
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj run)
    have hbase : Base w := ⟨base.zero,base.one⟩
    obtain ⟨cp,low,_⟩ := (laws.copies w hbase hb.1).mp hb.2
    refine ⟨⟨laws.back w hbase hb.1,cp⟩,decide_eq_true ?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < n <;> simp [Nat.testBit_mod_two_pow,hj,low]
  · have sub : 64 - n = 0 := by omega
    have val : (Word.value i).run s = some (hints s i,s) := by simp [Word.value,hints,hi]
    simp [bits,val,sub,booleans,groupsOfThree,pack,hn,Option.failure_eq_none] at he

theorem grindCheck_stock {s b : Builder} {t u : Transcript} (n : Nat)
    (hs : Allocated s) (ht : Ready t s) (w : Word → UInt64) (base : BaseWords w)
    (he : ((Transcript.grindCheck n).run t).run s = some (((),u),b)) (hb : Holds w b) :
    Holds w s ∧ FrontRun w t u (VerifierProgram.grindProofOfWork n) () := by
  by_cases hn : n = 0
  · subst n
    simp [Transcript.grindCheck] at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨hb,FrontRun.pure w t ()⟩
  obtain ⟨⟨v,q⟩,c,hv,hc,sc,bv,hq,_⟩ := next_replay hs t
  have hg : q.sponge.ground = none := by rw [hq]; exact ht.2
  have hps : SpongeBound q.sponge c := by rw [hq]; exact ht.1.lift sc
  obtain ⟨⟨i,p⟩,d,hi,hd,cd,bi,_⟩ := nonce_replay hc hps bv hg
  simp only [Transcript.grindCheck,hn,ite_false,StateT.run_bind,
    StateT.run_get,StateT.run_set,StateT.run_monadLift,pure_bind,bind_assoc] at he
  simp [hv,hi,discard] at he
  change ((((fun _ : List Val => ()) <$> (liftM (bits i n) : Walk _)).run {q with sponge := p}).run d) = _ at he
  simp only [StateT.run_map,StateT.run_monadLift,StateT.run_bind,StateT.run_pure] at he
  cases hbits : (bits i n).run d with
  | none => simp [hbits] at he
  | some pair =>
    obtain ⟨xs,last⟩ := pair
    simp [hbits] at he
    obtain ⟨rfl,rfl⟩ := he
    obtain ⟨hwd,pow⟩ := grind_window hd bi hbits base hb
    obtain ⟨rawc,hnonce⟩ := (absorbNonce_reads w base.zero base.one q.sponge v hg).read hi hwd.1
    obtain ⟨raws,cells,hfront,_,hbytes⟩ := (next_prefix w t).read hv rawc
    refine ⟨⟨raws,(sc.copies w).mp ((cd.copies w).mp hwd.2)⟩,cells,[eval w v],hfront,?_⟩
    intro rest roots log
    have ground : (readSponge w t.sponge).ground = none := by simp [readSponge,ht.2]
    change (w i, readSponge w p) = absorbNonce (m := Id) keccakF1600 (readSponge w q.sponge) (eval w v) at hnonce
    rw [hq] at hnonce
    simp only [stockRun,VerifierProgram.grindProofOfWork,hn,ite_false,stockState,run,hbytes,
      LeanVM.Protocol.Compile.takeScalar_toBytes_append,ground,bind,← hnonce,pow,ite_true]
    rfl

end VerifierCircuit.Proof
