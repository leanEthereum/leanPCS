module

public import VerifierCircuit.Proof.KeccakWindowBounds

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (keccakOutputWords keccakInputWords)

def WordClaimsBound (p : (List Val × Val) × List Val × Val) (b : Builder) :=
  ListBound p.1.1 b ∧ ValBound p.1.2 b ∧ ListBound p.2.1 b ∧ ValBound p.2.2 b ∧
    p.1.1.length=1600 ∧ p.2.1.length=keccakInputWords

theorem keccakClaims_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (out ins : List Val)
    (ho : ListBound out s) (hi : ListBound ins s) (no : out.length=keccakOutputWords)
    (ni : ins.length=keccakInputWords) :
    Stage s t (keccakClaims out ins) WordClaimsBound := by
  unfold keccakClaims
  apply (sample_stage hs ht.1).bind
  intro r u b hb sb hu hr
  apply (Stage.liftBuild hu (powers_sized_replay hb r hr (keccakOutputWords + keccakInputWords))).bind
  intro ws v d hd bd hv ⟨hw,nw⟩
  rw [List.splitAt_eq]
  let a := ws.take keccakOutputWords
  let b' := ws.drop keccakOutputWords
  have ha : ListBound a d := fun x hx => hw x (List.mem_of_mem_take hx)
  have hb' : ListBound b' d := fun x hx => hw x (List.mem_of_mem_drop hx)
  have na : a.length=keccakOutputWords := by simp only [a,List.length_take,nw]; omega
  have nb : b'.length=keccakInputWords := by simp only [b',List.length_drop,nw]; omega
  apply (Stage.liftBuild hv (weightsOf_replay hd LeanVM.Protocol.Verifier.outputWordWindows a ha
                              LeanVM.Protocol.Verifier.keccakBits)).bind
  intro buffer z e he de hz ⟨hbuf,nbuf⟩
  let se := (sb.trans bd).trans de
  apply (Stage.liftBuild hz (dot_replay he a out (ha.lift de) (ho.lift se) (na.trans no.symm))).bind
  intro ov x f hf ef hx hov
  apply (Stage.liftBuild hx (dot_replay hf b' ins (hb'.lift (de.trans ef)) (hi.lift (se.trans ef))
      (nb.trans ni.symm))).bind
  intro iv y q hq fq hy hiv
  exact Stage.pure hq hy ⟨hbuf.lift (ef.trans fq),hov.lift fq,hb'.lift ((de.trans ef).trans fq),hiv,nbuf,nb⟩

theorem keccakWords_checked {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (out ins : List Val)
    (ho : ListBound out s) (hi : ListBound ins s) (no : out.length=keccakOutputWords)
    (ni : ins.length=keccakInputWords) :
    CheckedWalk s t (keccakClaims out ins) (fun w => LeanVM.Protocol.Verifier.keccakClaims (out.map (eval w)) (ins.map
                                                                                                                (eval
                                                                                                                    w)))
      claimValues WordClaimsBound :=
  CheckedWalk.ofStage (keccakClaims_stage hs ht out ins ho hi no ni) (fun w h => keccakClaims_stock w h out ins)

end VerifierCircuit.Proof
