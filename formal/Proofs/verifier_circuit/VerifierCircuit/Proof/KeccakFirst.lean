module

public import VerifierCircuit.Proof.KeccakSliceWalk
import Batteries.Control.Lemmas

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (keccakSegments keccakSegmentBits keccakDepth)

def firstCells (inst out segPt : List Val) (ov committed : Val) : Build Claim := do
  let seg ← eqKernel segPt
  let v ← committed.add (← seg[keccakSegments-1]!.mul ov)
  return ⟨v,← eqKernel (inst.take 4),inst.drop 4 ++ segPt,.dense out⟩

def FirstBound (inst out segment : List Val) (c : Claim) (b : Builder) :=
  ClaimBound c b ∧ c.point = inst.drop 4 ++ segment ∧ c.weights = .dense out

theorem firstCells_replay {s : Builder} (hs : Allocated s) (inst out segment : List Val) (ov cv : Val)
    (hi : ListBound inst s) (ho : ListBound out s) (hg : ListBound segment s) (hv : ValBound ov s)
    (hc : ValBound cv s) :
    Replay s (firstCells inst out segment ov cv) (FirstBound inst out segment) := by
  apply (eqKernel_replay hs segment hg).bind
  intro seg d hd sd hsg
  apply (mul_replay hd _ ov (listBound_index hsg _) (hv.lift sd)).bind
  intro x e he de hx
  apply (add_replay he cv x (hc.lift (sd.trans de)) hx).bind
  intro val f hf ef hval
  let sf := (sd.trans de).trans ef
  apply (eqKernel_replay hf (inst.take 4) (fun x hx => (hi x (List.mem_of_mem_take hx)).lift sf)).bind
  intro mu q hq fq hm
  let sq := sf.trans fq
  refine Replay.pure hq ⟨⟨hval.lift fq,hm,?_,ho.lift sq⟩,rfl,rfl⟩
  intro x hx
  exact (List.mem_append.mp hx).elim (fun h => (hi x (List.mem_of_mem_drop h)).lift sq) (fun h => (hg x h).lift sq)

theorem firstCells_stock (w : Word → UInt64) (h : BaseWords w) (inst out segment : List Val) (ov cv : Val) :
    Reads w (firstCells inst out segment ov cv) (fun c => claimValue w c =
      LeanVM.Protocol.Verifier.keccakFirstClaim (inst.map (eval w)) (segment.map (eval w)) (out.map (eval w),eval w ov)
          (eval w cv)) := by
  let R := fun (v : E) =>
    (⟨v,LeanVM.Protocol.Verifier.eqKernel ((inst.map (eval w)).take 4),(inst.map (eval w)).drop 4 ++ segment.map (eval
                                                                                                                   w),
                                                                                                                       out.map (eval w)⟩ : LeanVM.Protocol.Verifier.KeccakClaim)
  apply Reads.calc (out := claimValue w) (fun vs => R (eval w cv + vs.getD (keccakSegments-1) 0 *
      eval w ov)) (eqKernel_reads w h segment)
  intro seg
  simp only [← eval_getElem!]
  apply Reads.calc (out := claimValue w) (fun x => R (eval w cv+x)) (mul_reads w h.oneExt h.zeroExt
      seg[keccakSegments-1]! ov)
  intro x
  apply Reads.calc (out := claimValue w) R (Emits.reads (add_emits w h.oneExt cv x))
  intro v
  apply (eqKernel_reads w h (inst.take 4)).bind (fun mu => Reads.pure w _
      (P := (· = (⟨v,mu,inst.drop 4++segment,.dense out⟩ : Claim))) rfl)
  rintro mu _ hm rfl
  simp only [claimValue,weightExpansion,R,List.map_append,List.map_drop,hm,List.map_take]

theorem stockKeccak_grouped (n : Nat) (inst : List E) (out ins : List E × E) :
    LeanVM.Protocol.Verifier.verifyKeccak n inst out ins =
    (do let segment ← VerifierProgram.sampleChallenges keccakSegmentBits
        let cv ← VerifierProgram.readScalar
        let first := LeanVM.Protocol.Verifier.keccakFirstClaim inst segment out cv
        let c ← LeanVM.Protocol.Verifier.keccakLayers n (List.range keccakDepth) first
        stockSlot n c first inst ins.1 cv ins.2) := by
  rfl

end VerifierCircuit.Proof
