module

public import VerifierCircuit.Proof.KeccakWeights
import Mathlib.Tactic.Ring

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def layerCombine (r a b c : Val) : Build Val := do a.add (← r.mul (← b.add (← r.mul c)))

theorem layerCombine_reads (w : Word → UInt64) (h : BaseWords w) (r a b c : Val) :
    Reads w (layerCombine r a b c) (fun v => eval w v = eval w a + eval w r * (eval w b + eval w r * eval w c)) := by
  let rr := eval w r
  let aa := eval w a
  let bb := eval w b
  apply Reads.calc (v := eval w) (fun v => aa+rr*(bb+v)) (mul_reads w h.oneExt h.zeroExt r c)
  intro z
  apply Reads.calc (v := eval w) (fun v => aa+rr*v) (Emits.reads (add_emits w h.oneExt b z))
  intro u
  apply Reads.calc (v := eval w) (fun v => aa+v) (mul_reads w h.oneExt h.zeroExt r u)
  exact fun v => Emits.reads (add_emits w h.oneExt a v)

def combinedLanes (laneEq : List E) (beta : E) : List E :=
  (List.range 25).map fun l => laneEq.getD l 0 + beta * (laneEq.getD (LeanVM.Protocol.Verifier.keccakAlong (64*l) 4 /
                                                                       64) 0 +
    beta * laneEq.getD (LeanVM.Protocol.Verifier.keccakAlong (64*l) 3 / 64) 0)

def nextLanes (laneEq : List Val) (beta : Val) : Build (List Val) :=
  (List.range 25).mapM fun l => layerCombine beta laneEq[l]!
    laneEq[LeanVM.Protocol.Verifier.keccakAlong (64*l) 4 / 64]! laneEq[LeanVM.Protocol.Verifier.keccakAlong (64*l) 3 /
                                                                        64]!

theorem nextLanes_reads (w : Word → UInt64) (h : BaseWords w) (laneEq : List Val) (beta : Val) :
    Reads w (nextLanes laneEq beta) (fun v => v.map (eval w) = combinedLanes (laneEq.map (eval w)) (eval w beta)) := by
  apply Reads.mapList
  intro l
  simpa only [eval_getElem!] using layerCombine_reads w h beta laneEq[l]!
    laneEq[LeanVM.Protocol.Verifier.keccakAlong (64*l) 4 / 64]! laneEq[LeanVM.Protocol.Verifier.keccakAlong (64*l) 3 /
                                                                        64]!

def stockLayerWeights (eq : List E) (beta : E) : List E :=
  (List.range LeanVM.Protocol.Verifier.keccakBits).map fun j => eq.getD j 0 +
    beta * (eq.getD (LeanVM.Protocol.Verifier.keccakAlong j 4) 0 + beta * eq.getD (LeanVM.Protocol.Verifier.keccakAlong
                                                                                    j 3) 0)

theorem combined_separable (a b : List E) (beta : E) (ha : a.length=6) (hb : b.length=5) :
    separableWeights (combinedLanes (LeanVM.Protocol.Verifier.eqKernel b) beta) (LeanVM.Protocol.Verifier.eqKernel a) =
      stockLayerWeights (LeanVM.Protocol.Verifier.eqKernel (a++b)) beta := by
  unfold separableWeights stockLayerWeights
  apply List.map_congr_left
  intro j hj
  have lj : j/64 < 25 := by have := List.mem_range.mp hj; omega
  have small : j%64 < 64 := Nat.mod_lt _ (by decide)
  have kernel (l : Nat) (hl : l<25) := kernel_split (l := l) (z := j%64) ha (by rw [hb]; omega) small
  let lane := j/64
  let row := fun k => ((lane%5+k)%5+5*(lane/5))
  have bounds (k : Nat) : row k < 25 := by dsimp [row,lane]; omega
  have along (k : Nat) : LeanVM.Protocol.Verifier.keccakAlong j k = 64*row k+j%64 := rfl
  have coord (k : Nat) : LeanVM.Protocol.Verifier.keccakAlong (64*lane) k /64 = row k := by
    simp [LeanVM.Protocol.Verifier.keccakAlong,row]
  rw [combinedLanes,range_getD _ _ _ _ lj,along 4,along 3,kernel _ (bounds 4),kernel _ (bounds 3)]
  have split := kernel lane lj
  rw [show 64*lane+j%64=j by dsimp [lane]; omega] at split
  rw [split]
  change ((_ + beta * (_ + beta * _)) * _) = _
  rw [coord 4,coord 3]
  ring

def claimValue (w : Word → UInt64) (c : Claim) : LeanVM.Protocol.Verifier.KeccakClaim :=
  ⟨eval w c.value,c.mu.map (eval w),c.point.map (eval w),weightExpansion w c.weights⟩

def layerOutput (mu pt t localPt laneEq zEq : List Val) (beta : Val) : Build Claim := do
  let lanes ← nextLanes laneEq beta
  return ⟨← layerCombine beta t[0]! t[1]! t[2]!,mu,pt,.transposed lanes (localPt.take 6) zEq⟩

theorem layerOutput_stock (w : Word → UInt64) (h : BaseWords w) (mu pt t localPt laneEq zEq : List Val) (beta : Val)
    (n : localPt.length=11) (hl : laneEq.map (eval w) = LeanVM.Protocol.Verifier.eqKernel ((localPt.drop 6).map (eval
                                                                                                                  w)))
    (hz : zEq.map (eval w) = LeanVM.Protocol.Verifier.eqKernel ((localPt.take 6).map (eval w))) :
    Reads w (layerOutput mu pt t localPt laneEq zEq beta) (fun c =>
      weightShape w c.weights ∧ claimValue w c =
      ⟨(t.map (eval w)).getD 0 0 + eval w beta * ((t.map (eval w)).getD 1 0 + eval w beta * (t.map (eval w)).getD 2 0),
        mu.map (eval w),pt.map (eval w),LeanVM.Protocol.Verifier.keccakLinearTranspose
          (stockLayerWeights (LeanVM.Protocol.Verifier.eqKernel (localPt.map (eval w))) (eval w beta))⟩) := by
  apply (nextLanes_reads w h laneEq beta).bind (Q := fun lanes c => ∃ v,
      c = ⟨v,mu,pt,.transposed lanes (localPt.take 6) zEq⟩ ∧
    eval w v = eval w t[0]! + eval w beta * (eval w t[1]! + eval w beta * eval w t[2]!))
  · intro lanes
    apply (layerCombine_reads w h beta t[0]! t[1]! t[2]!).bind
      (fun v => Reads.pure w _ (P := (· = (⟨v,mu,pt,.transposed lanes (localPt.take 6) zEq⟩ : Claim))) rfl)
    rintro v _ hv rfl; exact ⟨v,rfl,hv⟩
  · rintro lanes _ hc ⟨v,rfl,hv⟩
    refine ⟨⟨by simp [n],hz⟩,?_⟩
    simp only [claimValue,weightExpansion,hv,eval_getElem!,hc,hl,hz]
    rw [combined_separable _ _ _ (by simp [n]) (by simp [n])]
    simp

end VerifierCircuit.Proof
