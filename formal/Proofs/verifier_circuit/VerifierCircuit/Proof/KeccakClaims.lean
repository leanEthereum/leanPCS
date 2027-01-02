module

public import VerifierCircuit.Proof.KeccakWindows
public import VerifierCircuit.Proof.RingSwitchWalk
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem buildMapM_length {α β : Type} (f : α → Build β) (xs : List α) {s b : Builder}
    {ys : List β} (run : (xs.mapM f).run s = some (ys,b)) : ys.length = xs.length := mapM_run_length f xs run

theorem WalkReads.bindOfRun {α β γ δ : Type} {w : Word → UInt64} {f : Walk α} {g : α → Walk β}
    {p : VerifierProgram γ} {k : γ → VerifierProgram δ} {v : α → γ} {out : β → δ} {P : α → Prop}
    (hf : WalkReads w f p v) (valid : ∀ t s a u b, (f.run t).run s = some ((a,u),b) → P a)
    (hg : ∀ a, P a → WalkReads w (g a) (k (v a)) out) :
    WalkReads w (f >>= g) (p >>= k) out := by
  have rel := hf.bindRel_of_run (R := fun a b => out a = b) valid (fun a ha t =>
    (hg a ha t).imp (fun p hp => ⟨out p.1,hp,rfl⟩))
  exact fun t => (rel t).imp (by rintro ⟨a,u⟩ ⟨_,h,rfl⟩; exact h)

def claimValues (w : Word → UInt64) (q : (List Val × Val) × List Val × Val) :=
  ((q.1.1.map (eval w),eval w q.1.2),(q.2.1.map (eval w),eval w q.2.2))

private def wordClaims (out input ws : List E) :=
  let a := ws.take LeanVM.Protocol.Verifier.keccakOutputWords
  let b := ws.drop LeanVM.Protocol.Verifier.keccakOutputWords
  ((LeanVM.Protocol.Verifier.keccakOutputWeights a,LeanVM.Protocol.Verifier.dot a out),(b,LeanVM.Protocol.Verifier.dot
                                                                                         b input))

private theorem powers_length (base : Val) (count : Nat) :
    BuildReturns (powers base count) (·.length = count) := by
  let step := fun (p : Val × Array Val) (_ : Nat) => do
    return (← p.1.mul base, p.2.push p.1)
  have go (xs : List Nat) (v : Val) (arr : Array Val) :
      BuildReturns (xs.foldlM step (v, arr)) (·.2.size = arr.size + xs.length) := by
    induction xs generalizing v arr with
    | nil => exact BuildReturns.pure (by simp)
    | cons x xs ih =>
      simp only [List.foldlM_cons, step, bind_assoc, pure_bind]
      exact BuildReturns.skip _ fun next => ⟨fun run => by have h := (ih next (arr.push v)).run run; simp at h ⊢; omega⟩
  have loop := forIn_fold (m := Build) step (List.range' 0 count) (.constant 1, #[])
  simp only [step, bind_assoc, pure_bind] at loop
  simp only [powers, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, loop]
  exact (go _ _ _).bind fun _ h => BuildReturns.pure (by simpa using h)

theorem keccakClaims_stock (w : Word → UInt64) (h : BaseWords w) (out input : List Val) :
    WalkReads w (keccakClaims out input) (LeanVM.Protocol.Verifier.keccakClaims (out.map (eval w)) (input.map (eval w)))
    (claimValues w) := by
  let count := LeanVM.Protocol.Verifier.keccakOutputWords + LeanVM.Protocol.Verifier.keccakInputWords
  let tail := fun es => Pure.pure (f := VerifierProgram) (wordClaims (out.map (eval w)) (input.map (eval w)) es)
  apply (sample_stock w h.zero h.one).bind (k := fun r => tail (LeanVM.Protocol.Verifier.powers r count))
  intro r
  apply (WalkReads.lift (powers_reads w h r count)).bindOfRun (P := fun ws => ws.length = count) (k := tail)
  · intro t s a u b run
    cases e : (powers r count).run s with
    | none => simp [e] at run
    | some pair =>
      obtain ⟨v,q⟩ := pair
      simp [e] at run
      obtain ⟨⟨rfl,_⟩,_⟩ := run
      exact (powers_length r count).run e
  intro ws hw
  let a := ws.take LeanVM.Protocol.Verifier.keccakOutputWords
  let b := ws.drop LeanVM.Protocol.Verifier.keccakOutputWords
  have length : a.length = LeanVM.Protocol.Verifier.keccakOutputWords := by simp [a,hw,count]
  let endClaim := fun (os : List E) (ov iv : E) => ((os,ov),(b.map (eval w),iv))
  let ov := LeanVM.Protocol.Verifier.dot (a.map (eval w)) (out.map (eval w))
  let iv := LeanVM.Protocol.Verifier.dot (b.map (eval w)) (input.map (eval w))
  have same : tail (ws.map (eval w)) = pure (endClaim (LeanVM.Protocol.Verifier.keccakOutputWeights (a.map (eval w)))
                                              ov iv) := by
    simp only [tail,wordClaims,endClaim,a,b,ov,iv,List.map_take,List.map_drop]
  rw [same,List.splitAt_eq]
  apply WalkReads.letValue (fun os => pure (endClaim os ov iv)) (outputWeights_stock w h a length)
  intro os
  apply WalkReads.letValue (fun v => pure (endClaim (os.map (eval w)) v iv)) (dot_reads w h a out)
  intro v
  apply WalkReads.letValue (fun y => pure (endClaim (os.map (eval w)) (eval w v) y)) (dot_reads w h b input)
  intro y
  exact WalkReads.ret rfl

end VerifierCircuit.Proof
