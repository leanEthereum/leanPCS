module

public import VerifierCircuit.Proof.KeccakWindows
public import VerifierCircuit.Proof.RingSwitchWalk
import Batteries.Control.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile

theorem buildMapM_length {α β : Type} (f : α → Build β) (xs : List α) {s b : Builder}
    {ys : List β} (run : (xs.mapM f).run s = some (ys,b)) : ys.length = xs.length := by
  induction xs generalizing s ys b with
  | nil => cases run; rfl
  | cons x xs ih =>
    cases e : (f x).run s with
    | none => simp [List.mapM_cons,e] at run
    | some pair =>
      obtain ⟨a,b₁⟩ := pair
      cases d : (xs.mapM f).run b₁ with
      | none => simp [List.mapM_cons,e,d] at run
      | some pair =>
        obtain ⟨as,b₂⟩ := pair
        simp [List.mapM_cons,e,d] at run
        obtain ⟨rfl,_⟩ := run
        simp [ih d]

theorem eqKernel_size (pt : List Val) {s b : Builder} {vs : List Val}
    (run : (eqKernel pt).run s = some (vs,b)) : vs.length = 2 ^ pt.length := by
  let step : List Val → Val → Build (List Val) := fun low r => do
    let ps ← low.mapM fun (v : Val) => do let hi ← v.mul r; pure (← v.add hi,hi)
    pure (ps.map Prod.fst ++ ps.map Prod.snd)
  have go (xs low : List Val) (s b : Builder) (vs : List Val)
      (run : (xs.foldlM step low).run s = some (vs,b)) : vs.length = low.length * 2^xs.length := by
    induction xs generalizing low vs s b with
    | nil => cases run; simp
    | cons r xs ih =>
      simp only [List.foldlM_cons,step,bind_assoc,pure_bind] at run
      let f := fun (v : Val) => do let hi ← v.mul r; pure (← v.add hi,hi)
      change ((low.mapM f).run s).bind (fun p => (xs.foldlM step (p.1.map Prod.fst ++ p.1.map Prod.snd)).run
          p.2) = _ at run
      cases e : (low.mapM f).run s with
      | none => simp [e] at run
      | some pair =>
        obtain ⟨ps,q⟩ := pair
        have recRun : (xs.foldlM step (ps.map Prod.fst ++ ps.map Prod.snd)).run q = some (vs,b) := by
          simpa only [e,Option.bind_some] using run
        rw [ih _ _ _ _ recRun,List.length_append,List.length_map,List.length_map,buildMapM_length f low e,
          List.length_cons,pow_succ' 2,← Nat.mul_assoc,Nat.mul_two]
  simpa using go pt [.constant 1] s b vs run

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
  let a := ws.take Spec.Verifier.keccakOutputWords
  let b := (ws.drop Spec.Verifier.keccakInputBase).take Spec.Verifier.keccakInputWords
  ((Spec.Verifier.keccakOutputWeights a,Spec.Verifier.dot a out),(b,Spec.Verifier.dot b input))

theorem keccakClaims_stock (w : Word → UInt64) (h : BaseWords w) (out input : List Val) :
    WalkReads w (keccakClaims out input) (Spec.Verifier.keccakClaims (out.map (eval w)) (input.map (eval w)))
    (claimValues w) := by
  apply (samples_stock w h Spec.Verifier.keccakWordBits).bindOfRun (P := fun xs =>
      xs.length = Spec.Verifier.keccakWordBits)
  · intro t s a u b run
    simpa using walkMapM_length (fun _ => Transcript.sample) (List.range Spec.Verifier.keccakWordBits) s t run
  intro xs hx
  let tail := fun es => Pure.pure (f := VerifierProgram) (wordClaims (out.map (eval w)) (input.map (eval w)) es)
  apply (WalkReads.lift (eqKernel_reads w h xs)).bindOfRun (P := fun ws => ws.length = 2^xs.length) (k := tail)
  · intro t s a u b run
    cases e : (eqKernel xs).run s with
    | none => simp [e] at run
    | some pair =>
      obtain ⟨v,q⟩ := pair
      simp [e] at run
      obtain ⟨⟨rfl,_⟩,_⟩ := run
      exact eqKernel_size xs e
  intro ws hw
  let a := ws.take Spec.Verifier.keccakOutputWords
  let b := (ws.drop Spec.Verifier.keccakInputBase).take Spec.Verifier.keccakInputWords
  have maxWords : Spec.Verifier.keccakOutputWords ≤ 2 ^ Spec.Verifier.keccakWordBits := by decide
  have length : a.length = Spec.Verifier.keccakOutputWords := by simp [a,hw,hx,Nat.min_eq_left maxWords]
  let endClaim := fun (os : List E) (ov iv : E) => ((os,ov),(b.map (eval w),iv))
  let ov := Spec.Verifier.dot (a.map (eval w)) (out.map (eval w))
  let iv := Spec.Verifier.dot (b.map (eval w)) (input.map (eval w))
  have same : tail (ws.map (eval w)) = pure (endClaim (Spec.Verifier.keccakOutputWeights (a.map (eval w))) ov iv) := by
    simp only [tail,wordClaims,endClaim,a,b,ov,iv,List.map_take,List.map_drop]
  rw [same]
  apply WalkReads.letValue (fun os => pure (endClaim os ov iv)) (outputWeights_stock w h a length)
  intro os
  apply WalkReads.letValue (fun v => pure (endClaim (os.map (eval w)) v iv)) (dot_reads w h a out)
  intro v
  apply WalkReads.letValue (fun y => pure (endClaim (os.map (eval w)) (eval w v) y)) (dot_reads w h b input)
  intro y
  exact WalkReads.ret rfl

end VerifierCircuit.Proof
