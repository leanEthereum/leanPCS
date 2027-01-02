module

public import VerifierCircuit.Proof.WalkClaims

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem squares (is : List Nat) (v : E) :
    is.foldl (fun a _ => a*a) v = v ^ (2 ^ is.length) := by
  induction is generalizing v with
  | nil => simp
  | cons _ is ih => rw [List.foldl_cons,ih,← pow_two,List.length_cons,pow_succ' 2,pow_mul]

theorem frobenius8_reads (w : Word → UInt64) (h : BaseWords w) (v : Val) (p : Nat) :
    Reads w (frobenius8 v p) (fun a => eval w a = LeanVM.Protocol.Verifier.frobenius8 (eval w v) p) := by
  apply (Reads.fold w (fun a (_ : Nat) => a.mul a) (eval w) (fun a _ => a*a)
    (fun a _ => mul_reads w h.oneExt h.zeroExt a a) (List.range (8*p)) v).imp
  intro a ha
  simpa [squares,LeanVM.Protocol.Verifier.frobenius8,LeanVM.Protocol.Verifier.ringMapWidth] using ha

private def psiStep (p : Val × Val) (b : Val) : Build (Val × Val) := do
  let psi ← p.1.add (← b.mul p.2)
  let power ← p.2.mul p.2
  return (psi,power)

theorem ringPsi_reads (w : Word → UInt64) (h : BaseWords w) (v : Val) (g : List Val) :
    Reads w (ringPsi v g) (fun a => eval w a = LeanVM.Protocol.Verifier.ringPsi (eval w v) (g.map (eval w))) := by
  let read := fun p : Val × Val => (eval w p.1,eval w p.2)
  let step := fun (p : E × E) (b : Val) => (p.1 + eval w b * p.2, p.2 * p.2)
  have each (p : Val × Val) (b : Val) : Reads w (psiStep p b) (fun out => read out = step (read p) b) := by
    apply Reads.calc (v := eval w) (fun a => (eval w p.1+a,eval w p.2*eval w p.2)) (mul_reads w h.oneExt h.zeroExt b
        p.2)
    intro a
    apply Reads.calc (v := eval w) (fun x => (x,eval w p.2*eval w p.2)) (Emits.reads (add_emits w h.oneExt p.1 a))
    intro x
    exact (mul_reads w h.oneExt h.zeroExt p.2 p.2).bind
      (fun y => Reads.pure w _ (P := (· = (x,y))) rfl) (by rintro y _ hy rfl; exact Prod.ext rfl hy)
  have loop := forIn_fold (m := Build) psiStep g (.constant 0,v)
  simp only [psiStep,bind_assoc,pure_bind] at loop
  simp only [ringPsi,loop]
  apply (Reads.fold w psiStep read step each g (.constant 0,v)).bind (fun p => Reads.pure w _ (P := (· = p.1)) rfl)
  rintro p _ hp rfl
  simpa only [read,step,eval_constant,LeanVM.Protocol.Verifier.ringPsi,List.foldl_map] using congrArg Prod.fst hp

private def coefStep (p : List Val × List Val) (fp : Val) : Build (List Val × List Val) := do
  let cs := p.1 ++ (← p.2.mapM fp.mul)
  let powers ← p.2.mapM (frobenius8 · 1)
  return (cs,powers)

theorem ringCoefficients_reads (w : Word → UInt64) (h : BaseWords w) (f g : List Val) :
    Reads w (ringCoefficients f g)
    (fun cs => cs.map (eval w) = LeanVM.Protocol.Verifier.ringCoefficients (f.map (eval w)) (g.map (eval w))) := by
  let read := fun p : List Val × List Val => (p.1.map (eval w),p.2.map (eval w))
  let step := fun (p : List E ×
      List E) (fp : Val) => (p.1 ++ p.2.map (eval w fp * ·),p.2.map (LeanVM.Protocol.Verifier.frobenius8 · 1))
  have each (p : List Val × List Val) (fp : Val) : Reads w (coefStep p fp) (fun out =>
      read out = step (read p) fp) := by
    have left := Reads.mapList (fun x => eval w fp * eval w x) (eval w) (mul_reads w h.oneExt h.zeroExt fp) p.2
    have right := Reads.mapList (fun x => LeanVM.Protocol.Verifier.frobenius8 (eval w x) 1) (eval w) (fun x =>
        frobenius8_reads w h x 1) p.2
    apply left.bind (Q := fun cs out => read out = (p.1.map (eval w) ++ cs.map (eval w),
        p.2.map (fun x => LeanVM.Protocol.Verifier.frobenius8 (eval w x) 1)))
    · intro cs
      apply right.bind (fun ys => Reads.pure w _ (P := (· = (p.1++cs,ys))) rfl)
      rintro ys _ hy rfl
      simp only [read,List.map_append,hy]
    · intro cs out hc ho; simpa only [step,read,List.map_map,Function.comp_def,hc] using ho
  have loop := forIn_fold (m := Build) coefStep f ([],g)
  simp only [coefStep,bind_assoc,pure_bind] at loop
  simp only [ringCoefficients,loop]
  apply (Reads.fold w coefStep read step each f ([],g)).bind (fun p => Reads.pure w _ (P := (· = p.1)) rfl)
  rintro p _ hp rfl
  simpa only [read,step,LeanVM.Protocol.Verifier.ringCoefficients,List.foldl_map,List.map_nil] using congrArg Prod.fst
      hp

private def targetStep (images : List Val) (s : Val × E) (q : Val × Nat) : Build (Val × E) := do
  let z := (List.range 8).foldl (fun v _ => v*v) s.2
  let y ← polyEval images (.constant z)
  return (← s.1.add (← q.1.mul (← frobenius8 y q.2)),z)

theorem ringTarget_reads (w : Word → UInt64) (h : BaseWords w) (s f g : List Val)
    (hlen : f.length = LeanVM.Protocol.Verifier.ringMapWidth) :
    Reads w (ringTarget s f g) (fun a => eval w a =
      LeanVM.Protocol.Verifier.ringTarget (s.map (eval w)) (f.map (eval w)) (g.map (eval w))) := by
  let psi := fun x => LeanVM.Protocol.Verifier.ringPsi (eval w x) (g.map (eval w))
  let vals := List.map (eval w)
  let read := fun p : Val × E => (eval w p.1,p.2)
  let step := fun (images : List E) (p : E × E) (q : Val × Nat) =>
    let z := LeanVM.Protocol.Verifier.frobenius8 p.2 1
    (p.1 + eval w q.1 * LeanVM.Protocol.Verifier.frobenius8 (LeanVM.Protocol.Verifier.polyEval images z) q.2,z)
  have each (images : List Val) (p : Val × E) (q : Val × Nat) :
      Reads w (targetStep images p q) (fun a => read a = step (vals images) (read p) q) := by
    let z := (List.range 8).foldl (fun v _ => v*v) p.2
    have hz : z = LeanVM.Protocol.Verifier.frobenius8 p.2 1 := by
      simp [z,squares,LeanVM.Protocol.Verifier.frobenius8,LeanVM.Protocol.Verifier.ringMapWidth]
    unfold targetStep
    change Reads w (do let y ← polyEval images (.constant z); pure (← p.1.add (← q.1.mul (← frobenius8 y q.2)),z)) _
    simp only [step,read,← hz]
    apply Reads.calc (v := eval w) (fun a => (eval w p.1 + eval w q.1 * LeanVM.Protocol.Verifier.frobenius8 a q.2,z))
      (by simpa [vals] using polyEval_reads w h images (.constant z))
    intro y
    apply Reads.calc (v := eval w) (fun a => (eval w p.1 + eval w q.1*a,z)) (frobenius8_reads w h y q.2)
    intro a
    apply Reads.calc (v := eval w) (fun b => (eval w p.1+b,z)) (mul_reads w h.oneExt h.zeroExt q.1 a)
    intro b
    exact (Emits.reads (add_emits w h.oneExt p.1 b)).bind
      (fun c => Reads.pure w _ (P := (· = (c,z))) rfl) (by rintro c _ hc rfl; exact Prod.ext hc rfl)
  have zip : f.zipIdx = (List.range LeanVM.Protocol.Verifier.ringMapWidth).map (fun i => (f[i]!,i)) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    have ok : i < f.length := by simpa using hi
    simp [List.getElem?_eq_getElem ok]
  apply (Reads.mapList psi (eval w) (fun x => ringPsi_reads w h x g) s).bind
    (Q := fun images a => eval w a = (f.zipIdx.reverse.foldl (step (vals images)) (0,gen)).1)
  · intro images
    have loop := forIn_fold (m := Build) (targetStep images) f.zipIdx.reverse (.constant 0,gen)
    simp only [targetStep,bind_assoc,pure_bind] at loop
    simp only [loop]
    apply (Reads.fold w _ read _ (each images) _ (.constant 0,gen)).bind (fun p => Reads.pure w _ (P := (· = p.1)) rfl)
    rintro p _ hp rfl
    simpa only [read,eval_constant] using congrArg Prod.fst hp
  · intro images a hi ha
    simpa only [zip,← List.map_reverse,List.foldl_map,step,vals,hi,LeanVM.Protocol.Verifier.ringTarget,List.map_map,
      Function.comp_def,psi,eval_getElem!] using ha

private def bitsStep (p : Val × Array Val) (v : Val × Val) : Build (Val × Array Val) := do
  let a ← (← (Val.constant 1).add v.1).add v.2
  let prod ← p.1.mul a
  return (prod,p.2.push (← v.1.mul v.1))

private def weightStep (point : List Val) (p : Val × List Val) (c : Val) : Build (Val × List Val) := do
  let (prod,next) ← (p.2.zip point).foldlM bitsStep (c,#[])
  return (← p.1.add prod,next.toList)

private def weighted (v : E) (a b : E) := v*(1+a+b)

private theorem weight_bits (w : Word → UInt64) (h : BaseWords w) (xs ys : List Val)
    (v : Val) (acc : Array Val) :
    Reads w ((xs.zip ys).foldlM bitsStep (v,acc)) (fun (a,next) =>
      eval w a = ((xs.map (eval w)).zip (ys.map (eval w))).foldl (fun p (x,y) => weighted p x y) (eval w v) ∧
      next.toList.map (eval w) = acc.toList.map (eval w) ++
          (xs.take ys.length).map (fun x => eval w x * eval w x)) := by
  induction xs generalizing ys v acc with
  | nil => apply Reads.pure; simp
  | cons x xs ih =>
    cases ys with
    | nil => apply Reads.pure; simp
    | cons y ys =>
      simp only [List.zip_cons_cons,List.foldlM_cons,List.map_cons,List.foldl_cons,List.length_cons,List.take_succ_cons,
          bitsStep,bind_assoc,pure_bind]
      let rest := fun a => ((xs.map (eval w)).zip (ys.map (eval w))).foldl (fun p (x,y) => weighted p x y) a
      let result := fun (p : Val × Array Val) => (eval w p.1,p.2.toList.map (eval w))
      let tail := acc.toList.map (eval w)
      let more := (xs.take ys.length).map fun x => eval w x * eval w x
      suffices hr : Reads w _ (fun p => result p = (rest (weighted (eval w v) (eval w x) (eval w y)),
          tail ++ (eval w x * eval w x :: more))) by
        exact hr.imp (fun _ eq => ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩)
      unfold weighted
      apply Reads.calc (v := eval w) (fun a => (rest (eval w v*(a+eval w y)),tail ++ (eval w x*eval w x :: more)))
        (by simpa using Emits.reads (add_emits w h.oneExt (.constant 1) x))
      intro a
      apply Reads.calc (v := eval w) (fun b => (rest (eval w v*b),tail ++ (eval w x*eval w x :: more)))
        (Emits.reads (add_emits w h.oneExt a y))
      intro b
      apply Reads.calc (v := eval w) (fun c => (rest c,tail ++ (eval w x*eval w x :: more))) (mul_reads w h.oneExt
          h.zeroExt v b)
      intro c
      apply Reads.calc (v := eval w) (fun d => (rest (eval w c),tail ++ (d :: more))) (mul_reads w h.oneExt h.zeroExt x
          x)
      intro d
      apply (ih ys c (acc.push d)).imp
      rintro ⟨a,next⟩ ⟨ha,hn⟩
      exact Prod.ext ha (by simpa [tail,more] using hn)

theorem ringWeight_reads (w : Word → UInt64) (h : BaseWords w) (r point cs : List Val) :
    Reads w (ringWeight r point cs) (fun v => eval w v =
      LeanVM.Protocol.Verifier.ringWeight (r.map (eval w)) (point.map (eval w)) (cs.map (eval w))) := by
  let read := fun (p : Val × List Val) => (eval w p.1,p.2.map (eval w))
  let step := fun (p : E × List E) (c : Val) =>
    (p.1 + (p.2.zip (point.map (eval w))).foldl (fun v (x,y) => weighted v x y) (eval w c),
        (p.2.take point.length).map (fun x => x*x))
  have go (ks : List Val) (v : Val) (xs : List Val) :
      Reads w (ks.foldlM (weightStep point) (v,xs)) (fun p => read p = ks.foldl step (read (v,xs))) := by
    induction ks generalizing v xs with
    | nil => exact Reads.pure w _ rfl
    | cons c ks ih =>
      simp only [List.foldlM_cons,weightStep,bind_assoc,pure_bind,List.foldl_cons]
      apply (weight_bits w h xs point c #[]).bind (Q := fun pair p =>
        read p = ks.foldl step (eval w v + eval w pair.1,pair.2.toList.map (eval w)))
      · rintro ⟨prod,next⟩
        apply (Emits.reads (add_emits w h.oneExt v prod)).bind (fun a => ih a next.toList)
        intro a p ha hp
        simpa only [read,ha] using hp
      · rintro ⟨prod,next⟩ p ⟨ha,hn⟩ hp
        simpa only [step,read,ha,hn,Array.toList_empty,List.map_nil,List.nil_append,
          List.map_take,List.map_map,Function.comp_def] using hp
  have full (ks : List Val) (v : E) (xs : List E) (len : xs.length = point.length) :
      ks.foldl step (v,xs) = (ks.map (eval w)).foldl (fun (p : E × List E) c =>
        (p.1 + (p.2.zip (point.map (eval w))).foldl (fun v (x,y) => weighted v x y) c,p.2.map (fun x => x*x))) (v,
            xs) := by
    induction ks generalizing xs v with
    | nil => rfl
    | cons k ks ih =>
      have take : xs.take point.length = xs := by simp [← len]
      simp only [List.foldl_cons,step,List.map_cons,take]
      exact ih _ (xs.map (fun x => x*x)) (by simpa using len)
  have inner (xs : List Val) (c : Val) := forIn_fold (m := Build) bitsStep (xs.zip point) (c,#[])
  simp only [bitsStep,bind_assoc,pure_bind] at inner
  have outer := forIn_fold (m := Build) (weightStep point) cs (.constant 0,r)
  simp only [weightStep,bind_assoc,pure_bind] at outer
  unfold ringWeight
  apply Reads.guarded
  intro len
  simp only [inner,outer]
  apply (go cs (.constant 0) r).bind (fun p => Reads.pure w _ (P := (· = p.1)) rfl)
  rintro p _ hp rfl
  have eq := congrArg Prod.fst hp
  simp only [read,eval_constant] at eq
  rw [full cs 0 (r.map (eval w)) (by simpa using len)] at eq
  exact eq

end VerifierCircuit.Proof
