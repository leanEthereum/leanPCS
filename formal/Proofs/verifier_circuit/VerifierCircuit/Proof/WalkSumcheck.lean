module

public import VerifierCircuit.Proof.WalkTranscript
public import VerifierCircuit.Proof.WalkAlgebra

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem WalkReads.letValue {α β γ δ : Type} {w : Word → UInt64} {f : Build α} {g : α → Walk β}
    {v : α → γ} {out : β → δ} {b : γ} (k : γ → VerifierProgram δ)
    (hf : Reads w f (fun a => v a = b)) (hg : ∀ a, WalkReads w (g a) (k (v a)) out) :
    WalkReads w (liftM f >>= g) (k b) out := (WalkReads.lift hf).bind hg

theorem WalkReads.ret {α β : Type} {w : Word → UInt64} {a : α} {v : α → β} {b : β} (h : v a = b) :
    WalkReads w (Pure.pure a) (Pure.pure b) v := h ▸ WalkReads.pure w a v

private theorem repeat_stock {α β : Type} {w : Word → UInt64} {f : Walk α} {p : VerifierProgram β}
    {v : α → β} (hf : WalkReads w f p v) (ps : Nat → VerifierProgram (List β))
    (zero : ps 0 = pure []) (step : ∀ n, ps (n+1) = (do let x ← p; let xs ← ps n; pure (x :: xs))) (n : Nat) :
    WalkReads w ((List.range n).mapM (fun _ => f)) (ps n) (List.map v) := by
  induction n with
  | zero => simp only [List.range_zero,List.mapM_nil,zero]; exact WalkReads.ret rfl
  | succ n ih =>
    rw [step,List.range_succ_eq_map,List.mapM_cons,List.mapM_map]
    apply hf.bind
    intro a
    exact ih.bind (fun xs => WalkReads.ret rfl)

theorem nextScalars_stock (w : Word → UInt64) (h : BaseWords w) (n : Nat) :
    WalkReads w (Transcript.nextScalars n) (VerifierProgram.readScalars n) (List.map (eval w)) :=
  repeat_stock (nextScalar_stock w h.zero h.oneExt) _ rfl (fun _ => rfl) n

theorem samples_stock (w : Word → UInt64) (h : BaseWords w) (n : Nat) :
    WalkReads w (Transcript.samples n) (VerifierProgram.sampleChallenges n) (List.map (eval w)) :=
  repeat_stock (sample_stock w h.zero h.one) _ rfl (fun _ => rfl) n

theorem sumcheckRoundPoly_stock (w : Word → UInt64) (h : BaseWords w) (count : Nat)
    (claim : Val) (eq : Option Val) : WalkReads w (Transcript.sumcheckRoundPoly count claim eq)
      (LeanVM.Protocol.Verifier.sumcheckRoundPoly count (eval w claim) (eq.map (eval w))) (List.map (eval w)) := by
  cases eq with
  | none =>
    apply (nextScalar_stock w h.zero h.oneExt).bind
    intro c
    apply (nextScalars_stock w h (count-2)).bind
    intro tail
    apply WalkReads.letValue (fun s => pure (eval w c :: (eval w claim + s) :: tail.map (eval w))) (sum_reads w h tail)
    intro s
    apply WalkReads.letValue (fun x => pure (eval w c :: x :: tail.map (eval w))) (Emits.reads
        (add_emits w h.oneExt claim s))
    intro x
    exact WalkReads.ret rfl
  | some r =>
    apply (nextScalars_stock w h (count-1)).bind
    intro tail
    apply WalkReads.letValue (fun s => pure ((eval w claim + eval w r * s) :: tail.map (eval w))) (sum_reads w h tail)
    intro s
    apply WalkReads.letValue (fun x => pure ((eval w claim + x) :: tail.map (eval w))) (mul_reads w h.oneExt h.zeroExt r
        s)
    intro x
    apply WalkReads.letValue (fun y => pure (y :: tail.map (eval w))) (Emits.reads (add_emits w h.oneExt claim x))
    intro y
    exact WalkReads.ret rfl

private def rounds (count : Nat) : List (Option Val) → Val → Walk (List Val × Val)
  | [], c => pure ([],c)
  | eq :: eqs,c => do
      let cs ← Transcript.sumcheckRoundPoly count c eq
      let r ← Transcript.sample
      let v ← polyEval cs r
      let (pt, final) ← rounds count eqs v
      return (r :: pt,final)

private theorem rounds_loop (count : Nat) (eqs : List (Option Val)) (claim : Val) (point : Array Val) :
    (do let (c,pt) ← forIn eqs (claim,point) fun eq (v,rs) => do
          let cs ← Transcript.sumcheckRoundPoly count v eq
          let r ← Transcript.sample
          let x ← polyEval cs r
          pure (.yield (x,rs.push r))
        pure (pt.toList,c) : Walk _) =
    (do let (xs,v) ← rounds count eqs claim; pure (point.toList ++ xs,v)) := by
  induction eqs generalizing claim point with
  | nil => simp [rounds]
  | cons eq eqs ih =>
    simp only [List.forIn_cons,rounds,bind_assoc,pure_bind]
    congr 1
    funext cs
    congr 1
    funext r
    congr 1
    funext v
    rw [ih]
    simp

theorem sumcheck_stock (w : Word → UInt64) (h : BaseWords w) (claim : Val) (count : Nat) (eqs : List (Option Val)) :
    WalkReads w (sumcheck claim count eqs)
      (LeanVM.Protocol.Verifier.sumcheck (eval w claim) count (eqs.map (Option.map (eval w))))
      (fun (point,v) => (point.map (eval w),eval w v)) := by
  have same : sumcheck claim count eqs = rounds count eqs claim := by
    unfold sumcheck
    rw [rounds_loop]
    simp
  rw [same]
  clear same
  induction eqs generalizing claim with
  | nil => exact WalkReads.ret rfl
  | cons eq eqs ih =>
    apply (sumcheckRoundPoly_stock w h count claim eq).bind
    intro cs
    apply (sample_stock w h.zero h.one).bind
    intro r
    apply WalkReads.letValue (fun x => do
      let (pt,v) ← LeanVM.Protocol.Verifier.sumcheck x count (eqs.map (Option.map (eval w)))
      pure (eval w r :: pt,v)) (polyEval_reads w h cs r)
    intro v
    apply (ih v).bind
    rintro ⟨pt,y⟩
    exact WalkReads.ret rfl

theorem sumcheck_length {s b : Builder} {t u : Transcript} (c : Val) (n : Nat) (eqs : List (Option Val))
    {pt : List Val} {y : Val} (run : ((sumcheck c n eqs).run t).run s = some (((pt,y),u),b)) :
    pt.length=eqs.length := by
  have same : sumcheck c n eqs = rounds n eqs c := by unfold sumcheck; rw [rounds_loop]; simp
  rw [same] at run
  clear same
  induction eqs generalizing c s t pt y u b with
  | nil => cases run; rfl
  | cons eq eqs ih =>
    change (((Transcript.sumcheckRoundPoly n c eq).run t).run s).bind _ = _ at run
    obtain ⟨⟨⟨cs,v⟩,d⟩,_,run⟩ := Option.bind_eq_some_iff.mp run
    change ((Transcript.sample.run v).run d).bind _ = _ at run
    obtain ⟨⟨⟨r,v'⟩,d'⟩,_,run⟩ := Option.bind_eq_some_iff.mp run
    change (((liftM (polyEval cs r) : Walk Val).run v').run d').bind _ = _ at run
    obtain ⟨⟨⟨x,q'⟩,e⟩,_,run⟩ := Option.bind_eq_some_iff.mp run
    change (((rounds n eqs x).run q').run e).bind _ = _ at run
    obtain ⟨⟨⟨⟨rs,z⟩,q⟩,f⟩,sub,endRun⟩ := Option.bind_eq_some_iff.mp run
    cases endRun
    exact congrArg Nat.succ (ih x sub)

theorem sumcheck_cons (c : Val) (count : Nat) (eq : Option Val) (eqs : List (Option Val)) :
    sumcheck c count (eq::eqs) = (do
      let cs ← Transcript.sumcheckRoundPoly count c eq
      let r ← Transcript.sample
      let v ← polyEval cs r
      let (pt,y) ← sumcheck v count eqs
      pure (r::pt,y)) := by
  have unfoldRounds (x : Val) (es : List (Option Val)) : sumcheck x count es=rounds count es x := by
    unfold sumcheck; rw [rounds_loop]; simp
  simp only [unfoldRounds,rounds]

end VerifierCircuit.Proof
