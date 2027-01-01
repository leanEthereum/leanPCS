module

public import VerifierCircuit.Proof.WalkReplay
public import Spec.VerifierCircuit.Multilinear

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem fixed (k : E) (s : Builder) : ValBound (.constant k) s := by intro d e; contradiction

theorem Stage.mapList_length {α : Type} {f : α → Walk Val} (xs : List α) {s : Builder} {t : Transcript}
    (hs : Allocated s) (ht : Ready t s)
    (step : ∀ x ∈ xs, ∀ b u, Allocated b → s.values.size ≤ b.values.size → Ready u b → Stage b u (f x) ValBound) :
    Stage s t (xs.mapM f) (fun ys b => ListBound ys b ∧ ys.length = xs.length) := by
  induction xs generalizing s t with
  | nil => exact Stage.pure hs ht ⟨by intro x hx; contradiction,rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply (step x (by simp) s t hs (by rfl) ht).bind
    intro a u b hb sb hu ha
    apply (ih hb hu (fun y hy c v hc bc hv => step y (by simp [hy]) c v hc (sb.size.trans bc) hv)).bind
    intro as v c hc bc hv hxs
    apply Stage.pure hc hv
    refine ⟨?_,by simp [hxs.2]⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ha.lift bc
    · exact hxs.1 z hz

theorem Stage.mapList {α : Type} {f : α → Walk Val} (xs : List α) {s : Builder} {t : Transcript}
    (hs : Allocated s) (ht : Ready t s)
    (step : ∀ x ∈ xs, ∀ b u, Allocated b → s.values.size ≤ b.values.size → Ready u b → Stage b u (f x) ValBound) :
    Stage s t (xs.mapM f) ListBound := by
  exact (mapList_length xs hs ht step).imp (fun _ _ _ _ h => ⟨h.1,h.2.1⟩)

theorem nextScalars_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (n : Nat) :
    Stage s t (Transcript.nextScalars n) ListBound :=
  Stage.mapList _ hs ht (fun _ _ _ _ hb _ hu => nextScalar_stage hb hu)

theorem samples_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (n : Nat) :
    Stage s t (Transcript.samples n) ListBound :=
  Stage.mapList _ hs ht (fun _ _ _ _ hb _ hu => sample_stage hb hu.1)

theorem val_fold_replay {f : Val → Val → Build Val}
    (step : ∀ s, Allocated s → ∀ a b, ValBound a s → ValBound b s → Replay s (f a b) ValBound)
    {s : Builder} (hs : Allocated s) (xs : List Val) (hx : ListBound xs s) (a : Val) (ha : ValBound a s) :
    Replay s (xs.foldlM f a) ValBound := by
  induction xs generalizing s a with
  | nil => exact Replay.pure hs ha
  | cons x xs ih =>
    apply (step s hs a x ha (hx x (by simp))).bind
    intro v b hb sb hv
    exact ih hb (fun y hy => (hx y (by simp [hy])).lift sb) v hv

theorem product_replay {s : Builder} (hs : Allocated s) (xs : List Val) (hx : ListBound xs s) :
    Replay s (product xs) ValBound :=
  val_fold_replay (fun _ hs => mul_replay hs) hs xs hx _ (fixed 1 s)

theorem sum_replay {s : Builder} (hs : Allocated s) (xs : List Val) (hx : ListBound xs s) :
    Replay s (sum xs) ValBound :=
  val_fold_replay (fun _ hs => add_replay hs) hs xs hx _ (fixed 0 s)

theorem polyEval_replay {s : Builder} (hs : Allocated s) (xs : List Val) (hx : ListBound xs s)
    (r : Val) (hr : ValBound r s) : Replay s (polyEval xs r) ValBound := by
  let loop := fun (a c : Val) => do (← a.mul r).add c
  suffices fold : ∀ (cs : List Val) (a : Val) (s : Builder), Allocated s → ListBound cs s →
      ValBound a s → ValBound r s → Replay s (cs.foldlM loop a) ValBound by
    exact fold xs.reverse _ s hs (by simpa [ListBound] using hx) (fixed 0 s) hr
  intro cs
  induction cs with
  | nil => intro a s hs _ ha _; exact Replay.pure hs ha
  | cons c cs ih =>
    intro a s hs hcs ha hr
    simp only [List.foldlM_cons,loop,bind_assoc]
    apply (mul_replay hs a r ha hr).bind
    intro ar b hb sb har
    apply (add_replay hb ar c har ((hcs c (by simp)).lift sb)).bind
    intro v d hd bd hv
    exact ih v d hd (fun x hx => ((hcs x (by simp [hx])).lift sb).lift bd) hv ((hr.lift sb).lift bd)

theorem sumcheckRoundPoly_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (n : Nat) (c : Val) (hc : ValBound c s) (eq : Option Val) (he : ∀ x ∈ eq, ValBound x s) :
    Stage s t (Transcript.sumcheckRoundPoly n c eq) ListBound := by
  cases eq with
  | none =>
    apply (nextScalar_stage hs ht).bind
    intro k u b hb sb hu hk
    apply (nextScalars_stage hb hu (n-2)).bind
    intro xs v d hd bd hv hxs
    apply (Stage.liftBuild hv (sum_replay hd xs hxs)).bind
    intro y q e ha de hq hy
    apply (Stage.liftBuild hq (add_replay ha c y (((hc.lift sb).lift bd).lift de) hy)).bind
    intro z r f hf ef hr hz
    apply Stage.pure hf hr
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ((hk.lift bd).lift de).lift ef
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hz
    · exact ((hxs x hx).lift de).lift ef
  | some r =>
    apply (nextScalars_stage hs ht (n-1)).bind
    intro xs u b hb sb hu hxs
    apply (Stage.liftBuild hu (sum_replay hb xs hxs)).bind
    intro y v d hd bd hv hy
    apply (Stage.liftBuild hv (mul_replay hd r y (((he r rfl).lift sb).lift bd) hy)).bind
    intro z q e he de hq hz
    apply (Stage.liftBuild hq (add_replay he c z (((hc.lift sb).lift bd).lift de) hz)).bind
    intro a t f hf ef ht ha
    apply Stage.pure hf ht
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact (((hxs x hx).lift bd).lift de).lift ef

theorem sumcheck_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (n : Nat) (c : Val) (hc : ValBound c s) (eqs : List (Option Val)) (he : ∀ o ∈ eqs, ∀ x ∈ o, ValBound x s) :
    Stage s t (sumcheck c n eqs) (fun (pt,y) b => ListBound pt b ∧ ValBound y b) := by
  let loop := fun (eq : Option Val) (cv : Val × Array Val) => do
    let xs ← Transcript.sumcheckRoundPoly n cv.1 eq
    let r ← Transcript.sample
    let v ← polyEval xs r
    pure (ForInStep.yield (v,cv.2.push r))
  suffices go : ∀ eqs (s : Builder) (t : Transcript) (cv : Val × Array Val), Allocated s → Ready t s →
      (∀ o ∈ eqs, ∀ x ∈ o, ValBound x s) → ValBound cv.1 s → ListBound cv.2.toList s →
      Stage s t (forIn eqs cv loop) (fun (v,rs) b => ValBound v b ∧ ListBound rs.toList b) by
    apply (go eqs s t (c,#[]) hs ht he hc (by intro x hx; contradiction)).bind
    rintro ⟨v,rs⟩ u b hb _ hu ⟨hv,hrs⟩
    exact Stage.pure hb hu ⟨hrs,hv⟩
  intro eqs
  induction eqs with
  | nil => intro s t cv hs ht _ hc hp; exact Stage.pure hs ht ⟨hc,hp⟩
  | cons eq eqs ih =>
    intro s t cv hs ht he hc hp
    simp only [List.forIn_cons,loop,bind_assoc,pure_bind]
    apply (sumcheckRoundPoly_stage hs ht n cv.1 hc eq (he eq (by simp))).bind
    intro xs u b hb sb hu hxs
    apply (sample_stage hb hu.1).bind
    intro r q d hd bd hq hr
    apply (Stage.liftBuild hq (polyEval_replay hd xs (hxs.lift bd) r hr)).bind
    intro v m e ha de hm hy
    refine ih e m (v,cv.2.push r) ha hm ?_ hy ?_
    · intro o ho x hx
      exact (((he o (by simp [ho]) x hx).lift sb).lift bd).lift de
    · intro x hx
      simp only [Array.toList_push,List.mem_append,List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact (((hp x hx).lift sb).lift bd).lift de
      · exact hr.lift de

end VerifierCircuit.Proof
