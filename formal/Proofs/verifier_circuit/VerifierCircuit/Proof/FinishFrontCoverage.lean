module

public import VerifierCircuit.Proof.FinishQueue
import Batteries.Control.Lemmas
import Mathlib.Tactic.IntervalCases

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

attribute [local instance] growthInvariant

theorem backed_lift {s b : Builder} {p : Sponge} {i : Word} (g : RecordingGrowth s b) :
    Backed s p i → Backed b p i := Or.imp_left g.covered

theorem next_cells {s b : Builder} {t u : Transcript} {v : Val}
    (run : (Transcript.next.run t).run s = some ((v,u),b)) :
    ∃ d, v = Val.fromLimbs d ∧ u.sponge = t.sponge ∧ u.front.toList = t.front.toList ++ d.toList := by
  cases run
  exact ⟨_,rfl,rfl,by simp [List.append_assoc]⟩

def readFour : Walk
    Digest := do return #v[← Transcript.word,← Transcript.word,← Transcript.word,← Transcript.word]

theorem four_cells {s b : Builder} {t u : Transcript} {d : Digest}
    (run : (readFour.run t).run s = some ((d,u),b)) :
    u.sponge = t.sponge ∧ u.front.toList = t.front.toList ++ d.toList := by
  cases run
  exact ⟨rfl,by simp [List.append_assoc]⟩

theorem four_growth {s b : Builder} {t u : Transcript} {d : Digest}
    (run : (readFour.run t).run s = some ((d,u),b)) : RecordingGrowth s b := by
  have eff : PortsKept readFour := by unfold readFour; repeat first | exact word_ports | port_step
  exact (eff t).eq run

theorem observe_words {s b : Builder} {t u : Transcript} {d : Ext} (ht : QueueReady t.sponge)
    (run : ((Transcript.observe (.fromLimbs d)).run t).run s = some (((),u),b)) :
    QueueReady u.sponge ∧ u.front = t.front ∧ ∀ i, Backed s t.sponge i ∨ i ∈ d.toList → Backed b u.sponge i := by
  simp only [Transcript.observe,StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,StateT.run_monadLift,
      pure_bind,bind_assoc] at run
  obtain ⟨⟨p,c⟩,absorb,h⟩ := Option.bind_eq_some_iff.mp run
  cases h
  exact ⟨(absorb_backs ht absorb).1,rfl,(absorb_backs ht absorb).2⟩

theorem seqWalk {α β : Type} {f : Walk α} {g : α → Walk β} {s b : Builder} {t u : Transcript} {v : β}
    (run : ((f >>= g).run t).run s = some ((v,u),b)) :
    ∃ a p c, (f.run t).run s = some ((a,p),c) ∧ ((g a).run p).run c = some ((v,u),b) := by
  change ((f.run t).run s).bind _ = _ at run
  obtain ⟨⟨⟨a,p⟩,c⟩,h,k⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨a,p,c,h,k⟩

private theorem scalar_backed {s b : Builder} {t u : Transcript} {v : Val} (ht : FrontBacked s t)
    (run : (Transcript.nextScalar.run t).run s = some ((v,u),b)) : FrontBacked b u := by
  obtain ⟨x,p,c,read,rest⟩ := seqWalk (f := Transcript.next) run
  obtain ⟨d,rfl,sp,fr⟩ := next_cells read
  obtain ⟨⟨⟩,p',c',observe,done⟩ := seqWalk (f := Transcript.observe _) rest
  cases done
  obtain ⟨queue,front,keep⟩ := observe_words (sp ▸ ht.queue) observe
  refine ⟨queue,?_⟩; intro i hi
  have mem : i ∈ t.front.toList ++ d.toList := fr ▸ Array.mem_toList_iff.mpr (front ▸ hi)
  apply keep; apply Or.imp_left _ (List.mem_append.mp mem)
  exact fun h => sp ▸ backed_lift ((next_ports t).eq read) (ht.words i (Array.mem_toList_iff.mp h))

theorem digest_parts (d : Digest) (i : Word) (h : i ∈ d.toList) :
    i ∈ (#v[d[0],d[1],0] : Ext).toList ∨ i ∈ (#v[d[2],d[3],0] : Ext).toList := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp h
  have bound : k < 4 := by simpa using hk
  interval_cases k <;> simp

private theorem digest_backed {s b : Builder} {t u : Transcript} {d : Digest} (ht : FrontBacked s t)
    (run : (Transcript.nextDigest.run t).run s = some ((d,u),b)) : FrontBacked b u := by
  let lo (r : Digest) : Ext := #v[r[0],r[1],0]
  let hi (r : Digest) : Ext := #v[r[2],r[3],0]
  have form : Transcript.nextDigest = (do
      let r ← readFour
      Transcript.observe (.fromLimbs (lo r))
      Transcript.observe (.fromLimbs (hi r))
      pure r) := by simp only [readFour,Transcript.nextDigest,bind_assoc,pure_bind,lo,hi]
  rw [form] at run
  obtain ⟨r,p,c,read,rest⟩ := seqWalk (f := readFour) run
  obtain ⟨⟨⟩,x,a,obs,rest⟩ := seqWalk (f := Transcript.observe _) rest
  obtain ⟨⟨⟩,y,e,obs',last⟩ := seqWalk (f := Transcript.observe _) rest
  cases last
  obtain ⟨sp,fr⟩ := four_cells read
  obtain ⟨queue,front,keep⟩ := observe_words (sp ▸ ht.queue) obs
  obtain ⟨queue',front',keep'⟩ := observe_words queue obs'
  refine ⟨queue',?_⟩; intro i member
  have mem : i ∈ t.front.toList ++ d.toList :=
    fr ▸ Array.mem_toList_iff.mpr ((front'.trans front) ▸ member)
  rcases List.mem_append.mp mem with old | new
  · exact keep' i (.inl (keep i (.inl (sp ▸ backed_lift (four_growth read)
      (ht.words i (Array.mem_toList_iff.mp old))))))
  · exact (digest_parts d i new).elim (fun h => keep' i (.inl (keep i (.inr h)))) (fun h => keep' i (.inr h))

theorem sample_backed {s b : Builder} {t u : Transcript} {v : Val} (ht : FrontBacked s t)
    (run : (Transcript.sample.run t).run s = some ((v,u),b)) : FrontBacked b u ∧ u.sponge.pending = [] := by
  simp only [Transcript.sample,StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,StateT.run_monadLift,
      pure_bind,bind_assoc] at run
  obtain ⟨⟨⟨c,p⟩,a⟩,sample,h⟩ := Option.bind_eq_some_iff.mp run
  cases h
  obtain ⟨empty,covered⟩ := sample_flushes ht.queue sample
  exact ⟨⟨⟨by simp [empty],fun _ => empty⟩,fun i hi => Or.inl (covered i (ht.words i hi))⟩,empty⟩

theorem grind_backed {s b : Builder} {t u : Transcript} {n : Nat} (ht : FrontBacked s t)
    (run : ((Transcript.grindCheck n).run t).run s = some (((),u),b)) :
    FrontBacked b u ∧ (n ≠ 0 → u.sponge.pending = []) := by
  by_cases zero : n = 0
  · simpa [Transcript.grindCheck,zero] using (show _ from (by
      simp [Transcript.grindCheck,zero] at run; obtain ⟨rfl,rfl⟩ := run
      exact ht : FrontBacked b u))
  simp only [Transcript.grindCheck,zero,ite_false] at run
  obtain ⟨x,p,c,read,rest⟩ := seqWalk (f := Transcript.next) run
  obtain ⟨d,rfl,sp,fr⟩ := next_cells read
  simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_monadLift,pure_bind,bind_assoc] at rest
  obtain ⟨⟨⟨j,q⟩,a⟩,nonce,done⟩ := Option.bind_eq_some_iff.mp rest
  change ((((fun _ : List Val => ()) <$> (liftM (bits j n) : Walk _)).run {p with sponge := q}).run a) = _ at done
  simp only [StateT.run_map,StateT.run_monadLift,StateT.run_bind,StateT.run_pure] at done
  cases bs : (bits j n).run a with
  | none => simp [bs] at done
  | some pair =>
    obtain ⟨xs,e⟩ := pair
    simp [bs] at done
    obtain ⟨rfl,rfl⟩ := done
    obtain ⟨empty,cover⟩ := nonce_flushes (sp ▸ ht.queue) nonce
    refine ⟨⟨⟨by simp [empty],fun _ => empty⟩,?_⟩,fun _ => empty⟩
    intro i member
    have pos : i ∈ t.front.toList ++ d.toList := fr ▸ Array.mem_toList_iff.mpr member
    exact .inl (((bits_ports j n).eq bs).covered (cover i ((List.mem_append.mp pos).imp_left
      (fun h => sp ▸ backed_lift ((next_ports t).eq read) (ht.words i (Array.mem_toList_iff.mp h))))))

/-- A successful walk takes a state satisfying the input predicate to one satisfying the output predicate. -/
structure WalkPost {α : Type} (P Q : Builder → Transcript → Prop) (f : Walk α) : Prop where
  run {s b t u a} : P s t → (f.run t).run s = some ((a,u),b) → Q b u

theorem WalkPost.bind {α β : Type} {P Q R : Builder → Transcript → Prop} {f : Walk α} {g : α → Walk β}
    (first : WalkPost P Q f) (next : ∀ a, WalkPost Q R (g a)) : WalkPost P R (f >>= g) := by
  constructor; intro s b t u v h done
  obtain ⟨a,x,c,read,tail⟩ := seqWalk done
  exact (next a).run (first.run h read) tail

@[instance_reducible] def preserving (P : Builder → Transcript → Prop) : PortActions Walk where
  keeps := WalkPost P P
  pure _ := by constructor; rintro _ _ _ _ _ h ⟨⟩; exact h
  bind := WalkPost.bind

theorem WalkPost.liftBuild {α : Type} {P Q : Builder → Transcript → Prop} {f : Build α}
    (step : ∀ {s b t a}, P s t → f.run s = some (a,b) → Q b t) : WalkPost P Q (liftM f) := by
  constructor; intro s b t u x h run
  change (f.run s).bind _ = _ at run
  obtain ⟨⟨a,c⟩,read,last⟩ := Option.bind_eq_some_iff.mp run
  cases last
  exact step h read

theorem post_guard (P : Builder → Transcript → Prop) (v : Prop) [Decidable v] :
    WalkPost P P (guard (f := Walk) v) := by
  by_cases hv : v
  · simp only [hv,guard_true]; constructor; rintro _ _ _ _ _ h ⟨⟩; exact h
  · constructor; intro _ _ _ _ _ _ h; simp [hv,Option.failure_eq_none] at h

instance backedRules : TranscriptRules growthInvariant (preserving FrontBacked) where
  liftBuild h := WalkPost.liftBuild (fun ht run => ⟨ht.queue,fun i hi => backed_lift (h.eq run) (ht.words i hi)⟩)
  scalar := ⟨fun ht run => scalar_backed ht run⟩
  digest := ⟨fun ht run => digest_backed ht run⟩
  sample := ⟨fun ht run => (sample_backed ht run).1⟩
  grind _ := ⟨fun {s b t u x} ht run => by cases x; exact (grind_backed ht run).1⟩
  fail := by intro α; constructor; intro _ _ _ _ _ _ run; simp [Option.failure_eq_none] at run
  guardWalk := post_guard FrontBacked

end VerifierCircuit.Proof
