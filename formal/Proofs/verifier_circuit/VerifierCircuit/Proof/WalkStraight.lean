module

public import VerifierCircuit.Proof.WalkFoldAllocation
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.BusTableTerms

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A guarded arithmetic recorder retains the same extension guarantee on each successful run. -/
structure PartialReplay {α : Type} (s : Builder) (f : Build α) (P : α → Builder → Prop) : Prop where
  run : ∀ {a b}, f.run s = some (a,b) → Allocated b ∧ Extends s b ∧ P a b

theorem Replay.partial {α : Type} {s : Builder} {f : Build α} {P : α → Builder → Prop} (hf : Replay s f P) :
    PartialReplay s f P := by
  obtain ⟨a,b,eq,hb,ext,h⟩ := hf
  constructor
  intro _ _ he
  rw [eq] at he
  cases he
  exact ⟨hb,ext,h⟩

theorem PartialReplay.bind {α β : Type} {s : Builder} {f : Build α} {g : α → Build β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (hf : PartialReplay s f P)
    (hg : ∀ a b, Allocated b → Extends s b → P a b → PartialReplay b (g a) Q) :
    PartialReplay s (f >>= g) Q := by
  constructor
  intro y t he
  change (f.run s).bind (fun (a,b) => (g a).run b) = _ at he
  obtain ⟨⟨a,b⟩,left,right⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨hb,sb,ha⟩ := hf.run left
  obtain ⟨ht,bt,hy⟩ := (hg a b hb sb ha).run right
  refine ⟨ht,⟨sb.size.trans bt.size,fun i hi => (bt.values i (Nat.lt_of_lt_of_le hi sb.size)).trans (sb.values i hi),
    fun w => (bt.copies w).trans (sb.copies w),fun w hw h => bt.raw w hw (sb.raw w (bt.agrees hw) h)⟩,hy⟩

theorem PartialReplay.guard {α : Type} {s : Builder} (p : Prop) [Decidable p] {f : Build α} {P : α → Builder → Prop}
    (hg : p → PartialReplay s f P) : PartialReplay s (do guard p; f) P := by
  by_cases hp : p
  · simpa [hp] using hg hp
  · constructor; intro x b e; simp [hp,Option.failure_eq_none] at e

theorem PartialReplay.checked {α β : Type} {s : Builder} {t : Transcript} {f : Build α} {P : α → Builder → Prop}
    {v : (Word → UInt64) → α → β} {b : (Word → UInt64) → β} (ht : Ready t s) (hf : PartialReplay s f P)
    (read : ∀ w, BaseWords w → Reads w f (fun a => v w a = b w)) :
    CheckedWalk s t (liftM f) (fun w => pure (b w)) v P := by
  constructor
  intro x u d run
  cases e : f.run s with
  | none => simp [e] at run
  | some z =>
    rcases z with ⟨y,c⟩
    simp [e] at run
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := run
    obtain ⟨hc,sc,hy⟩ := hf.run e
    refine ⟨hc,sc.size,ht.lift sc,hy,?_⟩
    intro w base hw
    obtain ⟨r,eq⟩ := (read w base).read e hw.1
    exact ⟨⟨r,(sc.copies w).mp hw.2⟩,eq ▸ FrontRun.pure w t (b w)⟩

theorem listBound_index {s : Builder} {xs : List Val} (h : ListBound xs s) (i : Nat) : ValBound xs[i]! s := by
  by_cases hi : i < xs.length
  · simpa only [getElem!_pos xs i hi] using h _ (List.getElem_mem hi)
  · rw [getElem!_neg xs i hi]
    intro _ e; cases e

theorem dot_partial {s : Builder} (hs : Allocated s) (xs ys : List Val) (hx : ListBound xs s)
    (hy : ListBound ys s) : PartialReplay s (dot xs ys) ValBound := by
  apply PartialReplay.guard
  intro len
  simpa only [dot,len,guard_true,pure_bind] using (dot_replay hs xs ys hx hy len).partial

def FormBound (f : SymForm) (s : Builder) := ∀ p ∈ f.toList, ValBound p.2 s

/-- A bounded form at bounded inputs has a bounded value. -/
theorem ReplayRules.evaluate {I : Builder → Prop} (r : ReplayRules I)
    {s : Builder} (hs : I s) (f : SymForm) (hf : FormBound f s)
    (xs : List Val) (hx : ListBound xs s) : r.run s (f.evaluate xs) ValBound := by
  unfold SymForm.evaluate
  apply r.listFold f.toList (.constant 0) (P := ValBound) hs (fun _ e => by cases e)
  rintro ⟨m,c⟩ hm b hb sb a ha
  apply r.bind (r.listFold m c (P := ValBound) hb (valBound_grow (hf _ hm) sb) ?_)
  · intro v d hd bd hv
    exact r.add hd a v (ha.lift bd) hv
  · intro j _ d hd bd v hv
    exact r.mul hd v xs[j]! hv (valBound_grow (listBound_index hx j) (sb.trans bd))

theorem form_evaluate_replay {s : Builder} (hs : Allocated s) (f : SymForm) (hf : FormBound f s)
    (xs : List Val) (hx : ListBound xs s) : Replay s (f.evaluate xs) ValBound :=
  allocationRules.evaluate hs f hf xs hx

def FormRowBound (row : Array SymForm) (s : Builder) := ∀ f ∈ row.toList, FormBound f s

theorem tableTerm_partial {s : Builder} (hs : Allocated s) (fp : List Val)
    (fs : Array SymForm) (wt : Val) (vs : List Val) (state : Val) (hf : ListBound fp s)
    (hg : FormRowBound fs s) (hw : ValBound wt s) (hv : ListBound vs s) (hp : ValBound state s) :
    PartialReplay s (tableTermCells fp fs wt vs state) ValBound := by
  apply (Replay.listMap fs.toList hs (P := ValBound) (fun ha e => ha.lift e) ?_).partial.bind
  · intro ys e he se hy
    apply (dot_partial he fp ys (listBound_grow hf se.size) hy).bind
    intro z g hG eg hz
    let sg := se.size.trans eg.size
    apply (mul_replay hG wt z (valBound_grow hw sg) hz).partial.bind
    intro prod l hl gl hprod
    exact (add_replay hl state prod (valBound_grow hp (sg.trans gl.size)) hprod).partial
  · intro f hit b' hb' db
    exact form_evaluate_replay hb' f (fun q hq => valBound_grow (hg f hit q hq) db) vs (listBound_grow hv db)

end VerifierCircuit.Proof
