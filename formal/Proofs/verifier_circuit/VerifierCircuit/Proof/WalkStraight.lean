module

public import VerifierCircuit.Proof.WalkFoldAllocation
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.BusTableTerms

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit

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

/-- The constraints at bounded columns are bounded. -/
theorem ReplayRules.constraints {I : Builder → Prop} (r : ReplayRules I)
    {s : Builder} (hs : I s) (t : Spec.Verifier.Table)
    (vs : List Val) (hv : ListBound vs s) : r.run s (constraints t vs) ListBound := by
  unfold Spec.VerifierCircuit.constraints
  split
  · exact r.pure hs (by intro a h; contradiction)
  · let col := Spec.Verifier.columnIndexByName t.columns
    let x := vs[col "v_cond"]!
    let y := vs[col "w"]!
    let b := vs[col "b"]!
    have hx := listBound_index hv (col "v_cond")
    have hy := listBound_index hv (col "w")
    have hb := listBound_index hv (col "b")
    apply r.bind (r.mul hs x y hx hy)
    intro v s₁ h₁ e₁ hv
    apply r.bind (r.add h₁ b v (hb.lift e₁) hv)
    intro first s₂ h₂ e₂ hfirst
    apply r.bind (r.add h₂ b (.constant 1) ((hb.lift e₁).lift e₂) (fun _ e => by cases e))
    intro b1 s₃ h₃ e₃ hb1
    apply r.bind (r.mul h₃ x b1 (((hx.lift e₁).lift e₂).lift e₃) hb1)
    intro last s₄ h₄ e₄ hlast
    apply r.pure h₄
    intro a ha
    simp at ha
    exact ha.elim (fun e => e ▸ (hfirst.lift e₃).lift e₄) (fun e => e ▸ hlast)

theorem constraints_replay {s : Builder} (hs : Allocated s) (t : Spec.Verifier.Table)
    (vs : List Val) (hv : ListBound vs s) : Replay s (constraints t vs) ListBound :=
  allocationRules.constraints hs t vs hv

def FormRowBound (row : Array SymForm) (s : Builder) := ∀ f ∈ row.toList, FormBound f s

theorem tableTerm_partial {s : Builder} (hs : Allocated s) (cp fp : List Val) (t : Spec.Verifier.Table)
    (fs : Array SymForm) (wt : Val) (vs : List Val) (p : Nat × Val) (hc : ListBound cp s) (hf : ListBound fp s)
    (hg : FormRowBound fs s) (hw : ValBound wt s) (hv : ListBound vs s) (hp : ValBound p.2 s) :
    PartialReplay s (tableTermCells cp fp t fs wt vs p) (fun a b => ValBound a.2 b) := by
  apply (constraints_replay hs t vs hv).partial.bind
  intro cs b hb sb hcs
  have slice : ListBound ((cp.drop p.1).take cs.length) b := fun a ha =>
    valBound_grow (hc a (List.mem_of_mem_drop (List.mem_of_mem_take ha))) sb.size
  apply (dot_partial hb _ cs slice hcs).bind
  intro v d hd bd hv'
  let sd := sb.size.trans bd.size
  apply (Replay.listMap fs.toList hd (P := ValBound) (fun ha e => ha.lift e) ?_).partial.bind
  · intro ys e he de hy
    apply (dot_partial he fp ys (listBound_grow hf (sd.trans de.size)) hy).bind
    intro z g hG eg hz
    apply (add_replay hG v z ((hv'.lift de).lift eg) hz).partial.bind
    intro ab k hk gk hab
    let sk := ((sd.trans de.size).trans eg.size).trans gk.size
    apply (mul_replay hk wt ab (valBound_grow hw sk) hab).partial.bind
    intro prod l hl kl hprod
    apply (add_replay hl p.2 prod (valBound_grow hp (sk.trans kl.size)) hprod).partial.bind
    intro out m hm _ hout
    exact (Replay.pure (P := fun (a : Nat × Val) b => ValBound a.2 b) (x := (p.1+cs.length,out)) hm hout).partial
  · intro f hit b' hb' db
    have sz := sd.trans db
    exact form_evaluate_replay hb' f (fun q hq => valBound_grow (hg f hit q hq) sz) vs (listBound_grow hv sz)

end VerifierCircuit.Proof
