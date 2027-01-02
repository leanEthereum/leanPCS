module

public import VerifierCircuit.Proof.LeafClaimsRecords
public import VerifierCircuit.Proof.FinishUPortsCounts
public import VerifierCircuit.Proof.SizesUAnnounced

/-! # The ladder in `K`

Where the entries of the one-hots of the stack log and the rate are in `K`, the recording of `ladderOf` from a builder
whose cell zero is the constant zero keeps it, and the activity bit and the tree heights of each level are in `K`
(`ladderOf_inK`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level bit)
open LeafClaims

theorem zeroKept_lift {α : Type} (o : Option α) : ZeroKept (liftM o : Build α) (fun a => o = some a) := by
  cases o with
  | none => exact ⟨fun _ run => nomatch run⟩
  | some a => exact ZeroKept.pure (P := fun x => some a = some x) rfl

private theorem zeroKept_forIn {α β : Type} (xs : List α) {body : α → β → Build (ForInStep β)} {I : β → Prop}
    (step : ∀ x ∈ xs, ∀ b, I b → ZeroKept (body x b) (fun r => I r.value)) :
    ∀ init, I init → ZeroKept (forIn xs init body) I := by
  induction xs with
  | nil => exact fun _ h => .pure h
  | cons x xs ih =>
    intro init h
    rw [List.forIn_cons]
    refine (step x List.mem_cons_self init h).bind fun r hr => ?_
    cases r with
    | done b => exact .pure hr
    | yield b => exact ih (fun y hy b hb => step y (List.mem_cons_of_mem _ hy) b hb) b hr

theorem zeroKept_mapM {α β : Type} (xs : List α) {f : α → Build β} {P : β → Prop}
    (step : ∀ x ∈ xs, ZeroKept (f x) P) : ZeroKept (xs.mapM f) (fun ys => ∀ y ∈ ys, P y) := by
  induction xs with
  | nil => exact .pure (by simp)
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x List.mem_cons_self).bind fun y hy =>
      (ih fun z hz => step z (List.mem_cons_of_mem _ hz)).bind fun ys hys => .pure fun z hz => ?_
    rcases List.mem_cons.mp hz with rfl | hz
    exacts [hy, hys z hz]

private theorem kept {α : Type} {f : Build α} (k : @KeepsPorts zeroInvariant α f) : ZeroKept f (fun _ => True) :=
  ZeroKept.ofPorts k ⟨fun _ => trivial⟩

/-- The value of the class among values in `K`, with one-hots whose entries are in `K`, is in `K`. -/
theorem Ladder.pick_inK {ladder : Ladder} (hst : ∀ x ∈ ladder.stack.entries, InK x)
    (hra : ∀ x ∈ ladder.rate.entries, InK x) {value : Config → Val} (hv : ∀ c, InK (value c)) :
    ZeroKept (ladder.pick value) InK := by
  unfold Ladder.pick
  refine (zeroKept_forIn ladder.configs
    (I := fun st : List (List Val × Val) × Array Val => (∀ q ∈ st.1, InK q.2) ∧ ∀ x ∈ st.2.toList, InK x)
    (fun row _ st ⟨hq, ha⟩ => ?_) _ ⟨by simp, by simp⟩).bind fun st ⟨_, ha⟩ => InK.select hst ha
  obtain ⟨rows, atStack⟩ := st
  dsimp only
  split
  · rename_i fst selected found
    refine .pure ⟨hq, fun x hx => ?_⟩
    simp only [ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hx
    exact hx.elim (ha x) fun e => e ▸ hq _ (List.mem_of_find?_eq_some found)
  · refine (InK.select hra fun x hx => ?_).bind fun sel hsel => .pure ⟨fun q hq' => ?_, fun x hx => ?_⟩
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
      exact hv c
    · simp only [ForInStep.value, List.mem_append, List.mem_singleton] at hq'
      exact hq'.elim (hq q) fun e => e ▸ hsel
    · simp only [ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (ha x) fun e => e ▸ hsel

private theorem level_inK {ladder : Ladder} (hst : ∀ x ∈ ladder.stack.entries, InK x)
    (hra : ∀ x ∈ ladder.rate.entries, InK x) (i : Nat) (heights : List Val) :
    ZeroKept (ladder.level i heights) (fun slot => InK slot.active ∧ slot.height.entries = heights) := by
  unfold Ladder.level
  dsimp only
  refine (zeroKept_lift _).bind fun top _ => ?_
  refine (zeroKept_forIn _ (I := fun _ => True) (fun c _ counts _ => (ZeroKept.guard _).bind fun _ _ =>
    (ZeroKept.guard _).bind fun _ _ => .pure trivial) _ trivial).bind fun counts _ => ?_
  refine (Ladder.pick_inK hst hra fun b => by unfold bit; split <;> exact InK.constant ⟨rfl, rfl⟩).bind
    fun active ha => ?_
  refine (kept (Whir.Ladder.pick_ports _ _)).bind fun _ _ => ?_
  refine (kept (Whir.Ladder.pick_ports _ _)).bind fun _ _ => ?_
  refine (kept (Whir.Ladder.masks_ports _ _)).bind fun _ _ => ?_
  refine (kept (Whir.Ladder.masks_ports _ _)).bind fun _ _ => ?_
  refine (kept (Whir.Ladder.masks_ports _ _)).bind fun _ _ => ?_
  exact (kept (Whir.Ladder.masks_ports _ _)).bind fun _ _ => .pure ⟨ha, rfl⟩

/-- The ladder of one-hots whose entries are in `K` has the activity bit and the tree heights of each level in `K`. -/
theorem Ladder.new_inK {stack rate lanes : OneHot} (hst : ∀ x ∈ stack.entries, InK x)
    (hra : ∀ x ∈ rate.entries, InK x) (configs : List (List Config)) :
    ZeroKept (Ladder.new stack rate lanes configs)
      (fun ladder => ∀ slot ∈ ladder.levels, InK slot.active ∧ ∀ x ∈ slot.height.entries, InK x) := by
  unfold Ladder.new
  refine (ZeroKept.guard _).bind fun _ _ => (zeroKept_lift _).bind fun head _ => ?_
  refine (zeroKept_forIn _ (I := fun _ => True) (fun x _ _ _ => ?_) _ trivial).bind fun _ _ => ?_
  · obtain ⟨k, row⟩ := x
    dsimp only
    refine (ZeroKept.guard _).bind fun _ _ => (zeroKept_forIn _ (I := fun _ => True) (fun y _ _ _ => ?_) _
      trivial).bind fun _ _ => .pure trivial
    obtain ⟨r, c⟩ := y
    dsimp only
    exact (ZeroKept.guard _).bind fun _ _ => (zeroKept_lift _).bind fun _ _ => (ZeroKept.guard _).bind fun _ _ =>
      .pure trivial
  refine (zeroKept_forIn _ (I := fun heights : List Val => ∀ x ∈ heights, InK x) (fun x hx heights hh => ?_) _
    fun x hx => (List.eq_of_mem_replicate hx) ▸ InK.constant ⟨rfl, rfl⟩).bind fun heights hh => ?_
  · obtain ⟨atStack, k⟩ := x
    dsimp only
    refine (zeroKept_forIn _ (I := fun heights : List Val => ∀ x ∈ heights, InK x) (fun y hy h' hh' => ?_) _
      hh).bind fun h' hh' => .pure hh'
    obtain ⟨atRate, r⟩ := y
    dsimp only
    refine (zeroKept_lift _).bind fun x e => ?_
    refine (InK.mul (hst _ (List.fst_mem_of_mem_zipIdx hx)) (hra _ (List.fst_mem_of_mem_zipIdx hy))).bind
      fun p hp => (InK.add (hh' x (List.mem_of_getElem? e)) hp).bind fun q hq => .pure fun z hz => ?_
    rcases List.mem_or_eq_of_mem_set hz with hz | rfl
    exacts [hh' z hz, hq]
  dsimp only
  refine (zeroKept_lift _).bind fun top _ => ?_
  refine (zeroKept_mapM _ fun i _ => level_inK hst hra i heights).bind fun levels hl => ?_
  exact (kept (Whir.Ladder.masks_ports _ _)).bind fun _ _ => .pure fun slot hs => ⟨(hl slot hs).1,
    fun x hx => hh x ((hl slot hs).2 ▸ hx)⟩

/-- Where the entries of the one-hots of the stack log and the rate are in `K`, the recording of the ladder of the
counts keeps the cell zero as the constant zero and has the activity bit and the tree heights of each level in `K`. -/
theorem ladderOf_inK {stack rate lanes : OneHot} (hst : ∀ x ∈ stack.entries, InK x)
    (hra : ∀ x ∈ rate.entries, InK x) :
    ZeroKept (ladderOf stack rate lanes)
      (fun ladder => ∀ slot ∈ ladder.levels, InK slot.active ∧ ∀ x ∈ slot.height.entries, InK x) := by
  unfold ladderOf
  exact (zeroKept_mapM _ (P := fun _ => True) fun _ _ => (zeroKept_mapM _ (P := fun _ => True) fun _ _ =>
    (zeroKept_lift _).bind fun _ _ => .pure trivial).imp fun _ _ => trivial).bind fun configs _ =>
    Ladder.new_inK hst hra configs

end VerifierCircuit.Proof
