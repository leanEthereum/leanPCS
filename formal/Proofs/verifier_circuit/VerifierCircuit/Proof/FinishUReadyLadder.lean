module

public import VerifierCircuit.Proof.FinishUReadyLog
public import Spec.VerifierCircuit.Universal.Whir

/-! # Readiness of the WHIR ladder of a class

The selection of a value of the class among the ladders, the masks, each level of the ladder of the largest stack log
and the ladder itself keep the builder ready for the finisher and are bounded (`LadderBound`), for any hints.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level)

/-- Each value of a level of the ladder is bounded. -/
def WhirLevelBound (level : Level) (b : Builder) : Prop :=
  ValBound level.active b ∧ ValBound level.last b ∧ ValBound level.next b ∧ OneHotBound level.height b ∧
    ListBound level.samples b ∧ ListBound level.queries b ∧ ListBound level.ood b ∧ ListBound level.blocks b

/-- The one-hots, the levels and the round masks of the ladder are bounded. -/
def LadderBound (ladder : Ladder) (b : Builder) : Prop :=
  OneHotBound ladder.stack b ∧ OneHotBound ladder.rate b ∧ OneHotBound ladder.lanes b ∧
    (∀ level ∈ ladder.levels, WhirLevelBound level b) ∧ ListBound ladder.rounds b

private theorem bit_bound (condition : Bool) (b : Builder) : ValBound (Universal.Whir.bit condition) b := by
  unfold Universal.Whir.bit; split <;> exact constant_bound _ _

/-- The value of the class among bounded values of the ladders is bounded. -/
theorem Ladder.pick_ready {ladder : Ladder} {s : Builder} (hs : OneHotBound ladder.stack s)
    (hr : OneHotBound ladder.rate s) (value : Config → Val) (hv : ∀ c, ValBound (value c) s) :
    ReadyStep s (ladder.pick value) ValBound := by
  unfold Ladder.pick
  dsimp only
  let P := fun (p : List (List Val × Val) × Array Val) (b : Builder) =>
    (∀ q ∈ p.1, ValBound q.2 b) ∧ ListBound p.2.toList b
  apply (StateStep.forList _ _ _ P ⟨fun _ h => by simp at h, by simp [ListBound]⟩ ?_).bind
  · rintro ⟨_, atStack⟩ _ _ z ⟨_, ha⟩
    exact OneHot.select_ready (hs.grow z) ha
  rintro row _ ⟨rows, atStack⟩ b z ⟨hrows, ha⟩
  have push {c : Builder} {x : Val} (hx : ValBound x c) (z' : b.values.size ≤ c.values.size) :
      ListBound (atStack.push x).toList c := fun v m => by
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at m
    exact m.elim (fun m => valBound_grow (ha v m) z') (· ▸ hx)
  dsimp only
  split
  · rename_i selected e
    exact .pure ⟨hrows, push (hrows _ (List.mem_of_find?_eq_some e)) le_rfl⟩
  · apply (OneHot.select_ready (hr.grow z) fun v m => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp m; exact valBound_grow (hv c) z).bind
    intro sel _ _ z' hsel
    exact .pure ⟨fun q m => (List.mem_append.mp m).elim (fun m => valBound_grow (hrows q m) z')
      (fun e => by cases List.mem_singleton.mp e; exact hsel), push hsel z'⟩

/-- The masks of the class are bounded. -/
theorem Ladder.masks_ready {ladder : Ladder} {s : Builder} (hs : OneHotBound ladder.stack s)
    (hr : OneHotBound ladder.rate s) (count : Config → Option Nat) : ReadyStep s (ladder.masks count) ListBound := by
  unfold Ladder.masks
  exact StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun _ _ b z =>
    Ladder.pick_ready (hs.grow z) (hr.grow z) _ fun _ => bit_bound _ _

/-- A level of the ladder at bounded tree heights is bounded. -/
theorem Ladder.level_ready {ladder : Ladder} {s : Builder} (hs : OneHotBound ladder.stack s)
    (hr : OneHotBound ladder.rate s) (level : Nat) {heights : List Val} (hh : ListBound heights s) :
    ReadyStep s (ladder.level level heights) WhirLevelBound := by
  unfold Ladder.level
  dsimp only
  apply (readyOption (P := fun _ _ => True) _ s fun _ _ => trivial).bind; intro _ _ _ z₀ _
  apply (StateStep.forList _ _ _ (fun _ _ => True) trivial fun _ _ _ b _ _ =>
    (guard_ready _ b).bind fun _ _ _ _ _ => (guard_ready _ _).bind fun _ _ _ _ _ => .pure trivial).bind
  intro _ _ _ z₁ _
  have pick {b : Builder} (z : s.values.size ≤ b.values.size) (f : Config → Bool) :
      ReadyStep b (ladder.pick fun c => Universal.Whir.bit (f c)) ValBound :=
    Ladder.pick_ready (hs.grow z) (hr.grow z) _ fun _ => bit_bound _ _
  have masks {b : Builder} (z : s.values.size ≤ b.values.size) (count : Config → Option Nat) :
      ReadyStep b (ladder.masks count) ListBound := Ladder.masks_ready (hs.grow z) (hr.grow z) count
  apply (pick (by omega) _).bind; intro active _ _ z₂ ha
  apply (pick (by omega) _).bind; intro last _ _ z₃ hl
  apply (pick (by omega) _).bind; intro next _ _ z₄ hn
  apply (masks (by omega) _).bind; intro samples _ _ z₅ h₁
  apply (masks (by omega) _).bind; intro queries _ _ z₆ h₂
  apply (masks (by omega) _).bind; intro ood _ _ z₇ h₃
  apply (masks (by omega) _).bind; intro blocks _ _ z₈ h₄
  exact .pure ⟨valBound_grow ha (by omega), valBound_grow hl (by omega), valBound_grow hn (by omega),
    fun v m => valBound_grow (hh v m) (by omega), listBound_grow h₁ (by omega), listBound_grow h₂ (by omega),
    listBound_grow h₃ z₈, h₄⟩

/-- The ladder of bounded one-hots of the stack log, the rate and the lanes is bounded. -/
theorem Ladder.new_ready {stack rate lanes : OneHot} {s : Builder} (hs : OneHotBound stack s)
    (hr : OneHotBound rate s) (hl : OneHotBound lanes s) (configs : List (List Config)) :
    ReadyStep s (Ladder.new stack rate lanes configs) LadderBound := by
  unfold Ladder.new
  dsimp only
  apply (guard_ready _ s).bind; intro _ _ _ _ _
  apply (readyOption (P := fun _ _ => True) _ _ fun _ _ => trivial).bind; intro _ _ _ _ _
  apply (StateStep.forList _ _ _ (fun _ _ => True) trivial fun _ _ _ b _ _ =>
    (guard_ready _ b).bind fun _ _ _ _ _ => (StateStep.forList _ _ _ (fun _ _ => True) trivial fun _ _ _ c _ _ =>
      (guard_ready _ c).bind fun _ _ _ _ _ => (readyOption (P := fun _ _ => True) _ _ fun _ _ => trivial).bind
        fun _ _ _ _ _ => (guard_ready _ _).bind fun _ _ _ _ _ => .pure trivial).bind
      fun _ _ _ _ _ => .pure trivial).bind
  intro _ _ _ z₁ _
  have set {xs : List Val} {b : Builder} (hx : ListBound xs b) (k : Nat) {x : Val} (h : ValBound x b) :
      ListBound (xs.set k x) b := fun v m => (List.mem_or_eq_of_mem_set m).elim (hx v) (· ▸ h)
  apply (StateStep.forList _ _ _ (fun (xs : List Val) b => ListBound xs b)
    (fun v m => (List.eq_of_mem_replicate m) ▸ constant_bound _ _) ?_).bind
  rotate_left
  · rintro x mx xs b z hx
    apply (StateStep.forList _ _ _ (fun (xs : List Val) b => ListBound xs b) hx ?_).bind
    · intro ys _ _ _ hys; exact .pure hys
    rintro y my ys c z' hy
    apply (readyGet hy _).bind; intro h c₁ _ z₁ hh
    apply (readyMul _ _ (valBound_grow (hs x.1 (List.fst_mem_of_mem_zipIdx mx)) (by omega))
      (valBound_grow (hr y.1 (List.fst_mem_of_mem_zipIdx my)) (by omega))).bind
    intro p c₂ _ z₂ hp
    apply (readyAdd _ _ (valBound_grow hh z₂) hp).bind; intro q _ _ z₃ hq
    exact .pure (set (listBound_grow hy (by omega)) _ hq)
  intro heights _ _ z₂ hheights
  apply (readyOption (P := fun _ _ => True) _ _ fun _ _ => trivial).bind; intro _ _ _ z₃ _
  apply (StateStep.mapList _ (P := WhirLevelBound) (fun ⟨a, b, c, d, e, f, g, h⟩ z => ⟨valBound_grow a z,
    valBound_grow b z, valBound_grow c z, d.grow z, listBound_grow e z, listBound_grow f z, listBound_grow g z,
    listBound_grow h z⟩) fun level _ c z => Ladder.level_ready (hs.grow (by omega)) (hr.grow (by omega)) level
      (listBound_grow hheights (by omega))).bind
  intro levels _ _ z₄ hlevels
  apply (Ladder.masks_ready (hs.grow (by omega)) (hr.grow (by omega)) _).bind; intro rounds _ _ z₅ hrounds
  exact .pure ⟨hs.grow (by omega), hr.grow (by omega), hl.grow (by omega), fun level m => by
    obtain ⟨a, b, c, d, e, f, g, h⟩ := hlevels level m
    exact ⟨valBound_grow a z₅, valBound_grow b z₅, valBound_grow c z₅, d.grow z₅, listBound_grow e z₅,
      listBound_grow f z₅, listBound_grow g z₅, listBound_grow h z₅⟩, hrounds⟩

end VerifierCircuit.Proof
