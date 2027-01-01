module

public import VerifierCircuit.Proof.WhirLevelUForwardLevel
public import VerifierCircuit.Proof.LeafClaimsUnits
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.WhirLevelURecords
public import VerifierCircuit.Proof.FinishWhirUAddressesFresh

/-! # The activity of each level is a unit selector at the end of WHIR

Each level of WHIR on the pool opens its tree inside `switched slot.active`, whose `readIf` appends a unit with the
selector `slot.active` (`EndsWithUnit.switched`). Each step of WHIR on the pool appends units only. So at the end of
`verifyWhir` on the pool the activity `slot.active` of each level with cells is the selector of a unit of the transcript
(`verifyWhirU_activeUnits`). The activity of each recorded opening is such a selector, so the compact addresses of the
unit selectors give the addresses of its cells.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- The transcript has a unit with the selector `sel`, where `sel` has cells. -/
def HasUnit (sel : Val) (u : Transcript) : Prop := ∀ c ∈ sel.cells, ∃ x ∈ u.units, x.2.2 = sel

/-- Each run ends with a unit whose selector is `sel`, where `sel` has cells. -/
def EndsWithUnit {α : Type} (sel : Val) (f : Walk α) : Prop :=
  ∀ {s b : Builder} {t u : Transcript} {a : α}, (f.run t).run s = some ((a, u), b) → HasUnit sel u

/-- A unit stays over each run that appends units. -/
theorem HasUnit.appends {α : Type} {sel : Val} {f : Walk α} (h : Appends f) {s b : Builder} {t u : Transcript}
    {a : α} (run : (f.run t).run s = some ((a, u), b)) (hu : HasUnit sel t) : HasUnit sel u := fun c hc =>
  let ⟨x, hx, e⟩ := hu c hc
  let ⟨_, _, _, units, _⟩ := h.run run
  ⟨x, Array.mem_toList_iff.mp (units ▸ List.mem_append_left _ (Array.mem_toList_iff.mpr hx)), e⟩

/-- A switched step ends with a unit whose selector is its selector. -/
theorem EndsWithUnit.switched {α : Type} [Mux α] (sel : Val) (keep : α) (step : Walk α) :
    EndsWithUnit sel (Transcript.switched sel keep step) := by
  intro s b t u a run c hc
  have one : sel ≠ .constant 1 := by rintro rfl; simp [Val.constant] at hc
  have zero : sel ≠ .constant 0 := by rintro rfl; simp [Val.constant] at hc
  obtain ⟨y, v, d, sp, e, hr, -, -, rfl⟩ := switched_run one zero run
  rw [readIf_run] at hr
  obtain ⟨⟨⟨x, w⟩, f⟩, -, h⟩ := Option.map_eq_some_iff.mp hr
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨-, rfl⟩, -⟩ := h
  exact ⟨_, Array.mem_push_self, rfl⟩

/-- A unit of the later part of a run stays to its end. -/
theorem EndsWithUnit.after {α β : Type} {sel : Val} {f : Walk α} {g : α → Walk β}
    (h : ∀ a, EndsWithUnit sel (g a)) : EndsWithUnit sel (f >>= g) := fun run =>
  let ⟨_, _, _, _, last⟩ := seq_run run
  h _ last

/-- A unit of the first part of a run stays to its end where the later part appends units. -/
theorem EndsWithUnit.before {α β : Type} {sel : Val} {f : Walk α} {g : α → Walk β} (h : EndsWithUnit sel f)
    (k : ∀ a, Appends (g a)) : EndsWithUnit sel (f >>= g) := fun run =>
  let ⟨_, _, _, first, last⟩ := seq_run run
  (h first).appends (k _) last

/-- The part of a level before the opening of its tree appends units only. -/
theorem Appends.levelHead (state : FoldState) (slot : Level) (count : Nat) : Appends (levelHead state slot count) :=
  ((Appends.switchedSumcheck _ _ _).bind fun _ => Appends.pure _).bind fun _ =>
    (Appends.switched _ _ (Appends.residualStep _ _)).bind fun _ =>
    (Appends.switched _ _ (Appends.nextStep _ _)).bind fun _ =>
    (Appends.queriesU _ _).bind fun _ => (KeepsUnits.lift _).appends.bind fun _ =>
    (Appends.switched _ _ KeepsUnits.sample.appends).bind fun _ => Appends.pure _

/-- The part of a level after the opening of its tree keeps the units. -/
theorem KeepsUnits.levelEnd (state : FoldState) (slot : Level) (logN : Nat) (claim : Val) (folds residual : List Val)
    (root : Digest) (ood : List Val) (value lambda : Val) (positions values : List Val)
    (pool : Universal.Merkle.Pool) :
    KeepsUnits (levelEnd state slot logN claim folds residual root ood value lambda positions values pool) := by
  rw [levelEnd_split]
  unfold levelSums
  repeat first
    | apply KeepsUnits.bind | intro _ | apply KeepsUnits.lift | apply KeepsUnits.pure | apply KeepsUnits.mapM
    | apply KeepsUnits.forIn | split

private theorem never {α : Type} {f : Walk α} (fail : ∀ t s, (f.run t).run s = none) :
    Appends f ∧ ∀ sel, EndsWithUnit sel f :=
  ⟨⟨fun run => by rw [fail] at run; cases run⟩, fun _ _ _ _ _ _ run => by rw [fail] at run; cases run⟩

/-- Level `k` of WHIR on the pool appends units only, and it ends with a unit whose selector is the activity of the
level. -/
theorem levelU_activeUnit (state : FoldState) (pool : Universal.Merkle.Pool) (ladder : Ladder) (k : Nat) :
    Appends (state.level Universal.Merkle.openings pool ladder k) ∧ ∀ slot, ladder.levels[k]? = some slot →
      EndsWithUnit slot.active (state.level Universal.Merkle.openings pool ladder k) := by
  have rows (h : LevelHead) (pool' : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree)
      (rowWords : OneHot) (fold : List Word → Build Val) :
      Appends (Universal.Whir.rows Universal.Merkle.openings pool' tree h.positions rowWords fold) :=
    Appends.switched _ _ (open_keepsUnits _ _ _ _ _).appends
  cases htop : ladder.top with
  | none =>
    have fail : ∀ t s, ((state.level Universal.Merkle.openings pool ladder k).run t).run s = none := fun t s => by
      unfold FoldState.level; rw [htop]; rfl
    exact ⟨(never fail).1, fun _ _ => (never fail).2 _⟩
  | some top =>
  cases hslot : ladder.levels[k]? with
  | none =>
    have fail : ∀ t s, ((state.level Universal.Merkle.openings pool ladder k).run t).run s = none := fun t s => by
      unfold FoldState.level; rw [htop, hslot]; rfl
    exact ⟨(never fail).1, fun _ h => nomatch h⟩
  | some slot =>
  cases hcount : top.folds[k]? with
  | none =>
    have fail : ∀ t s, ((state.level Universal.Merkle.openings pool ladder k).run t).run s = none := fun t s => by
      unfold FoldState.level; rw [htop, hslot, liftM_some, pure_bind, liftM_some, pure_bind, hcount]; rfl
    exact ⟨(never fail).1, fun _ _ => (never fail).2 _⟩
  | some count =>
  rw [level_eq htop hslot hcount, levelWalk_head]
  refine ⟨(Appends.levelHead _ _ _).bind fun h => (KeepsUnits.lift _).appends.bind fun _ =>
    (rows h _ _ _ _).bind fun _ => (KeepsUnits.levelEnd ..).appends,
    fun slot' e => ?_⟩
  cases e
  exact EndsWithUnit.after fun _ => EndsWithUnit.after fun _ => EndsWithUnit.before
    (EndsWithUnit.switched _ _ _) fun _ =>
    (KeepsUnits.levelEnd ..).appends

/-- The checks after the levels append units only. -/
theorem Appends.lastU (state : FoldState) (opening : Universal.Opening) : Appends (state.last opening) := by
  unfold FoldState.last
  repeat first
    | exact Appends.switchedSumcheck _ _ _ | exact (KeepsUnits.lift _).appends | exact Appends.pure _
    | apply Appends.bind | intro _ | apply Appends.forIn

/-- A fold of steps that append units appends units. -/
theorem Appends.foldlM {β γ : Type} {f : β → γ → Walk β} (h : ∀ y x, Appends (f y x)) :
    ∀ (xs : List γ) (init : β), Appends (xs.foldlM f init)
  | [], _ => Appends.pure _
  | x :: xs, init => by
    rw [List.foldlM_cons]
    exact (h init x).bind fun y => Appends.foldlM h xs y

private theorem foldlM_units {β : Type} {f : β → Nat → Walk β} {sel : Nat → Val}
    (step : ∀ y k, Appends (f y k) ∧ EndsWithUnit (sel k) (f y k)) :
    ∀ (xs : List Nat) {init : β} {s b : Builder} {t u : Transcript} {r : β},
      ((xs.foldlM f init).run t).run s = some ((r, u), b) → ∀ k ∈ xs, HasUnit (sel k) u
  | [], _, _, _, _, _, _, _, k, hk => nomatch hk
  | x :: xs, init, s, b, t, u, r, run, k, hk => by
    rw [List.foldlM_cons] at run
    obtain ⟨y, p, c, first, last⟩ := seq_run run
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ((step init k).2 first).appends (Appends.foldlM (fun y x => (step y x).1) xs y) last
    · exact foldlM_units step xs last k hk

/-- At the end of WHIR on the pool the activity of each level with cells is the selector of a unit of the transcript.
-/
theorem verifyWhirU_activeUnits (opening : Universal.Opening) {s b : Builder} {t u : Transcript}
    {r : List Val × Universal.Merkle.Pool}
    (run : ((Universal.Whir.verifyWhir Universal.Merkle.openings opening).run t).run s = some ((r, u), b)) :
    ∀ slot ∈ opening.ladder.levels, HasUnit slot.active u := by
  unfold Universal.Whir.verifyWhir at run
  obtain ⟨_, t₁, b₁, -, run⟩ := seq_run run
  obtain ⟨⟨state, pool⟩, t₂, b₂, levels, run⟩ := seq_run run
  have mid := foldlM_units (sel := fun k => (opening.ladder.levels[k]?.map (·.active)).getD (.constant 0))
    (fun ⟨st, pl⟩ k => by
      refine ⟨(levelU_activeUnit st pl opening.ladder k).1, ?_⟩
      cases hk : opening.ladder.levels[k]? with
      | none => exact fun _ c hc => nomatch hc
      | some slot => exact (levelU_activeUnit st pl opening.ladder k).2 slot hk) _ levels
  intro slot hslot
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hslot
  have at_k := mid k (List.mem_range.mpr hk)
  simp only [List.getElem?_eq_getElem hk, e, Option.map_some, Option.getD_some] at at_k
  refine HasUnit.appends ?rest run at_k
  exact (Appends.lastU _ _).bind fun _ => (KeepsUnits.lift _).appends.bind fun _ =>
    (KeepsUnits.lift _).appends.bind fun _ => Appends.pure _

/-- At the end of WHIR on the pool each cell word of the activity of each level has each property that each cell word
of each unit selector has, such as a compact address. -/
theorem verifyWhirU_activeWords (opening : Universal.Opening) {s b : Builder} {t u : Transcript}
    {r : List Val × Universal.Merkle.Pool}
    (run : ((Universal.Whir.verifyWhir Universal.Merkle.openings opening).run t).run s = some ((r, u), b))
    {P : Word → Prop} (units : ∀ x ∈ u.units, ∀ c ∈ x.2.2.cells, ∀ j ∈ c.toList, P j) :
    ∀ slot ∈ opening.ladder.levels, ∀ c ∈ slot.active.cells, ∀ j ∈ c.toList, P j := fun slot hslot c hc =>
  let ⟨x, hx, e⟩ := verifyWhirU_activeUnits opening run slot hslot c hc
  units x hx c (e ▸ hc)

end VerifierCircuit.Proof
