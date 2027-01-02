module

public import VerifierCircuit.Proof.FinishWhirUHeightsOpening
public import VerifierCircuit.Proof.FinishWhirUAddresses
public import VerifierCircuit.Proof.WhirLevelUForwardLevel
import VerifierCircuit.Proof.PoolEmptyLevelPorts
import VerifierCircuit.Proof.FinishWhirUPortsLast
import VerifierCircuit.Proof.FinishPoolReady
import VerifierCircuit.Proof.FinishPoolClasses
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.WhirLevelURecords
public import VerifierCircuit.Proof.FinishWhirUHeightsLeaf

/-! # The height entries of the pool openings of WHIR reach a covered word through the gates

Each opening of WHIR on the pool keeps `HeightsReach` and adds its tree (`open_heights`), and so does the switched step
`rows` of each level (`rows_heights`) and each level (`levelU_heights`). `Pool.close` puts each give record into the
sources of its shuffle (`Pool.close_covers`). So at the end of `verifyWhir` on the pool each cell word of each height
entry of each recorded opening reaches a covered word through the gates (`verifyWhirU_heights`). At a builder that
extends that recording and is ready for the finisher, each such word is allocated and keeps a compact address or is a
two-use product output (`verifyWhirU_heightAddresses`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Merkle
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)
open Pins.Front (build_bind walk_bind lift_run)
attribute [local instance] growthInvariant

theorem oneHot_grow {o : OneHot} {s t : Builder} (h : OneHotBound o s) (g : RecordingGrowth s t) :
    OneHotBound o t := fun x hx y hy w hw => (h x hx y hy w hw).trans_le g.size

/-- An opening of an active tree on the walk extends the recording, keeps the openings of the pool and `HeightsReach`,
and adds an opening of the tree. -/
theorem open_heights {s b : Builder} {t u : Transcript} {pool : Pool} {tree : Tree} {queries : List Val}
    {rowWords : OneHot} {fold : List Word → Build Val} {out : List Val × Pool}
    (hf : ∀ ws, KeepsPorts (fold ws)) (active : tree.active ≠ .constant 0) (height : OneHotBound tree.height s)
    (h : HeightsReach pool s)
    (run : ((«open» pool tree queries rowWords fold).run t).run s = some ((out, u), b)) :
    RecordingGrowth s b ∧ (∀ o ∈ pool.openings, o ∈ out.2.openings) ∧ (∃ o ∈ out.2.openings, o.tree = tree) ∧
      HeightsReach out.2 b := by
  refine ⟨(open_ports pool tree queries rowWords fold hf t).eq run, ?_⟩
  unfold «open» at run
  obtain ⟨⟨es, pool₁⟩, t₁, b₁, read, rest⟩ := walk_bind run
  obtain ⟨rfl, -, e⟩ := entries_run read
  obtain ⟨opened, -⟩ := lift_run rest
  have openings : pool₁.openings = pool.openings := (congrArg Pool.openings e).trans rfl
  have gives : pool₁.gives = pool.gives := (congrArg Pool.gives e).trans rfl
  obtain ⟨keep, added, reach⟩ := opening_heights hf active height
    (h.grow (growthInvariant.refl _) (fun o ho => openings ▸ ho) fun r hr => gives ▸ hr) opened
  exact ⟨fun o ho => keep o (openings ▸ ho), added, reach⟩

theorem mux_pool {s t : Builder} {on keep x : List Val × Universal.Merkle.openings.Pool} {sel : Val}
    (run : (Mux.mux on sel keep).run s = some (x, t)) : x.2 = on.2 := by
  obtain ⟨_, u, -, rest⟩ := build_bind run
  obtain ⟨_, v, pool, done⟩ := build_bind rest
  cases pool
  cases done
  rfl

/-- The rows of a level extend the recording, keep the openings of the pool and `HeightsReach`, and add an opening of
the tree where it is not the constant zero. -/
theorem rows_heights {s b : Builder} {t u : Transcript} {pool : Pool} {tree : Tree} {positions : List Val}
    {rowWords : OneHot} {fold : List Word → Build Val} {out : List Val × Pool}
    (hf : ∀ ws, KeepsPorts (fold ws)) (height : OneHotBound tree.height s) (h : HeightsReach pool s)
    (run : ((Universal.Whir.rows Universal.Merkle.openings pool tree positions rowWords fold).run t).run s =
      some ((out, u), b)) :
    RecordingGrowth s b ∧ (∀ o ∈ pool.openings, o ∈ out.2.openings) ∧
      (tree.active ≠ .constant 0 → ∃ o ∈ out.2.openings, o.tree = tree) ∧ HeightsReach out.2 b := by
  unfold Universal.Whir.rows at run
  by_cases one : tree.active = .constant 1
  · rw [one, switched_one] at run
    obtain ⟨G, keep, opened, reach⟩ := open_heights hf (by rw [one]; simp [Val.constant]) height h run
    exact ⟨G, keep, fun _ => opened, reach⟩
  by_cases zero : tree.active = .constant 0
  · rw [zero, switched_zero] at run
    cases run
    exact ⟨growthInvariant.refl _, fun _ => id, fun h => absurd zero h, h⟩
  obtain ⟨y, v, c, sp, d, hr, hs, ho, rfl⟩ := switched_run one zero run
  obtain ⟨_, _, step, -⟩ := readIf_step hr
  obtain ⟨Gc, keep, opened, hc⟩ := open_heights hf zero height h step
  have Gd : RecordingGrowth c d := (Mux.sponge_ports _ _ _).eq hs
  have Gb : RecordingGrowth d b := (show KeepsPorts _ from Mux.prod_ports
    (Mux.list_ports fun x y => Mux.val_ports x _ y) (fun x _ => PortActions.pure x) y _).eq ho
  rw [mux_pool ho]
  exact ⟨growth Gc (growth Gd Gb), keep, fun _ => opened, hc.grow (growth Gd Gb) (fun _ => id) fun _ => id⟩

theorem levelHead_grows (state : FoldState) (slot : Level) (count : Nat) :
    PortsKept (levelHead state slot count) := by
  rw [levelHead_front]
  exact PortActions.bind (levelFront_ports (fun sel => switched_ports sel _ (keepPorts_list _ fun _ => scalar_ports)
    fun a => Mux.list_ports (fun x y => Mux.val_ports x sel y) a _) (fun sel => grindCheckIf_ports sel _) state slot
    count) fun _ => PortActions.bind (queriesU_ports _ _) fun _ => levelBack_ports _ _ _

/-- Level `k` of WHIR on the pool extends the recording, keeps the openings of the pool and `HeightsReach`, and adds an
opening of the height of the level where its activity is not the constant zero, where the entries of the height
one-hots of the ladder are allocated. -/
theorem levelU_heights {s b : Builder} {t u : Transcript} {state : FoldState} {pool : Pool} {ladder : Ladder}
    {k : Nat} {out : FoldState × Pool} (heights : ∀ slot ∈ ladder.levels, OneHotBound slot.height s)
    (h : HeightsReach pool s)
    (run : ((state.level Universal.Merkle.openings pool ladder k).run t).run s = some ((out, u), b)) :
    RecordingGrowth s b ∧ (∀ o ∈ pool.openings, o ∈ out.2.openings) ∧
      (∀ slot, ladder.levels[k]? = some slot → slot.active ≠ .constant 0 →
        ∃ o ∈ out.2.openings, o.tree.height = slot.height) ∧ HeightsReach out.2 b := by
  cases htop : ladder.top with
  | none => unfold FoldState.level at run; rw [htop] at run; cases run
  | some top =>
  cases hslot : ladder.levels[k]? with
  | none => unfold FoldState.level at run; rw [htop, hslot] at run; cases run
  | some slot =>
  cases hcount : top.folds[k]? with
  | none =>
    unfold FoldState.level at run
    rw [htop, hslot, liftM_some, pure_bind, liftM_some, pure_bind, hcount] at run
    cases run
  | some count =>
  rw [level_eq htop hslot hcount, levelWalk_head] at run
  obtain ⟨hd, t₁, b₀, head, afterHead⟩ := walk_bind run
  obtain ⟨factors, _, b₁, weights, afterWeights⟩ := walk_bind afterHead
  obtain ⟨opened, t₂, b₂, rows, rest⟩ := walk_bind afterWeights
  have gw : RecordingGrowth b₀ b₁ := (show KeepsPorts _ from levelWeights_ports _ _ _).eq (lift_run weights).1
  have G₁ : RecordingGrowth s b₁ := growth ((levelHead_grows state slot count t).eq head) gw
  obtain ⟨G₂, keep, added, reach⟩ := rows_heights (fun ws => rowFold_kept k factors ws)
    (oneHot_grow (heights slot (List.mem_of_getElem? hslot)) G₁) (h.grow G₁ (fun _ => id) fun _ => id) rows
  have G₃ : RecordingGrowth b₂ b := ((levelEnd_ports ..) t₂).eq rest
  rw [(levelEnd_pool ..).run rest]
  refine ⟨growth G₁ (growth G₂ G₃), keep, fun slot' e active => ?_, reach.grow G₃ (fun _ => id) fun _ => id⟩
  cases Option.some.inj e
  obtain ⟨o, ho, tree⟩ := added active
  exact ⟨o, ho, by rw [tree]⟩

/-- Each fold of steps that keep the openings and each give record keeps them. -/
private theorem fold_fields {β : Type} {f : Pool → β → Build Pool}
    (each : ∀ q x, BuildReturns (f q x) fun q' => q'.openings = q.openings ∧ ∀ r ∈ q.gives, r ∈ q'.gives) :
    ∀ (xs : List β) (q : Pool),
      BuildReturns (xs.foldlM f q) fun q' => q'.openings = q.openings ∧ ∀ r ∈ q.gives, r ∈ q'.gives
  | [], _ => BuildReturns.pure ⟨rfl, fun _ => id⟩
  | x :: xs, q => by
    rw [List.foldlM_cons]
    exact (each q x).bind fun q₁ ⟨o₁, g₁⟩ => ⟨fun run =>
      let ⟨o₂, g₂⟩ := (fold_fields each xs q₁).run run
      ⟨o₂.trans o₁, fun r hr => g₂ r (g₁ r hr)⟩⟩

private theorem unit_fields (q : Pool) (node : Node) :
    BuildReturns (q.unit node) fun q' => q'.openings = q.openings ∧ ∀ r ∈ q.gives, r ∈ q'.gives := by
  unfold Pool.unit
  exact (BuildReturns.any _).bind fun _ _ => (BuildReturns.any _).bind fun _ _ => (BuildReturns.any _).bind fun _ _ =>
    (BuildReturns.any _).bind fun _ _ => (BuildReturns.any _).bind fun _ _ => (BuildReturns.any _).bind fun _ _ =>
    (give_fields _ _).bind fun _ h₁ => (take_fields _ _).bind fun _ h₂ => (BuildReturns.any _).bind fun _ _ =>
    (take_fields _ _).bind fun _ h₃ => BuildReturns.pure ⟨by simp only [h₃.2.1, h₂.2.1, h₁.2.1],
      fun r hr => by rw [h₃.2.2, h₂.2.2]; exact h₁.2.2 r hr⟩

private theorem free_fields (q : Pool) (hint : Hint) :
    BuildReturns (q.free hint) fun q' => q'.openings = q.openings ∧ ∀ r ∈ q.gives, r ∈ q'.gives := by
  unfold Pool.free
  exact (BuildReturns.any _).bind fun _ _ => (BuildReturns.any _).bind fun _ _ => (BuildReturns.any _).bind fun _ _ =>
    ⟨fun run => let ⟨_, o, g⟩ := (give_fields _ _).run run; ⟨o, g⟩⟩

private theorem sink_fields (q : Pool) (hint : Hint) :
    BuildReturns (q.sink hint) fun q' => q'.openings = q.openings ∧ ∀ r ∈ q.gives, r ∈ q'.gives := by
  unfold Pool.sink
  exact (BuildReturns.any _).bind fun _ _ => (BuildReturns.any _).bind fun _ _ =>
    ⟨fun run => let ⟨_, o, g⟩ := (take_fields _ _).run run; ⟨o, fun r hr => g ▸ hr⟩⟩

/-- `Pool.close` keeps the openings, and each word of each record that the pool gives before it is a covered word
after it, a word of a source record of its shuffle. -/
theorem Pool.close_covers {s t : Builder} {p q : Pool} {sizes : Sizes} (run : (p.close sizes).run s = some (q, t)) :
    q.openings = p.openings ∧ ∀ j, GiveWord p j → CoveredWord t j := by
  dsimp only [Pool.close] at run
  obtain ⟨_, s₁, -, r₁⟩ := build_bind run
  obtain ⟨_, s₂, -, r₂⟩ := build_bind r₁
  obtain ⟨_, s₃, -, r₃⟩ := build_bind r₂
  obtain ⟨p₁, s₄, h₁, r₄⟩ := build_bind r₃
  obtain ⟨p₂, s₅, h₂, r₅⟩ := build_bind r₄
  obtain ⟨p₃, s₆, h₃, r₆⟩ := build_bind r₅
  obtain ⟨_, s₇, -, r₇⟩ := build_bind r₆
  obtain ⟨_, s₈, -, r₈⟩ := build_bind r₇
  obtain ⟨_, s₉, -, r₉⟩ := build_bind r₈
  obtain ⟨_, s₁₀, sh, r₁₀⟩ := build_bind r₉
  obtain ⟨_, s₁₁, loop, done⟩ := build_bind r₁₀
  cases done
  obtain ⟨o₁, g₁⟩ := (fold_fields unit_fields _ _).run h₁
  obtain ⟨o₂, g₂⟩ := (fold_fields free_fields _ _).run h₂
  obtain ⟨o₃, g₃⟩ := (fold_fields sink_fields _ _).run h₃
  have G : RecordingGrowth s₁₀ t := (show KeepsPorts _ from keepPorts_for (m := Build) _ _ fun _ _ =>
    KeepsPorts.bind (KeepsPorts.assertEq _ _) fun _ => KeepsPorts.bind (KeepsPorts.assertEq _ _) fun _ =>
      KeepsPorts.pure _).eq loop
  exact ⟨o₃.trans (o₂.trans o₁), fun j ⟨r, hr, x, hx, hj⟩ =>
    G.covered (shuffle_sources sh (Array.mem_toList_iff.mpr (g₃ r (g₂ r (g₁ r hr)))) hx j hj)⟩

theorem walk_foldlM {α β : Type} {f : β → α → Walk β} (I : β → Builder → Prop) (J : α → β → Prop)
    (step : ∀ y x {t s u b z}, I y s → ((f y x).run t).run s = some ((z, u), b) →
      I z b ∧ J x z ∧ ∀ x', J x' y → J x' z) :
    ∀ (xs : List α) {init : β} {t s u b z}, I init s → ((xs.foldlM f init).run t).run s = some ((z, u), b) →
      I z b ∧ (∀ x', J x' init → J x' z) ∧ ∀ x ∈ xs, J x z
  | [], _, _, _, _, _, _, h, run => by cases run; exact ⟨h, fun _ => id, fun _ h => nomatch h⟩
  | x :: xs, init, t, s, u, b, z, h, run => by
    rw [List.foldlM_cons] at run
    obtain ⟨y, t₁, b₁, first, rest⟩ := walk_bind run
    obtain ⟨hy, jx, keep⟩ := step init x h first
    obtain ⟨hz, keep', each⟩ := walk_foldlM I J step xs hy rest
    exact ⟨hz, fun x' j => keep' x' (keep x' j), fun x' hx' => (List.mem_cons.mp hx').elim
      (fun e => e ▸ keep' x jx) (each x')⟩

theorem walk_guard {p : Prop} [Decidable p] {t u : Transcript} {s b : Builder} {x : Unit}
    (run : ((guard p : Walk Unit).run t).run s = some ((x, u), b)) : b = s := by
  by_cases h : p
  · simp only [guard, h, ↓reduceIte] at run; cases run; rfl
  · simp [guard, h, StateT.run_failure, Option.failure_eq_none] at run

theorem walk_option {α : Type} {o : Option α} {t u : Transcript} {s b : Builder} {x : α}
    (run : ((liftM o : Walk α).run t).run s = some ((x, u), b)) : b = s := by
  cases o <;> cases run
  rfl

/-- At the end of `verifyWhir` on the pool the pool has an opening of the height of each level whose activity is not
the constant zero, and each cell word of each height entry of each recorded opening whose height one-hot has two
entries or more reaches a covered word through the gates, where the weight program extends the recording and the
entries of the height one-hots of the ladder are allocated. -/
theorem verifyWhirU_heights (opening : Universal.Opening) {s b : Builder} {t u : Transcript}
    {r : List Val × Universal.Merkle.Pool} (basis : ∀ p, KeepsPorts (opening.basis p))
    (heights : ∀ slot ∈ opening.ladder.levels, OneHotBound slot.height s)
    (run : ((Universal.Whir.verifyWhir Universal.Merkle.openings opening).run t).run s = some ((r, u), b)) :
    (∀ slot ∈ opening.ladder.levels, slot.active ≠ .constant 0 → ∃ o ∈ r.2.openings, o.tree.height = slot.height) ∧
      ∀ o ∈ r.2.openings, 2 ≤ o.tree.height.entries.length → ∀ x ∈ o.tree.height.entries, ∀ c ∈ x.cells,
        ∀ i ∈ c.toList, Reaches b (CoveredWord b) i := by
  dsimp only [Universal.Whir.verifyWhir] at run
  obtain ⟨_, t₁, b₁, g, r₁⟩ := walk_bind run
  cases walk_guard g
  obtain ⟨⟨state, pool⟩, t₂, b₂, levels, r₂⟩ := walk_bind r₁
  clear run r₁
  obtain ⟨⟨G₂, reach₂⟩, -, opened⟩ := walk_foldlM
    (fun (y : FoldState × Pool) c => RecordingGrowth s c ∧ HeightsReach y.2 c)
    (fun k y => ∀ slot, opening.ladder.levels[k]? = some slot → slot.active ≠ .constant 0 →
      ∃ o ∈ y.2.openings, o.tree.height = slot.height)
    (fun _ _ _ _ _ _ _ ⟨G, h⟩ step =>
      let ⟨G', keep, added, h'⟩ := levelU_heights (fun slot m => oneHot_grow (heights slot m) G) h step
      ⟨⟨growth G G', h'⟩, added, fun _ j slot e a => let ⟨o, ho, same⟩ := j slot e a; ⟨o, keep o ho, same⟩⟩)
    _ ⟨growthInvariant.refl _, HeightsReach.empty _⟩ levels
  obtain ⟨_, t₃, b₃, last, r₃⟩ := walk_bind r₂
  obtain ⟨_, t₄, b₄, hsizes, r₄⟩ := walk_bind r₃
  cases walk_option hsizes
  obtain ⟨closed, t₅, b₅, close, done⟩ := walk_bind r₄
  cases done
  have G₃ : RecordingGrowth b₂ b₃ := (lastU_effect state opening basis t₂).eq last
  obtain ⟨openings, covers⟩ := Pool.close_covers (lift_run close).1
  have G₅ : RecordingGrowth b₃ b := (Pool.close_ports _ _).eq (lift_run close).1
  refine ⟨fun slot hslot active => ?_, fun o ho two x hx c hc i hi => ?_⟩
  · obtain ⟨k, hk, e⟩ := List.getElem_of_mem hslot
    obtain ⟨o, ho, same⟩ := opened k (List.mem_range.mpr hk) slot (by rw [← e]; exact List.getElem?_eq_getElem hk)
      active
    exact ⟨o, openings ▸ ho, same⟩
  exact ((reach₂ o (openings ▸ ho) two x hx c hc i hi).giveGrow G₃ fun _ => id).move G₅.gates fun j hj =>
    .here (hj.elim (covers j) G₅.covered)

/-- A word that reaches a covered word through the gates of a builder that is ready for the finisher is allocated, and
it keeps a compact address or is a two-use product output. -/
theorem Reaches.coveredAddress {b : Builder} (hb : ForestReady b) (ready : FinishReady b) {i : Word}
    (r : Reaches b (CoveredWord b) i) : i < b.parent.size ∧ (Addressable b i ∨ twoUseProduct b i) := by
  have bound : i < b.parent.size := by
    cases r with
    | here h => exact (h.address ready).1
    | gate emitted _ word =>
      refine ready.slots i (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨_, Array.mem_toList_iff.mpr emitted, ?_⟩))))
      simpa only [gateSlots] using word
  exact ⟨bound, r.address_or_product hb bound⟩

theorem two_of_drop {l : List Val} {x : Val} (h : x ∈ l.drop 1) : 2 ≤ l.length := by
  have := List.length_pos_of_mem h
  simp only [List.length_drop] at this
  omega

/-- At a builder that extends the recording of `verifyWhir` on the pool and is ready for the finisher, each cell word
of each height entry after entry 0 of each recorded opening, and of each level whose activity is not the constant
zero, is allocated, and it keeps a compact address or is a two-use product output. -/
theorem verifyWhirU_heightAddresses (opening : Universal.Opening) {s b e : Builder} {t u : Transcript}
    {r : List Val × Universal.Merkle.Pool} (basis : ∀ p, KeepsPorts (opening.basis p))
    (heights : ∀ slot ∈ opening.ladder.levels, OneHotBound slot.height s)
    (run : ((Universal.Whir.verifyWhir Universal.Merkle.openings opening).run t).run s = some ((r, u), b))
    (g : RecordingGrowth b e) (he : ForestReady e) (ready : FinishReady e) :
    (∀ o ∈ r.2.openings, ∀ x ∈ o.tree.height.entries.drop 1, ∀ c ∈ x.cells, ∀ i ∈ c.toList,
      i < e.parent.size ∧ (Addressable e i ∨ twoUseProduct e i)) ∧
    ∀ slot ∈ opening.ladder.levels, slot.active ≠ .constant 0 → ∀ x ∈ slot.height.entries.drop 1, ∀ c ∈ x.cells,
      ∀ i ∈ c.toList, i < e.parent.size ∧ (Addressable e i ∨ twoUseProduct e i) := by
  obtain ⟨opened, reach⟩ := verifyWhirU_heights opening basis heights run
  have each : ∀ o ∈ r.2.openings, ∀ x ∈ o.tree.height.entries.drop 1, ∀ c ∈ x.cells, ∀ i ∈ c.toList,
      i < e.parent.size ∧ (Addressable e i ∨ twoUseProduct e i) := fun o ho x hx c hc i hi =>
    Reaches.coveredAddress he ready ((reach o ho (two_of_drop hx) x (List.mem_of_mem_drop hx) c hc i hi).move
      g.gates fun _ h => .here (g.covered h))
  refine ⟨each, fun slot hslot active x hx => ?_⟩
  obtain ⟨o, ho, same⟩ := opened slot hslot active
  exact each o ho x (same ▸ hx)

end VerifierCircuit.Proof
