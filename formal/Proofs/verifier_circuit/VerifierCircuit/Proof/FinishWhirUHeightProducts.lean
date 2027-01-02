module

public import VerifierCircuit.Proof.FinishWhirUHeightProductsOpening
import VerifierCircuit.Proof.FinishWhirUProduct
import VerifierCircuit.Proof.FinishWhirUHeights
import VerifierCircuit.Proof.PoolEmptyLevelPorts
import VerifierCircuit.Proof.FinishWhirUPortsLast
import VerifierCircuit.Proof.FinishPoolReady
import Batteries.Control.Lemmas

/-! # The height entries after entry 0 of the levels of WHIR on the pool keep compact addresses

Each opening of WHIR on the pool keeps `HeightProductsReach` (`open_heightProducts`), and so do the rows of each level
(`rows_heightProducts`) and each level (`levelU_heightProducts`). At the end of `verifyWhir` on the pool each cell word
of each height entry after entry 0 of each recorded opening has a scale gate whose output reaches a covered word
(`verifyWhirU_heightProductsReach`). Where the recording keeps two cached words in one copy class only in the class of
word 0 (`Pins.Separate`), the second operand of a scale gate is not one after the copy, because its first word is a
cached word of a value other than one. So `fuse` keeps the wire of each such word, also of a two-use product output,
and each of these words keeps a compact address (`verifyWhirU_heightProducts`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Merkle
open Spec.VerifierCircuit.Universal.Whir (Ladder FoldState)
open Pins.Front (walk_bind lift_run)
attribute [local instance] growthInvariant

/-- An opening of an active tree on the walk extends the recording and keeps `HeightProductsReach`. -/
theorem open_heightProducts {s b : Builder} {t u : Transcript} {pool : Pool} {tree : Tree} {queries : List Val}
    {rowWords : OneHot} {fold : List Word → Build Val} {out : List Val × Pool}
    (hf : ∀ ws, KeepsPorts (fold ws)) (active : tree.active ≠ .constant 0) (height : OneHotBound tree.height s)
    (h : HeightProductsReach pool s)
    (run : ((«open» pool tree queries rowWords fold).run t).run s = some ((out, u), b)) :
    RecordingGrowth s b ∧ HeightProductsReach out.2 b := by
  refine ⟨(open_ports pool tree queries rowWords fold hf t).eq run, ?_⟩
  unfold «open» at run
  obtain ⟨⟨es, pool₁⟩, t₁, b₁, read, rest⟩ := walk_bind run
  obtain ⟨rfl, -, e⟩ := entries_run read
  have openings : pool₁.openings = pool.openings := (congrArg Pool.openings e).trans rfl
  have gives : pool₁.gives = pool.gives := (congrArg Pool.gives e).trans rfl
  exact opening_heightProducts hf active height
    (h.grow (growthInvariant.refl _) (fun o ho => openings ▸ ho) fun r hr => gives ▸ hr) (lift_run rest).1

/-- The rows of a level extend the recording and keep `HeightProductsReach`. -/
theorem rows_heightProducts {s b : Builder} {t u : Transcript} {pool : Pool} {tree : Tree} {positions : List Val}
    {rowWords : OneHot} {fold : List Word → Build Val} {out : List Val × Pool}
    (hf : ∀ ws, KeepsPorts (fold ws)) (height : OneHotBound tree.height s) (h : HeightProductsReach pool s)
    (run : ((Universal.Whir.rows Universal.Merkle.openings pool tree positions rowWords fold).run t).run s =
      some ((out, u), b)) :
    RecordingGrowth s b ∧ HeightProductsReach out.2 b := by
  unfold Universal.Whir.rows at run
  by_cases one : tree.active = .constant 1
  · rw [one, switched_one] at run
    exact open_heightProducts hf (by rw [one]; simp [Val.constant]) height h run
  by_cases zero : tree.active = .constant 0
  · rw [zero, switched_zero] at run
    cases run
    exact ⟨growthInvariant.refl _, h⟩
  obtain ⟨y, v, c, sp, d, hr, hs, ho, rfl⟩ := switched_run one zero run
  obtain ⟨_, _, step, -⟩ := readIf_step hr
  obtain ⟨Gc, hc⟩ := open_heightProducts hf zero height h step
  have Gd : RecordingGrowth c d := (Mux.sponge_ports _ _ _).eq hs
  have Gb : RecordingGrowth d b := (show KeepsPorts _ from Mux.prod_ports
    (Mux.list_ports fun x y => Mux.val_ports x _ y) (fun x _ => PortActions.pure x) y _).eq ho
  rw [mux_pool ho]
  exact ⟨growth Gc (growth Gd Gb), hc.grow (growth Gd Gb) (fun _ => id) fun _ => id⟩

/-- Level `k` of WHIR on the pool extends the recording and keeps `HeightProductsReach`, where the entries of the
height one-hots of the ladder are allocated. -/
theorem levelU_heightProducts {s b : Builder} {t u : Transcript} {state : FoldState} {pool : Pool} {ladder : Ladder}
    {k : Nat} {out : FoldState × Pool} (heights : ∀ slot ∈ ladder.levels, OneHotBound slot.height s)
    (h : HeightProductsReach pool s)
    (run : ((state.level Universal.Merkle.openings pool ladder k).run t).run s = some ((out, u), b)) :
    RecordingGrowth s b ∧ HeightProductsReach out.2 b := by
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
  obtain ⟨G₂, reach⟩ := rows_heightProducts (fun ws => rowFold_kept k factors ws)
    (oneHot_grow (heights slot (List.mem_of_getElem? hslot)) G₁) (h.grow G₁ (fun _ => id) fun _ => id) rows
  have G₃ : RecordingGrowth b₂ b := ((levelEnd_ports ..) t₂).eq rest
  rw [(levelEnd_pool ..).run rest]
  exact ⟨growth G₁ (growth G₂ G₃), reach.grow G₃ (fun _ => id) fun _ => id⟩

/-- At the end of `verifyWhir` on the pool each cell word of each height entry after entry 0 of each recorded opening
has a scale gate whose output reaches a covered word, where the weight program extends the recording and the entries
of the height one-hots of the ladder are allocated. -/
theorem verifyWhirU_heightProductsReach (opening : Universal.Opening) {s b : Builder} {t u : Transcript}
    {r : List Val × Universal.Merkle.Pool} (basis : ∀ p, KeepsPorts (opening.basis p))
    (heights : ∀ slot ∈ opening.ladder.levels, OneHotBound slot.height s)
    (run : ((Universal.Whir.verifyWhir Universal.Merkle.openings opening).run t).run s = some ((r, u), b)) :
    ∀ o ∈ r.2.openings, ∀ x ∈ o.tree.height.entries.drop 1, ∀ c ∈ x.cells, ∀ i ∈ c.toList,
      ScaledRead b (CoveredWord b) i := by
  dsimp only [Universal.Whir.verifyWhir] at run
  obtain ⟨_, t₁, b₁, g, r₁⟩ := walk_bind run
  cases walk_guard g
  obtain ⟨⟨state, pool⟩, t₂, b₂, levels, r₂⟩ := walk_bind r₁
  clear run r₁
  obtain ⟨⟨-, reach₂⟩, -, -⟩ := walk_foldlM
    (fun (y : FoldState × Pool) c => RecordingGrowth s c ∧ HeightProductsReach y.2 c) (fun _ _ => True)
    (fun _ _ _ _ _ _ _ ⟨G, h⟩ step =>
      let ⟨G', h'⟩ := levelU_heightProducts (fun slot m => oneHot_grow (heights slot m) G) h step
      ⟨⟨growth G G', h'⟩, trivial, fun _ _ => trivial⟩)
    _ ⟨growthInvariant.refl _, HeightProductsReach.empty _⟩ levels
  obtain ⟨_, t₃, b₃, last, r₃⟩ := walk_bind r₂
  obtain ⟨_, t₄, b₄, hsizes, r₄⟩ := walk_bind r₃
  cases walk_option hsizes
  obtain ⟨closed, t₅, b₅, close, done⟩ := walk_bind r₄
  cases done
  have G₃ : RecordingGrowth b₂ b₃ := (lastU_effect state opening basis t₂).eq last
  obtain ⟨openings, covers⟩ := Pool.close_covers (lift_run close).1
  have G₅ : RecordingGrowth b₃ b := (Pool.close_ports _ _).eq (lift_run close).1
  intro o ho x hx c hc i hi
  exact ((reach₂ o (openings ▸ ho) x hx c hc i hi).giveGrow G₃ fun _ => id).move G₅ fun j hj =>
    .here (hj.elim (covers j) G₅.covered)

/-- The second operand of a scale gate is not one after the copy, where two cached words share a copy class only in
the class of word 0. -/
theorem ScaledRead.factor {b : Builder} (ready : FinishReady b) (separate : Pins.Separate b) {g : Gate} {k : UInt64}
    (k1 : k ≠ 1) (cached : b.constants[k]? = some g.b[0]) : g.b.map (copyRepresentative b) ≠ oneExt := by
  intro h
  have pin := ready.allocated.pin k _ cached
  have first : root b.parent g.b[0] = 1 := by
    rw [← root_parent ready.downward _ (ready.allocated.size ▸ pin.1)]
    simpa [oneExt] using congrArg (·[0]) h
  have one : root b.parent 1 = 1 := by rw [← first, Pins.root_root]
  have same := separate k 1 _ 1 cached ready.one (first.trans one.symm) (by rw [first]; decide)
  exact k1 (pin.2.symm.trans (same ▸ ready.allocated.one))

/-- At a builder that extends the recording of `verifyWhir` on the pool, is ready for the finisher and keeps two cached
words in one copy class only in the class of word 0, each cell word of each height entry after entry 0 of each level
whose activity is not the constant zero is allocated and keeps a compact address. -/
theorem verifyWhirU_heightProducts (opening : Universal.Opening) {s b e : Builder} {t u : Transcript}
    {r : List Val × Universal.Merkle.Pool} (basis : ∀ p, KeepsPorts (opening.basis p))
    (heights : ∀ slot ∈ opening.ladder.levels, OneHotBound slot.height s)
    (run : ((Universal.Whir.verifyWhir Universal.Merkle.openings opening).run t).run s = some ((r, u), b))
    (g : RecordingGrowth b e) (he : ForestReady e) (ready : FinishReady e) (separate : Pins.Separate e) :
    ∀ slot ∈ opening.ladder.levels, slot.active ≠ .constant 0 → ∀ x ∈ slot.height.entries.drop 1, ∀ c ∈ x.cells,
      ∀ i ∈ c.toList, i < e.parent.size ∧ Addressable e i := by
  intro slot hslot active x hx c hc i hi
  obtain ⟨o, ho, same⟩ := (verifyWhirU_heights opening basis heights run).1 slot hslot active
  obtain ⟨gate, emitted, read, ⟨k, k1, cached⟩, out⟩ :=
    (verifyWhirU_heightProductsReach opening basis heights run o ho x (same ▸ hx) c hc i hi).move g
      fun _ h => .here (g.covered h)
  have word : i ∈ gateSlots gate := by simp only [gateSlots, List.mem_append]; exact .inl (.inl (.inl read))
  have bound := (Reaches.coveredAddress he ready (.gate emitted out word)).1
  exact ⟨bound, Reaches.address_of_operand he emitted (out.toClass ready) (.inl read) bound
    (ScaledRead.factor ready separate k1 cached)⟩

end VerifierCircuit.Proof
