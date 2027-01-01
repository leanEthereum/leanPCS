module

public import VerifierCircuit.Proof.PoolEmptyLevelPorts
public import VerifierCircuit.Proof.PoolEmptyQueries
public import VerifierCircuit.Proof.PoolEmptyRows
public import VerifierCircuit.Proof.FinishUReadyLadder
public import VerifierCircuit.Proof.WhirLevelUKeptOpen
import VerifierCircuit.Proof.FinishFrontCoverage

/-! # A level at the hints of the empty proof

A level keeps the values, ends allocated and keeps the transcript of the empty proof, and the pool after it holds the
trees of the levels of the class below `k + 1` (`level_empty`). Its query slots read below `2 ^ height` at the height
that the one-hot of the level reads, and the slots past the query count of the class read as slot 0
(`queries_values`). The rows of its tree add the level to the pool (`rows_emptyPool`), and its end returns the pool.
A level whose activity is the constant zero keeps the pool (`level_zeroActive`), so each level has an activity that is
not the constant zero.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit.Universal.Whir (levelWeights)

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- Each class of the ladder has a positive query count at each of its levels. -/
theorem LadderShape.queries_pos {ladder : Ladder} (shape : LadderShape ladder) {c : Config}
    (hc : c ∈ ladder.configs.flatten) {k : ℕ} (hk : k < c.folds.length) : 0 < c.queries[k]! := by
  have hkl : k < c.levels.length := by simpa [Config.folds] using hk
  obtain ⟨r, -, hlad⟩ := shape.stock c hc
  have := (ladder_levels hlad).2 _ (List.getElem_mem hkl)
  simpa [Config.queries, List.getElem!_eq_getElem?_getD, hkl] using this

/-- A run of level `k` reads its slot. -/
private theorem level_slot {state : FoldState} {pool : Universal.Merkle.Pool} {ladder : Ladder} {k : ℕ}
    {t u : Transcript} {s b : Builder} {r : FoldState × Universal.Merkle.Pool}
    (run : ((FoldState.level state Universal.Merkle.openings pool ladder k).run t).run s = some ((r, u), b)) :
    ∃ slot, ladder.levels[k]? = some slot := by
  cases h : ladder.levels[k]? with
  | some slot => exact ⟨slot, rfl⟩
  | none =>
    unfold FoldState.level at run
    obtain ⟨_, _, _, -, rest⟩ := seqWalk run
    obtain ⟨_, _, _, read, -⟩ := seqWalk rest
    rw [h] at read
    cases read

/-- At the hints of the empty proof level `k` keeps the values, ends allocated and keeps the transcript that reads and
has no proof byte left, and the pool after it holds the trees of the levels of the class below `k + 1`. -/
theorem level_empty {s₀ s : Builder} {t : Transcript} (hs : Allocated s) (cursor : EmptyCursor s t)
    (keeps : Keeps s₀ s) {ladder : Ladder} (shape : LadderShape ladder) (cells : LadderBound ladder s₀)
    (nonzero : ∀ slot ∈ ladder.levels, slot.active ≠ .constant 0)
    {c : Config} (hc : c ∈ ladder.configs.flatten) (reads : LadderReads (hints s₀) ladder c)
    (values : ∀ i slot, ladder.levels[i]? = some slot → i < c.folds.length → slot.height.value = classHeight c i)
    (lanes : OneHotReads (hints s₀) ladder.lanes ladder.lanes.value)
    {k : ℕ} {state : FoldState} (hroot : Bounded state.root s) {pool : Universal.Merkle.Pool}
    (hpool : EmptyPool c ladder.levels k pool s) :
    ∀ {r : FoldState × Universal.Merkle.Pool} {u : Transcript} {b : Builder},
      ((FoldState.level state Universal.Merkle.openings pool ladder k).run t).run s = some ((r, u), b) →
      Keeps s b ∧ Allocated b ∧ EmptyCursor b u ∧ EmptyPool c ladder.levels (k + 1) r.2 b := by
  intro r u b run
  obtain ⟨top, htop, length, -⟩ := shape.top
  obtain ⟨slot, hslot⟩ := level_slot run
  have hk : k < ladder.levels.length := (List.getElem?_eq_some_iff.mp hslot).1
  have hkt : k < top.folds.length := length ▸ hk
  have hcount : top.folds[k]? = some top.folds[k] := List.getElem?_eq_getElem hkt
  have hmem := List.mem_of_getElem? hslot
  obtain ⟨hactive, -, -, hheight, hsamples, hqueries, -, -⟩ := cells.2.2.2.1 slot hmem
  have at₀ := reads.levels k slot hslot
  rw [level_eq htop hslot hcount, levelWalk_head] at run
  obtain ⟨h, u₁, b₁, head, rest⟩ := seqWalk run
  obtain ⟨factors, uw, bw, weights, afterWeights⟩ := seqWalk rest
  obtain ⟨opened, u₂, b₂, rows, last⟩ := seqWalk afterWeights
  -- The head is the front, the query slots and the back.
  rw [levelHead_front] at head
  obtain ⟨f, t₂, s₂, front, rest₁⟩ := seqWalk head
  obtain ⟨positions, t₃, s₃, queries, back⟩ := seqWalk rest₁
  obtain ⟨k₂, hs₂, c₂⟩ := levelFront_empty _ _ _ hs cursor front
  obtain ⟨k₃, hs₃, c₃⟩ := queries_empty _ _ hs₂ c₂ queries
  obtain ⟨k₁, hb₁, c₁⟩ := levelBack_empty _ _ _ hs₃ c₃ back
  have hpositions : h.positions = positions := (WalkReturns.skip _ fun _ => WalkReturns.skip _ fun _ =>
    WalkReturns.pure rfl : WalkReturns _ (·.positions = positions)).run back
  -- The height that the one-hot of the level reads is the height of the class where the class has the level.
  obtain ⟨height, hreads, hclass⟩ : ∃ height, OneHotReads (hints s₀) slot.height height ∧
      (k < c.folds.length → height = classHeight c k) := by
    by_cases hkc : k < c.folds.length
    · exact ⟨_, at₀.height hkc, fun _ => rfl⟩
    · obtain ⟨height, h⟩ := at₀.anyHeight
      exact ⟨height, h, fun h' => absurd h' hkc⟩
  have deep : height < 64 := by have := shape.heights slot hmem; have := hreads.2.1; omega
  have s₀₂ := keeps.trans k₂
  obtain ⟨-, bound₃, length₃, small₃, copies₃⟩ := queries_values hs₂ (first := f.2.2.2.2)
    ⟨fun x hx => valBound_grow (hheight x hx) s₀₂.size, listBound_grow hsamples s₀₂.size,
      listBound_grow hqueries s₀₂.size⟩ (shape.counts slot hmem).symm (hreads.agrees hheight s₀₂.hints)
    (by rw [← at₀.queries]; exact List.map_congr_left fun v hv => eval_agrees (hqueries v hv) s₀₂.hints)
    deep.le (shape.slots slot hmem).1 queries
  -- The rows of the tree add the level to the pool.
  obtain ⟨kw, hbw, cw⟩ := step_empty
    (keepPorts_lift (inv := allocatedKept) (levelWeights_ports (inv := allocatedKept) ..))
    (WalkPost.liftBuild fun h _ => h) hb₁ c₁ weights
  have s₁ := k₂.trans (k₃.trans (k₁.trans kw))
  have s₀₁ := keeps.trans s₁
  have same (p : Val) (hp : p ∈ positions) : eval (hints bw) p = eval (hints s₃) p :=
    eval_agrees (bound₃ p hp) (k₁.trans kw).hints
  subst hpositions
  let width := 3 * 2 ^ top.folds[k]
  let rowWords := if k = 0 then ladder.lanes else (⟨width, width, [.constant 1]⟩ : OneHot)
  have bound : OneHotBound rowWords bw := by
    unfold rowWords
    split
    · exact cells.2.2.1.grow s₀₁.size
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact constant_bound _ _
  have rowAt : OneHotReads (hints bw) rowWords rowWords.value := by
    unfold rowWords
    split
    · exact lanes.agrees cells.2.2.1 s₀₁.hints
    · simp [OneHotReads, indicator, eval_constant]
  obtain ⟨k₄, hb₂, c₄, pool₂⟩ := rows_emptyPool (tree := ⟨k, state.root, slot.height, slot.active⟩)
    hbw cw hslot (hpool.keep s₁) rfl
    (by have := shape.numbers; omega) (hroot.grow s₁.size) (valBound_grow hactive s₀₁.size) (nonzero slot hmem)
    (fun x hx => valBound_grow (hheight x hx) s₀₁.size)
    (by rw [eval_agrees hactive s₀₁.hints]; exact at₀.active) (hreads.agrees hheight s₀₁.hints) deep
    (fun hkc => ⟨hclass hkc, (values k slot hslot hkc).trans (hclass hkc).symm, shape.queries_pos hc hkc,
      (shape.levels k slot hslot c hc hkc).1⟩)
    length₃ (fun e => (shape.slots slot hmem).1 (List.length_eq_zero_iff.mp (length₃ ▸ e ▸ rfl)))
    (fun p hp => by rw [same p hp]; exact small₃ p hp)
    (fun hkc p hp q hq => by
      rw [same p (List.mem_of_mem_drop hp), same q (List.mem_of_mem_head? hq)]
      exact copies₃ p (by simpa [hkc] using hp) q hq)
    bound rowAt (rowFold_kept (inv := allocatedKept) k factors) rows
  -- The end returns the pool.
  obtain ⟨k₅, hb, cb⟩ := levelEnd_empty _ _ _ _ _ _ _ _ _ _ _ _ _ hb₂ c₄ last
  have pool_eq := (levelEnd_pool _ _ _ _ _ _ _ _ _ _ _ _ _).run last
  exact ⟨s₁.trans (k₄.trans k₅), hb, cb, pool_eq ▸ pool₂.keep k₅⟩

end VerifierCircuit.Proof
