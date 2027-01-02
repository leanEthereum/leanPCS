module

public import VerifierCircuit.Proof.FinishWhirUFinalRound
public import VerifierCircuit.Proof.FinishWhirUReadyLast
import VerifierCircuit.Proof.FinishWhirUClassesReach
import Batteries.Control.Lemmas

/-! # The weight of the terminal check is not the constant 0

The challenges of WHIR are new samples or selections of new samples. So each coordinate of the point of the terminal
check is the constant 0 or has new cells without an offset (`Fresh`), and selections keep this (`Ladder.select_fresh`).
At such a point the stacked basis ends with a new gate (`BasisNew`). The glued claims read only older values, so they
give the constant 0, cells older than the basis or cells past it (`Split`). So their sum, the weight, is not the
constant 0 (`terminalWeight_nonzero`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config FoldState Ladder)
attribute [local instance] unitsInvariant

/-- The value is the constant 0, or it has cells whose first limb is at least `n` and no offset. -/
def Fresh (n : Nat) (v : Val) : Prop := v = .constant 0 ∨ v.offset = 0 ∧ ∃ X, v.cells = some X ∧ n ≤ X[0]

/-- At each point of fresh coordinates the basis gives the bounded cells of a gate output past the start of the call.
-/
def BasisNew (basis : Weight) (n : Nat) : Prop :=
  ∀ {q b : Builder} {x : List Val} {B : Val}, FinishReady q → n ≤ q.values.size → ListBound x q →
    (∀ v ∈ x, Fresh n v) → (basis x).run q = some (B, b) → ∃ X, B.cells = some X ∧ q.values.size ≤ X[0] ∧ Bounded X b

/-- The weight of the terminal check of `FoldState.last` at the final challenges `tail`. -/
def terminalWeight (state : FoldState) (opening : Universal.Opening) (tail : List Val) : Build Val := do
  let classPoint := fun (c : Config) => state.folds.take c.folds.sum ++ tail.take (c.logN - c.folds.sum)
  let point ← opening.ladder.select classPoint
  let rotated ← opening.ladder.select fun c => (classPoint c).rotateLeft c.folds[0]!
  let basis ← opening.basis rotated
  let glued ← state.glued.foldlM (fun (acc : Val) g => do acc.add (← g.atPoint point)) (.constant 0)
  basis.add glued

/-- From a ready builder with a bounded ladder and fold state, at bounded final challenges, where the folds and the
final challenges are fresh at `n`, the weight of the terminal check is not the constant 0. -/
def TerminalWeight (opening : Universal.Opening) (n : Nat) : Prop :=
  ∀ {state : FoldState} {tail : List Val} {w : Val} {s b : Builder}, FinishReady s →
    LadderBound opening.ladder s → FoldBoundU state s → ListBound tail s → n ≤ s.values.size →
    (∀ v ∈ state.folds ++ tail, Fresh n v) → (terminalWeight state opening tail).run s = some (w, b) →
    w ≠ .constant 0

theorem fresh_iff {n : Nat} {v : Val} : Fresh n v ↔ v.offset = 0 ∧ ∀ X, v.cells = some X → n ≤ X[0] := by
  obtain ⟨c, k⟩ := v
  cases c <;> simp [Fresh, Val.constant, eq_comm]

theorem Fresh.mono {n m : Nat} {v : Val} (h : Fresh n v) (le : m ≤ n) : Fresh m v :=
  fresh_iff.mpr ⟨(fresh_iff.mp h).1, fun X e => le.trans ((fresh_iff.mp h).2 X e)⟩

theorem fresh_zero {n : Nat} : Fresh n (.constant 0) := .inl rfl

private theorem sizeAdd {a c v : Val} {s t : Builder} (run : (a.add c).run s = some (v, t)) :
    s.values.size ≤ t.values.size :=
  (KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.add _ _) run).1.size

private theorem sizeMul {a c v : Val} {s t : Builder} (run : (a.mul c).run s = some (v, t)) :
    s.values.size ≤ t.values.size :=
  (KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.mul _ _) run).1.size

/-- A sum of fresh values is fresh. -/
theorem freshAdd {n : Nat} {a c : Val} {s : Builder} (le : n ≤ s.values.size) (ha : Fresh n a) (hc : Fresh n c) :
    StateStep (fun _ => True) s (a.add c) fun v _ => Fresh n v := by
  constructor; intro v t _ run
  rw [fresh_iff] at ha hc ⊢
  refine ⟨trivial, sizeAdd run, by rw [(add_offset a c).run run, ha.1, hc.1, add_zero], fun X hX => ?_⟩
  rcases add_cases run with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, P, -, -, -, e, -, fresh, -⟩
  · exact ha.2 X (e.symm.trans hX)
  · exact hc.2 X (e.symm.trans hX)
  · simp [e] at hX
  · rw [e] at hX; cases hX; exact le.trans fresh

/-- A product with a fresh value is fresh. -/
theorem freshMul {n : Nat} {a c : Val} {s : Builder} (le : n ≤ s.values.size) (hc : Fresh n c) :
    StateStep (fun _ => True) s (a.mul c) fun v _ => Fresh n v := by
  constructor; intro v t _ run
  rw [fresh_iff] at hc ⊢
  refine ⟨trivial, sizeMul run, (mul_offset_zero a c (.inr hc.1)).run run, fun X hX => ?_⟩
  rcases mul_cases run with ⟨e, -⟩ | ⟨-, one, -⟩ | ⟨-, -, e⟩ | ⟨P, e, fresh, -⟩
  · simp [e] at hX
  · simp [hc.1] at one
  · exact hc.2 X (e.symm.trans hX)
  · rw [e] at hX; cases hX; exact le.trans fresh

private theorem addStep (a c : Val) (s : Builder) : StateStep (fun _ => True) s (a.add c) fun _ _ => True :=
  ⟨fun _ run => ⟨trivial, sizeAdd run, trivial⟩⟩

private theorem guardStep (p : Prop) [Decidable p] (s : Builder) :
    StateStep (fun _ => True) s (guard p : Build Unit) fun _ _ => True :=
  ⟨fun _ run => by obtain ⟨-, rfl⟩ := guard_run run; exact ⟨trivial, le_rfl, trivial⟩⟩

private theorem addTo_fresh {n : Nat} {s : Builder} (distinct : List (Val × Val)) {entry value : Val}
    (hd : ∀ p ∈ distinct, Fresh n p.1) (hv : Fresh n value) :
    StateStep (fun _ => True) s (OneHot.addTo distinct entry value) fun ds _ => ∀ p ∈ ds, Fresh n p.1 := by
  induction distinct generalizing s with
  | nil => exact .pure fun p m => by cases List.mem_singleton.mp m; exact hv
  | cons pair rest ih =>
    obtain ⟨v, sum⟩ := pair
    have head : Fresh n v := hd (v, sum) (by simp)
    unfold OneHot.addTo
    split
    · exact (addStep sum entry s).bind fun y _ _ _ _ => .pure fun p m =>
        (List.mem_cons.mp m).elim (fun e => by rw [e]; exact head) (fun m => hd p (.tail _ m))
    · exact (ih fun p m => hd p (.tail _ m)).bind fun ys _ _ _ h => .pure fun p m =>
        (List.mem_cons.mp m).elim (fun e => by rw [e]; exact head) (h p)

/-- The selection of fresh values by a one-hot is fresh. -/
theorem OneHot.select_fresh {n : Nat} {s : Builder} {o : OneHot} {values : List Val} (le : n ≤ s.values.size)
    (hv : ∀ v ∈ values, Fresh n v) : StateStep (fun _ => True) s (o.select values) fun v _ => Fresh n v := by
  unfold OneHot.select
  apply (guardStep _ s).bind; intro _ _ _ z₀ _
  cases values with
  | nil => constructor; intro _ _ _ run; simp [Option.failure_eq_none] at run
  | cons first rest =>
    dsimp only
    split
    · exact .pure (hv first (by simp))
    · apply (StateStep.foldList _ _ _ (fun ds _ => ∀ p ∈ ds, Fresh n p.1) (fun _ h => by simp at h)
        fun ⟨entry, value⟩ m ds _ _ hd => addTo_fresh ds hd (hv value (List.of_mem_zip m).2)).bind
      intro distinct _ _ z₁ hd
      apply StateStep.foldList _ _ _ (fun v _ => Fresh n v) fresh_zero
      rintro ⟨value, sum⟩ m acc _ z₂ hacc
      have le' := le.trans (z₀.trans (z₁.trans z₂))
      apply (freshMul le' (hd _ (List.mem_filter.mp m).1)).bind; intro p _ _ z₃ hp
      exact freshAdd (le'.trans z₃) hacc hp

/-- The value of the class among fresh values of the ladders is fresh. -/
theorem Ladder.pick_fresh {n : Nat} {ladder : Ladder} {s : Builder} (le : n ≤ s.values.size) (value : Config → Val)
    (hv : ∀ c, Fresh n (value c)) : StateStep (fun _ => True) s (ladder.pick value) fun v _ => Fresh n v := by
  unfold Ladder.pick
  dsimp only
  let P := fun (p : List (List Val × Val) × Array Val) (_ : Builder) =>
    (∀ q ∈ p.1, Fresh n q.2) ∧ ∀ v ∈ p.2.toList, Fresh n v
  apply (StateStep.forList _ _ _ P ⟨fun _ h => by simp at h, by simp⟩ ?_).bind
  · rintro ⟨_, atStack⟩ _ _ z ⟨_, ha⟩
    exact OneHot.select_fresh (le.trans z) ha
  rintro row _ ⟨rows, atStack⟩ b z ⟨hrows, ha⟩
  have push {x : Val} (hx : Fresh n x) : ∀ v ∈ (atStack.push x).toList, Fresh n v := fun v m => by
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at m
    exact m.elim (ha v) (· ▸ hx)
  dsimp only
  split
  · rename_i selected e
    exact .pure ⟨hrows, push (hrows _ (List.mem_of_find?_eq_some e))⟩
  · apply (OneHot.select_fresh (le.trans z) fun v m => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp m; exact hv c).bind
    intro sel _ _ _ hsel
    exact .pure ⟨fun q m => (List.mem_append.mp m).elim (hrows q)
      (fun e => by cases List.mem_singleton.mp e; exact hsel), push hsel⟩

/-- The vector of the class among fresh vectors of the ladders is fresh. -/
theorem Ladder.select_fresh {n : Nat} {ladder : Ladder} {s : Builder} (le : n ≤ s.values.size)
    (candidate : Config → List Val) (hc : ∀ c, ∀ v ∈ candidate c, Fresh n v) :
    StateStep (fun _ => True) s (ladder.select candidate) fun vs _ => ∀ v ∈ vs, Fresh n v := by
  unfold Ladder.select
  exact StateStep.mapList _ (P := fun v _ => Fresh n v) (fun h _ => h) fun i _ b z =>
    Ladder.pick_fresh (le.trans z) _ fun c => by
      rw [List.getD_eq_getElem?_getD]
      cases e : (candidate c)[i]? with
      | none => exact fresh_zero
      | some v => exact hc c v (List.mem_of_getElem? e)

/-- The cells of the value, if any, have a first limb below `lo` or at least `hi`. -/
def Split (lo hi : Nat) (v : Val) : Prop := ∀ X, v.cells = some X → X[0] < lo ∨ hi ≤ X[0]

private theorem split_constant {lo hi : Nat} (c : E) : Split lo hi (.constant c) := fun _ h => nomatch h

private theorem split_of_bound {lo hi : Nat} {v : Val} {b : Builder} (h : ValBound v b) (le : b.values.size ≤ lo) :
    Split lo hi v := fun X e => .inl ((h X e _ (by simp)).trans_le le)

private theorem splitAdd {lo hi : Nat} {a c : Val} {s : Builder} (le : hi ≤ s.values.size) (ha : Split lo hi a)
    (hc : Split lo hi c) : StateStep (fun _ => True) s (a.add c) fun v _ => Split lo hi v := by
  constructor; intro v t _ run
  refine ⟨trivial, sizeAdd run, fun X hX => ?_⟩
  rcases add_cases run with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, P, -, -, -, e, -, fresh, -⟩
  · exact ha X (e.symm.trans hX)
  · exact hc X (e.symm.trans hX)
  · simp [e] at hX
  · rw [e] at hX; cases hX; exact .inr (le.trans fresh)

private theorem splitMul {lo hi : Nat} {a c : Val} {s : Builder} (le : hi ≤ s.values.size) (ha : Split lo hi a)
    (hc : Split lo hi c) : StateStep (fun _ => True) s (a.mul c) fun v _ => Split lo hi v := by
  constructor; intro v t _ run
  refine ⟨trivial, sizeMul run, fun X hX => ?_⟩
  rcases mul_cases run with ⟨e, -⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨P, e, fresh, -⟩
  · simp [e] at hX
  · exact ha X (e.symm.trans hX)
  · exact hc X (e.symm.trans hX)
  · rw [e] at hX; cases hX; exact .inr (le.trans fresh)

private theorem eqEval_split {lo hi : Nat} {s : Builder} {a c : List Val} (le : hi ≤ s.values.size)
    (ha : ∀ v ∈ a, Split lo hi v) (hc : ∀ v ∈ c, Split lo hi v) :
    StateStep (fun _ => True) s (eqEval a c) fun v _ => Split lo hi v := by
  unfold eqEval
  apply (guardStep _ s).bind; intro _ _ _ z₀ _
  apply StateStep.foldList _ _ _ (fun v _ => Split lo hi v) (split_constant _)
  rintro ⟨x, y⟩ m acc _ z hacc
  have le' := le.trans (z₀.trans z)
  apply (splitAdd le' (split_constant 1) (ha x (List.of_mem_zip m).1)).bind; intro u _ _ z₁ hu
  apply (splitAdd (le'.trans z₁) hu (hc y (List.of_mem_zip m).2)).bind; intro w _ _ z₂ hw
  exact splitMul (le'.trans (z₁.trans z₂)) hacc hw

/-- A glued claim of split values at a split point is split, where the builder has at least the size `hi`. -/
private theorem atPoint_split {lo hi : Nat} {s : Builder} (g : Spec.VerifierCircuit.Whir.Glued) {point : List Val}
    (le : hi ≤ s.values.size)
    (hg : Split lo hi g.lam ∧ (∀ v ∈ g.ood, Split lo hi v) ∧ (∀ c ∈ g.what, ∀ v ∈ c, Split lo hi v) ∧
      ∀ v ∈ g.weights, Split lo hi v)
    (hp : ∀ v ∈ point, Split lo hi v) : StateStep (fun _ => True) s (g.atPoint point) fun v _ => Split lo hi v := by
  obtain ⟨hl, ho, hw, hx⟩ := hg
  unfold Spec.VerifierCircuit.Whir.Glued.atPoint
  have hd : ∀ v ∈ point.drop g.start, Split lo hi v := fun v m => hp v (List.mem_of_mem_drop m)
  dsimp only
  apply (StateStep.forList _ _ _ (fun v _ => Split lo hi v) (split_constant _) ?_).bind
  · intro induced b _ z hi'
    have le' := le.trans z
    apply (eqEval_split le' ho hd).bind; intro e _ _ z₁ he
    apply (splitMul (le'.trans z₁) hl hi').bind; intro m _ _ z₂ hm
    apply (splitAdd (le'.trans (z₁.trans z₂)) he hm).bind; intro a _ _ z₃ ha
    exact splitMul (le'.trans (z₁.trans (z₂.trans z₃))) hl ha
  rintro ⟨coords, weight⟩ m induced b z hi'
  apply (StateStep.forList _ _ _ (fun v _ => Split lo hi v) (hx weight (List.of_mem_zip m).2) ?_).bind
  · intro w c _ zc hw'
    exact (splitAdd (le.trans (z.trans zc)) hi' hw').bind fun y _ _ _ hy => .pure hy
  rintro ⟨r, x⟩ mr w c zc hw'
  have le' := le.trans (z.trans zc)
  apply (splitAdd le' (split_constant _) (hw coords (List.of_mem_zip m).1 x (List.of_mem_zip mr).2)).bind
  intro a _ _ z₁ ha
  apply (splitMul (le'.trans z₁) (hd r (List.of_mem_zip mr).1) ha).bind; intro p _ _ z₂ hp'
  apply (splitAdd (le'.trans (z₁.trans z₂)) (split_constant _) hp').bind; intro q _ _ z₃ hq
  exact (splitMul (le'.trans (z₁.trans (z₂.trans z₃))) hw' hq).bind fun y _ _ _ hy => .pure hy

/-- The weight of the terminal check is not the constant 0 where the basis is `BasisNew`. -/
theorem terminalWeight_nonzero {opening : Universal.Opening} {n : Nat} (basis : BasisNew opening.basis n) :
    TerminalWeight opening n := by
  intro state tail w s b ready ladder fold htail le fresh run
  obtain ⟨hst, hra, -, -, -⟩ := ladder
  unfold terminalWeight at run
  dsimp only at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨point, s₁⟩, h₁, run⟩ := Option.bind_eq_some_iff.mp run
  rw [StateT.run_bind] at run
  obtain ⟨⟨rotated, s₂⟩, h₂, run⟩ := Option.bind_eq_some_iff.mp run
  rw [StateT.run_bind] at run
  obtain ⟨⟨B, s₃⟩, h₃, run⟩ := Option.bind_eq_some_iff.mp run
  rw [StateT.run_bind] at run
  obtain ⟨⟨G, s₄⟩, h₄, h₅⟩ := Option.bind_eq_some_iff.mp run
  have member (c : Config) {v : Val}
      (m : v ∈ state.folds.take c.folds.sum ++ tail.take (c.logN - c.folds.sum)) : v ∈ state.folds ++ tail :=
    (List.mem_append.mp m).elim (fun m => List.mem_append_left _ (List.mem_of_mem_take m))
      (fun m => List.mem_append_right _ (List.mem_of_mem_take m))
  have hpoint (c : Config) : ListBound (state.folds.take c.folds.sum ++ tail.take (c.logN - c.folds.sum)) s :=
    fun v m => (List.mem_append.mp m).elim (fun m => fold.folds v (List.mem_of_mem_take m))
      (fun m => htail v (List.mem_of_mem_take m))
  obtain ⟨r₁, z₁, bp⟩ := (Ladder.select_ready hst hra _ hpoint).run ready h₁
  obtain ⟨r₂, z₂, br⟩ := (Ladder.select_ready (hst.grow z₁) (hra.grow z₁) _
    fun c v m => valBound_grow (hpoint c v (mem_of_mem_rotateLeft m)) z₁).run r₁ h₂
  obtain ⟨-, -, fr⟩ := (Ladder.select_fresh (le.trans z₁) _
    fun c v m => fresh v (member c (mem_of_mem_rotateLeft m))).run trivial h₂
  obtain ⟨X, hX, newX, boundX⟩ := basis r₂ (le.trans (z₁.trans z₂)) br fr h₃
  have lt₃ : X[0] < s₃.values.size := boundX _ (by simp)
  have old {v : Val} {c : Builder} (h : ValBound v c) (z : c.values.size ≤ s₂.values.size) :
      Split s₂.values.size s₃.values.size v := split_of_bound h z
  have hG := (StateStep.foldList (I := fun _ => True) state.glued (Val.constant 0) _
    (fun v _ => Split s₂.values.size s₃.values.size v) (split_constant _) fun g mg acc c zc hacc => by
      obtain ⟨l, o, wh, x⟩ := fold.glued g mg
      have zs : s.values.size ≤ s₂.values.size := z₁.trans z₂
      exact (atPoint_split g zc ⟨old l zs, fun v m => old (o v m) zs, fun c' m v m' => old (wh c' m v m') zs,
        fun v m => old (x v m) zs⟩ fun v m => old (bp v m) z₂).bind
        fun y _ _ zy hy => splitAdd (zc.trans zy) hacc hy).run trivial h₄
  intro zero
  rcases add_cases h₅ with ⟨-, e⟩ | ⟨hn, -⟩ | ⟨same, -⟩ | ⟨-, -, P, -, -, -, e, -⟩
  · rw [zero, hX] at e; cases e
  · rw [hX] at hn; cases hn
  · rcases hG.2.2 X (same.symm.trans hX) with lt | ge
    · exact absurd newX (Nat.not_le.mpr lt)
    · exact absurd lt₃ (Nat.not_lt.mpr ge)
  · rw [zero] at e; cases e

end VerifierCircuit.Proof
