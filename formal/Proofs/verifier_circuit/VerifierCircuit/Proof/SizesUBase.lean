module

public import VerifierCircuit.Proof.SwitchOneHot
public import Spec.VerifierCircuit.Universal.Multilinear
import Mathlib.Tactic.Ring
import Batteries.Control.Lemmas

/-! # The reading of a one-hot as a value

`OneHotReads w o v` says that the assignment `w` reads the entries of `o` as the indicator of `v`. A satisfying
assignment of `OneHot.new` reads its one-hot as a value in the interval (`oneHot_new_reads`). Then `select` reads as the
entry of `v` (`oneHot_select_reads`) and `mask` as `[j < v]` (`oneHot_mask_reads`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- The entries of `o` read as the indicator of `v` under `w`. -/
def OneHotReads (w : Word → UInt64) (o : OneHot) (v : Nat) : Prop :=
  o.low ≤ v ∧ v < o.low + o.entries.length ∧ o.entries.map (eval w) = indicator o.entries.length (v - o.low)

/-- Each entry of `o` is bounded by `s`. -/
def OneHotBound (o : OneHot) (s : Builder) : Prop := ∀ x ∈ o.entries, ValBound x s

/-- A one-hot that its entries read at the values of `s` reads so at each assignment that agrees with `s`. -/
theorem OneHotReads.agrees {o : OneHot} {s : Builder} {v : ℕ} (ho : OneHotBound o s) (h : OneHotReads (hints s) o v)
    {w : Word → UInt64} (hw : Agrees w s) : OneHotReads w o v :=
  ⟨h.1, h.2.1, by rw [← h.2.2]; exact List.map_congr_left fun x hx => eval_agrees (ho x hx) hw⟩

/-- The first `n` bits of `N` as field elements. -/
def natBits (N n : Nat) : List E := (List.range n).map fun k => if N.testBit k then 1 else 0

/-- The value of the kappa of a source at the memory log `m` and the table log heights `hs`. Source 0 is the constant
0, source 1 the memory log and source `2 + t` the height of table `t`. -/
def kappaValue (m : Nat) (hs : List Nat) (source : Universal.Source) : Nat :=
  (if source.1 = 0 then 0 else if source.1 = 1 then m else hs.getD (source.1 - 2) 0) + source.2

/-- The words of the stack of a class, which are `2^kappa` for each column with a block in the stack. -/
def stackTotal (logBytecode m : Nat) (hs : List Nat) : Nat :=
  ((Universal.columnKappaSources logBytecode).reduceOption.map fun source => 2 ^ kappaValue m hs source).sum

/-- The words of the push side of the bus of a class, which are the four framework blocks and a block for each push
flush of each table. -/
def pushTotal (logBytecode m : Nat) (hs : List Nat) : Nat :=
  (((Universal.blockKappaSources logBytecode).take
    (4 + (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum)).map fun source => 2 ^ kappaValue m hs
                                                                                                source).sum

theorem OneHotBound.grow {o : OneHot} {s t : Builder} (h : OneHotBound o s) (g : s.values.size ≤ t.values.size) :
    OneHotBound o t := fun x hx => valBound_grow (h x hx) g

theorem OneHotReads.high {w : Word → UInt64} {o : OneHot} {v : Nat} (h : OneHotReads w o v) : v ≤ o.high := by
  unfold OneHot.high; have := h.2.1; omega

/-- A fact of each successful run joins the bound of a `Checked`. -/
theorem Checked.withFact {α : Type} {s : Builder} {f : Build α} {B : α → Builder → Prop}
    {P : (Word → UInt64) → α → Prop} (h : Checked s f B P) {F : α → Builder → Prop}
    (fact : ∀ {a t}, f.run s = some (a, t) → F a t) : Checked s f (fun a t => B a t ∧ F a t) P := by
  constructor
  intro a t run
  obtain ⟨ht, st, hb, hp⟩ := h.check run
  exact ⟨ht, st, ⟨hb, fact run⟩, hp⟩

/-- A reading that uses the bound of the run. -/
theorem Checked.impBound {α : Type} {s : Builder} {f : Build α} {B : α → Builder → Prop}
    {P P' : (Word → UInt64) → α → Prop} (h : Checked s f B P)
    (hp : ∀ w a t, B a t → BaseWords w → P w a → P' w a) : Checked s f B P' := by
  constructor
  intro a t run
  obtain ⟨ht, st, hb, r⟩ := h.check run
  exact ⟨ht, st, hb, fun w base hw => (r w base hw).imp_right (hp w a t hb base)⟩

private theorem guard_bind {α : Type} {p : Prop} [Decidable p] {f : Build α} {s t : Builder} {a : α}
    (run : (guard p >>= fun _ => f).run s = some (a, t)) : p := by
  by_contra hp
  simp [guard, hp, StateT.run_failure] at run

private theorem oneHot_new_length {low high value : Nat} {s t : Builder} {o : OneHot}
    (run : (OneHot.new low high value).run s = some (o, t)) : low ≤ high ∧ o.entries.length = high - low + 1 := by
  obtain ⟨_, _, _, _, length⟩ := OneHot.new_bounds run
  exact ⟨by omega, length⟩

/-- A satisfying assignment reads the one-hot of `OneHot.new low high value` as a value between `low` and `high`. -/
theorem oneHot_new_reads {s : Builder} (hs : Allocated s) (low high value : Nat) :
    Checked s (OneHot.new low high value)
      (fun o t => o.low = low ∧ o.entries.length = high - low + 1 ∧ OneHotBound o t)
      (fun w o => ∃ v, v ≤ high ∧ OneHotReads w o v) := by
  refine (((oneHot_checked hs low high value).withFact oneHot_new_length).impBound
    fun w o t ⟨⟨hl, _⟩, order, hn⟩ _ ⟨k, hk, he⟩ => ⟨low + k, by omega, by omega, by omega, ?_⟩).imp
    (fun o t _ _ ⟨⟨hl, hb⟩, _, hn⟩ => ⟨hl, hn, hb⟩) fun _ _ _ h => h
  rw [he, hn, hl, Nat.add_sub_cancel_left]

theorem indicator_sum (n k : Nat) : (indicator n k).sum = if k < n then 1 else 0 := by
  induction n with
  | zero => simp [indicator]
  | succ n ih =>
    rw [indicator, List.range_succ, List.map_append, List.sum_append, ← indicator, ih]
    by_cases h : k < n
    · simp [h, show k < n + 1 by omega, show n ≠ k by omega]
    · by_cases e : k = n
      · subst e; simp
      · simp [h, show ¬ k < n + 1 by omega, Ne.symm e]

/-- `select` reads as the value at the entry of `v`. -/
theorem oneHot_select_reads {s : Builder} (hs : Allocated s) {o : OneHot} {values : List Val} (ho : OneHotBound o s)
    (hv : ListBound values s) :
    Checked s (o.select values) ValBound
      (fun w x => ∀ v, OneHotReads w o v → eval w x = eval w (values.getD (v - o.low) default)) := by
  have length : ∀ {x t}, (o.select values).run s = some (x, t) → values.length = o.entries.length :=
    fun run => guard_bind (by unfold OneHot.select at run; exact run)
  refine (((select_checked hs o values ho hv).withFact length).impBound
    fun w x t ⟨_, len⟩ _ h v ⟨lo, hi, he⟩ => ?_).imp (fun _ _ _ _ h => h.1) fun _ _ _ h => h
  have one : (o.entries.map (eval w)).sum = 1 := by
    rw [he, indicator_sum, ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
  have inside : v - o.low < values.length := by omega
  rw [h one, weighted_indicator w o.entries values (v - o.low) (by rw [he, len]) inside,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some]

/-- `mask` reads as `[j < v]` for each `j` below the largest value. -/
theorem oneHot_mask_reads {s : Builder} (hs : Allocated s) {o : OneHot} (ho : OneHotBound o s) :
    Checked s o.mask ListBound
      (fun w m => ∀ v, OneHotReads w o v →
        m.map (eval w) = (List.range o.high).map fun j => if j < v then 1 else 0) := by
  refine (mask_checked hs o ho).imp (fun _ _ _ _ h => h) fun w m _ h v ⟨lo, hi, he⟩ => ?_
  rw [h, he, mask_of_indicator o.low o.entries.length (v - o.low) (by omega)]
  have top : o.low + (o.entries.length - 1) = o.high := by unfold OneHot.high; omega
  rw [top, Nat.add_sub_cancel' lo]

end VerifierCircuit.Proof
