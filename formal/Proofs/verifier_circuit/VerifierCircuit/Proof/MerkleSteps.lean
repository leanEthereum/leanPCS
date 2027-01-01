module

public import VerifierCircuit.Proof.MerkleCap
public import Spec.VerifierCircuit.Serialize
public import Mathlib.Data.List.Chain
public import VerifierCircuit.Proof.MerkleIndex
public import VerifierCircuit.Proof.MerkleLabels
public import VerifierCircuit.Proof.MerkleRecords
import Batteries.Control.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Option.Basic

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

theorem Kept.guard {α : Type} {s : Builder} {t : Transcript} {p : Prop} [Decidable p] {f : Walk α}
    {B : α → Builder → Prop} {P : (Spec.VerifierCircuit.Word → UInt64) → α → Prop} (h : p → Kept s t f B P) :
    Kept s t (do guard p; f) B P := by
  by_cases hp : p
  · simpa [hp] using h hp
  · constructor
    intro a q he
    simp [hp, Option.failure_eq_none] at he

theorem Kept.failure {α : Type} {s : Builder} {t : Transcript} {B : α → Builder → Prop}
    {P : (Spec.VerifierCircuit.Word → UInt64) → α → Prop} : Kept s t (failure : Walk α) B P := by
  constructor
  intro a q he
  simp [Option.failure_eq_none] at he

private theorem read_kept {s : Builder} (hs : Allocated s) (t : Transcript) (side : Side) (n : Nat) :
    Kept s t (Transcript.read side n) (fun _ b => b = s) (fun _ _ => True) := by
  constructor
  intro x b he
  simp only [Transcript.read, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure] at he
  change some _ = some _ at he
  cases he
  exact ⟨hs, Nat.le_refl _, ⟨rfl, rfl, rfl⟩, fun _ _ h => ⟨h, trivial⟩⟩

theorem Kept.failure_bind {α β : Type} {s : Builder} {t : Transcript} {f : α → Walk β}
    {B : β → Builder → Prop} {P : (Spec.VerifierCircuit.Word → UInt64) → β → Prop} :
    Kept s t ((Alternative.failure : Walk α) >>= f) B P := by
  constructor
  intro a q he
  simp [Option.failure_eq_none] at he

/-- The paths read from the back keep the sponge and the front cells. Each path has a leaf of the
committed width. -/
theorem readPaths_kept {s : Builder} (hs : Allocated s) (t : Transcript) (sorted : List Nat)
    (height width : Nat) :
    Kept s t (Merkle.readPaths sorted height width)
      (fun paths _ => paths.length = sorted.length ∧ ∀ p ∈ paths, p.leaf.length = width)
      (fun _ _ => True) := by
  unfold Merkle.readPaths
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  refine Kept.seq (Kept.loop _ _ _ (fun _ _ _ => True) (fun _ _ _ => True) hs trivial
    (fun _ _ => trivial) fun _ _ _ _ q _ _ hq _ _ _ => ?_) fun _ u b _ _ hb _ _ => ?_
  · exact Kept.pure hq _ ⟨_, rfl, trivial⟩ fun _ _ _ => ⟨_, rfl, trivial⟩
  refine Kept.seq (read_kept hb u _ _) fun rest v b' _ _ hb' _ _ => ?_
  refine Kept.seq (Kept.loop _ _ _
    (fun _ st _ => ∀ r ∈ st.2, r.2.length = width) (fun _ _ _ => True) hb'
    (by simp) (fun _ _ => trivial) fun _ q _ st c v' _ hc hr _ _ => ?_)
    fun st v'' c _ _ hc _ hr => ?_
  · split
    · next ws tail h =>
      have hw := (LeanVM.Protocol.Compile.takeRowBack_eq_some h).1
      refine Kept.pure hc _ ⟨_, rfl, fun r hr' => ?_⟩ fun _ _ _ => ⟨_, rfl, trivial⟩
      rcases Array.mem_push.mp hr' with hr' | rfl
      · exact hr r hr'
      · simp [hw]
    · exact Kept.failure_bind
  split
  · refine Kept.guard fun _ => ?_
    refine (Kept.mapM _ (fun (p : LeanVM.Protocol.Compile.Opening) _ =>
      p.leaf.length = width) (fun _ _ _ => True)
      (fun _ _ _ h _ => h) sorted hc fun q _ q' u' hq' _ _ _ => ?_).imp
      (fun _ _ _ _ h => h) (by intros; trivial)
    split
    · next ws h =>
      exact Kept.pure hq' _ (hr _ (by simpa using List.mem_of_find?_eq_some h)) fun _ _ => trivial
    · exact Kept.failure
  · exact Kept.failure

theorem ListBound.get {xs : List Val} {s : Builder} (h : ListBound xs s) (k : Nat) :
    ValBound xs[k]! s := by
  by_cases hk : k < xs.length
  · rw [getElem!_pos xs k hk]
    exact h _ (List.getElem_mem hk)
  · rw [getElem!_neg xs k hk]
    exact fun _ e => nomatch e

theorem Bounded.grow {n : Nat} {x : Vector Spec.VerifierCircuit.Word n} {s t : Builder} (h : Bounded x s)
    (size : s.values.size ≤ t.values.size) : Bounded x t := fun i hi => Nat.lt_of_lt_of_le (h i hi) size

theorem frees_checked {n : Nat} {s : Builder} (hs : Allocated s) (x : Vector UInt64 n) :
    Checked s (x.mapM Word.free) Bounded (fun _ _ => True) :=
  Checked.ofReplay ((frees_replay x hs).imp fun _ _ _ _ h => h.1) fun w _ => Emits.reads (frees_emits w x)

theorem groupsOfThree_length {α : Type} : ∀ l : List α, (groupsOfThree l).length = (l.length + 2) / 3
  | [] => by simp [groupsOfThree]
  | [_] => by simp [groupsOfThree]
  | [_, _] => by simp [groupsOfThree]
  | _ :: _ :: _ :: l => by
    simp only [groupsOfThree, List.length_cons, groupsOfThree_length l]
    omega

theorem map_eq_of_zip {α β : Type} {f : α → β} :
    ∀ {l₁ l₂ : List α}, l₁.length = l₂.length → (∀ ab ∈ l₁.zip l₂, f ab.1 = f ab.2) →
      l₁.map f = l₂.map f
  | [], [], _, _ => rfl
  | a :: l₁, b :: l₂, hl, h => by
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    simp only [List.map_cons, h.1, map_eq_of_zip (by simpa using hl) h.2]

theorem isBit_word {x : UInt64} (h : IsBit ⟨x⟩) : x = 0 ∨ x = 1 := by
  rcases h with h | h
  · exact Or.inl (congrArg K.lane h)
  · exact Or.inr (congrArg K.lane h)

theorem bits_eval (w : Spec.VerifierCircuit.Word → UInt64) (hz : w 0 = 0) (ids : List Spec.VerifierCircuit.Word)
    (h : ∀ i ∈ ids, IsBit ⟨w i⟩) :
    (ids.map Val.ofWord).map (eval w) = (ids.map (w · == 1)).map bitE := by
  simp only [List.map_map]
  refine List.map_congr_left fun i hi => ?_
  simp only [Function.comp_apply, ofWord_eval w hz]
  rcases isBit_word (h i hi) with e | e <;> rw [e] <;> rfl

end VerifierCircuit.Proof
