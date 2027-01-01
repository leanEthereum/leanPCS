module

public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import Base.Ntt.Novel
public import LeanPCS.Security.Frame
public import PcsUse.Basic
public import PcsUse.Run
public import PcsUse.Multi
public import PcsUse.Frame
public import PcsUse.Fs
public import PcsUse.Stable
public import PcsUse.Sponge
public import PcsUse.Prefix
public import PcsUse.Repeat
public import PcsUse.Couple
public import PcsUse.FrameRpm
public import PcsUse.Complete
public import PcsUse.Claim
public import PcsUse.Games
public import PcsUse.Zk.Layouts
public import LeanPcs.Zk.Masked.Instance
public import PcsUse.Cost
public import PcsUse.RawFresh
public import PcsUse.Agree
public import PcsUse.FoldChal
public import LeanPCS.Spec.Membership.Half
public import LeanPcs.Common.FieldLaws
public import Base.Chi.Cantor
public import LeanPcs.Zk.Alg.Layout
public import LeanPCS.Spec.Membership.Verifier
public import Base.QuotientSecurity.Concrete
public import Base.QuotientSecurity.Tables
public import LeanPcs.Field
public import LeanPCS.Security.Membership
public import LeanPcs.Common.Probability
public import Base.Keccak.Bytes

/-!
# Costs, counts and births

What the chains' proofs share (the PIOPs' chains are the chain sponge's, `PcsUse.TranscriptChain`):

* the query costs of composed computations (`cost_bind`, `cost_mapM`, …);
* counting: a predicate's elements (`card_filter_or`, `card_filter_mono`, `card_exists_le`) and a set's
  (`ncard_mono`, `ncard_or_le`, `ncard_exists_mem_le`);
* a fresh bad answer is monotone in the bad set and the transcript (`freshBad_mono`, `freshBad_of_take`);
* a message's first answer (`Born`): a message answered at the end was born at some step (`born_of_answer`), its
  answer the transcript's from then on (`born_answer`, `born_answer_le`, `born_mem`), and no bad answer at its birth
  (`not_bad_of_born`).
-/

open LeanPCS

@[expose] public section

open Security

namespace PcsUse.Chain

/-! ## Costs -/

section
open OracleComp OracleSpec
open Spec Spec.Field Spec.Keccak LeanPcs.Protocol LeanPcs.Field
open LeanPCS.Security.Frame (recorded)
open PcsUse (Always)
export PcsUse (always_true)

/-- **A sequence's calls**, the second part's counted on the values the first part can return. -/
theorem cost_bind_always {α β : Type} :
    ∀ {c : Rpm.Comp α} {f : α → Rpm.Comp β} {P : α → Prop} {a b : ℕ},
      c.QueryCostAtMost Rpm.permutationCallCost a → Always c P →
      (∀ x, P x → (f x).QueryCostAtMost Rpm.permutationCallCost b) →
      (c >>= f).QueryCostAtMost Rpm.permutationCallCost (a + b)
  | .pure x, _, _, _, _, _, hP, hf => PcsUse.queryCostAtMost_mono _ (hf x hP) (Nat.le_add_left _ _)
  | .query q k, f, P, a, b, hc, hP, hf => ⟨by have := hc.1; omega, fun r ↦ by
      have h := cost_bind_always (c := k r) (f := f) (hc.2 r) (hP r) hf
      rw [show a + b - Rpm.permutationCallCost q = a - Rpm.permutationCallCost q + b by
        have := hc.1; omega]
      exact h⟩

/-- A bind's calls are at most the sum of its two parts'. -/
theorem cost_bind {α β : Type} {c : Rpm.Comp α} {f : α → Rpm.Comp β} {a b : ℕ}
    (hc : c.QueryCostAtMost Rpm.permutationCallCost a)
    (hf : ∀ x, (f x).QueryCostAtMost Rpm.permutationCallCost b) :
    (c >>= f).QueryCostAtMost Rpm.permutationCallCost (a + b) :=
  LeanPcs.Complete.free_bind _ hc hf

/-- `pure` makes no call. -/
theorem cost_pure {α : Type} (x : α) (a : ℕ) :
    (pure x : Rpm.Comp α).QueryCostAtMost Rpm.permutationCallCost a := trivial

/-- Mapping a computation keeps its bound on calls. -/
theorem cost_map {α β : Type} {c : Rpm.Comp α} (g : α → β) {a : ℕ}
    (hc : c.QueryCostAtMost Rpm.permutationCallCost a) :
    (g <$> c).QueryCostAtMost Rpm.permutationCallCost a := by
  rw [map_eq_bind_pure_comp, ← Nat.add_zero a]
  exact cost_bind hc fun _ ↦ cost_pure _ 0

/-- A bound on calls can be raised. -/
theorem cost_mono {α : Type} {c : Rpm.Comp α} {a b : ℕ}
    (hc : c.QueryCostAtMost Rpm.permutationCallCost a) (h : a ≤ b) :
    c.QueryCostAtMost Rpm.permutationCallCost b :=
  PcsUse.queryCostAtMost_mono _ hc h

/-- A bind within `B`: the first part within `a ≤ B`, the rest within `B - a`. -/
theorem cost_bind_le {α β : Type} {c : Rpm.Comp α} {f : α → Rpm.Comp β} {a B : ℕ}
    (hc : c.QueryCostAtMost Rpm.permutationCallCost a) (hf : ∀ x, (f x).QueryCostAtMost Rpm.permutationCallCost (B - a))
    (h : a ≤ B) : (c >>= f).QueryCostAtMost Rpm.permutationCallCost B :=
  cost_mono (cost_bind hc hf) (by omega)

/-- A bind within `B`, the rest counted on the values the first part can return. -/
theorem cost_bind_always_le {α β : Type} {c : Rpm.Comp α} {f : α → Rpm.Comp β} {P : α → Prop} {a B : ℕ}
    (hc : c.QueryCostAtMost Rpm.permutationCallCost a) (hP : PcsUse.Always c P)
    (hf : ∀ x, P x → (f x).QueryCostAtMost Rpm.permutationCallCost (B - a)) (h : a ≤ B) :
    (c >>= f).QueryCostAtMost Rpm.permutationCallCost B :=
  cost_mono (cost_bind_always hc hP hf) (by omega)

/-- Binding two computations without permutation calls makes none. -/
theorem cost_bind0 {α β : Type} {c : Rpm.Comp α} {f : α → Rpm.Comp β}
    (hc : c.QueryCostAtMost Rpm.permutationCallCost 0) (hf : ∀ x, (f x).QueryCostAtMost Rpm.permutationCallCost 0) :
    (c >>= f).QueryCostAtMost Rpm.permutationCallCost 0 :=
  cost_bind (a := 0) (b := 0) hc hf

/-- A computation within `N` before its continuation, then a continuation within what is left and `C`: within
`N + C`. -/
theorem queryCostWithin_bind {α β : Type} {next : α → ℕ → Prop} {f : α → Rpm.Comp β} {C : ℕ}
    (hf : ∀ a rest, next a rest → (f a).QueryCostAtMost Rpm.permutationCallCost (rest + C)) :
    ∀ {c : Rpm.Comp α} {N : ℕ}, c.QueryCostWithin Rpm.permutationCallCost N next →
      (c >>= f).QueryCostAtMost Rpm.permutationCallCost (N + C)
  | .pure a, _, h => hf a _ h
  | .query q k, N, h => ⟨by have := h.1; omega, fun r ↦ by
      have := queryCostWithin_bind hf (c := k r) (h.2 r)
      rwa [show N - Rpm.permutationCallCost q + C = N + C - Rpm.permutationCallCost q by have := h.1; omega]
        at this⟩

/-- A list's `mapM`: at most `b` calls an element. -/
theorem cost_mapM {α β : Type} (f : α → Rpm.Comp β) {b : ℕ} :
    ∀ (l : List α), (∀ x ∈ l, (f x).QueryCostAtMost Rpm.permutationCallCost b) →
      (l.mapM f).QueryCostAtMost Rpm.permutationCallCost (l.length * b)
  | [], _ => trivial
  | x :: l, h => by
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine cost_bind (h x List.mem_cons_self) fun _ ↦ ?_
    rw [← Nat.add_zero (l.length * b)]
    exact cost_bind (cost_mapM f l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)) fun _ ↦ cost_pure _ 0

end

/-! ## Counting -/

section
attribute [local irreducible] LeanPcs.Protocol.Compile.instFintypeDigest instFintypeVector

/-- The count of `p ∨ q` is at most the counts of `p` and of `q` added. -/
theorem card_filter_or {α : Type} [Fintype α] [DecidableEq α] (p q : α → Prop) [DecidablePred p] [DecidablePred q] :
    (Finset.univ.filter fun a ↦ p a ∨ q a).card ≤ (Finset.univ.filter p).card + (Finset.univ.filter q).card := by
  rw [Finset.filter_or]
  exact Finset.card_union_le _ _

/-- A stronger predicate is satisfied by no more elements. -/
theorem card_filter_mono {α : Type} [Fintype α] {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a → q a) : (Finset.univ.filter p).card ≤ (Finset.univ.filter q).card :=
  Finset.card_le_card fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a (Finset.mem_filter.mp ha).2⟩

/-- A predicate that never holds is satisfied by no element. -/
theorem card_filter_false {α : Type} [Fintype α] {p : α → Prop} [DecidablePred p] (h : ∀ a, ¬ p a) :
    (Finset.univ.filter p).card = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ↦ h a)

open Classical in
/-- **A union over a finite set.** -/
theorem card_exists_le {ι α : Type} [Fintype α] [DecidableEq α] (C : Set ι) (hC : C.Finite) {n : ℕ}
    (hn : C.ncard ≤ n) (B : ι → α → Prop) {b : ℕ} (hB : ∀ i, (Finset.univ.filter (B i)).card ≤ b)
    [DecidablePred fun c ↦ ∃ i ∈ C, B i c] :
    (Finset.univ.filter fun c ↦ ∃ i ∈ C, B i c).card ≤ n * b := by
  calc _ ≤ (hC.toFinset.biUnion fun i ↦ Finset.univ.filter (B i)).card := Finset.card_le_card fun c hc ↦ by
        obtain ⟨i, hi, hb⟩ := (Finset.mem_filter.mp hc).2
        exact Finset.mem_biUnion.mpr ⟨i, hC.mem_toFinset.mpr hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    _ ≤ ∑ i ∈ hC.toFinset, (Finset.univ.filter (B i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ hC.toFinset, b := Finset.sum_le_sum fun i _ ↦ hB i
    _ = hC.toFinset.card * b := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * b := Nat.mul_le_mul_right _ (by rw [← Set.ncard_eq_toFinset_card C hC]; exact hn)

/-! ### Counting sets -/

section Ncard

variable {α : Type} [Finite α]

/-- A weaker predicate holds of at least as many elements. -/
theorem ncard_mono {p q : α → Prop} (h : ∀ a, p a → q a) : {a | p a}.ncard ≤ {a | q a}.ncard :=
  Set.ncard_le_ncard h (Set.toFinite _)

omit [Finite α] in
/-- The count of `p ∨ q` is at most the counts of `p` and `q` summed. -/
theorem ncard_or_le (p q : α → Prop) : {a | p a ∨ q a}.ncard ≤ {a | p a}.ncard + {a | q a}.ncard := by
  rw [Set.ofPred_or]
  exact Set.ncard_union_le _ _

/-- **A union over a list**, each part of its own count. -/
theorem ncard_exists_mem_le_sum {ι : Type} (B : ι → α → Prop) (c : ι → ℕ) (hB : ∀ i, {a | B i a}.ncard ≤ c i) :
    ∀ l : List ι, {a | ∃ i ∈ l, B i a}.ncard ≤ (l.map c).sum
  | [] => by simp
  | x :: l => by
    have hsub : ∀ a, (∃ i ∈ x :: l, B i a) → B x a ∨ ∃ i ∈ l, B i a := fun a ⟨i, hi, hb⟩ ↦ by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Or.inl hb
      · exact Or.inr ⟨i, hi, hb⟩
    rw [List.map_cons, List.sum_cons]
    exact (ncard_mono hsub).trans ((ncard_or_le _ _).trans (add_le_add (hB x) (ncard_exists_mem_le_sum B c hB l)))

/-- **A union over a list.** -/
theorem ncard_exists_mem_le {ι : Type} (B : ι → α → Prop) {b : ℕ} (hB : ∀ i, {a | B i a}.ncard ≤ b)
    (l : List ι) : {a | ∃ i ∈ l, B i a}.ncard ≤ l.length * b := by
  have h := ncard_exists_mem_le_sum B (fun _ ↦ b) hB l
  rwa [List.map_const', List.sum_replicate, smul_eq_mul] at h

end Ncard

end

/-! ## Fresh answers -/

section
open Spec LeanPcs.Protocol
open PcsUse (Evals BadSet FreshBad answersOf)
open LeanPcs (PermutationTranscript)
open LeanPCS.Spec.LeanPcs (Digest320)
/-- `FreshBad` is monotone in the bad set. -/
theorem freshBad_mono {B B' : BadSet} (h : ∀ L m d, B L m d → B' L m d) {T : LeanPcs.PermutationTranscript}
    (hB : FreshBad B T) : FreshBad B' T := by
  obtain ⟨t, ht, m, d, hd, h'⟩ := hB
  refine ⟨t, ht, m, d, hd, h'.imp (fun h'' ↦ ⟨h''.1, h _ _ _ h''.2⟩) id⟩

/-- A fresh bad answer in a prefix of a transcript is one in the transcript. -/
theorem freshBad_of_take {B : BadSet} {T : LeanPcs.PermutationTranscript} {j : ℕ} (hB : FreshBad B (T.take j)) :
    FreshBad B T := by
  obtain ⟨t, ht, m, d, hd, h'⟩ := hB
  have htj : t < j := lt_of_lt_of_le ht (by simp)
  have htT : t < T.length := lt_of_lt_of_le ht (by simp)
  rw [List.take_take, Nat.min_eq_left (by omega)] at hd
  rw [List.take_take, Nat.min_eq_left (by omega)] at h'
  exact ⟨t, htT, m, d, hd, h'⟩

/-- **A message first answered at step `k`**, with the answer `d`. -/
structure Born (T : LeanPcs.PermutationTranscript) (m : Bytes) (d : Digest320) (k : ℕ) : Prop where
  lt : k < T.length
  before : answersOf (T.take k) m = none
  after : answersOf (T.take (k + 1)) m = some d

/-! ## Births -/

section Born

variable {Bad : BadSet} {T : LeanPcs.PermutationTranscript} (hf : ¬ FreshBad Bad T)
include hf

/-- **A message answered at the end was born at some step.** -/
theorem born_of_answer {m : Bytes} {d : Digest320} (h : answersOf T m = some d) : ∃ k, Born T m d k := by
  obtain ⟨k, hk, h0, h1⟩ := PcsUse.exists_birth_nil (by rw [h]; simp : answersOf T m ≠ none)
  obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.mp h1
  have := (PcsUse.answersOf_take_end hf hd').symm.trans h
  cases this
  exact ⟨k, hk, h0, hd'⟩

/-- A born message's answer is its answer at the end. -/
theorem born_answer {m : Bytes} {d : Digest320} {k : ℕ} (hb : Born T m d k) : answersOf T m = some d :=
  PcsUse.answersOf_take_end hf hb.after

/-- A born message's answer is its answer at every later prefix. -/
theorem born_answer_le {m : Bytes} {d : Digest320} {k : ℕ} (hb : Born T m d k) {j : ℕ} (hj : k < j) :
    answersOf (T.take j) m = some d :=
  PcsUse.answersOf_take_le hf hb.after j hj

/-- A born message and its answer are among the evaluations of every later prefix. -/
theorem born_mem {m : Bytes} {d : Digest320} {k : ℕ} (hb : Born T m d k) {j : ℕ} (hj : k < j) :
    (m, d) ∈ LeanPcs.pcsEvaluations (T.take j) :=
  PcsUse.lookupEval_mem (born_answer_le hf hb hj)

/-- **A bad answer at a birth is a bad answer of the transcript.** -/
theorem not_bad_of_born {m : Bytes} {d : Digest320} {k : ℕ} (hb : Born T m d k) :
    ¬ Bad (LeanPcs.pcsEvaluations (T.take k)) m d :=
  fun hB ↦ hf ⟨k, hb.lt, m, d, hb.after, Or.inl ⟨hb.before, hB⟩⟩

end Born

end

end PcsUse.Chain

end
