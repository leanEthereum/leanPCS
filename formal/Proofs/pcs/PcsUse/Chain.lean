module

public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import Base.Ntt.Novel
public import Security.Frame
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
public import Spec.Membership.Half
public import LeanPcs.Common.FieldLaws
public import Base.Chi.Cantor
public import LeanPcs.Zk.Alg.Layout
public import Spec.Membership.Verifier
public import Base.QuotientSecurity.Concrete
public import Base.QuotientSecurity.Tables
public import LeanPcs.Field
public import Security.Membership
public import LeanPcs.Common.Probability
public import Base.Keccak.Bytes

/-!
# The Keccak-256 chain of a transcript, and costs

The Fiat–Shamir chains of the PIOPs are Keccak-256 sponges over the permutation, their states 32-byte digests and
their challenges a state's last 24 bytes (`chalOfDigest`, `stateOf`, `chalOf`). A Keccak-256 call computed in a game is
a run of its transcript (`KRun`, `always_recorded_keccak`); the bad states and answers are few (`card_chalOf_eq_le`,
`card_stateOf_eq_le`, `card_stateBad_le`); a message's first answer (`Born`); a fresh bad answer is monotone in the bad
set and the transcript (`freshBad_mono`, `freshBad_of_take`). Off a bad set holding `stateBad` and `keccakBad`, the
chain's messages are born in order (`born_before`), and a state finds the message it is the answer of (`prevOf_eq`).
And the query costs of composed computations (`cost_bind`, `cost_mapM`, …).
-/

@[expose] public section

open Security

namespace PcsUse.Chain

/-! ## Costs -/

section
open OracleComp OracleSpec
open Spec Spec.Membership Spec.Field Spec.Keccak Spec.LeanIsa LeanPcs.Protocol LeanPcs.Field
open Security.Frame (recorded)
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

/-! ## Challenges -/

section
open Spec Spec.Membership Spec.Field Spec.Keccak Spec.LeanIsa LeanPcs.Protocol LeanPcs.Field
open Security.Frame (recorded)
open PcsUse (Always)
/-- The challenge of a Keccak-256 digest: its last 24 bytes. -/
def chalOfDigest (h : Digest256) : E := elementOfBytes ((digestBytes h).drop 8)

end

/-! ## Keccak-256 runs -/

section
open Spec Spec.Membership Spec.Field Spec.Keccak Spec.LeanIsa LeanPcs.Protocol LeanPcs.Field
open Security.Frame (recorded)
open PcsUse (Always)
open LeanPcs (PermutationTranscript)
open Spec.LeanPcs (Digest320)
/-- **A Keccak-256 run of the transcript**: the sponge run of `x` with the suffix byte, its 320-bit answer `d`. -/
def KRun (T : LeanPcs.PermutationTranscript) (x : Bytes) (d : Digest320) : Prop :=
  ∃ t, PcsUse.RunIn (PcsUse.FwdIn T) LeanPcs.pcsKit.iv (LeanPcs.pcsKit.pad.pad (x ++ [LeanPcs.keccakTag])) t ∧
    d = LeanPcs.pcsKit.digest.symm t.1.1

theorem KRun.mono {T T' : LeanPcs.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {x : Bytes} {d : Digest320}
    (hr : KRun T x d) : KRun T' x d :=
  let ⟨t, ht, he⟩ := hr
  ⟨t, ht.mono fun _ hp ↦ PcsUse.FwdIn.mono h hp, he⟩

/-- The chain state of an answer: its Keccak-256 digest's 32 bytes. -/
def stateOf (d : Digest320) : Bytes := digestBytes (LeanPcs.truncate256 d)

/-- The challenge of an answer: its state's last 24 bytes. -/
def chalOf (d : Digest320) : E := chalOfDigest (LeanPcs.truncate256 d)

/-- A Keccak-256 call computed in a game is a run of its transcript. -/
theorem always_recorded_keccak (x : Bytes) :
    Always (recorded (Keccak.keccak256With Rpm.queryPermutation x)) fun p ↦
      ∃ d, KRun (LeanPcs.commitQueries p.2) x d ∧ p.1 = LeanPcs.truncate256 d :=
  (PcsUse.always_recorded_keccak256With x).mono fun _ ⟨t, ht, he⟩ ↦ ⟨_, ⟨t, ht, rfl⟩, he⟩

end

/-! ## Bad states and answers -/

section
attribute [local irreducible] LeanPcs.Protocol.Compile.instFintypeDigest instFintypeVector
open Spec Spec.Membership Spec.Field Spec.Keccak Spec.LeanIsa LeanPcs.Protocol LeanPcs.Field
open PcsUse (Evals BadSet)
open Spec.LeanPcs (Digest320)
/-- **The Keccak-256 evaluation of `H` whose chain state is `st`**, the first found. -/
def prevOf (H : Evals) (st : Bytes) : Option (Bytes × Digest320) :=
  H.find? fun p ↦ p.1.getLast? == some LeanPcs.keccakTag && stateOf p.2 == st

/-- **A state used before it is drawn.** -/
def stateBad : BadSet := fun H m d ↦ (∃ p ∈ H, p.1.take 32 = stateOf d) ∨ m.take 32 = stateOf d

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

open Classical
theorem take_stateOf (d : Digest320) : (stateOf d).take 8 = wordBytes d[0] := by
  unfold stateOf digestBytes LeanPcs.truncate256
  simp only [Vector.toList_mk, List.flatMap_cons]
  exact List.take_left' (LeanPcs.Protocol.KeccakHash.wordBytes_length _)

/-- A chain state has 32 bytes. -/
theorem length_stateOf (d : Digest320) : (stateOf d).length = 32 := KeccakHash.digestBytes_length _

/-- **The answers of one challenge**: at most `2^128`, their first and last words free. -/
theorem card_chalOf_eq_le (e : E) : (Finset.univ.filter fun d : Digest320 ↦ chalOf d = e).card ≤ 2 ^ 128 := by
  rw [← Fintype.card_subtype]
  have hinj : Function.Injective fun d : {d : Digest320 // chalOf d = e} ↦ ((d.1 : Vector UInt64 5)[0],
      (d.1 : Vector UInt64 5)[4]) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [Prod.mk.injEq] at hab
    obtain ⟨h0, h4⟩ := hab
    have hc : chalOf a = chalOf b := ha.trans hb.symm
    have hd : (stateOf a).drop 8 = (stateOf b).drop 8 := by
      have := congrArg Spec.elementBytes hc
      unfold chalOf chalOfDigest at this
      rwa [Base.Keccak.elementBytes_elementOfBytes (by rw [List.length_drop]; exact (length_stateOf a) ▸ rfl),
        Base.Keccak.elementBytes_elementOfBytes (by rw [List.length_drop]; exact (length_stateOf b) ▸ rfl)] at this
    have hs : stateOf a = stateOf b := by
      rw [← List.take_append_drop 8 (stateOf a), ← List.take_append_drop 8 (stateOf b), take_stateOf,
        take_stateOf, h0, hd]
    have ht := KeccakHash.digestBytes_injective hs
    refine Subtype.ext (Vector.ext fun i hi ↦ ?_)
    simp only [LeanPcs.truncate256, Vector.mk.injEq, Array.mk.injEq, List.cons.injEq] at ht
    interval_cases i <;> simp_all
  refine (Fintype.card_le_of_injective _ hinj).trans (le_of_eq ?_)
  rw [Fintype.card_prod, LeanPcs.Protocol.Compile.Rom.card_uint64]
  norm_num

/-- **The answers of one state**: at most `2^64`. -/
theorem card_stateOf_eq_le (s : Bytes) : (Finset.univ.filter fun d : Digest320 ↦ stateOf d = s).card ≤ 2 ^ 64 := by
  by_cases hs : ∃ d₀ : Digest320, stateOf d₀ = s
  · obtain ⟨d₀, rfl⟩ := hs
    refine (card_filter_mono (q := fun d ↦ LeanPcs.truncate256 d = LeanPcs.truncate256 d₀)
      fun d hd ↦ KeccakHash.digestBytes_injective hd).trans ?_
    rw [← Fintype.card_subtype]
    exact PcsUse.card_truncate256_le _
  · push Not at hs
    have h0 : Finset.univ.filter (fun d : Digest320 ↦ stateOf d = s) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun d _ ↦ hs d
    rw [h0, Finset.card_empty]
    exact Nat.zero_le _

/-- At most `(H.length + 1) * 2^64` answers give a state used before. -/
theorem card_stateBad_le (H : Evals) (m : Bytes) :
    (Finset.univ.filter (stateBad H m)).card ≤ (H.length + 1) * 2 ^ 64 := by
  let S : List Bytes := m.take 32 :: H.map fun p ↦ p.1.take 32
  calc _ ≤ (Finset.univ.filter fun d : Digest320 ↦ ∃ s ∈ {s | s ∈ S}, stateOf d = s).card :=
        card_filter_mono fun d hd ↦ by
          rcases hd with ⟨p, hp, he⟩ | he
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩), he.symm⟩
          · exact ⟨_, List.mem_cons_self, he.symm⟩
    _ ≤ (H.length + 1) * 2 ^ 64 := by
          have hset : {s | s ∈ S} = (S.toFinset : Set Bytes) := by
            ext s
            simp
          refine card_exists_le _ S.finite_toSet ?_ _ fun s ↦ by convert card_stateOf_eq_le s
          rw [hset, Set.ncard_coe_finset]
          exact (List.toFinset_card_le _).trans (by simp [S])

end

/-! ## Fresh answers -/

section
open Spec Spec.Membership Spec.Field Spec.Keccak Spec.LeanIsa LeanPcs.Protocol LeanPcs.Field
open PcsUse (Evals BadSet FreshBad answersOf)
open LeanPcs (PermutationTranscript)
open Spec.LeanPcs (Digest320)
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

/-! ## Births off a bad set holding the collisions -/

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

/-- **A chain message is born after the message whose state it starts with**, when the bad set holds `stateBad`. -/
theorem born_before (hS : ∀ H m d, stateBad H m d → Bad H m d) {xp xn : Bytes} {dp dn : Digest320} {kp kn : ℕ}
    (hp : Born T (xp ++ [LeanPcs.keccakTag]) dp kp) (hn : Born T (xn ++ [LeanPcs.keccakTag]) dn kn)
    (hxn : 32 ≤ xn.length) (hs : xn.take 32 = stateOf dp) : kp < kn := by
  by_contra hle
  push Not at hle
  apply not_bad_of_born hf hp
  refine hS _ _ _ ?_
  have htake : (xn ++ [LeanPcs.keccakTag]).take 32 = stateOf dp := by
    rw [List.take_append_of_le_length hxn, hs]
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl ⟨_, born_mem hf hn hlt, htake⟩
  · subst heq
    have e := PcsUse.eq_of_born_same hp.lt hn.before (by rw [hn.after]; simp) hp.before (by rw [hp.after]; simp)
    exact Or.inr (e ▸ htake)

/-- **The message a state finds** is the one whose answer it is, when the bad set holds `keccakBad`. -/
theorem prevOf_eq (hK : ∀ H m d, PcsUse.keccakBad H m d → Bad H m d) {xp : Bytes} {dp : Digest320} {kp : ℕ}
    (hp : Born T (xp ++ [LeanPcs.keccakTag]) dp kp) {j : ℕ} (hj : kp < j) :
    prevOf (LeanPcs.pcsEvaluations (T.take j)) (stateOf dp) = some (xp ++ [LeanPcs.keccakTag], dp) := by
  have hmem := born_mem hf hp hj
  have hfk : ¬ FreshBad PcsUse.keccakBad T := fun h ↦ hf (freshBad_mono hK h)
  unfold prevOf
  rcases hq : List.find? (fun p ↦ p.1.getLast? == some LeanPcs.keccakTag && stateOf p.2 == stateOf dp)
    (LeanPcs.pcsEvaluations (T.take j)) with _ | q
  · rw [List.find?_eq_none] at hq
    exact (hq _ hmem (by simp)).elim
  · have hP := List.find?_some hq
    have hqm := List.mem_of_find?_eq_some hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hP
    have hqT : answersOf T q.1 = some q.2 :=
      PcsUse.answersOf_take_end hf (PcsUse.answersOf_of_mem (fun h ↦ hf (freshBad_of_take h)) hqm)
    have h1 : q.1 = xp ++ [LeanPcs.keccakTag] :=
      PcsUse.keccak_inj hfk (PcsUse.lookupEval_mem hqT) (PcsUse.lookupEval_mem (born_answer hf hp))
        hP.1 (by simp [PcsUse.IsKeccakMsg]) (KeccakHash.digestBytes_injective hP.2)
    have h2 : q.2 = dp := Option.some.inj (hqT.symm.trans (h1 ▸ born_answer hf hp))
    rw [hq]
    exact congrArg some (Prod.ext h1 h2)

end Born

end

end PcsUse.Chain

end
