module

public import VerifierCircuit.Count.Basic
public import Spec.VerifierCircuit.Universal.Transcript
import VerifierCircuit.Proof.Builder

/-!
# The sizes of the common steps of the recorder

The graded lemmas of the elements of `E`, the shuffle, the transcript and its sponge, the selections and the switched
steps, the arithmetic of lists, the sumchecks and the one-hot sizes. `X_costs` bounds the sizes that `X` adds, and each
such lemma whose hypotheses the search can close adds a rule to `count_lemma`. A bound that grows with the length of a
list takes a bound `k` of that length, so that the search closes it for a list whose length does not depend on earlier
results.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-! ## Loops with a bound for each element -/

section Sums

variable {m : Type → Type} [Monad m] [Counted m] {α β : Type}

/-- A loop whose body yields, moves an invariant from the count of the elements before it to the next count, and adds
the bound of its element. -/
theorem costs_forIn_sum {f : α → β → m (ForInStep β)} {n : α → Sizes} {I : Nat → β → Prop} (xs : List α) {init : β}
    (h : ∀ i x b, xs[i]? = some x → I i b → costs (f x b) (n x) fun s ↦ ∃ c, s = .yield c ∧ I (i + 1) c)
    (hi : I 0 init) : costs (forIn xs init f) (xs.map n).sum (I xs.length) := by
  induction xs generalizing I init with
  | nil => exact costs_le (Counted.pure hi) (by simp only [List.map_nil, List.sum_nil]; sizes_le)
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine costs_le (n := n a + (xs.map n).sum) (Counted.bind (h 0 a init rfl hi) fun s hs ↦ ?_)
      (by simp only [List.map_cons, List.sum_cons]; exact Sizes.le_refl _)
    obtain ⟨b, rfl, hb⟩ := hs
    exact ih (I := fun j ↦ I (j + 1)) (fun i x c hx hc ↦ h (i + 1) x c hx hc) hb

/-- A loop whose body at index `i` yields, moves an invariant from `i` to `i + 1` and adds the bound `n i`. -/
theorem costs_forIn_range {f : α → β → m (ForInStep β)} {n : Nat → Sizes} {I : Nat → β → Prop} (xs : List α)
    {init : β} (h : ∀ i x b, i < xs.length → I i b → costs (f x b) (n i) fun s ↦ ∃ c, s = .yield c ∧ I (i + 1) c)
    (hi : I 0 init) : costs (forIn xs init f) ((List.range xs.length).map n).sum (I xs.length) := by
  induction xs generalizing n I init with
  | nil =>
    exact costs_le (Counted.pure hi)
      (by simp only [List.length_nil, List.range_zero, List.map_nil, List.sum_nil]; sizes_le)
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine costs_le (n := n 0 + ((List.range xs.length).map fun i ↦ n (i + 1)).sum)
      (Counted.bind (h 0 a init (by simp) hi) fun s hs ↦ ?_)
      (by simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
          exact Sizes.le_refl _)
    obtain ⟨b, rfl, hb⟩ := hs
    exact ih (I := fun j ↦ I (j + 1)) (fun i x c hx hc ↦ h (i + 1) x c (by simpa using hx) hc) hb

/-- `mapM` adds the bound of each element, and its results have the facts of the body. -/
theorem costs_mapM_sum [LawfulMonad m] {f : α → m β} {n : α → Sizes} {Q : β → Prop} (xs : List α)
    (h : ∀ x ∈ xs, costs (f x) (n x) Q) : costs (xs.mapM f) (xs.map n).sum fun ys ↦ ∀ y ∈ ys, Q y := by
  induction xs with
  | nil => exact costs_le (Counted.pure (by simp)) (by simp only [List.map_nil, List.sum_nil]; sizes_le)
  | cons a xs ih =>
    rw [List.mapM_cons]
    exact costs_le (Counted.bind (h a (by simp)) fun y hy ↦ Counted.bind (ih fun x hx ↦ h x (by simp [hx]))
      fun ys hys ↦ Counted.pure (List.forall_mem_cons.mpr ⟨hy, hys⟩))
      (by simp only [List.map_cons, List.sum_cons]; sizes_le)

end Sums

/-- A sum of bounds `a + g x • c` is at most the count of the elements times `a` and the sum of `g` times `c`. -/
theorem sum_add_smul_le {α : Type} (a c : Sizes) (g : α → Nat) :
    ∀ xs : List α, (xs.map fun x ↦ a + g x • c).sum ≤ xs.length • a + (xs.map g).sum • c
  | [] => by simp only [List.map_nil, List.sum_nil, List.length_nil]; sizes_le
  | x :: xs => by
    have := sum_add_smul_le a c g xs
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    sizes_le

/-- `sum_add_smul_le` with bounds of the count of the elements and of the sum of `g`. -/
theorem sum_add_smul_le_of {α : Type} {a c : Sizes} {g : α → Nat} {xs : List α} {k s : Nat} (hk : xs.length ≤ k)
    (hs : (xs.map g).sum ≤ s) : (xs.map fun x ↦ a + g x • c).sum ≤ k • a + s • c := by
  have h := sum_add_smul_le a c g xs
  have := Nat.mul_le_mul_right a.gates hk
  have := Nat.mul_le_mul_right a.calls hk
  have := Nat.mul_le_mul_right a.records hk
  have := Nat.mul_le_mul_right c.gates hs
  have := Nat.mul_le_mul_right c.calls hs
  have := Nat.mul_le_mul_right c.records hs
  simp only [Sizes.le_def, Sizes.add_gates, Sizes.add_calls, Sizes.add_records, Sizes.smul_gates, Sizes.smul_calls,
    Sizes.smul_records] at h ⊢
  omega

/-- The first elements of a zip are a prefix of the first list. -/
theorem sum_zip_fst_le {α β : Type} (g : α → Nat) :
    ∀ (xs : List α) (ys : List β), ((xs.zip ys).map fun p ↦ g p.1).sum ≤ (xs.map g).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, _ :: ys => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    have := sum_zip_fst_le g xs ys
    omega

/-- The second elements of a zip are a prefix of the second list. -/
theorem sum_zip_snd_le {α β : Type} (g : β → Nat) :
    ∀ (xs : List α) (ys : List β), ((xs.zip ys).map fun p ↦ g p.2).sum ≤ (ys.map g).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: xs, y :: ys => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    have := sum_zip_snd_le g xs ys
    omega

/-- A change of one element adds at most `d` to a sum. -/
theorem sum_modify_le {α : Type} (h : α → Nat) (g : α → α) (d : Nat) :
    ∀ (l : List α) (i : Nat), (∀ x, l[i]? = some x → h (g x) ≤ h x + d) → ((l.modify i g).map h).sum ≤ (l.map h).sum + d
  | [], _, _ => by simp
  | x :: l, 0, hx => by
    simp only [List.modify_zero_cons, List.map_cons, List.sum_cons]
    have := hx x rfl
    omega
  | x :: l, i + 1, hx => by
    simp only [List.modify_succ_cons, List.map_cons, List.sum_cons]
    have := sum_modify_le h g d l i fun y hy ↦ hx y (by simpa using hy)
    omega

/-! ## Elements of `E` -/

theorem limbs_costs (v : Val) : Costs v.limbs ⟨1, 0, 0⟩ := by unfold Val.limbs; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply limbs_costs)

theorem constant_limbs_costs (v : E) : Costs (Val.constant v).limbs 0 := by unfold Val.limbs Val.constant; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply constant_limbs_costs)

theorem add_costs (a b : Val) : Costs (a.add b) ⟨1, 0, 0⟩ := by unfold Val.add; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply add_costs)

theorem scale_costs (x : Ext) (k l : E) : Costs (Val.scale x k l) ⟨1, 0, 0⟩ := by unfold Val.scale; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply scale_costs)

theorem mul_costs (a b : Val) : Costs (a.mul b) ⟨3, 0, 0⟩ := by unfold Val.mul; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply mul_costs)

theorem mul_constant_costs (a : Val) (c : E) : Costs (a.mul (Val.constant c)) ⟨1, 0, 0⟩ := by
  obtain ⟨cells, k⟩ := a
  cases cells with
  | none => exact costs_le (costs_pure _) (by sizes_le)
  | some x => exact scale_costs x k c

theorem val_free_costs (v : E) : Costs (Val.free v) 0 := by unfold Val.free; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply val_free_costs)

theorem val_value_costs (v : Val) : Costs v.value 0 :=
  build_quiet fun _ _ _ run ↦ by cases run; exact ⟨rfl, rfl, rfl, trivial⟩
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply val_value_costs)

theorem assertEq_costs (a b : Val) : Costs (a.assertEq b) ⟨1, 0, 0⟩ := by unfold Val.assertEq; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply assertEq_costs)

theorem assertNonzero_costs (a : Val) : Costs a.assertNonzero ⟨4, 0, 0⟩ := by unfold Val.assertNonzero; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply assertNonzero_costs)

private theorem groupsOfThree_length {α : Type} : ∀ l : List α, (groupsOfThree l).length = (l.length + 2) / 3
  | _ :: _ :: _ :: rest => by simp only [groupsOfThree, List.length_cons, groupsOfThree_length rest]; omega
  | [] | [_] | [_, _] => by simp [groupsOfThree]

private theorem length_le_of_mem_groupsOfThree {α : Type} {g : List α} :
    ∀ {l : List α}, g ∈ groupsOfThree l → g.length ≤ 3
  | _ :: _ :: _ :: _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact length_le_of_mem_groupsOfThree h
  | [], h => by simp [groupsOfThree] at h
  | [_], h | [_, _], h => by rw [List.mem_singleton.mp h]; simp

/-- `booleans` returns one value for each boolean. -/
theorem booleans_costs (values : List Bool) {k : Nat} (hk : values.length ≤ k) :
    costs (booleans values) (((k + 2) / 3) • ⟨5, 0, 0⟩) fun bs ↦ bs.length = values.length := by
  unfold booleans
  refine costs_le (Counted.bind (costs_mapM (n := 0) (Q := fun _ ↦ True) values fun _ _ ↦ free_costs _)
    fun bits hbits ↦ costs_bind (costs_forIn_le (n := ⟨5, 0, 0⟩) (k := (k + 2) / 3) _ _ ?_
      fun _ _ _ ↦ by count_auto) fun _ ↦ Counted.pure (by simp [hbits.1])) (by sizes_le)
  rw [groupsOfThree_length, hbits.1]; omega
macro_rules | `(tactic| count_lemma) => `(tactic| (with_reducible apply booleans_costs) <;> length_le)

theorem pack_costs (bits : List Val) (start : Nat) {k : Nat} (hk : bits.length ≤ k) :
    Costs (pack bits start) (((k + 2) / 3) • ⟨7, 0, 0⟩ + ⟨9, 0, 0⟩) := by
  unfold pack
  refine costs_le (costs_bind (guard_costs _) fun _ ↦ costs_bind (costs_forIn_le (n := ⟨7, 0, 0⟩)
    (k := (k + 2) / 3) _ _ ?_ fun ⟨group, _⟩ hg _ ↦ ?_) fun _ ↦ (by count_auto : Costs _ ⟨9, 0, 0⟩)) (by sizes_le)
  · simp only [List.length_zipIdx, groupsOfThree_length]; omega
  · have := length_le_of_mem_groupsOfThree (List.fst_mem_of_mem_zipIdx hg)
    count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| (with_reducible apply pack_costs) <;> length_le)

/-- `bits` returns one value for each bit from `start`. -/
theorem bits_costs (word : Word) (start : Nat) :
    costs (bits word start) ⟨274, 0, 0⟩ fun bs ↦ bs.length = 64 - start := by
  unfold bits
  refine costs_le (costs_bind (value_costs word) fun _ ↦ Counted.bind (booleans_costs _ (k := 64 - start) (by simp))
    fun bs hbs ↦ costs_bind (pack_costs bs start (k := 64 - start) (by simpa using Nat.le_of_eq hbs)) fun _ ↦
    costs_bind (assertEq_costs _ _) fun _ ↦ Counted.pure (by simpa using hbs)) (by sizes_le)
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply bits_costs)

/-! ## The shuffle -/

/-- A shuffle whose sides have one length adds its source records and the limbs of each record. -/
theorem recordShuffle_costs (src dst : List (Val × Val)) (h : src.length = dst.length) :
    Costs (recordShuffle src dst) ⟨2 * (src.length + dst.length), 0, src.length⟩ := by
  unfold recordShuffle
  have ext (x : Val × Val) : Costs (do pure (← x.1.limbs, ← x.2.limbs) : Build Record) ⟨2, 0, 0⟩ := by count_auto
  refine costs_le (n := src.length • ⟨2, 0, 0⟩ + (dst.length • ⟨2, 0, 0⟩ + ⟨0, 0, src.length⟩))
    (Counted.bind (costs_mapM src fun x _ ↦ ext x) fun a ha ↦ Counted.bind (costs_mapM dst fun x _ ↦ ext x)
      fun b hb ↦ ?_) (by sizes_le)
  rw [← ha.1]
  exact push_costs ⟨a, b⟩ (by rw [ha.1, hb.1, h])

/-- The destination of `shuffle` has one row for each row of its source. -/
theorem shuffle_costs (rows : List (Val × Val)) (dest : List Nat) :
    costs (shuffle rows dest) ⟨4 * rows.length, 0, rows.length⟩ fun dst ↦ dst.length = rows.length := by
  unfold shuffle assignShuffle
  refine costs_le (costs_bind get_build fun _ ↦ Counted.bind (costs_mapM_length (n := 0) (Q := fun _ ↦ True) _
    (Proof.shuffleHints_length ..) fun _ _ ↦ by unfold freeRecord; count_auto) fun dst hdst ↦
    costs_bind (costs_le (recordShuffle_costs rows dst hdst.1.symm) (k := ⟨4 * rows.length, 0, rows.length⟩)
      (by rw [hdst.1]; sizes_le)) fun _ ↦ Counted.pure hdst.1) (by sizes_le)
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply shuffle_costs)

/-! ## The transcript -/

theorem read_costs (side : Side) (size : Nat) : Costs (Transcript.read side size) 0 := by
  unfold Transcript.read; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply read_costs)

theorem word_costs : Costs Transcript.word 0 := by unfold Transcript.word; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply word_costs)

theorem next_costs : Costs Transcript.next 0 := by unfold Transcript.next; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply next_costs)

/-- The sponge steps keep at most four pending values, so that a duplex reads at most four values. -/
theorem duplex_costs (s : Sponge) (h : s.pending.length ≤ 4) : costs s.duplex ⟨4, 1, 0⟩ fun u ↦ u.pending = [] := by
  unfold Sponge.duplex
  exact costs_le (costs_bind (costs_mapM_le (n := ⟨1, 0, 0⟩) s.pending h fun _ _ ↦ by count_auto) fun _ ↦
    costs_bind (keccak_costs _) fun _ ↦ Counted.pure rfl) (by sizes_le)

theorem absorb_costs (s : Sponge) (v : Val) (tag : UInt64) (h : s.pending.length ≤ 4) :
    costs (s.absorb v tag) ⟨4, 1, 0⟩ fun u ↦ u.pending.length ≤ 4 := by
  unfold Sponge.absorb
  refine costs_le (n := 0 + (⟨4, 1, 0⟩ + 0)) (costs_bind (guard_costs _) fun _ ↦ ?_) (by sizes_le)
  split
  · exact Counted.bind (duplex_costs s h) fun u hu ↦ Counted.pure (by simp [hu])
  · exact costs_le (Counted.bind (Counted.pure (P := (· = s)) rfl) fun u hu ↦ Counted.pure (by
      subst hu; simp only [List.length_append, List.length_cons, List.length_nil]; omega))
      (by sizes_le)

theorem challenge_costs (s : Sponge) : Costs s.challenge ⟨1, 0, 0⟩ := by unfold Sponge.challenge; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply challenge_costs)

theorem sponge_sample_costs (s : Sponge) (h : s.pending.length ≤ 4) :
    costs s.sample ⟨5, 1, 0⟩ fun r ↦ r.2.pending.length ≤ 4 := by
  unfold Sponge.sample
  split
  · exact costs_le (Counted.pure h) (by sizes_le)
  · exact costs_le (Counted.bind (duplex_costs s h) fun u hu ↦ costs_bind (challenge_costs u) fun _ ↦
      Counted.pure (by simp [hu])) (by sizes_le)

theorem absorbNonce_costs (s : Sponge) (v : Val) (h : s.pending.length ≤ 4) :
    costs (s.absorbNonce v) ⟨9, 2, 0⟩ fun r ↦ r.2.pending.length ≤ 4 := by
  unfold Sponge.absorbNonce
  exact costs_le (Counted.bind (absorb_costs s v 4 h) fun u hu ↦ Counted.bind (duplex_costs u hu) fun w hw ↦
    costs_bind (challenge_costs w) fun _ ↦ Counted.pure (by simp [hw])) (by sizes_le)

theorem observe_costs (v : Val) : Costs (Transcript.observe v) ⟨4, 1, 0⟩ := by
  unfold Transcript.observe
  exact costs_le (get_bind fun t ready ↦ Counted.bind (lift_costs (absorb_costs t.sponge v 1 ready)) fun _ h ↦
    set_costs h) (by sizes_le)
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply observe_costs)

theorem sample_costs : Costs Transcript.sample ⟨5, 1, 0⟩ := by
  unfold Transcript.sample
  exact costs_le (get_bind fun t ready ↦ Counted.bind (lift_costs (sponge_sample_costs t.sponge ready)) fun _ h ↦
    costs_bind (set_costs h) fun _ ↦ costs_pure _) (by sizes_le)
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply sample_costs)

theorem nextScalar_costs : Costs Transcript.nextScalar ⟨4, 1, 0⟩ := by unfold Transcript.nextScalar; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply nextScalar_costs)

theorem nextScalars_costs (n : Nat) :
    costs (Transcript.nextScalars n) (n • ⟨4, 1, 0⟩) fun vs ↦ vs.length = n :=
  Counted.mono (costs_mapM (List.range n) fun _ _ ↦ nextScalar_costs) (by sizes_le) fun _ h ↦ by simpa using h.1
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply nextScalars_costs)

theorem samples_costs (n : Nat) : costs (Transcript.samples n) (n • ⟨5, 1, 0⟩) fun vs ↦ vs.length = n :=
  Counted.mono (costs_mapM (List.range n) fun _ _ ↦ sample_costs) (by sizes_le) fun _ h ↦ by simpa using h.1
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply samples_costs)

theorem nextDigest_costs : Costs Transcript.nextDigest ⟨8, 2, 0⟩ := by unfold Transcript.nextDigest; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply nextDigest_costs)

theorem grindCheck_costs (n : Nat) : Costs (Transcript.grindCheck n) ⟨283, 2, 0⟩ := by
  unfold Transcript.grindCheck
  split
  · exact costs_le (costs_pure _) (by sizes_le)
  · exact costs_le (costs_bind next_costs fun nonce ↦ get_bind fun t ready ↦
      Counted.bind (lift_costs (absorbNonce_costs t.sponge nonce ready)) fun _ h ↦
      costs_bind (set_costs h) fun _ ↦ costs_discard (lift_costs (bits_costs _ n))) (by sizes_le)
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply grindCheck_costs)

theorem nextScalarOr_costs (padding : E) : Costs (Transcript.nextScalarOr padding) ⟨4, 1, 0⟩ := by
  unfold Transcript.nextScalarOr words; rw [Proof.mapM_three]; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply nextScalarOr_costs)

/-! ## Selections and switched steps -/

theorem mux_costs (sel on off : Val) : Costs (mux sel on off) ⟨5, 0, 0⟩ := by unfold mux; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply mux_costs)

theorem muxVal_costs (sel on keep : Val) : Costs (Mux.mux on sel keep) ⟨5, 0, 0⟩ := mux_costs sel on keep
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply muxVal_costs)

theorem assertEqIf_costs (sel a b : Val) : Costs (assertEqIf sel a b) ⟨5, 0, 0⟩ := by unfold assertEqIf; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply assertEqIf_costs)

theorem muxPair_costs {α β : Type} [Mux α] [Mux β] {sel : Val} {keep : α × β} {k₁ k₂ : Sizes} {P₁ : α → Prop}
    {P₂ : β → Prop} (h₁ : ∀ x, costs (Mux.mux x sel keep.1) k₁ P₁) (h₂ : ∀ x, costs (Mux.mux x sel keep.2) k₂ P₂)
    (on : α × β) : costs (Mux.mux on sel keep) (k₁ + k₂) fun r ↦ P₁ r.1 ∧ P₂ r.2 := by
  dsimp only [Mux.mux]
  exact costs_le (Counted.bind (h₁ _) fun _ hx ↦ Counted.bind (h₂ _) fun _ hy ↦ Counted.pure ⟨hx, hy⟩) (by sizes_le)

theorem muxList_costs {α : Type} [Mux α] {sel : Val} {keep : List α} {k : Sizes}
    (h : ∀ a b : α, Costs (Mux.mux a sel b) k) (on : List α) :
    costs (Mux.mux on sel keep) (keep.length • k) fun ys ↦ ys.length = keep.length := by
  dsimp only [Mux.mux]
  exact costs_le (Counted.bind (guard_costs _) fun _ hl ↦ Counted.mono (costs_mapM_length _ (by simp [hl])
    fun x _ ↦ h x.1 x.2) (Sizes.le_refl _) fun _ h ↦ h.1) (by sizes_le)

theorem muxWords_costs {n : Nat} (sel : Val) (on keep : Vector Word n) :
    Costs (Mux.mux on sel keep) (((n + 2) / 3) • ⟨6, 0, 0⟩) := by
  dsimp only [Mux.mux]
  refine costs_le (costs_bind (constant_costs 0) fun _ ↦ costs_bind (costs_mapM_le (n := ⟨6, 0, 0⟩)
    (k := (n + 2) / 3) _ (by simp [groupsOfThree_length]) fun _ _ ↦ by count_auto) fun _ ↦
    costs_dite (fun _ ↦ costs_pure _) fun _ ↦ failure_costs (n := 0)) (by sizes_le)

/-- The selection of a sponge with at most four pending values. -/
theorem muxSponge_costs (sel : Val) (on keep : Sponge) (h : on.pending.length ≤ 4) :
    costs (Mux.mux on sel keep) ⟨79, 0, 0⟩ fun u ↦ u.pending.length ≤ 4 := by
  unfold instMuxSponge; dsimp only
  refine costs_le (n := 0 + (0 + (4 • ⟨5, 0, 0⟩ + (9 • ⟨6, 0, 0⟩ + ⟨5, 0, 0⟩))))
    (costs_bind (guard_costs _) fun _ ↦ costs_bind (guard_costs _) fun _ ↦ Counted.bind (costs_le (costs_mapM
      (Q := fun _ ↦ True) _ fun _ _ ↦ ?_) (Sizes.smul_le_smul_right ⟨5, 0, 0⟩ (l := 4) ?_)) fun pending hp ↦
    costs_bind (muxWords_costs _ _ _) fun _ ↦ ?_) (by sizes_le)
  · count_auto
  · simp only [List.length_zip]; omega
  · have : pending.length ≤ 4 := by simp only [hp.1, List.length_zip]; omega
    split
    · exact costs_le (Counted.bind (costs_map _ (mux_costs _ _ _)) fun _ _ ↦ Counted.pure this) (by sizes_le)
    · exact costs_le (Counted.bind (costs_pure _) fun _ _ ↦ Counted.pure this) (by sizes_le)

theorem readIf_costs {α : Type} {sel : Val} {step : Walk α} {n : Sizes} {P : α → Prop} (hstep : costs step n P) :
    Costs (Transcript.readIf sel step) n := by
  unfold Transcript.readIf; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply readIf_costs)

/-- A switched step records the step, the selection of the sponge and the selection of the output. Its output has a
fact that the step, the kept value and the selection give. -/
theorem switched_costs {α : Type} [Mux α] {sel : Val} {keep : α} {step : Walk α} {n k : Sizes} {Q : α → Prop}
    (hstep : costs step n Q) (hkeep : Q keep) (hmux : ∀ x, costs (Mux.mux x sel keep) k Q) :
    costs (Transcript.switched sel keep step) (n + ⟨79, 0, 0⟩ + k) Q := by
  unfold Transcript.switched
  split
  · exact costs_le hstep (by sizes_le)
  · split
    · exact costs_le (Counted.pure hkeep) (by sizes_le)
    · exact costs_le (get_bind fun t₀ _ ↦ costs_bind (readIf_costs hstep) fun output ↦ get_bind fun t ready ↦
        Counted.bind (lift_costs (muxSponge_costs sel t.sponge t₀.sponge ready)) fun _ h ↦
        costs_bind (set_costs h) fun _ ↦ lift_costs (hmux output)) (by sizes_le)

theorem grindCheckIf_costs (sel : Val) (n : Nat) : Costs (Transcript.grindCheckIf sel n) ⟨603, 2, 0⟩ := by
  unfold Transcript.grindCheckIf
  split
  · exact costs_le (grindCheck_costs n) (by sizes_le)
  · refine costs_le (Counted.bind (guard_walk _) fun _ h64 ↦ costs_bind next_costs fun nonce ↦
      get_bind fun t ready ↦ Counted.bind (lift_costs (absorbNonce_costs t.sponge nonce ready)) fun _ h ↦
      costs_bind (set_costs h) fun _ ↦ (?_ : Costs _ ⟨594, 0, 0⟩)) (by sizes_le)
    count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply grindCheckIf_costs)

/-! ## Arithmetic of lists -/

theorem sum_costs (xs : List Val) {k : Nat} (hk : xs.length ≤ k) : Costs (sum xs) (k • ⟨1, 0, 0⟩) := by
  unfold sum; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| (with_reducible apply sum_costs) <;> length_le)

theorem product_costs (xs : List Val) {k : Nat} (hk : xs.length ≤ k) :
    Costs (product xs) (k • ⟨3, 0, 0⟩) := by
  unfold product; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| (with_reducible apply product_costs) <;> length_le)

theorem polyEval_costs (cs : List Val) (r : Val) {k : Nat} (hk : cs.length ≤ k) :
    Costs (polyEval cs r) (k • ⟨4, 0, 0⟩) := by
  unfold polyEval; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| (with_reducible apply polyEval_costs) <;> length_le)

theorem dot_costs (left right : List Val) {k : Nat} (hk : left.length ≤ k) :
    Costs (dot left right) (k • ⟨4, 0, 0⟩) := by
  unfold dot; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| (with_reducible apply dot_costs) <;> length_le)

theorem eqEval_costs (left right : List Val) {k : Nat} (hk : left.length ≤ k) :
    Costs (eqEval left right) (k • ⟨5, 0, 0⟩) := by
  unfold eqEval; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| (with_reducible apply eqEval_costs) <;> length_le)

theorem powers_costs (base : Val) (count : Nat) : Costs (powers base count) (count • ⟨3, 0, 0⟩) := by
  simp only [powers, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply powers_costs)

theorem indexMle_costs (point : List Val) {k : Nat} (hk : point.length ≤ k) :
    Costs (indexMle point) (k • ⟨7, 0, 0⟩) := by
  unfold indexMle; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| (with_reducible apply indexMle_costs) <;> length_le)

theorem paddingWeight_costs (point bs : List Val) {k : Nat} (hk : point.length ≤ k) :
    Costs (paddingWeight point bs) (k • ⟨9, 0, 0⟩ + ⟨4, 0, 0⟩) := by
  unfold paddingWeight; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| (with_reducible apply paddingWeight_costs) <;> length_le)

theorem eqAbove_costs (p : LeanVM.Protocol.Verifier.Placement) (point : List Val) {k : Nat} (hk : point.length ≤ k) :
    Costs (eqAbove p point) (k • ⟨5, 0, 0⟩) := by
  unfold eqAbove selectorPoint; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| (with_reducible apply eqAbove_costs) <;> length_le)

theorem foldPairs_costs {f : Val → Val → Build Val} {k : Sizes} (h : ∀ a b, Costs (f a b) k) :
    ∀ xs : List Val, costs (foldPairs f xs) ((xs.length / 2) • k) fun ys ↦ ys.length = xs.length / 2
  | a :: b :: rest => by
    unfold foldPairs
    refine costs_le (Counted.bind (h a b) fun _ _ ↦ Counted.bind (foldPairs_costs h rest) fun ys hys ↦
      Counted.pure ?_) ?_
    · simp only [List.length_cons, hys]; omega
    · simp only [List.length_cons, show (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 by omega]; sizes_le
  | [] => costs_le (Counted.pure rfl) (by sizes_le)
  | [_] => failure_costs

/-- The evaluation of the multilinear with `values` at `point` folds at most half of the values per coordinate. -/
theorem multilinearEval_costs (values point : List Val) {k l : Nat} (hk : values.length ≤ k) (hl : point.length ≤ l) :
    Costs (multilinearEval values point) (l • ((k / 2) • ⟨5, 0, 0⟩)) := by
  unfold multilinearEval
  refine costs_le (costs_bind (guard_costs _) fun _ ↦ costs_bind (costs_le (costs_foldlM
    (I := fun xs : List Val ↦ xs.length ≤ k) (n := (k / 2) • ⟨5, 0, 0⟩) point
    (fun xs hxs _ _ ↦ Counted.mono (foldPairs_costs (k := ⟨5, 0, 0⟩) (fun _ _ ↦ by count_auto) xs)
      (Sizes.smul_le_smul_right _ (Nat.div_le_div_right hxs)) fun _ h ↦ by omega) hk)
    (Sizes.smul_le_smul_right _ hl)) fun _ ↦ option_costs _) (by sizes_le)
macro_rules | `(tactic| count_lemma) => `(tactic| (with_reducible apply multilinearEval_costs) <;> length_le)

/-- A fold from `2 ^ j` elements whose body adds four gates for each element and doubles them. -/
private theorem doubling_costs {f : List Val → Val → Build (List Val)}
    (h : ∀ low r, costs (f low r) (low.length • ⟨4, 0, 0⟩) fun e ↦ e.length = 2 * low.length) :
    ∀ (xs low : List Val) (j : Nat), low.length = 2 ^ j →
      costs (xs.foldlM f low) ((2 ^ (j + xs.length) - 2 ^ j) • ⟨4, 0, 0⟩) fun e ↦ e.length = 2 ^ (j + xs.length)
  | [], low, j, hl => costs_le (Counted.pure hl) (by sizes_le)
  | r :: xs, low, j, hl => by
    rw [List.foldlM_cons]
    have exponent : j + 1 + xs.length = j + (r :: xs).length := by simp only [List.length_cons]; omega
    have double : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    have grows : 2 ^ (j + 1) ≤ 2 ^ (j + 1 + xs.length) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [← exponent]
    refine costs_le (n := 2 ^ j • ⟨4, 0, 0⟩ + (2 ^ (j + 1 + xs.length) - 2 ^ (j + 1)) • ⟨4, 0, 0⟩)
      (Counted.bind (hl ▸ h low r) fun e he ↦ doubling_costs h xs e (j + 1) (by rw [he, double])) (by sizes_le)

/-- The equality table of `point` has `2 ^ point.length` entries. -/
theorem eqKernel_costs (point : List Val) {k : Nat} (hk : point.length ≤ k) :
    costs (eqKernel point) (2 ^ k • ⟨4, 0, 0⟩) fun e ↦ e.length = 2 ^ point.length := by
  unfold eqKernel
  have := Nat.pow_le_pow_right (n := 2) (by omega) hk
  refine Counted.mono (doubling_costs (fun low r ↦ ?_) point _ 0 rfl) (by rw [Nat.zero_add]; sizes_le)
    fun _ h ↦ by simpa using h
  refine costs_le (Counted.bind (costs_mapM (n := ⟨4, 0, 0⟩) (Q := fun _ ↦ True) low fun _ _ ↦ by count_auto)
    fun pairs hp ↦ Counted.pure ?_) (by sizes_le)
  simp only [List.length_append, List.length_map, hp.1]; omega
macro_rules | `(tactic| count_lemma) => `(tactic| (with_reducible apply eqKernel_costs) <;> length_le)

/-! ## Sumchecks -/

/-- A round polynomial has at most `count + 2` coefficients. -/
theorem roundPoly_costs (count : Nat) (claim : Val) (eq : Option Val) :
    costs (Transcript.sumcheckRoundPoly count claim eq) ((count + 1) • ⟨5, 1, 0⟩ + ⟨4, 0, 0⟩)
      fun cs ↦ cs.length ≤ count + 2 := by
  unfold Transcript.sumcheckRoundPoly
  split
  · refine costs_le (costs_bind nextScalar_costs fun _ ↦ Counted.bind (nextScalars_costs _) fun tail ht ↦
      costs_bind (lift_costs (costs_foldlM_le tail _ (Nat.le_of_eq ht) fun _ _ _ ↦ add_costs _ _)) fun _ ↦
      costs_bind (lift_costs (add_costs _ _)) fun _ ↦ Counted.pure (by simp [ht])) (by sizes_le)
  · refine costs_le (Counted.bind (nextScalars_costs _) fun tail ht ↦
      costs_bind (lift_costs (costs_foldlM_le tail _ (Nat.le_of_eq ht) fun _ _ _ ↦ add_costs _ _)) fun _ ↦
      costs_bind (lift_costs (mul_costs _ _)) fun _ ↦ costs_bind (lift_costs (add_costs _ _)) fun _ ↦
        Counted.pure (by simp only [List.length_cons, ht]; omega)) (by sizes_le)

/-- The sizes of a round of a sumcheck with `count` coefficients. -/
def roundCost (count : Nat) : Sizes := ⟨9 * count + 22, count + 2, 0⟩

/-- The point of a sumcheck has one coordinate for each round. -/
theorem sumcheck_costs (claim : Val) (count : Nat) (equalities : List (Option Val)) :
    costs (sumcheck claim count equalities) (equalities.length • roundCost count)
      fun r ↦ r.1.length = equalities.length := by
  unfold sumcheck
  refine costs_le (Counted.bind (costs_forIn_index equalities (I := fun i (b : Val × Array Val) ↦ b.2.size = i)
    (n := roundCost count) (fun i _ b _ _ hb ↦ ?_) rfl) fun b hb ↦ Counted.pure (by simpa using hb)) (by sizes_le)
  exact costs_le (Counted.bind (roundPoly_costs count b.1 _) fun cs hcs ↦ costs_bind sample_costs fun _ ↦
    costs_bind (lift_costs (polyEval_costs cs _ hcs)) fun _ ↦
      Counted.pure ⟨_, rfl, by simp [hb]⟩) (by simp only [roundCost]; sizes_le)

/-- The point of a switched sumcheck has one coordinate for each round. -/
theorem switchedSumcheck_costs (claim : Val) (count : Nat) (rounds : List (Val × Option Val)) :
    costs (Universal.switchedSumcheck claim count rounds) (rounds.length • (roundCost count + ⟨89, 0, 0⟩))
      fun r ↦ r.1.length = rounds.length := by
  unfold Universal.switchedSumcheck
  have step (claim : Val) (eq : Option Val) : Costs (do
      let cs ← Transcript.sumcheckRoundPoly count claim eq
      let r ← Transcript.sample
      return (r, ← polyEval cs r) : Walk (Val × Val)) (roundCost count) :=
    costs_le (Counted.bind (roundPoly_costs count claim eq) fun cs hcs ↦ costs_bind sample_costs fun _ ↦
      costs_bind (lift_costs (polyEval_costs cs _ hcs)) fun _ ↦
        costs_pure _) (by simp only [roundCost]; sizes_le)
  refine costs_le (Counted.bind (costs_forIn_index rounds (I := fun i (b : Val × Array Val) ↦ b.2.size = i)
    (n := roundCost count + ⟨89, 0, 0⟩) (fun i x b _ _ hb ↦ ?_) rfl) fun b hb ↦ Counted.pure (by simpa using hb))
    (by sizes_le)
  exact costs_le (Counted.bind (switched_costs (step b.1 x.2) trivial fun _ ↦
    costs_forget (muxPair_costs (fun _ ↦ muxVal_costs _ _ _) (fun _ ↦ muxVal_costs _ _ _) _)) fun _ _ ↦
    Counted.pure ⟨_, rfl, by simp [hb]⟩) (by sizes_le)

/-- A switched step with the selector one is the step. -/
theorem switched_one_costs {α : Type} [Mux α] {keep : α} {step : Walk α} {n : Sizes} {Q : α → Prop}
    (hstep : costs step n Q) : costs (Transcript.switched (.constant 1) keep step) n Q := by
  unfold Transcript.switched
  exact costs_le (by simpa using hstep) (Sizes.le_refl _)

/-- A switched sumcheck selects the sponge and the output only in the rounds whose selector is not one. -/
theorem switchedSumcheck_ones_costs (claim : Val) (count : Nat) (rounds : List (Val × Option Val)) {switches : Nat}
    (hswitches : (rounds.filter fun r ↦ r.1 ≠ .constant 1).length ≤ switches) :
    costs (Universal.switchedSumcheck claim count rounds) (rounds.length • roundCost count + switches • ⟨89, 0, 0⟩)
      fun r ↦ r.1.length = rounds.length := by
  unfold Universal.switchedSumcheck
  have step (claim : Val) (eq : Option Val) : Costs (do
      let cs ← Transcript.sumcheckRoundPoly count claim eq
      let r ← Transcript.sample
      return (r, ← polyEval cs r) : Walk (Val × Val)) (roundCost count) :=
    costs_le (Counted.bind (roundPoly_costs count claim eq) fun cs hcs ↦ costs_bind sample_costs fun _ ↦
      costs_bind (lift_costs (polyEval_costs cs _ hcs)) fun _ ↦
        costs_pure _) (by simp only [roundCost]; sizes_le)
  let n := fun r : Val × Option Val ↦ roundCost count + if r.1 = .constant 1 then 0 else ⟨89, 0, 0⟩
  have total : ∀ rs : List (Val × Option Val),
      (rs.map n).sum ≤ rs.length • roundCost count + (rs.filter fun r ↦ r.1 ≠ .constant 1).length • ⟨89, 0, 0⟩ := by
    intro rs
    induction rs with
    | nil => simp only [List.map_nil, List.sum_nil]; sizes_le
    | cons r rs ih =>
      by_cases hr : r.1 = .constant 1 <;>
        simp only [n, List.map_cons, List.sum_cons, List.filter_cons, hr, ne_eq, not_true_eq_false, not_false_eq_true,
          decide_false, decide_true, ↓reduceIte, Bool.false_eq_true, List.length_cons] at ih ⊢ <;>
        sizes_le
  refine costs_le (Counted.bind (costs_forIn_sum rounds (I := fun i (b : Val × Array Val) ↦ b.2.size = i)
    (n := n) (fun i x b _ hb ↦ ?_) rfl) fun b hb ↦ Counted.pure (by simpa using hb))
    (by have := total rounds; sizes_le)
  by_cases hx : x.1 = .constant 1
  · obtain ⟨sel, eq⟩ := x
    simp only at hx; subst hx
    exact costs_le (Counted.bind (switched_one_costs (step b.1 eq)) fun _ _ ↦ Counted.pure ⟨_, rfl, by simp [hb]⟩)
      (by simp only [n, ↓reduceIte]; sizes_le)
  · exact costs_le (Counted.bind (switched_costs (step b.1 x.2) trivial fun _ ↦
      costs_forget (muxPair_costs (fun _ ↦ muxVal_costs _ _ _) (fun _ ↦ muxVal_costs _ _ _) _)) fun _ _ ↦
      Counted.pure ⟨_, rfl, by simp [hb]⟩) (by simp only [n, hx, ↓reduceIte]; sizes_le)

/-! ## One-hot sizes -/

/-- `addTo` adds at most one sum and one pair. -/
theorem oneHot_addTo_costs (entry value : Val) : ∀ distinct : List (Val × Val),
    costs (OneHot.addTo distinct entry value) ⟨1, 0, 0⟩ fun r ↦ r.length ≤ distinct.length + 1
  | [] => by simp only [OneHot.addTo]; exact costs_le (Counted.pure (by simp)) (by sizes_le)
  | (v, _) :: rest => by
    simp only [OneHot.addTo]
    split
    · exact costs_le (costs_bind (add_costs _ _) fun _ ↦ Counted.pure (by simp)) (by sizes_le)
    · exact costs_le (Counted.bind (oneHot_addTo_costs entry value rest) fun _ h ↦
      Counted.pure (by simp only [List.length_cons]; omega))
        (by sizes_le)

theorem oneHot_select_costs (o : OneHot) (values : List Val) :
    Costs (o.select values) (o.entries.length • ⟨5, 0, 0⟩) := by
  unfold OneHot.select
  refine costs_le (n := 0 + o.entries.length • ⟨5, 0, 0⟩) (costs_bind (guard_costs _) fun _ ↦ ?_) (by sizes_le)
  split
  · split
    · exact costs_le (costs_pure _) (by sizes_le)
    · refine costs_le (Counted.bind (costs_foldlM_index (I := fun i (d : List (Val × Val)) ↦ d.length ≤ i)
        (n := ⟨1, 0, 0⟩) _ (fun _ d _ _ _ hd ↦ Counted.mono (oneHot_addTo_costs _ _ d) (Sizes.le_refl _)
          fun _ h ↦ by omega)
        (Nat.le_refl 0)) fun d hd ↦ costs_foldlM_le (n := ⟨4, 0, 0⟩) (k := o.entries.length) _ _ ?_
          fun _ _ _ ↦ by count_auto) ?_
      · have := List.length_filter_le (fun x : Val × Val ↦ decide (x.1 ≠ .constant 0)) d
        simp only [List.length_zip] at hd; omega
      · simp only [List.length_zip]; sizes_le
  · exact failure_costs
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply oneHot_select_costs)

theorem oneHot_mask_costs (o : OneHot) : Costs o.mask (o.entries.length • ⟨1, 0, 0⟩) := by
  unfold OneHot.mask; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply oneHot_mask_costs)

/-- A one-hot size from `low` to `high` has at most `high - low + 1` entries. -/
theorem oneHot_new_costs (low high value : Nat) :
    costs (OneHot.new low high value) (2 ^ log2Ceil (high - low + 1) • ⟨10, 0, 0⟩)
      fun o ↦ o.low = low ∧ o.entries.length ≤ high - low + 1 := by
  unfold OneHot.new
  have := Nat.lt_two_pow_self (n := log2Ceil (high - low + 1))
  refine costs_le (costs_bind (guard_costs _) fun _ ↦ costs_bind (guard_costs _) fun _ ↦
    Counted.bind (booleans_costs _ (k := log2Ceil (high - low + 1)) (by simp)) fun bits hbits ↦
    Counted.bind (eqKernel_costs bits (k := log2Ceil (high - low + 1)) (by simpa using Nat.le_of_eq hbits))
      fun entries he ↦
    costs_bind (costs_forIn_le (n := ⟨1, 0, 0⟩) (k := 2 ^ log2Ceil (high - low + 1)) _ _ ?_
      fun _ _ _ ↦ by count_auto) fun _ ↦ Counted.pure ⟨rfl, List.length_take_le ..⟩) (by sizes_le)
  simp only [List.length_drop, he, hbits, List.length_map, List.length_range]; omega
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply oneHot_new_costs)

end VerifierCircuit.Count

end
