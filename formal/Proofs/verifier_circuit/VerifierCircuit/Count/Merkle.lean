module

public import VerifierCircuit.Count.Library
public import LeanPCS.Spec.VerifierCircuit.Universal.Merkle
import VerifierCircuit.Proof.FinishPoolOpenings

/-!
# The sizes of the Merkle openings on the pool

An opening with `q` queries adds a leaf, a hash, a fold and a claim for each entry and a shuffle of `q` records. The
close of the pool adds its units, free claims and sinks and a shuffle of all given claims. Each shuffle keeps
`Balanced`, so the two sides of each shuffle of a recorded circuit have one length.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Count

open Spec.Field Spec.VerifierCircuit
open Spec.VerifierCircuit.Universal.Merkle (Pool)

/-- The sizes of a hash of `n` words, a Keccak-f call and at most 12 gates for each block of 17 words. -/
def hashCost (n : Nat) : Sizes := (n / 17 + 1) • ⟨12, 1, 0⟩

theorem forIn_pure_costs {α β : Type} (xs : List α) (init : β) (f : α → β → β) :
    Costs (forIn xs init fun x s ↦ (pure (ForInStep.yield (f x s)) : Build _)) 0 :=
  costs_le (costs_forIn_le (n := 0) xs init (Nat.le_refl _) fun _ _ _ ↦ costs_pure _) (by sizes_le)

theorem option_fact {α : Type} (o : Option α) : costs (liftM o : Build α) 0 fun x ↦ o = some x := by
  refine build_quiet fun s x t run ↦ ?_
  cases o <;> simp [liftM, monadLift, MonadLift.monadLift] at run
  obtain ⟨rfl, rfl⟩ := run; exact ⟨rfl, rfl, rfl, rfl⟩

theorem option_walk {α : Type} (o : Option α) : costs (liftM o : Walk α) 0 fun x ↦ o = some x :=
  lift_costs (option_fact o)

/-- A hash absorbs a block of 17 words with one Keccak-f call, and the sum of a later block into the lanes takes at
most 12 gates. -/
theorem hash_costs (ws : List Word) : Costs (Merkle.hash ws) (hashCost ws.length) := by
  unfold Spec.VerifierCircuit.Merkle.hash hashCost
  refine costs_le (n := (ws.length / 17 + 1) • ⟨12, 1, 0⟩ + 0) ?_ (by sizes_le)
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  refine costs_bind (costs_forIn_le (k := ws.length / 17 + 1) _ _ (by simp) fun i _ s ↦ ?_) fun _ ↦ ?_
  · refine costs_le (n := 17 • 0 + max (⟨0, 1, 0⟩ + 0) (6 • ⟨2, 0, 0⟩ + (⟨0, 1, 0⟩ + 0))) ?_ (by sizes_le)
    refine costs_bind (vector_mapM _ fun _ ↦ ?_) fun input ↦ costs_ite (costs_bind (keccak_costs _) fun _ ↦
      costs_pure _) (costs_bind (costs_forIn_le (k := 6) _ _ (by simp) fun g _ s ↦ ?_) fun _ ↦
      costs_bind (keccak_costs _) fun _ ↦ costs_pure _)
    · split
      · exact costs_pure _
      · exact constant_costs _
    · exact costs_le (costs_ite (costs_bind (add_costs _ _) fun _ ↦ costs_bind (limbs_costs _) fun _ ↦
        costs_bind (forIn_pure_costs _ _ _) fun _ ↦ costs_pure _) (costs_pure _)) (by sizes_le)
  · split
    · exact costs_pure _
    · exact failure_costs

theorem record_costs (c : Universal.Merkle.Claim) : Costs c.record ⟨2, 0, 0⟩ := by
  unfold Universal.Merkle.Claim.record; count_auto

theorem give_costs (p : Pool) (c : Universal.Merkle.Claim) :
    costs (p.give c) ⟨2, 0, 0⟩ fun r ↦ r.gives.size = p.gives.size + 1 :=
  costs_le (costs_bind (record_costs c) fun _ ↦ Counted.pure (by simp)) (by sizes_le)

theorem take_costs (p : Pool) (c : Universal.Merkle.Claim) : costs (p.take c) ⟨2, 0, 0⟩ fun r ↦ r.gives = p.gives :=
  costs_le (costs_bind (record_costs c) fun _ ↦ Counted.pure rfl) (by sizes_le)

/-- A hash unit hashes two digests in one block and gives one claim. -/
theorem unit_costs (p : Pool) (node : Universal.Merkle.Node) :
    costs (p.unit node) ⟨25, 1, 0⟩ fun r ↦ r.gives.size = p.gives.size + 1 := by
  unfold Universal.Merkle.Pool.unit
  have pair (a b : Digest) : Costs (Merkle.hash (a.toList ++ b.toList)) ⟨12, 1, 0⟩ :=
    costs_le (hash_costs _) (by simp only [hashCost, List.length_append, Vector.length_toList]; sizes_le)
  refine costs_le (costs_bind (vector_mapM _ fun _ ↦ vector_mapM _ free_costs) fun _ ↦
    costs_bind (free_costs _) fun _ ↦ costs_bind (free_costs _) fun _ ↦ costs_bind (mul_costs _ _) fun _ ↦
    costs_bind (mul_costs _ _) fun _ ↦ costs_bind (pair _ _) fun _ ↦ Counted.bind (give_costs _ _) fun p₁ h₁ ↦
    Counted.bind (take_costs _ _) fun p₂ h₂ ↦ costs_bind (add_costs _ _) fun _ ↦
    Counted.bind (take_costs _ _) fun p₃ h₃ ↦ Counted.pure ?_) (by sizes_le)
  simp only [h₃, h₂, h₁]

theorem hashCost_mono {a b : Nat} (h : a ≤ b) : hashCost a ≤ hashCost b :=
  Sizes.smul_le_smul_right _ (Nat.succ_le_succ (Nat.div_le_div_right h))

theorem leaf_costs (path : Spec.Verifier.Compile.Opening) (rowWords : OneHot) (leafWords : Nat) :
    costs (Universal.Merkle.leaf path rowWords leafWords) ⟨rowWords.entries.length + 6 * path.leaf.length, 0, 0⟩
      fun row ↦ row.length = path.leaf.length := by
  unfold Universal.Merkle.leaf
  refine costs_le (costs_bind (guard_costs _) fun _ ↦ costs_bind (oneHot_mask_costs _) fun _ ↦
    Counted.bind (costs_mapM (Q := fun _ ↦ True) (n := 0) _ fun _ _ ↦ by count_auto) fun row hrow ↦
    costs_bind (costs_forIn_le (n := ⟨6, 0, 0⟩) (k := path.leaf.length) _ _ ?_ fun ⟨_, _⟩ _ _ ↦ ?_) fun _ ↦
    Counted.pure ?_) (by sizes_le)
  · simp only [List.length_drop, List.length_zipIdx, hrow.1]; omega
  · dsimp only
    split
    · exact costs_le (costs_bind (add_costs _ _) fun _ ↦ costs_bind (assertEqIf_costs _ _ _) fun _ ↦ costs_pure _)
        (by sizes_le)
    · exact costs_le (costs_bind (failure_costs (n := 0) (P := fun _ ↦ True)) fun _ ↦ costs_pure _) (by sizes_le)
  · simpa using hrow.1

theorem readPaths_costs (sorted : List Nat) (height row leaf : Nat) :
    costs (Universal.Merkle.readPaths sorted height row leaf) 0 fun ps ↦ ∀ p ∈ ps, p.leaf.length ≤ max leaf row := by
  intro x ready s ⟨ps, y⟩ t hs run
  obtain ⟨rfl, same, -⟩ := Proof.paths_same run
  refine ⟨by sizes_le, hs, by simp only [Ready, ← same.1]; exact ready, ?_⟩
  simp only [Universal.Merkle.readPaths, StateT.run_bind, StateT.run_get, pure_bind] at run
  split at run
  · cases run
    intro p hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    simp
  · intro p hp
    rw [(Proof.read_shape sorted height row leaf _ _ _ _ _ run).2 p hp]
    omega

theorem entries_costs (pool : Pool) (tree : Universal.Merkle.Tree) (queries : List Val) (row leaf : Nat) :
    costs (Universal.Merkle.entries pool tree queries row leaf) 0
      fun r ↦ (∀ e ∈ r.1, e.path.leaf.length ≤ max leaf row) ∧ r.2.gives = pool.gives := by
  unfold Universal.Merkle.entries
  refine costs_le (costs_bind (costs_mapM_le (n := 0) _ (Nat.le_refl _) fun _ _ ↦ by count_auto) fun _ ↦
    Counted.bind (readPaths_costs _ _ _ _) fun paths hpaths ↦ Counted.bind (option_walk _)
    fun read hread ↦ Counted.pure ⟨?_, by rw [Proof.read_keeps hread]⟩) (by sizes_le)
  intro e he
  obtain ⟨⟨⟨_, _⟩, _, path⟩, mem, rfl⟩ := List.mem_map.mp he
  exact hpaths _ (List.of_mem_zip (List.of_mem_zip mem).2).2

/-- The sizes of an opening with `q` queries, a height one-hot of `h` entries, a row one-hot of `m` entries, leaves of
`w` words and a fold of sizes `fold`. -/
def openingCost (q h m w : Nat) (fold : Sizes) : Sizes :=
  q • (fold + hashCost w + ⟨m + 6 * w + 26, 0, 1⟩) + ⟨5 * h + 8, 0, 0⟩

/-- The sizes of one entry of an opening with a row one-hot of `m` entries, leaves of `w` words and a fold of sizes
`fold`. -/
def entryCost (m w : Nat) (fold : Sizes) : Sizes := fold + hashCost w + ⟨m + 6 * w + 16, 0, 0⟩

theorem opening_costs (pool : Pool) (tree : Universal.Merkle.Tree) (queries : List Val)
    (entries : List Universal.Merkle.Entry) (rowWords : OneHot) (leafWords w : Nat) (fold : List Word → Build Val)
    {foldCost : Sizes} (hfold : ∀ row, Costs (fold row) foldCost) (hw : ∀ e ∈ entries, e.path.leaf.length ≤ w) :
    costs (Universal.Merkle.opening pool tree queries entries rowWords leafWords fold)
      (openingCost queries.length tree.height.entries.length rowWords.entries.length w foldCost)
      fun r ↦ r.1.length = queries.length ∧ r.2.gives.size ≤ pool.gives.size + queries.length := by
  unfold Universal.Merkle.opening
  refine costs_le (n := 0 + (0 + (tree.height.entries.length • ⟨5, 0, 0⟩ + (⟨3, 0, 0⟩ +
    (((queries.length + 2) / 3) • ⟨5, 0, 0⟩ + (queries.length • entryCost rowWords.entries.length w foldCost +
    ⟨5 * queries.length + 5, 0, queries.length⟩)))))) ?_ (by simp only [openingCost, entryCost]; sizes_le)
  refine Counted.bind (guard_costs _) fun _ ⟨nonempty, length⟩ ↦ costs_bind (option_costs _) fun _ ↦
    costs_bind (oneHot_select_costs _ _) fun _ ↦ costs_bind (mul_costs _ _) fun _ ↦
    Counted.bind (booleans_costs _ (k := queries.length) ?_) fun repeats hrepeats ↦ ?_
  · simp only [List.length_map, List.length_drop, length]; omega
  have pairs : ((Val.constant 0 :: repeats).zip entries).length = queries.length := by
    have := List.length_pos_of_ne_nil nonempty
    simp only [List.length_zip, List.length_cons, hrepeats, List.length_map, List.length_drop, length]; omega
  refine Counted.bind (Counted.mono (costs_foldlM_index _ (n := entryCost rowWords.entries.length w foldCost)
    (I := fun i st ↦ st.1.gives.size = pool.gives.size + i ∧ st.2.2.1.length = i)
    (fun i ⟨p, before, rows, cells⟩ ⟨rep, entry⟩ _ mem ⟨hp, hr⟩ ↦ ?_) ⟨rfl, rfl⟩)
    (Sizes.smul_le_smul_right _ (Nat.le_of_eq pairs)) fun st hst ↦ pairs ▸ hst)
    fun ⟨p, _, rows, cells⟩ ⟨hp, hr⟩ ↦ (?_ : costs _ ⟨5 * queries.length + 5, 0, queries.length⟩ _)
  · dsimp only
    have short := hw entry (List.of_mem_zip mem).2
    exact costs_le (costs_bind (free_costs _) fun _ ↦ Counted.bind (leaf_costs entry.path rowWords leafWords)
      fun row hrow ↦ costs_bind (assertEqIf_costs _ _ _) fun _ ↦ costs_bind (hfold row) fun _ ↦
      costs_bind (mux_costs _ _ _) fun _ ↦ costs_bind (costs_le (hash_costs row) (hashCost_mono (hrow ▸ short)))
      fun _ ↦ costs_bind (add_costs _ _) fun _ ↦ costs_bind (mul_costs _ _) fun _ ↦
      Counted.bind (give_costs _ _) fun p' hp' ↦ Counted.pure ⟨by rw [hp', hp]; omega, by simp [hr]⟩)
      (by simp only [entryCost]; sizes_le)
  · exact costs_le (costs_bind (option_costs _) fun _ ↦ costs_bind (mul_costs _ _) fun _ ↦
      Counted.bind (take_costs _ _) fun p' hp' ↦ Counted.bind (shuffle_costs rows _) fun moved hm ↦
      Counted.bind (costs_mapM_length (n := ⟨1, 0, 0⟩) (Q := fun _ ↦ True) _ (by simp [hm, hr])
        fun ⟨⟨_, _⟩, _⟩ _ ↦ costs_le (costs_bind (assertEq_costs _ _) fun _ ↦ costs_pure _) (by sizes_le))
      fun values hv ↦ Counted.pure ⟨hv.1, Nat.le_of_eq (by rw [hp', hp])⟩) (by sizes_le)

/-- An opening returns a value for each query and gives a claim to the pool for each query. -/
theorem open_costs (pool : Pool) (tree : Universal.Merkle.Tree) (queries : List Val) (rowWords : OneHot)
    (leafWords : Nat) (fold : List Word → Build Val) {foldCost : Sizes} (hfold : ∀ row, Costs (fold row) foldCost) :
    costs (Universal.Merkle.open pool tree queries rowWords leafWords fold)
      (openingCost queries.length tree.height.entries.length rowWords.entries.length (max leafWords rowWords.value)
        foldCost)
      fun r ↦ r.1.length = queries.length ∧ r.2.gives.size ≤ pool.gives.size + queries.length := by
  unfold Universal.Merkle.open
  exact costs_le (Counted.bind (entries_costs pool tree queries rowWords.value leafWords) fun ⟨entries, read⟩
    ⟨short, same⟩ ↦ Counted.mono (lift_costs (opening_costs read tree queries entries rowWords leafWords _ fold hfold
      short)) (Sizes.le_refl _) fun r hr ↦ ⟨hr.1, same ▸ hr.2⟩) (by sizes_le)

/-- The selection of a pool keeps the pool of the step. -/
theorem muxPool_costs {merkle : Universal.Whir.Openings} (sel : Val) (on keep : merkle.Pool) :
    costs (Mux.mux on sel keep) 0 (· = on) :=
  Counted.pure rfl

/-- The sizes of the close of a pool with `gives` given claims to `sizes`. The shuffle has a record for each given claim
and for each unit and free claim that the close adds. -/
def closeCost (gives : Nat) (sizes : Universal.Merkle.Sizes) : Sizes :=
  ⟨25 * sizes.units + 2 * sizes.frees + 2 * sizes.sinks + 6 * (gives + sizes.units + sizes.frees), sizes.units,
    gives + sizes.units + sizes.frees⟩

theorem size_foldl_push {α β γ : Type} {f : Array α × β → γ → Array α × β}
    (h : ∀ p x, (f p x).1.size = p.1.size + 1) : ∀ (xs : List γ) (init : Array α × β),
      (xs.foldl f init).1.size = init.1.size + xs.length
  | [], _ => rfl
  | x :: xs, init => by rw [List.foldl_cons, size_foldl_push h xs, h, List.length_cons]; omega

theorem plan_lengths {sizes : Universal.Merkle.Sizes} {nodes : List Universal.Merkle.Node}
    {gives takes : List Universal.Merkle.Hint} {x : List Universal.Merkle.Node × List Universal.Merkle.Hint ×
      List Universal.Merkle.Hint} (h : Universal.Merkle.plan sizes nodes gives takes = some x) :
    x.1.length = sizes.units ∧ x.2.1.length = sizes.frees ∧ x.2.2.length = sizes.sinks := by
  simp only [Universal.Merkle.plan, guard] at h
  split at h
  · split at h
    · obtain rfl := Option.some.inj h
      have unused := size_foldl_push (α := Universal.Merkle.Node) (γ := Nat) (f := fun x _ ↦
        (x.fst.push { children := #v[x.snd, default] }, Universal.Merkle.Node.claims
          { children := #v[x.snd, default] } |>.fst.digest)) (fun _ _ ↦ Array.size_push ..)
        (List.range (sizes.units - nodes.length)) (#[], default)
      simp only [List.length_append, List.length_replicate, Array.length_toList, unused, List.length_range,
        List.size_toArray, List.length_nil]
      omega
    · cases h
  · cases h

theorem hint_costs (record : Val × Val) : Costs (Universal.Merkle.Hint.of record) 0 := by
  unfold Universal.Merkle.Hint.of; count_auto

theorem pool_free_costs (p : Pool) (hint : Universal.Merkle.Hint) :
    costs (p.free hint) ⟨2, 0, 0⟩ fun r ↦ r.gives.size = p.gives.size + 1 := by
  unfold Universal.Merkle.Pool.free
  exact costs_le (costs_bind (vector_mapM _ free_costs) fun _ ↦ costs_bind (free_costs _) fun _ ↦
    costs_bind (free_costs _) fun _ ↦ give_costs _ _) (by sizes_le)

theorem sink_costs (p : Pool) (hint : Universal.Merkle.Hint) :
    costs (p.sink hint) ⟨2, 0, 0⟩ fun r ↦ r.gives = p.gives := by
  unfold Universal.Merkle.Pool.sink
  exact costs_le (costs_bind (vector_mapM _ free_costs) fun _ ↦ costs_bind (free_costs _) fun _ ↦
    take_costs _ _) (by sizes_le)

/-- The close adds the units, the free claims and the sinks of `sizes` and a shuffle of all given claims. -/
theorem close_costs (p : Pool) (sizes : Universal.Merkle.Sizes) :
    Costs (p.close sizes) (closeCost p.gives.size sizes) := by
  unfold Universal.Merkle.Pool.close
  have hints (xs : List (Val × Val)) : Costs (xs.mapM Universal.Merkle.Hint.of) 0 :=
    costs_le (costs_mapM_le xs (Nat.le_refl _) fun _ _ ↦ hint_costs _) (by sizes_le)
  refine costs_le (n := 0 + (0 + (0 + closeCost p.gives.size sizes))) (costs_bind (hints _) fun _ ↦
    costs_bind (hints _) fun _ ↦ Counted.bind (option_fact _) fun ⟨units, frees, sinks⟩ hplan ↦ ?_)
    (by sizes_le)
  obtain ⟨hu, hf, hs⟩ := plan_lengths hplan
  dsimp only at hu hf hs ⊢
  let records := p.gives.size + sizes.units + sizes.frees
  refine costs_le (n := units.length • ⟨25, 1, 0⟩ + (frees.length • ⟨2, 0, 0⟩ + (sinks.length • ⟨2, 0, 0⟩ +
    ⟨6 * records, 0, records⟩)))
    (Counted.bind (costs_foldlM_index units (I := fun i q ↦ q.gives.size = p.gives.size + i)
      (fun _ q _ _ _ hq ↦ Counted.mono (unit_costs q _) (Sizes.le_refl _) fun _ h ↦ by omega) rfl) fun p₁ h₁ ↦
    Counted.bind (costs_foldlM_index frees (I := fun i q ↦ q.gives.size = p₁.gives.size + i)
      (fun _ q _ _ _ hq ↦ Counted.mono (pool_free_costs q _) (Sizes.le_refl _) fun _ h ↦ by omega) rfl) fun p₂ h₂ ↦
    Counted.bind (costs_foldlM sinks (I := fun q ↦ q.gives = p₂.gives)
      (fun q hq _ _ ↦ Counted.mono (sink_costs q _) (Sizes.le_refl _) fun _ h ↦ h.trans hq) rfl) fun p₃ h₃ ↦ ?_)
    (by simp only [closeCost, records]; sizes_le)
  have size : p₃.gives.size = records := by simp only [h₃, h₂, h₁, records]; omega
  refine costs_le (costs_bind (hints _) fun _ ↦ costs_bind (hints _) fun _ ↦ costs_bind (option_costs _) fun _ ↦
    Counted.bind (shuffle_costs _ _) fun moved hm ↦ costs_bind (costs_forIn_le (n := ⟨2, 0, 0⟩) (k := records) _ _ ?_
      fun _ _ _ ↦ by count_auto) fun _ ↦ costs_pure _) (by simp only [Array.length_toList, size]; sizes_le)
  simp only [List.length_zip, hm, Array.length_toList, size]; omega

theorem sizes_new {units roots entries : Nat} {sizes : Universal.Merkle.Sizes}
    (h : Universal.Merkle.Sizes.new units roots entries = some sizes) :
    units < 2 ^ 31 ∧ roots ≤ 2 ^ 31 ∧ sizes = ⟨units, units + roots + 1, entries + 1⟩ := by
  simp only [Universal.Merkle.Sizes.new, guard] at h
  split at h
  · exact ⟨‹_ ∧ _›.1, ‹_ ∧ _›.2, (Option.some.inj h).symm⟩
  · cases h

/-- The two sides of each shuffle of a balanced builder have one length, in the form of `Counts.shuffles`. -/
theorem balanced_all {b : Builder} (h : Balanced b) :
    (b.circuit.shuffles.all fun s ↦ s.src.length = s.dst.length) = true :=
  Array.all_eq_true_iff_forall_mem.mpr fun s hs ↦ decide_eq_true (h s hs)

theorem balanced_empty : Balanced {} := fun _ h ↦ by simp at h

end VerifierCircuit.Count

end
