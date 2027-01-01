module

public import VerifierCircuit.Proof.LeafClaimsKept
public import VerifierCircuit.Proof.LeafClaimsModel
public import VerifierCircuit.Proof.SizesUOrderStep
public import VerifierCircuit.Proof.PoolKept
public import VerifierCircuit.Proof.LeafClaimsRecords

open LeanPCS

/-!
# The entries and the extract direction of one opening

`Universal.Merkle.entries` sorts the query slots by their values, reads a path for each sorted value and marks each
entry whose value is the value before it. Where the path of a value depends on the value alone, as for the paths of the
stock reader, the entries have the hypotheses of the honest direction (`entries_honest`). Their slots are each slot
once, the first entry does not repeat, an entry that repeats has the path of the entry before it, and the index of
each path is the value of its slot. For any hints, the run keeps the sponge and the front words, gives an entry for each
slot with a leaf of `leafWords` words, and changes only the nodes of the pool (`entries_kept`). From a ready start it
runs and keeps the builder (`entries_records`, with `entries_runs` of `LeafClaimsRecords`).

A recorded opening that holds adds its part of the value model to the pool (`opening_kept`, from `opening_reads` of
`LeafClaimsKept` and `EntryReads.opens` of `LeafClaimsModel`), and so does the universal opening, the entries and then
the opening (`open_kept`). Neither assumes anything about the hash. What the openings add from the empty pool is the
boundary `Opened` of the closed pool (`Adds.opened`).
-/

@[expose] public section

namespace VerifierCircuit.Proof.LeafClaims

open Spec.Field Spec.VerifierCircuit HashPool

/-- Where the path of each sorted value depends on the value alone and has that value as its index, the entries of an
opening hold each slot once, the first entry does not repeat, an entry that repeats has the path of the entry before
it, and the index of each path is the value of its slot. -/
theorem entries_honest (values : List ℕ) (f : ℕ → Spec.Verifier.Compile.Opening) (hf : ∀ q, (f q).leafIndex = q) :
    let order := values.zipIdx.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
    let sorted := order.map (·.1)
    let repeats := false :: (sorted.zip sorted.tail).map fun (before, index) => before == index
    let es : List Universal.Merkle.Entry :=
      (order.zip (repeats.zip (sorted.map f))).map fun ((_, slot), r, path) => ⟨slot, r, path⟩
    (es.map (·.slot)).Perm (List.range values.length) ∧ (∀ e ∈ es.head?, e.repeat = false) ∧
      es.IsChain (fun x y => y.repeat = true → y.path = x.path) ∧
      ∀ e ∈ es, values[e.slot]? = some e.path.leafIndex := by
  intro order sorted repeats es
  have horder : order.length = values.length := by simp [order]
  have hsorted : sorted.length = values.length := by simp [sorted, horder]
  have hrepeats : values.length ≤ repeats.length := by
    rcases Nat.eq_zero_or_pos values.length with h | h
    · simp [h]
    · simp [repeats, hsorted]
      omega
  have hlen : es.length = values.length := by
    simp only [es, List.length_map, List.length_zip, horder, hsorted]
    omega
  have hget : ∀ k (hk : k < es.length), es[k] = ⟨(order[k]'(by omega)).2, repeats[k]'(by omega),
      f (sorted[k]'(by omega))⟩ := by
    intro k hk
    simp [es]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have slots : es.map (·.slot) = order.map (·.2) :=
      List.ext_getElem (by simp [hlen, horder]) fun k h₁ _ => by
        simp only [List.getElem_map]
        rw [hget k (by simpa using h₁)]
    rw [slots, List.range_eq_range', ← List.zipIdx_map_snd]
    exact (List.mergeSort_perm _ _).map _
  · intro e he
    have h0 : 0 < es.length := List.length_pos_iff_exists_mem.mpr ⟨e, List.mem_of_mem_head? he⟩
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, Option.mem_def, Option.some.injEq] at he
    rw [← he, hget 0 h0]
    rfl
  · rw [List.isChain_iff_getElem]
    intro k hk hr
    have e₁ := hget k (by omega)
    have e₂ := hget (k + 1) hk
    rw [e₂] at hr
    rw [e₁, e₂]
    have hs : sorted[k]'(by omega) = sorted[k + 1]'(by omega) := by
      simpa [repeats, List.getElem_zip] using hr
    simp only [hs]
  · intro e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    rw [hget k hk]
    have hmem : order[k]'(by omega) ∈ values.zipIdx := (List.mergeSort_perm _ _).subset (List.getElem_mem _)
    simpa [hf, sorted] using List.mem_zipIdx_iff_getElem?.mp hmem

private theorem value_checked {s : Builder} (hs : Allocated s) (v : Val) :
    Checked s v.value (fun _ _ => True) (fun _ _ => True) := by
  constructor
  intro a b he
  simp only [Val.value, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure] at he
  cases he
  exact ⟨hs, le_rfl, trivial, fun _ _ h => ⟨h, trivial⟩⟩

private theorem read_nodes {p q : Universal.Merkle.Pool} {tree : ℕ} {paths : List Spec.Verifier.Compile.Opening}
    (h : p.read tree paths = some q) : q = { p with nodes := q.nodes } := by
  unfold Universal.Merkle.Pool.read at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, rfl⟩ := h
  rfl

private theorem Kept.ofGet {α : Type} {s : Builder} {t : Transcript} {f : Transcript → Walk α}
    {B : α → Builder → Prop} {P : (Word → UInt64) → α → Prop} (h : Kept s t (f t) B P) :
    Kept s t (get >>= f) B P := by
  unfold Kept at *
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  exact h

/-- The paths that the universal reader reads keep the sponge and the front words, one for each sorted value, each with
a leaf of `leaf` words. -/
theorem readPathsU_kept {s : Builder} (hs : Allocated s) (t : Transcript) (sorted : List ℕ) (height row leaf : ℕ)
    (fits : row ≤ leaf) :
    Kept s t (Universal.Merkle.readPaths sorted height row leaf)
      (fun paths _ => paths.length = sorted.length ∧ ∀ p ∈ paths, p.leaf.length = leaf) (fun _ _ => True) := by
  unfold Universal.Merkle.readPaths
  refine Kept.ofGet ?_
  split
  · exact Kept.pure hs t ⟨by simp, by simp⟩ fun _ _ => trivial
  · exact (readPaths_kept hs t sorted height row leaf).imp
      (fun _ _ _ _ ⟨hl, hp⟩ => ⟨hl, fun p hp' => (hp p hp').trans (Nat.sub_add_cancel fits)⟩) fun _ _ _ h => h

/-- For any hints, the entries of an opening keep the sponge and the front words. There is an entry for each slot, each
leaf has `leafWords` words, and the pool changes only in its nodes. -/
theorem entries_kept {s : Builder} (hs : Allocated s) (t : Transcript) (pool : Universal.Merkle.Pool)
    (tree : Universal.Merkle.Tree) (queries : List Val) (rowWords leafWords : ℕ) (fits : rowWords ≤ leafWords) :
    Kept s t (Universal.Merkle.entries pool tree queries rowWords leafWords)
      (fun r _ => r.1.length = queries.length ∧ (∀ e ∈ r.1, e.path.leaf.length = leafWords) ∧
        r.2 = { pool with nodes := r.2.nodes })
      (fun _ _ => True) := by
  unfold Universal.Merkle.entries
  refine Kept.seq (Kept.mapM _ (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ _ _ => trivial) queries hs
    fun q _ b u hb _ _ _ => ?_) fun values u₁ b₁ _ _ hb₁ _ ⟨hlen, _⟩ => ?_
  · exact Kept.seq (Kept.lift (value_checked hb q)) fun _ v c _ _ hc _ _ =>
      Kept.pure hc v trivial fun _ _ _ => trivial
  extract_lets order sorted repeats
  refine Kept.seq (readPathsU_kept hb₁ u₁ sorted _ rowWords leafWords fits)
    fun paths u₂ b₂ _ _ hb₂ _ ⟨hpaths, hleaf⟩ => ?_
  refine Kept.seq (Kept.lift (Checked.option hb₂ _)) fun pool' u₃ b₃ _ _ hb₃ _ hread => ?_
  refine Kept.pure hb₃ u₃ ⟨?_, fun e he => ?_, read_nodes hread⟩ fun _ _ => by intros; trivial
  · rcases Nat.eq_zero_or_pos queries.length with h | h
    · have : values = [] := List.eq_nil_of_length_eq_zero (hlen.trans h)
      simp [order, this, h]
    · simp only [List.length_map, List.length_zip, List.length_cons, hpaths, repeats, sorted, order,
        List.length_mergeSort, List.length_zipIdx, List.length_tail, hlen]
      omega
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact hleaf _ (List.of_mem_zip (List.of_mem_zip hx).2).2

/-- A recorded opening that holds adds its part of the value model to the pool (`Opens`). Where the opening is active,
its tree is the serializer's `openingTree`, it gives the fields of `TreeReads` that it owns, and it returns the fold of
the leaf at each query value once no free claim sits at the place of an opened leaf. This assumes nothing about the
hash. -/
theorem opening_kept {s : Builder} (hs : Allocated s) (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree)
    (queries : List Val) (entries : List Universal.Merkle.Entry) (rowWords : OneHot) (leafWords : ℕ)
    (fold : List Word → Build Val) (F : (Word → UInt64) → List UInt64 → E)
    (hq : ListBound queries s) (hroot : Bounded tree.root s) (hactive : ValBound tree.active s)
    (hheight : OneHotBound tree.height s) (hrow : OneHotBound rowWords s)
    (hleaf : ∀ e ∈ entries, e.path.leaf.length = leafWords)
    (hfold : ∀ ws q, Allocated q → s.values.size ≤ q.values.size → (∀ i ∈ ws, i < q.values.size) →
      Checked q (fold ws) ValBound (fun w v => eval w v = F w (ws.map w))) :
    Checked s (Universal.Merkle.opening pool tree queries entries rowWords leafWords fold)
      (fun r b => Appended pool r.2 tree rowWords queries entries.length b ∧ ListBound r.1 b ∧
        r.1.length = queries.length)
      (fun w r => ∀ (active : Bool) (height row : ℕ), eval w tree.active = (if active then 1 else 0) →
        OneHotReads w tree.height height → OneHotReads w rowWords row →
        Opens w pool r.2 r.1 active height row leafWords (fun l => F w (l.map K.lane))) :=
  (opening_reads hs pool tree queries entries rowWords leafWords fold F hq hroot hactive hheight hrow hleaf
    hfold).imp (fun _ _ _ _ h => h) fun _ _ _ h active height row on heightAt rowAt => by
      obtain ⟨xs, reads⟩ := h active height row on heightAt rowAt
      exact reads.opens heightAt rowAt

/-- A recorded universal opening (`Universal.Merkle.open`, the entries and then the opening) that holds keeps the sponge
and the front words and adds its part of the value model to the pool. The pool after the entries differs from `pool`
only in its nodes. -/
theorem open_kept {s : Builder} (hs : Allocated s) (t : Transcript) (pool : Universal.Merkle.Pool)
    (tree : Universal.Merkle.Tree) (queries : List Val) (rowWords : OneHot) (leafWords : ℕ)
    (fold : List Word → Build Val) (F : (Word → UInt64) → List UInt64 → E)
    (hq : ListBound queries s) (hroot : Bounded tree.root s) (hactive : ValBound tree.active s)
    (hheight : OneHotBound tree.height s) (hrow : OneHotBound rowWords s) (fits : rowWords.value ≤ leafWords)
    (hfold : ∀ ws q, Allocated q → s.values.size ≤ q.values.size → (∀ i ∈ ws, i < q.values.size) →
      Checked q (fold ws) ValBound (fun w v => eval w v = F w (ws.map w))) :
    Kept s t (Universal.Merkle.open pool tree queries rowWords leafWords fold)
      (fun r b => (∃ nodes, Appended { pool with nodes } r.2 tree rowWords queries queries.length b) ∧
        ListBound r.1 b ∧ r.1.length = queries.length)
      (fun w r => ∀ (active : Bool) (height row : ℕ), eval w tree.active = (if active then 1 else 0) →
        OneHotReads w tree.height height → OneHotReads w rowWords row →
        Opens w pool r.2 r.1 active height row leafWords (fun l => F w (l.map K.lane))) := by
  unfold Universal.Merkle.open
  refine Kept.seq (entries_kept hs t pool tree queries rowWords.value leafWords fits)
    fun x u b _ _ hb sb ⟨hlen, hleaf, hpool⟩ => ?_
  obtain ⟨es, pool'⟩ := x
  replace hpool : pool' = { pool with nodes := pool'.nodes } := hpool
  replace hleaf : ∀ e ∈ es, e.path.leaf.length = leafWords := hleaf
  replace hlen : es.length = queries.length := hlen
  refine (Kept.lift (opening_kept hb pool' tree queries es rowWords leafWords fold F
    (fun v hv => valBound_grow (hq v hv) sb) (fun i hi => Nat.lt_of_lt_of_le (hroot i hi) sb)
    (valBound_grow hactive sb) (hheight.grow sb) (hrow.grow sb) hleaf
    fun ws q hq' sq => hfold ws q hq' (sb.trans sq))).imp
    (fun r c _ _ ⟨app, hr, hl⟩ => ⟨⟨pool'.nodes, ?_⟩, hr, hl⟩) fun w r _ h _ active height row on hh hr => ?_
  · rw [hlen, hpool] at app
    exact app
  · have opens := h active height row on hh hr
    rw [hpool] at opens
    obtain ⟨o, ho, part, ⟨nodes, gives, takes⟩, rest⟩ := opens
    exact ⟨o, ho, part, ⟨nodes, gives, takes⟩, rest⟩

/-- A record of the pool read through `recordOf` and decoded as `Hint.of` decodes it is the claim again. -/
theorem hintClaim_recordOf (c : Claim K K) : hintClaim (hintOf (recordOf c)) = c := by
  obtain ⟨l, i, d⟩ := c
  simp only [hintClaim, hintOf, recordOf]
  congr 1
  ext j hj
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

end VerifierCircuit.Proof.LeafClaims
