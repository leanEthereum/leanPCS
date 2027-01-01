module

public import VerifierCircuit.Proof.LeafClaims
public import VerifierCircuit.Proof.SizesUBase

/-!
# What one opening adds to the value model

The facts that the circuit of one opening states entry by entry (`EntryReads`) give the part of the value model that
the opening adds (`EntryReads.opens`). Where the opening is active, its tree is the serializer's `openingTree`. The
query values are its positions, and the leaf of the first entry of each index is the leaf of that index. The first
entry of an index does not repeat, so it gives the leaf claim of its position, and the claims of the other entries are
free claims. Where no free claim sits at the place of an opened leaf, each entry that does not repeat is the first
entry of its index, so the value of each query slot is the fold of the leaf at its value. `Adds.append` joins what two
openings add in turn.
-/

@[expose] public section

namespace VerifierCircuit.Proof.LeafClaims

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit HashPool
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile (distinctPositions distinctPositions_pairwise mem_distinctPositions)

private theorem eOfNat_lane {n : ℕ} (hn : n < 2 ^ 64) : (eOfNat n).c0.lane.toNat = n := by
  simp only [eOfNat, ofK, K.ofBits, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]

theorem ofBits_inj {q n : ℕ} (hq : q < 2 ^ 64) (hn : n < 2 ^ 64) (h : K.ofBits q = K.ofBits n) : q = n := by
  have := congrArg (fun a : K => a.lane.toNat) h
  simp only [K.ofBits, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hn] at this
  exact this

private theorem carried_fst (fold : List K → E) :
    ∀ (before : E) (xs : List EntryValue), (carried fold before xs).map Prod.fst = xs.map (·.index)
  | _, [] => rfl
  | before, x :: xs => by simp only [carried, List.map_cons, carried_fst fold _ xs]

/-- The value that each entry carries is the fold of the leaf at its index, where each entry that does not repeat has
the leaf at its index and the value before an entry that repeats is the fold of the leaf at its index. -/
private theorem carried_eq (fold : List K → E) (leafAt : ℕ → List K) :
    ∀ (before : E) (xs : List EntryValue), (∀ x ∈ xs, x.repeat = false → x.leaf = leafAt x.index) →
      (∀ x ∈ xs.head?, x.repeat = true → before = fold (leafAt x.index)) →
      xs.IsChain (fun x y => y.repeat = true → y.index = x.index) →
      ∀ p ∈ carried fold before xs, p.2 = fold (leafAt p.1)
  | _, [], _, _, _ => by simp [carried]
  | before, x :: xs, leaves, start, chain => by
    have value : (if x.repeat then before else fold x.leaf) = fold (leafAt x.index) := by
      cases h : x.repeat
      · simp only [Bool.false_eq_true, ↓reduceIte, leaves x List.mem_cons_self h]
      · simp only [↓reduceIte, start x rfl h]
    intro p hp
    simp only [carried, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact value
    refine carried_eq fold leafAt _ xs (fun y hy => leaves y (List.mem_cons_of_mem _ hy)) (fun y hy hr => ?_)
      chain.tail p hp
    cases xs with
    | nil => simp at hy
    | cons z zs =>
      obtain rfl : y = z := by simpa using hy.symm
      rw [value, (List.isChain_cons_cons.mp chain).1 hr]

/-- The first entry of an index does not repeat. -/
theorem first_entry {xs : List EntryValue} (first : ∀ x ∈ xs.head?, x.repeat = false)
    (chain : xs.IsChain fun x y => y.repeat = true → y.index = x.index) {q : ℕ} {x : EntryValue}
    (hx : xs.find? (fun x => x.index = q) = some x) : x.repeat = false := by
  obtain ⟨hq, pre, post, rfl, hpre⟩ := List.find?_eq_some_iff_append.mp hx
  simp only [decide_eq_true_eq] at hq
  rcases List.eq_nil_or_concat pre with rfl | ⟨pre, y, rfl⟩
  · exact first x rfl
  cases h : x.repeat
  · rfl
  have link := (List.isChain_append.mp chain).2.2 y (by simp) x rfl h
  have := hpre y (by simp)
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
  exact absurd (link.symm.trans hq) this

/-- A one-hot that reads as the indicator of `v` has the value `v` at the serializer. -/
theorem OneHotReads.oneHotAt_eq {w : Word → UInt64} {o : OneHot} {v : ℕ} (h : OneHotReads w o v) :
    oneHotAt w o = some v := by
  obtain ⟨lo, hi, he⟩ := h
  have after : (o.entries.drop 1).map (eval w) = (List.range' 1 (o.entries.length - 1)).map
      fun j => if j = v - o.low then (1 : E) else 0 := by
    rw [List.map_drop, he, indicator, ← List.map_drop, List.range_eq_range', List.drop_range']
  unfold VerifierCircuit.Proof.oneHotAt
  rw [after]
  rcases Nat.eq_zero_or_pos (v - o.low) with zero | pos
  · rw [List.findIdx?_eq_none_iff.mpr fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      simp [show j ≠ v - o.low by simp at hj; omega]]
    simp; omega
  · rw [show (List.map (fun j => if j = v - o.low then (1 : E) else 0)
        (List.range' 1 (o.entries.length - 1))).findIdx? (· = 1) = some (v - o.low - 1) by
      rw [List.findIdx?_eq_some_iff_getElem]
      refine ⟨by simp; omega, by simp; omega, fun j hj => ?_⟩
      simp only [List.getElem_map, List.getElem_range', decide_eq_true_eq, show 1 + 1 * j ≠ v - o.low by omega,
        ↓reduceIte]
      exact zero_ne_one]
    simp; omega

/-- The leaf of the first entry of index `q`, which does not repeat, is the serializer's leaf of `q`. -/
theorem firstLeaf_eq {w : Word → UInt64} {o : Universal.Merkle.OpeningCells} {q : ℕ} {x : EntryValue}
    (hx : (o.entries.map (EntryValue.ofCells w)).find? (fun x => x.index = q) = some x) (hr : x.repeat = false) :
    ∃ c ∈ o.entries, EntryValue.ofCells w c = x ∧ eval w c.2.2 = 0 ∧ firstLeaf w o q = x.leaf := by
  rw [List.find?_map] at hx
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨hq, pre, post, hsplit, hpre⟩ := List.find?_eq_some_iff_append.mp hc
  have zero : eval w c.2.2 = 0 := by simpa [EntryValue.ofCells] using hr
  have index : (w c.1).toNat = q := by simpa [EntryValue.ofCells] using hq
  refine ⟨c, List.mem_of_find?_eq_some hc, rfl, zero, ?_⟩
  have found : o.entries.find? (fun x => (w x.1).toNat = q ∧ eval w x.2.2 = 0) = some c := by
    refine List.find?_eq_some_iff_append.mpr ⟨by simp [index, zero], pre, post, hsplit, fun a ha => ?_⟩
    have other : (w a.1).toNat ≠ q := by simpa [EntryValue.ofCells] using hpre a ha
    simp [other]
  simp only [firstLeaf, found, EntryValue.ofCells]

/-- The facts that the circuit of an opening states entry by entry give what the opening adds to the value model. -/
theorem EntryReads.opens {w : Word → UInt64} {before after : Universal.Merkle.Pool} {tree : Universal.Merkle.Tree}
    {rowWords : OneHot} {queries values : List Val} {active : Bool} {height row leafWords : ℕ} {fold : List K → E}
    {xs : List EntryValue}
    (reads : EntryReads w before after tree rowWords active height row leafWords fold queries values xs)
    (heightAt : OneHotReads w tree.height height) (rowAt : OneHotReads w rowWords row) :
    Opens w before after values active height row leafWords fold := by
  obtain ⟨cells, hpush, hcells⟩ := reads.cells
  set o : Universal.Merkle.OpeningCells := ⟨tree, rowWords, queries, cells⟩
  have ho : o ∈ after.openings.back? := by simp [hpush, o]
  cases active
  · refine ⟨o, ho, ⟨[], xs.map (EntryValue.claim 0), [(0, tree.root.map w)], []⟩, ⟨rfl, ?_, ?_⟩, fun _ => rfl,
      fun h => nomatch h⟩
    · rw [reads.gives]
      simp [Pool.gives, Function.comp_def]
    · rw [reads.takes]
      simp [Pool.takes, Encoding.field]
  set L := Encoding.field.level tree.number height
  have index : ∀ x ∈ xs, x.index < 2 ^ 64 := by
    intro x hx
    rw [← hcells] at hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
    exact UInt64.toNat_lt _
  set positions := positionsAt w o with hpositions
  have indices : (xs.map fun x => eOfNat x.index).Perm (queries.map (eval w)) := by
    have h := reads.slots.map Prod.fst
    rw [List.map_map, List.map_fst_zip (by simp [reads.length.1])] at h
    have e : (carried fold 0 xs).map (Prod.fst ∘ fun p => (eOfNat p.1, p.2)) = xs.map fun x => eOfNat x.index := by
      rw [show (Prod.fst ∘ fun p : ℕ × E => (eOfNat p.1, p.2)) = eOfNat ∘ Prod.fst from rfl, ← List.map_map,
        carried_fst, List.map_map]
      rfl
    rwa [e] at h
  have hqueries : queries.map (eval w) = positions.map eOfNat := by
    rw [hpositions, positionsAt, List.map_map]
    refine List.map_congr_left fun q hq => ?_
    obtain ⟨x, hx, e⟩ := List.mem_map.mp (indices.mem_iff.mpr (List.mem_map_of_mem hq))
    simp only [Function.comp_apply, ← e, eOfNat_lane (index x hx)]
  have bound : ∀ q ∈ positions, q < 2 ^ 64 := by
    intro q hq
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hq
    exact UInt64.toNat_lt _
  have perm : (xs.map (·.index)).Perm positions := by
    have h := indices.map fun e => e.c0.lane.toNat
    rw [hqueries, List.map_map, List.map_map] at h
    have e₁ : xs.map ((fun e : E => e.c0.lane.toNat) ∘ fun x => eOfNat x.index) = xs.map (·.index) :=
      List.map_congr_left fun x hx => eOfNat_lane (index x hx)
    have e₂ : positions.map ((fun e : E => e.c0.lane.toNat) ∘ eOfNat) = positions :=
      (List.map_congr_left fun q hq => eOfNat_lane (bound q hq)).trans (List.map_id _)
    rwa [e₁, e₂] at h
  let leafAt := firstLeaf w o
  let t := openingTree w o height
  have earliest : ∀ q ∈ positions, ∃ x, xs.find? (fun x => x.index = q) = some x ∧ x.index = q ∧
      x.repeat = false ∧ leafAt q = x.leaf := by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr hq)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun x => decide (x.index = y.index))).mpr ⟨y, hy, by simp⟩)
    have hr := first_entry reads.first reads.repeats hx
    obtain ⟨-, -, -, -, hleaf⟩ := firstLeaf_eq (o := o) (hcells ▸ hx) hr
    exact ⟨x, hx, by simpa using List.find?_some hx, hr, hleaf⟩
  have sub : (t.leaves Encoding.field).Subperm (xs.map (EntryValue.claim L)) := by
    refine List.Nodup.subperm ?_ ?_
    · refine List.Nodup.map_on (fun a ha b hb h => ?_) (distinctPositions_pairwise _).nodup
      exact ofBits_inj (bound a (mem_distinctPositions.mp ha)) (bound b (mem_distinctPositions.mp hb))
        (congrArg Claim.index h)
    · intro c hc
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
      obtain ⟨x, hx, hxq, hxr, hleaf⟩ := earliest q (mem_distinctPositions.mp hq)
      refine List.mem_map.mpr ⟨x, List.mem_of_find?_eq_some hx, ?_⟩
      simp only [EntryValue.claim, hxr, Bool.false_eq_true, ↓reduceIte, hxq, ← hleaf]
      rfl
  obtain ⟨frees, hfrees⟩ : ∃ frees, (xs.map (EntryValue.claim L)).Perm (t.leaves Encoding.field ++ frees) := by
    obtain ⟨l, hl, hsub⟩ := sub
    obtain ⟨m, hm⟩ := hsub.exists_perm_append
    exact ⟨m, hm.trans (hl.append_right m)⟩
  refine ⟨o, ho, ⟨[], frees, [], [t]⟩, ⟨rfl, ?_, ?_⟩, ?_, fun _ => ⟨rfl, OneHotReads.oneHotAt_eq heightAt,
    OneHotReads.oneHotAt_eq rowAt, reads.number, by have := reads.deep; omega, hqueries, ?_, ?_, ?_⟩⟩
  · rw [reads.gives]
    refine List.Perm.append_left _ ?_
    have := (hfrees.trans List.perm_append_comm).map recordOf
    simpa [Pool.gives, List.map_map, Function.comp_def] using this
  · rw [reads.takes]
    have zero : K.ofBits 0 = 0 := rfl
    simp [Pool.takes, Tree.rootClaim, t, openingTree, o, Encoding.field, zero]
  · intro h
    cases h
  · intro q hq
    obtain ⟨x, hx, hxq, hxr, -⟩ := earliest q hq
    obtain ⟨c, hc, rfl, zero, -⟩ := firstLeaf_eq (o := o) (hcells ▸ hx) hxr
    exact ⟨c, hc, hxq, zero⟩
  · intro q hq
    obtain ⟨x, hx, -, -, hleaf⟩ := earliest q hq
    rw [show firstLeaf w o q = leafAt q from rfl, hleaf]
    exact reads.shape x (List.mem_of_find?_eq_some hx)
  intro free
  have leaves : ∀ x ∈ xs, x.repeat = false → x.leaf = leafAt x.index := by
    intro x hx hr
    have hq : x.index ∈ positions := perm.subset (List.mem_map_of_mem hx)
    obtain ⟨x₀, h₀, h₀q, h₀r, hleaf⟩ := earliest x.index hq
    rw [hleaf]
    obtain ⟨-, pre, post, hsplit, hpre⟩ := List.find?_eq_some_iff_append.mp h₀
    rw [hsplit] at hx
    rcases List.mem_append.mp hx with hx | hx
    · simpa using hpre x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    exfalso
    let live : Claim K K → Bool := fun c => decide ((c.level, c.index) = (L, K.ofBits x.index))
    have two : 2 ≤ (xs.map (EntryValue.claim L)).countP live := by
      have first : (live ∘ EntryValue.claim L) x₀ = true := by simp [live, EntryValue.claim, h₀r, h₀q]
      have later : 0 < post.countP (live ∘ EntryValue.claim L) :=
        List.countP_pos_iff.mpr ⟨x, hx, by simp [live, EntryValue.claim, hr]⟩
      rw [hsplit, List.countP_map, List.countP_append, List.countP_cons, first]
      simp only [↓reduceIte]
      omega
    have one : (t.leaves Encoding.field ++ frees).countP live ≤ 1 := by
      have none : frees.countP live = 0 := List.countP_eq_zero.mpr fun c hc => by
        simpa [live] using free c hc x.index hq
      rw [List.countP_append, none, add_zero, Tree.leaves, List.countP_map,
        List.countP_congr (q := fun q => q == x.index) fun q hq' => ?_, ← List.count_eq_countP,
        (distinctPositions_pairwise _).nodup.count]
      · split <;> omega
      simp only [Function.comp_apply, live, decide_eq_true_eq, Prod.mk.injEq, beq_iff_eq]
      exact ⟨fun h => ofBits_inj (bound q (mem_distinctPositions.mp hq')) (bound _ hq) h.2, fun h => ⟨rfl, h ▸ rfl⟩⟩
    have := hfrees.countP_eq live
    omega
  have carriedEq := carried_eq fold leafAt 0 xs leaves
    (fun x hx hr => by rw [reads.first x hx] at hr; cases hr) reads.repeats
  have hlen : values.length = (positionsAt w o).length := by simp [positionsAt, o, reads.length.1]
  refine List.ext_getElem (by simp [hlen]) fun j h₁ h₂ => ?_
  have hj : j < queries.length := by simpa [positionsAt, o] using h₂
  have hv : j < values.length := by simpa using h₁
  have hp : j < positions.length := by simpa [hpositions, positionsAt, o] using hj
  have mem : (eval w queries[j], eval w values[j]) ∈ (queries.map (eval w)).zip (values.map (eval w)) := by
    have := List.getElem_mem (l := (queries.map (eval w)).zip (values.map (eval w))) (n := j)
      (by simp only [List.length_zip, List.length_map]; omega)
    simpa [List.getElem_zip] using this
  obtain ⟨p, hpc, e⟩ := List.mem_map.mp (reads.slots.mem_iff.mpr mem)
  simp only [Prod.mk.injEq] at e
  obtain ⟨x, hx, hxp⟩ := List.mem_map.mp (carried_fst fold 0 xs ▸ List.mem_map_of_mem (f := Prod.fst) hpc)
  have hq : eOfNat p.1 = eOfNat positions[j] := by
    have := congrArg (·[j]?) hqueries
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hp, Option.map_some,
      Option.some.injEq] at this
    rw [e.1, this]
  have same : p.1 = positions[j] := by
    have := congrArg (fun e : E => e.c0.lane.toNat) hq
    rwa [eOfNat_lane (hxp ▸ index x hx), eOfNat_lane (bound _ (List.getElem_mem _))] at this
  simp only [List.getElem_map]
  rw [← e.2, carriedEq p hpc, same]

/-! One active opening of tree 0 at height 1 with one entry at position 1, a row of one word, and the records of its
leaf claim and its root, satisfies every hypothesis of `EntryReads.opens` together. A first entry that repeats and a
nonzero word before the row are rejected. -/
namespace Witness

/-- The index word is cell 2 with the value 1, the leaf word is cell 3 with the value 7. -/
def w (i : Word) : UInt64 := if i = 2 then 1 else if i = 3 then 7 else 0

def tree : Universal.Merkle.Tree := ⟨0, #v[0, 0, 0, 0], ⟨1, 1, [.constant 1]⟩, .constant 1⟩
def rowWords : OneHot := ⟨1, 1, [.constant 1]⟩
def queries : List Val := [.constant (eOfNat 1)]
def values : List Val := [.constant 5]
def entry : EntryValue := ⟨1, [K.ofLane 7], false⟩
def cells : List (Word × List Word × Val) := [(2, [3], .constant 0)]

/-- The records of claims of the value model, as constant values. -/
def records (cs : List (Claim K K)) : Array (Val × Val) :=
  (cs.map fun c => (Val.constant (recordOf c).1, Val.constant (recordOf c).2)).toArray

def after : Universal.Merkle.Pool where
  gives := records [entry.claim (Encoding.field.level 0 1)]
  takes := records [⟨Encoding.field.level 0 0, 0, #v[0, 0, 0, 0]⟩]
  openings := #[⟨tree, rowWords, queries, cells⟩]

theorem reads : EntryReads w {} after tree rowWords true 1 1 1 (fun _ => 5) queries values [entry] where
  cells := ⟨cells, rfl, rfl⟩
  first := by simp [entry]
  repeats := by simp
  gives := by simp [after, records, valPair, tree]
  takes := by simp [after, records, valPair, tree, w]
  shape := by simp [entry]
  slots := by simp [carried, entry, queries, values]
  length := ⟨rfl, rfl⟩
  number := by decide
  deep := by decide

theorem heightAt : OneHotReads w tree.height 1 := by
  simp [OneHotReads, tree, indicator]

theorem rowAt : OneHotReads w rowWords 1 := by
  simp [OneHotReads, rowWords, indicator]

/-- All the hypotheses hold together, so the opening adds its part of the value model. -/
theorem opens : Opens w {} after values true 1 1 1 (fun _ => 5) := EntryReads.opens reads heightAt rowAt

/-- A first entry that repeats is rejected. -/
theorem first_rejected (xs : List EntryValue) (hx : xs.head? = some ⟨1, [K.ofLane 7], true⟩) :
    ¬ EntryReads w {} after tree rowWords true 1 1 1 (fun _ => 5) queries values xs := fun h => by
  simpa using h.first _ hx

/-- A nonzero word before the row is rejected. -/
theorem shape_rejected :
    ¬ EntryReads w {} after tree rowWords true 1 0 1 (fun _ => 5) queries values [entry] := fun h => by
  obtain ⟨words, -, he⟩ := h.shape entry (by simp)
  simp only [entry, Nat.sub_zero, List.replicate_one, List.cons_append, List.nil_append, List.cons.injEq] at he
  exact absurd (congrArg K.lane he.1) (by decide)

end Witness

end VerifierCircuit.Proof.LeafClaims
