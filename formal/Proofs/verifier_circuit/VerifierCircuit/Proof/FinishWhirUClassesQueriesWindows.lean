module

public import VerifierCircuit.Proof.FinishWhirUClassesQueriesSwitch
public import VerifierCircuit.Proof.WhirQueriesU

/-! # Copy classes of the windows of a WHIR query sample

The bits of a sample are new words. Each prefix pack past the first is a gate output newer than the bits, so the sum of
the next pack is a new gate output too (`PrefixCells`). Where a level has several tree heights of at least two bits, no
window reads the first prefix pack, which is a bit itself. So each window of a sample is a data value with no offset
(`addWindows_classes`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

private theorem gateLt {s t : Builder} {a b c d : Ext} (run : (gate a b c).run s = some (d, t)) :
    d[0] < t.values.size := by
  have bound : Bounded d t := by
    simp only [gate, StateT.run_bind, StateT.run_get, pure_bind] at run
    split at run
    · cases run; intro w m; simp at m; rcases m with rfl | rfl | rfl <;> simp
    · obtain ⟨⟨out, c⟩, read, rest⟩ := Option.bind_eq_some_iff.mp run
      cases rest
      exact fun w m => (free_vector_range read w m).2
  exact bound _ (by simp)

/-- The product of a word and a nonzero constant is the word at the constant one, and otherwise a gate output newer
than the builder. -/
private theorem scaleBit {w : Word} {c : E} {s t : Builder} {g : Val} (nz : c ≠ 0)
    (run : ((Val.ofWord w).mul (.constant c)).run s = some (g, t)) :
    c = 1 ∧ g = Val.ofWord w ∧ t = s ∨
      c ≠ 1 ∧ ∃ d, g = ⟨some d, 0 * c⟩ ∧ s.values.size ≤ d[0] ∧ d[0] < t.values.size ∧ DataValue t g := by
  rcases Pins.mul_none_right run rfl with ⟨absurd, -⟩ | ⟨x, hx, scale⟩
  · cases absurd
  cases hx
  change (Val.scale _ 0 c).run s = some (g, t) at scale
  by_cases one : c = 1
  · subst one; simp only [Val.scale, one_ne_zero, ↓reduceIte] at scale; cases scale; exact .inl ⟨rfl, rfl, rfl⟩
  simp only [Val.scale, nz, one, ↓reduceIte, StateT.run_bind] at scale
  obtain ⟨⟨k, u⟩, limbs, scale⟩ := Option.bind_eq_some_iff.mp scale
  obtain ⟨⟨d, e⟩, gt, done⟩ := Option.bind_eq_some_iff.mp scale
  cases done
  refine .inr ⟨one, d, rfl, ?_, gateLt gt, fun z hz => ?_⟩
  · rw [gate_first gt]; exact ((show KeepsPorts _ from keepPorts_limbs _).eq limbs).size
  · cases hz; exact fun _ m => ComputedWord.gate gt m

/-- The sum of two values of different cells is a gate output newer than the builder. -/
private theorem addFresh {a b v : Val} {x y : Ext} {s t : Builder} (hx : a.cells = some x) (hy : b.cells = some y)
    (ne : x ≠ y) (run : (a.add b).run s = some (v, t)) :
    ∃ e, v = ⟨some e, a.offset + b.offset⟩ ∧ s.values.size ≤ e[0] ∧ e[0] < t.values.size ∧ DataValue t v := by
  obtain ⟨ac, k⟩ := a; obtain ⟨bc, l⟩ := b
  cases hx; cases hy
  simp [Val.add, ne] at run
  obtain ⟨d, hd, rfl⟩ := run
  exact ⟨d, rfl, (gate_first hd).ge, gateLt hd, fun z hz => by cases hz; exact fun _ m => ComputedWord.gate hd m⟩

/-- The prefix packs of bits older than `m`. The first is zero, the second has cells, and each later one is a data value
whose cells are newer than `m`. Each has no offset. -/
def PrefixCells (m : Nat) (b : Builder) (pf : Array Val) : Prop :=
  ∀ k (h : k < pf.size), pf[k].offset = 0 ∧ (k = 0 → pf[k].cells = none) ∧
    (0 < k → ∃ x, pf[k].cells = some x ∧ x[0] < b.values.size ∧ (1 < k → m ≤ x[0])) ∧ (k ≠ 1 → DataValue b pf[k])

theorem PrefixCells.grow {m : Nat} {s t : Builder} {pf : Array Val} (h : PrefixCells m s pf) (hs : ForestReady s)
    (g : RecordingGrowth s t) : PrefixCells m t pf := fun k hk =>
  let ⟨o, z, c, d⟩ := h k hk
  ⟨o, z, fun p => let ⟨x, e, lt, n⟩ := c p; ⟨x, e, lt.trans_le g.size, n⟩, fun n => (d n).grow hs g⟩

/-- Each prefix pack but the second is a data value with no offset, also past the end of the array. -/
theorem PrefixCells.get {m : Nat} {b : Builder} {pf : Array Val} (h : PrefixCells m b pf) {k : Nat} (one : k ≠ 1) :
    DataValue b pf[k]! ∧ pf[k]!.offset = 0 := by
  by_cases hk : k < pf.size
  · rw [getElem!_pos pf k hk]; exact ⟨(h k hk).2.2.2 one, (h k hk).1⟩
  · rw [getElem!_neg pf k hk]; exact ⟨ComputedVal.none rfl, rfl⟩

private theorem prefixPush {m j : Nat} {w : Word} {pf : Array Val} {s t : Builder} {r : ForInStep (Array Val)}
    (hs : ForestReady s) (hm : m ≤ s.values.size) (hw : w < m) (size : pf.size = j + 1) (hp : PrefixCells m s pf)
    (run : (do return ForInStep.yield (pf.push (← pf[j]!.add (← (Val.ofWord w).mul (.constant (gen ^ j))))) :
      Build _).run s = some (r, t)) :
    RecordingGrowth s t ∧ InputClassesKept s t ∧ ∃ out, r = .yield out ∧ out.size = j + 2 ∧ PrefixCells m t out := by
  rw [StateT.run_bind] at run
  obtain ⟨⟨g, s₁⟩, mul, run⟩ := Option.bind_eq_some_iff.mp run
  rw [StateT.run_bind] at run
  obtain ⟨⟨a, s₂⟩, add, done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  obtain ⟨g₁, k₁⟩ := ClassAction.quiet (KeepsPorts.mul _ _) (Pins.Val.mul_quiet _ _) hs mul
  have h₁ := g₁.forest hs
  obtain ⟨g₂, k₂⟩ := ClassAction.quiet (KeepsPorts.add _ _) (Pins.Val.add_quiet _ _) h₁ add
  have g := growthInvariant.trans g₁ g₂
  refine ⟨g, fun i _ c => k₂ i (k₁ i c), _, rfl, by simp [size], ?_⟩
  have old := hp.grow hs g
  have hj : j < pf.size := by omega
  rw [getElem!_pos pf j hj] at add
  obtain ⟨oj, zj, cj, -⟩ := hp j hj
  have fresh : a.offset = 0 ∧ ∃ x, a.cells = some x ∧ x[0] < s₂.values.size ∧ (0 < j → m ≤ x[0]) ∧
      (0 < j → DataValue s₂ a) := by
    rcases scaleBit (pow_ne_zero j (by decide)) mul with ⟨one, rfl, rfl⟩ | ⟨one, d, rfl, lo, hi, -⟩
    · cases j with
      | zero =>
        obtain ⟨rfl, rfl⟩ := Pins.add_none_left add (zj rfl)
        exact ⟨by simp [oj, Val.ofWord, Val.fromLimbs], _, rfl, hw.trans_le hm, fun h => absurd h (Nat.lt_irrefl 0),
          fun h => absurd h (Nat.lt_irrefl 0)⟩
      | succ i =>
        cases i with
        | zero => exact absurd one (by simpa using (by decide : gen ≠ 1))
        | succ i =>
          obtain ⟨x, hx, lt, ge⟩ := cj (by omega)
          have ne : x ≠ #v[w, 0, 0] := fun e => by
            have h := ge (by omega); rw [e] at h; exact absurd h (Nat.not_le.mpr hw)
          obtain ⟨e, rfl, lo, hi, data⟩ := addFresh hx rfl ne add
          exact ⟨by simp [oj, Val.ofWord, Val.fromLimbs], e, rfl, hi, fun _ => hm.trans lo, fun _ => data⟩
    · cases j with
      | zero => exact absurd (pow_zero gen) one
      | succ i =>
        obtain ⟨x, hx, lt, -⟩ := cj (by omega)
        have ne : x ≠ d := fun e => absurd (e ▸ lt) (Nat.not_lt.mpr lo)
        obtain ⟨e, rfl, lo', hi', data⟩ := addFresh hx rfl ne add
        exact ⟨by simp [oj], e, rfl, hi', fun _ => hm.trans (g₁.size.trans lo'), fun _ => data⟩
  intro k hk
  rw [Array.size_push] at hk
  by_cases lt : k < pf.size
  · rw [Array.getElem_push_lt lt]; exact old k lt
  have e : k = pf.size := by omega
  subst e
  rw [Array.getElem_push_eq]
  obtain ⟨oa, x, hx, hi, ge, data⟩ := fresh
  refine ⟨oa, fun z => by omega, fun _ => ⟨x, hx, hi, fun p => ge (by omega)⟩, fun n => data (by omega)⟩

private theorem prefixLoop {m : Nat} : ∀ (bits : List Val) (n : Nat) (pf : Array Val) {s t : Builder}
    {out : Array Val}, ForestReady s → m ≤ s.values.size → (∀ v ∈ bits, ∃ w, v = Val.ofWord w ∧ w < m) →
    pf.size = n + 1 → PrefixCells m s pf →
    (forIn (bits.zipIdx n) pf (fun (x : Val × Nat) (prefixes : Array Val) => do
      return ForInStep.yield (prefixes.push (← prefixes[x.2]!.add (← x.1.mul (.constant (gen ^ x.2)))))) :
        Build (Array Val)).run s = some (out, t) →
    RecordingGrowth s t ∧ InputClassesKept s t ∧ PrefixCells m t out
  | [], _, _, _, _, _, _, _, _, _, hp, run => by
    rw [List.zipIdx_nil, List.forIn_nil] at run
    cases run; exact ⟨growthInvariant.refl _, fun _ _ => id, hp⟩
  | v :: bits, n, pf, s, t, out, hs, hm, hb, size, hp, run => by
    rw [List.zipIdx_cons, List.forIn_cons, StateT.run_bind] at run
    obtain ⟨⟨r, b⟩, first, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨w, rfl, hw⟩ := hb v (by simp)
    obtain ⟨g₁, k₁, _, rfl, size', hp'⟩ := prefixPush hs hm hw size hp first
    obtain ⟨g₂, k₂, last⟩ := prefixLoop bits (n + 1) _ (g₁.forest hs) (hm.trans g₁.size)
      (fun u m => hb u (.tail _ m)) size' hp' rest
    exact ⟨growthInvariant.trans g₁ g₂, k₁.trans g₁ k₂, last⟩

/-- The prefix packs of bits older than the builder keep the classes and have the cells of `PrefixCells`. -/
theorem prefixPacks_cells {bits : List Val} {s : Builder} (hs : ForestReady s)
    (hb : ∀ v ∈ bits, ∃ w, v = Val.ofWord w ∧ w < s.values.size) :
    InputRun s (prefixPacks bits) (fun pf b => PrefixCells s.values.size b pf) := by
  constructor; intro out t run
  unfold prefixPacks at run
  refine prefixLoop bits 0 _ hs le_rfl hb rfl ?_ run
  intro k hk
  simp only [List.size_toArray, List.length_singleton, Nat.lt_one_iff] at hk
  subst hk
  exact ⟨rfl, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0), fun _ => ComputedVal.none rfl⟩

private theorem packOffset {bits : List Val} {start : Nat} {s t : Builder} {v : Val}
    (run : (pack bits start).run s = some (v, t)) : v.offset = 0 := by
  unfold pack at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_, _⟩, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_, _⟩, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨m₁, _⟩, h₁, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨lo, _⟩, hlo, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨m₂, _⟩, h₂, done⟩ := Option.bind_eq_some_iff.mp run
  have z₁ := (mul_offset_zero _ _ (.inl rfl)).run h₁
  have z₂ := (mul_offset_zero _ _ (.inl rfl)).run h₂
  have zl := (add_offset _ _).run hlo
  rw [(add_offset _ _).run done, zl, z₁, z₂]
  simp [Val.ofWord, Val.fromLimbs]

private theorem forall₂Right {α β : Type} {R : α → β → Prop} {P : β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → (∀ a b, R a b → P b) → ∀ y ∈ ys, P y
  | _, _, .nil, _ => by simp
  | _, _, .cons r rest, h => fun y m => (List.mem_cons.mp m).elim (fun e => e ▸ h _ _ r) (forall₂Right rest h y)

/-- The bits of a word are new words. -/
private theorem bitsWords {w : Word} {start : Nat} {s t : Builder} {bs : List Val} (hs : Allocated s)
    (run : (bits w start).run s = some (bs, t)) : ∀ v ∈ bs, ∃ i, v = Val.ofWord i ∧ i < t.values.size := by
  unfold bits at run
  obtain ⟨⟨z, u⟩, read, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨vs, b⟩, boolean, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨v, c⟩, packRun, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_, e⟩, check, last⟩ := Option.bind_eq_some_iff.mp run
  cases last
  have hu : u = s := by
    change (Word.value w).run s = some (z, u) at read
    cases h : s.values[w]? <;> simp [Word.value, h] at read
    exact read.2.symm
  subst hu
  obtain ⟨ids, t', spec, words, -⟩ :=
    booleans_spec hs ((List.range (64 - start)).map fun j => z.toNat.testBit (start + j))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (boolean.symm.trans spec))
  have later := ((pack_ports _ _).eq packRun).size.trans ((KeepsPorts.assertEq _ _).eq check).size
  intro x hx
  obtain ⟨i, mi, rfl⟩ := List.mem_map.mp hx
  exact ⟨i, rfl, (forall₂Right words (fun _ _ h => h.1) i mi).trans_le later⟩

private theorem windowsRun (heights : List (Nat × Nat)) (i : Nat) {bits : List Val} {prefixes : Array Val}
    {windows : List (List Val)} {m : Nat} {s : Builder} (hs : ForestReady s) (hp : PrefixCells m s prefixes)
    (hw : ∀ w ∈ windows, ∀ v ∈ w, DataValue s v ∧ v.offset = 0) (depth : heights.length ≤ 1 ∨ ∀ h ∈ heights, 2 ≤ h.1) :
    InputRun s (((heights.zip (slotsAt heights i)).zip windows).mapM fun (((depth, _), start, stop), ws) => do
      return ws ++ (← (List.range (stop - start)).mapM fun c => windowAt heights bits prefixes (c * depth) depth))
      (fun out b => ∀ w ∈ out, ∀ v ∈ w, DataValue b v ∧ v.offset = 0) := by
  refine InputRun.mapM _ _ _ hs (fun h hb g v m => let ⟨d, z⟩ := h v m; ⟨d.grow hb g, z⟩) ?_
  rintro ⟨⟨⟨depth', count⟩, start, stop⟩, old⟩ mo b hb gb
  have mem := (List.of_mem_zip (List.of_mem_zip mo).1).1
  have two : heights.length ≠ 1 → 2 ≤ depth' := fun ne =>
    depth.resolve_left (by have := List.length_pos_of_mem mem; omega) _ mem
  dsimp only
  refine (InputRun.mapM _ _ (fun v b => DataValue b v ∧ v.offset = 0) hb
    (fun h hc g => ⟨h.1.grow hc g, h.2⟩) fun c _ e he ge => ?_).bind fun ws f gf hws => ?_
  · unfold windowAt
    split
    · exact InputRun.quiet he (pack_ports _ _) (Pins.pack_quiet _ _) fun r => ⟨computed_pack r, packOffset r⟩
    · rename_i ne
      have hp' := hp.grow hs (growthInvariant.trans gb ge)
      have d2 := two ne
      have hi := hp'.get (k := c * depth' + depth') (by omega)
      have ha := hp'.get (k := c * depth') (fun e => by
        rcases Nat.eq_zero_or_pos c with rfl | pos
        · simp at e
        · have := Nat.le_mul_of_pos_left depth' pos; omega)
      refine (InputRun.quiet he (KeepsPorts.add _ _) (Pins.Val.add_quiet _ _)
        (P := fun d b => DataValue b d ∧ d.offset = 0) fun r => ⟨computed_add hi.1 ha.1 r,
          (add_zero_offsets _ _ hi.2 ha.2).run r⟩).bind fun d e' ge' hd => ?_
      exact InputRun.quiet (ge'.forest he) (KeepsPorts.mul _ _) (Pins.Val.mul_quiet _ _) fun r =>
        ⟨computed_mul hd.1 (ComputedVal.none rfl) r, (mul_offset_zero _ _ (.inl hd.2)).run r⟩
  · refine .pure fun v m => ?_
    rcases List.mem_append.mp m with m | m
    · exact (hw old (List.of_mem_zip mo).2 v m).imp (·.grow hs (growthInvariant.trans gb gf)) id
    · exact hws v m

/-- The windows that a sample adds are data values with no offset where the old windows are and the sample is a data
value, at one tree height or at several of at least two bits. -/
theorem addWindows_classes (heights : List (Nat × Nat)) (i : Nat) {sample : Val} {windows : List (List Val)}
    {s : Builder} (hs : ForestReady s) (hv : DataValue s sample)
    (hw : ∀ w ∈ windows, ∀ v ∈ w, DataValue s v ∧ v.offset = 0) (depth : heights.length ≤ 1 ∨ ∀ h ∈ heights, 2 ≤ h.1) :
    InputRun s (addWindows heights i sample windows) (fun out b => ∀ w ∈ out, ∀ v ∈ w, DataValue b v ∧ v.offset = 0) :=
    by
  unfold addWindows
  refine (InputRun.quiet hs (keepPorts_limbs _) (Pins.Val.limbs_quiet _)
    (P := fun ls b => ∀ w ∈ ls.toList, ComputedWord (fun _ => False) b w) fun r => computed_limbs hs hv r).bind
    fun ls b₁ g₁ hl => ?_
  have h₁ := g₁.forest hs
  have grow {bs : List Val} {b c : Builder} (h : ∀ v ∈ bs, ∃ i, v = Val.ofWord i ∧ i < b.values.size)
      (_ : ForestReady b) (g : RecordingGrowth b c) : ∀ v ∈ bs, ∃ i, v = Val.ofWord i ∧ i < c.values.size :=
    fun v m => let ⟨i, e, lt⟩ := h v m; ⟨i, e, lt.trans_le g.size⟩
  refine (InputRun.mapM _ _ (fun bs b => ∀ v ∈ bs, ∃ i, v = Val.ofWord i ∧ i < b.values.size) h₁ grow
    fun w mw b hb gb => ⟨fun r => ⟨(bits_ports w 0).eq r,
      computed_bits hb ((hl w (List.mem_of_mem_take mw)).grow h₁ gb) r,
      bitsWords (s := b) ⟨hb.allocated.size, hb.allocated.base, hb.allocated.zero, hb.allocated.one,
        hb.allocated.pin⟩ r⟩⟩).bind fun bss b₂ g₂ hbits => ?_
  have h₂ := g₂.forest h₁
  have hw₂ := fun w m v mv => let ⟨d, z⟩ := hw w m v mv; And.intro (d.grow hs (growthInvariant.trans g₁ g₂)) z
  dsimp only
  split
  · refine (prefixPacks_cells h₂ fun v m => ?_).bind fun pf b₃ g₃ hp => ?_
    · obtain ⟨l, ml, hv⟩ := List.mem_flatten.mp (List.mem_of_mem_take m); exact hbits l ml v hv
    exact windowsRun heights i (g₃.forest h₂) hp (fun w m v mv => (hw₂ w m v mv).imp (·.grow h₂ g₃) id) depth
  · refine windowsRun heights i (m := 0) h₂ (fun k hk => ?_) hw₂ depth
    simp only [List.size_toArray, List.length_singleton, Nat.lt_one_iff] at hk
    subst hk
    exact ⟨rfl, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0), fun _ => ComputedVal.none rfl⟩

end VerifierCircuit.Proof
