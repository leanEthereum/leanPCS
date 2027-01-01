-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Chi.KeccakGadget
public import Membership.F0.Circ.Bytes

open LeanPCS

@[expose] public section

/-!
# The membershipT rows compute the statement

`spec_swapBit`: the swap of a level (`differ = node ⊕ sibling`, `left = χ(node, ¬direction, differ)`,
`right = left ⊕ differ`) computes the ordered pair. `spec_level`: a level computes
`h40("membership-node", left ‖ right)` of the ordered pair, its sibling and direction being `321` new inputs.
`spec_levels`: `n` levels compute the path. `spec_membershipBuild`: the rows of `membershipT` before `finishT`
compute `x`'s hash (its first `320` wires the leaf, its last `320` the tag `y`), the root and the message, for every
valuation whose input bits are a secret's, and fit in `4,010,312` rows.
-/

namespace Membership.F0.ChiCircuit

open Base.Keccak (Bits)
open PcsCircuit (bitOf hash_congr h40_bits h40_length Secret depth xh_bits leaf_length y_length bitOf_take
  bitOf_drop)

open _root_.LeanPCS.Spec.Field Builder

-- Facts about the sources a gadget returns must not be unfolded: reducing `IsRow a` or `Valid b a` by
-- its match would evaluate the gadget's run.
attribute [local irreducible] IsRow Below Valid

theorem array_append_getD {α : Type} (a b : Array α) (d : α) (p : Nat) :
    (a ++ b).getD p d = if p < a.size then a.getD p d else b.getD (p - a.size) d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split <;> rfl

/-! ## The swap -/

/-- One bit of the swap: `differ`, `left`, `right`, three rows. -/
def swapBit (node sibling : Array Src) (keep : Src) (i : Nat) : BuildM (Src × Src) := do
  let differ ← xorG (node.getD i .zero) (sibling.getD i .zero)
  let l ← chiG (node.getD i .zero) keep differ
  let r ← xorG l differ
  pure (l, r)

/-- The rest of a level, after its inputs: the swap, then the hash of the ordered pair. -/
def levelTail (node sibling : Array Src) (direction : Src) : BuildM (Array Src) := do
  let keep ← notG direction
  let lr ← (List.range 320).mapM (swapBit node sibling keep)
  shakeBlock (tagBlock Spec.Membership.nodeTag ++ (lr.map Prod.fst).toArray ++ (lr.map Prod.snd).toArray) 40

theorem level_eq (node : Array Src) :
    level node = (freeBits 320 >>= fun sibling => input >>= fun direction => levelTail node sibling direction) :=
  rfl

/-- **The swap**, one bit: `left` is the sibling if the direction is set, else the node; `right` the
other; three rows. -/
theorem spec_swapBit {node sibling : Array Src} {keep : Src} {D : (Nat → Bool) → Bool} {i : Nat} {b : Builder}
    (hb : WF b) (hn : Valid b (node.getD i .zero) ∧ IsRow (node.getD i .zero))
    (hs : Valid b (sibling.getD i .zero) ∧ IsRow (sibling.getD i .zero))
    (hk : Computes b keep (fun v => !D v) ∧ IsRow keep) :
    Spec (swapBit node sibling keep i) b 3 fun lr b' =>
      Out True (fun v => if D v then read v (sibling.getD i .zero) else read v (node.getD i .zero)) lr.1 b' ∧
      Out True (fun v => if D v then read v (node.getD i .zero) else read v (sibling.getD i .zero)) lr.2 b' := by
  unfold swapBit
  refine Spec.bind (k := 1) (k' := 1 + (1 + 0)) (spec_xorG hb hn.1 hs.1) fun d b1 hg1 ⟨hdr, hdc⟩ => ?_
  have hdrow : IsRow d := hdr (Or.inr hs.2)
  refine Spec.bind (k := 1) (k' := 1 + 0)
    ((spec_chiG hg1.wf (hn.1.of_ext hg1.ext) (hk.1.1.of_ext hg1.ext) hdc.1).mono
      (by rw [chiCost_row hdrow]) fun _ _ _ h => h) fun l b2 hg2 ⟨hlr, hlc⟩ => ?_
  refine Spec.bind (k := 1) (k' := 0) (spec_xorG hg2.wf hlc.1 (hdc.1.of_ext hg2.ext))
    fun r b3 hg3 ⟨hrr, hrc⟩ =>
      Spec.pure hg3.wf ⟨⟨fun _ => hlr ⟨hn.2, hk.2, hdrow⟩, ?_⟩, ⟨fun _ => hrr (Or.inr hdrow), ?_⟩⟩
  · refine (hlc.of_ext hg3.ext).congr fun v hv => ?_
    have hv1 := hv.of_ext (hg2.ext.trans hg3.ext)
    have hv0 := hv1.of_ext hg1.ext
    simp only [hk.1.2 v hv0, hdc.2 v hv1]
    cases D v <;> cases read v (node.getD i .zero) <;> cases read v (sibling.getD i .zero) <;> rfl
  · refine hrc.congr fun v hv => ?_
    have hv2 := hv.of_ext hg3.ext
    have hv1 := hv2.of_ext hg2.ext
    have hv0 := hv1.of_ext hg1.ext
    simp only [hlc.2 v hv2, hdc.2 v hv1, hk.1.2 v hv0]
    cases D v <;> cases read v (node.getD i .zero) <;> cases read v (sibling.getD i .zero) <;> rfl

/-- The data a level hashes: the ordered pair of the node's bits `N` and the sibling's `S`, the
sibling first when `d`. -/
def pairBits (N S : Nat → Bool) (d : Bool) (p : Nat) : Bool :=
  if p < 320 then (if d then S p else N p) else (if d then N (p - 320) else S (p - 320))

/-- The bits of `tag32 tag ‖ data`, the data's bits `D`. -/
def tagMsg (tag : List UInt8) (D : Nat → Bool) (p : Nat) : Bool :=
  if p < 256 then bitOf (Spec.Frame.tag32 tag) p else D (p - 256)

/-- The tag's constant wires read the bits of `tag32 tag`. -/
theorem tagBlock_read (tag : List UInt8) (v : Nat → Bool) (q : Nat) (hq : q < 256) :
    read v ((tagBlock tag).getD q .zero) = bitOf (Spec.Frame.tag32 tag) q := by
  simp only [tagBlock]
  rw [getD_map_range_toArray _ _ _ _ hq]
  simp only [bitOf]
  split <;> simp_all

/-- The tag's constant wires are valid. -/
theorem tagBlock_valid (tag : List UInt8) (b : Builder) (q : Nat) (hq : q < 256) :
    Valid b ((tagBlock tag).getD q .zero) := by
  simp only [tagBlock]
  rw [getD_map_range_toArray _ _ _ _ hq]
  split
  · exact valid_one b
  · exact valid_zero b

theorem tagBlock_size (tag : List UInt8) : (tagBlock tag).size = 256 := by simp [tagBlock]

/-- The rows of a level after its inputs: the NOT, three a bit, SHAKE256 read to 40 bytes. -/
def tailRows : Nat := 1 + (3 * 320 + keccakRows true)

/-- **The rest of a level**: the hash of the ordered pair, rows. -/
theorem spec_levelTail {node sibling : Array Src} {direction : Src} {b : Builder} (hb : WF b)
    (hn : ∀ i < 320, Valid b (node.getD i .zero) ∧ IsRow (node.getD i .zero))
    (hs : ∀ i < 320, Valid b (sibling.getD i .zero) ∧ IsRow (sibling.getD i .zero))
    (hd : Valid b direction ∧ IsRow direction) :
    Spec (levelTail node sibling direction) b tailRows fun out b' => ∀ k < 320,
      Out True (fun v => PcsCircuit.ShakeBits.hash 112 (tagMsg Spec.Membership.nodeTag
        (pairBits (fun p => read v (node.getD p .zero)) (fun p => read v (sibling.getD p .zero)) (read v direction)))
        k) (out.getD k .zero) b' := by
  unfold levelTail tailRows
  refine Spec.bind (spec_notG hb hd.1) fun keep b1 hg1 ⟨hkr, hkc⟩ => ?_
  have hm := Spec.mapM_range (swapBit node sibling keep) 320 b1 3
    (fun i lr b' => Out True (fun v => if read v direction then read v (sibling.getD i .zero)
        else read v (node.getD i .zero)) lr.1 b' ∧
      Out True (fun v => if read v direction then read v (node.getD i .zero)
        else read v (sibling.getD i .zero)) lr.2 b')
    (fun _ _ _ _ h ⟨h1, h2⟩ => ⟨Out.mono _ _ _ _ _ h h1, Out.mono _ _ _ _ _ h h2⟩)
    (fun i hi b' he hw => spec_swapBit (D := fun v => read v direction) hw
      ⟨((hn i hi).1.of_ext (hg1.ext.trans he)), (hn i hi).2⟩
      ⟨((hs i hi).1.of_ext (hg1.ext.trans he)), (hs i hi).2⟩
      ⟨(hkc.congr fun v _ => rfl).of_ext he, hkr hd.2⟩) hg1.wf
  refine Spec.bind (k := 3 * 320) (k' := keccakRows true) hm fun lr b2 hg2 ⟨hlen, hlr⟩ => ?_
  have hpair : ∀ p < 640, Out True (fun v => pairBits (fun p => read v (node.getD p .zero))
      (fun p => read v (sibling.getD p .zero)) (read v direction) p)
      (((lr.map Prod.fst).toArray ++ (lr.map Prod.snd).toArray).getD p .zero) b2 := by
    intro p hp
    rw [array_append_getD]
    simp only [List.size_toArray, List.length_map, hlen, pairBits]
    by_cases h : p < 320
    · simp only [h, ite_true]
      rw [toArray_getD_of_lt (lr.map Prod.fst) _ _ (by simp [hlen, h])]
      simpa using (hlr p (by omega)).1
    · simp only [h, ite_false]
      rw [toArray_getD_of_lt (lr.map Prod.snd) _ _ (by simp [hlen]; omega)]
      simpa using (hlr (p - 320) (by omega)).2
  have hsplit : ∀ p, (tagBlock Spec.Membership.nodeTag ++ (lr.map Prod.fst).toArray ++
      (lr.map Prod.snd).toArray).getD p .zero = if p < 256 then (tagBlock Spec.Membership.nodeTag).getD p .zero
      else ((lr.map Prod.fst).toArray ++ (lr.map Prod.snd).toArray).getD (p - 256) .zero := by
    intro p
    rw [Array.append_assoc, array_append_getD, tagBlock_size]
  have hsize : (tagBlock Spec.Membership.nodeTag ++ (lr.map Prod.fst).toArray ++
      (lr.map Prod.snd).toArray).size = 8 * 112 := by
    simp [tagBlock_size, hlen]
  refine (spec_shakeBlock 40 (by norm_num) true hg2.wf hsize (by norm_num) (fun p hp => ?_)
    (fun _ => ⟨by norm_num, fun p h1 h2 => ?_⟩)).mono
    (Nat.le_refl _) fun out b3 hg3 hout k hk => ⟨fun _ => (hout k hk).1 rfl, (hout k hk).2.congr fun v hv => ?_⟩
  · rw [hsplit]
    split
    · exact tagBlock_valid _ _ _ (by assumption)
    · exact (hpair (p - 256) (by omega)).2.1
  · rw [hsplit, ite_eq_right (by omega)]
    exact (hpair (p - 256) (by omega)).1 trivial
  · refine hash_congr (fun p hp => ?_) k hk
    rw [hsplit, tagMsg]
    split
    · exact tagBlock_read _ _ _ (by assumption)
    · exact (hpair (p - 256) (by omega)).2.2 v (hv.of_ext hg3.ext)

/-! ## A level -/

/-- The rows of a level: `321` inputs, then the rest. -/
def levelRows : Nat := 321 + tailRows

/-- **A level**: `321` new input rows from the current size `s` (the sibling's bits, then the
direction), and the hash of the ordered pair of the node and the sibling. -/
theorem spec_level {node : Array Src} {b : Builder} (hb : WF b)
    (hn : ∀ i < 320, Valid b (node.getD i .zero) ∧ IsRow (node.getD i .zero)) :
    RowsExt b (runB (level node) b).2 ∧ WF (runB (level node) b).2 ∧
    (runB (level node) b).2.rows.size ≤ b.rows.size + levelRows ∧
    (runB (level node) b).2.inputs = b.inputs ++ ((List.range 321).map (b.rows.size + ·)).toArray ∧
    ∀ k < 320, Valid (runB (level node) b).2 ((runB (level node) b).1.getD k .zero) ∧
      IsRow ((runB (level node) b).1.getD k .zero) ∧
      ∀ v, Sat v (runB (level node) b).2 → read v ((runB (level node) b).1.getD k .zero) =
        PcsCircuit.ShakeBits.hash 112 (tagMsg Spec.Membership.nodeTag (pairBits (fun p => read v (node.getD p .zero))
          (fun p => v (b.rows.size + p)) (v (b.rows.size + 320)))) k := by
  have hfb : runB (freeBits 320) b = ((runB ((List.range 320).mapM fun _ => input) b).1.toArray,
      (runB ((List.range 320).mapM fun _ => input) b).2) := by
    unfold freeBits; rw [runB_bind, runB_pure]
  rw [level_eq, runB_bind, hfb, runB_bind, runB_input]
  obtain ⟨h1ext, h1size, h1wf, h1inp, h1res, h1sat⟩ := spec_freeBits_list (List.range 320) b hb
  generalize runB ((List.range 320).mapM fun _ => input) b = r1 at h1ext h1size h1wf h1inp h1res h1sat ⊢
  obtain ⟨l, b1⟩ := r1
  simp only at h1ext h1size h1wf h1inp h1res h1sat ⊢
  simp only [List.length_range] at h1size h1inp h1res
  subst h1res
  have hs := hb.size
  have hb2 := addInput_wf h1wf
  have h2ext : RowsExt b b1.addInput := h1ext.trans (addInput_rowsExt b1)
  have h2size := addInput_size b1
  have hsib : ∀ i < 320, Valid b1.addInput
      ((((List.range 320).map fun k => Src.row (b.rows.size + k)).toArray).getD i .zero) ∧
      IsRow ((((List.range 320).map fun k => Src.row (b.rows.size + k)).toArray).getD i .zero) := by
    intro i hi
    rw [getD_map_range_toArray _ _ _ _ hi]
    exact ⟨valid_row (by unfold publicRows at hs ⊢; omega) (by omega), isRow_row _⟩
  have hdir : Valid b1.addInput (.row b1.rows.size) ∧ IsRow (.row b1.rows.size) :=
    ⟨valid_row (by unfold publicRows at hs ⊢; omega) (by omega), isRow_row _⟩
  obtain ⟨hg, hout⟩ := spec_levelTail hb2 (fun i hi => ⟨((hn i hi).1.of_rowsExt h2ext), (hn i hi).2⟩) hsib hdir
  refine ⟨?_, ?_, ?_, ?_, fun k hk => ?_⟩
  · exact h2ext.trans hg.ext.toRowsExt
  · exact hg.wf
  · have := hg.le; unfold levelRows; omega
  · rw [hg.ext.inputs_eq]
    simp only [Builder.addInput, h1inp, h1size]
    rw [show List.range 321 = List.range 320 ++ [320] from List.range_succ, List.map_append]
    apply Array.ext'
    simp only [Array.toList_push, Array.toList_append, List.map_cons, List.map_nil, List.append_assoc]
  · obtain ⟨hk1, hk2, hk3⟩ := hout k hk
    refine ⟨hk2, hk1 trivial, fun v hv => ?_⟩
    rw [hk3 v hv]
    refine hash_congr (fun p hp => ?_) k hk
    simp only [tagMsg, pairBits]
    have hread : ∀ q < 320, read v ((((List.range 320).map fun k => Src.row (b.rows.size + k)).toArray).getD q
        .zero) = v (b.rows.size + q) := fun q hq => by rw [getD_map_range_toArray _ _ _ _ hq]; rfl
    have hd : read v (Src.row b1.rows.size) = v (b.rows.size + 320) := by simp [h1size]
    rw [hd]
    split
    · rfl
    · split
      · split
        · exact hread _ (by omega)
        · rfl
      · split
        · rfl
        · exact hread _ (by omega)

/-! ## The path -/

/-- SHAKE256's block read to `out` bytes returns `8 out` wires. -/
theorem shakeBlock_size (M : Array Src) (out : Nat) (b : Builder) : (runB (shakeBlock M out) b).1.size = 8 * out := by
  unfold shakeBlock
  rw [runB_bind, runB_pure]
  simp

/-- A level returns `320` wires. -/
theorem level_size (node : Array Src) (b : Builder) : (runB (level node) b).1.size = 320 := by
  rw [level_eq, runB_bind, runB_bind]
  unfold levelTail
  rw [runB_bind, runB_bind]
  exact shakeBlock_size _ 40 _

/-- `n` levels from `node`. -/
def levelsRun (n : Nat) (node : Array Src) (b : Builder) : Array Src × Builder :=
  runB ((List.range n).foldlM (fun node _ => level node) node) b

theorem levelsRun_zero (node : Array Src) (b : Builder) : levelsRun 0 node b = (node, b) := rfl

theorem levelsRun_succ (n : Nat) (node : Array Src) (b : Builder) :
    levelsRun (n + 1) node b = runB (level (levelsRun n node b).1) (levelsRun n node b).2 := by
  unfold levelsRun
  rewrite [List.range_succ, List.foldlM_append, runB_bind, List.foldlM_cons, runB_bind, List.foldlM_nil,
    runB_pure]
  exact Prod.mk.eta

/-- The input bits of levels `0 … n - 1`, from input index `I0`, are the secret's: level `i`'s
sibling bit `j`, then its direction. -/
def LevelInputs (s : Secret) (v : Nat → Bool) (ins : Array Nat) (I0 n : Nat) : Prop :=
  ∀ i < n, (∀ j < 320, v (ins.getD (I0 + 321 * i + j) 0) = bitOf (s.siblings.getD i []) j) ∧
    v (ins.getD (I0 + 321 * i + 320) 0) = s.directions.testBit i

theorem up_length (s : Secret) (node : List UInt8) (i : Nat) : (s.up node i).length = 40 := by
  unfold Secret.up Spec.Membership.pair; split <;> exact h40_length _ _

/-- The node reached after `n` levels of the path is `40` bytes. -/
theorem path_length (s : Secret) (h0 : List UInt8) (h0l : h0.length = 40) :
    ∀ n, ((List.range n).foldl s.up h0).length = 40
  | 0 => h0l
  | n + 1 => by rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact up_length _ _ _

/-- **The path**: `n` levels compute `n` steps of `Secret.up` from the node's value, for every
valuation whose level inputs are the secret's; `321 n` inputs, at most `n` levels' rows. -/
theorem spec_levels (s : Secret) (hsib : ∀ i < depth, (s.siblings.getD i []).length = 40)
    (Q : (Nat → Bool) → Prop) :
    ∀ (n : Nat), n ≤ depth → ∀ (node : Array Src) (h0 : List UInt8) (b : Builder), WF b → h0.length = 40 →
      (∀ k < 320, Valid b (node.getD k .zero) ∧ IsRow (node.getD k .zero)) →
      (∀ v, Sat v b → Q v → ∀ k < 320, read v (node.getD k .zero) = bitOf h0 k) →
      RowsExt b (levelsRun n node b).2 ∧ WF (levelsRun n node b).2 ∧
      (levelsRun n node b).2.rows.size ≤ b.rows.size + n * levelRows ∧
      (∃ L : Array Nat, (levelsRun n node b).2.inputs = b.inputs ++ L ∧ L.size = 321 * n) ∧
      (∀ k < 320, Valid (levelsRun n node b).2 ((levelsRun n node b).1.getD k .zero) ∧
        IsRow ((levelsRun n node b).1.getD k .zero)) ∧
      ∀ v, Sat v (levelsRun n node b).2 → Q v → LevelInputs s v (levelsRun n node b).2.inputs b.inputs.size n →
        ∀ k < 320, read v ((levelsRun n node b).1.getD k .zero) = bitOf ((List.range n).foldl s.up h0) k := by
  intro n
  induction n with
  | zero =>
    intro _ node h0 b hb _ hnode hsem
    rw [levelsRun_zero]
    exact ⟨RowsExt.refl b, hb, by simp, ⟨#[], by simp, rfl⟩, hnode, fun v hv hq _ k hk => hsem v hv hq k hk⟩
  | succ n ih =>
    intro hn node h0 b hb hh0 hnode hsem
    obtain ⟨e1, w1, z1, ⟨L, hL, hLs⟩, val1, sem1⟩ := ih (by omega) node h0 b hb hh0 hnode hsem
    rw [levelsRun_succ]
    generalize levelsRun n node b = r at e1 w1 z1 hL val1 sem1 ⊢
    obtain ⟨nd, bn⟩ := r
    simp only at e1 w1 z1 hL val1 sem1 ⊢
    obtain ⟨e2, w2, z2, inp2, out2⟩ := spec_level w1 val1
    refine ⟨e1.trans e2, w2, ?_, ⟨L ++ ((List.range 321).map (bn.rows.size + ·)).toArray, ?_, ?_⟩,
      fun k hk => ⟨(out2 k hk).1, (out2 k hk).2.1⟩, fun v hv hq hin k hk => ?_⟩
    · have : (n + 1) * levelRows = n * levelRows + levelRows := Nat.succ_mul _ _
      omega
    · rw [inp2, hL, Array.append_assoc]
    · simp [hLs]; omega
    -- the inputs of the first `n` levels are where they were
    have hsize : bn.inputs.size = b.inputs.size + 321 * n := by rw [hL, Array.size_append, hLs]
    have hget : ∀ q < bn.inputs.size, (runB (level nd) bn).2.inputs.getD q 0 = bn.inputs.getD q 0 := by
      intro q hq; rw [inp2, array_append_getD, ite_eq_left hq]
    have hnew : ∀ p < 321, (runB (level nd) bn).2.inputs.getD (b.inputs.size + 321 * n + p) 0 =
        bn.rows.size + p := by
      intro p hp
      rw [inp2, array_append_getD, ite_eq_right (by omega), getD_map_range_toArray _ _ _ _ (by omega)]
      omega
    have hin' : LevelInputs s v bn.inputs b.inputs.size n := by
      intro i hi
      obtain ⟨h1, h2⟩ := hin i (by omega)
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [← hget _ (by omega)]; exact h1 j hj
      · rw [← hget _ (by omega)]; exact h2
    have hvn := hv.of_rowsExt e2
    have hnode' := sem1 v hvn hq hin'
    obtain ⟨hsibn, hdirn⟩ := hin n (by omega)
    rw [(out2 k hk).2.2 v hv, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hS : ∀ p < 320, v (bn.rows.size + p) = bitOf (s.siblings.getD n []) p := by
      intro p hp; rw [← hnew p (by omega)]; exact hsibn p hp
    have hD : v (bn.rows.size + 320) = s.directions.testBit n := by
      rw [← hnew 320 (by omega)]; exact hdirn
    have hpl := path_length s h0 hh0 n
    have hsl := hsib n (by unfold depth at hn ⊢; omega)
    unfold Secret.up Spec.Membership.pair
    rw [hD]
    split
    · rename_i hd
      have h112 : 32 + (s.siblings.getD n [] ++ (List.range n).foldl s.up h0).length = 112 := by
        rw [List.length_append, hsl, hpl]
      rw [← h112]
      refine h40_bits _ _ (by rw [List.length_append, hsl, hpl]; omega) _ (fun p hp => ?_) k hk
      unfold tagMsg pairBits
      by_cases h1 : p < 256
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1, Base.Keccak.bitOf_append, hsl]
        simp only [hd, ↓reduceIte]
        by_cases h2 : p - 256 < 320
        · rw [ite_eq_left h2, ite_eq_left (show p - 256 < 8 * 40 by omega)]
          exact hS _ h2
        · rw [ite_eq_right h2, ite_eq_right (show ¬ p - 256 < 8 * 40 by omega),
            show p - 256 - 8 * 40 = p - 256 - 320 by omega]
          exact hnode' _ (by omega)
    · rename_i hd
      have h112 : 32 + ((List.range n).foldl s.up h0 ++ s.siblings.getD n []).length = 112 := by
        rw [List.length_append, hsl, hpl]
      rw [← h112]
      refine h40_bits _ _ (by rw [List.length_append, hsl, hpl]; omega) _ (fun p hp => ?_) k hk
      unfold tagMsg pairBits
      by_cases h1 : p < 256
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1, Base.Keccak.bitOf_append, hpl]
        simp only [hd, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : p - 256 < 320
        · rw [ite_eq_left h2, ite_eq_left (show p - 256 < 8 * 40 by omega)]
          exact hnode' _ h2
        · rw [ite_eq_right h2, ite_eq_right (show ¬ p - 256 < 8 * 40 by omega),
            show p - 256 - 8 * 40 = p - 256 - 320 by omega]
          exact hS _ (by omega)

/-! ## The membershipT rows -/

-- From here on a run is opaque: unifying with a run must not evaluate it.
attribute [local irreducible] runB

/-- A secret of the statement's shape: `x` is `32` bytes and the `32` siblings `40` bytes each. -/
def _root_.Membership.F0.PcsCircuit.Secret.WellFormedK (s : Secret) : Prop :=
  s.x.length = 32 ∧ ∀ i < depth, (s.siblings.getD i []).length = 40

/-- The input bits of the circuit are the secret's: `x`'s `256` bits, then each level's sibling and
direction (`membership_inputs`). -/
def SecretInputs (s : Secret) (v : Nat → Bool) (ins : Array Nat) : Prop :=
  (∀ k < 256, v (ins.getD k 0) = bitOf s.x k) ∧ LevelInputs s v ins 256 depth

/-- The rows of `membershipT` before `finishT`, at most: the public rows, `x`, its hash and the message's, the path. -/
def buildRows : Nat := publicRows + 256 + 2 * keccakRows true + depth * levelRows

/-- `buildRows` is `4010312`. -/
theorem buildRows_eq : buildRows = 4010312 := by decide

theorem wf_new : WF Builder.new :=
  ⟨by simp [Builder.new], by simp [Builder.new], fun r h => by simp [Builder.new] at h,
    fun r h => by simp [Builder.new] at h, fun r h1 h2 => by simp [Builder.new] at h2; omega⟩

theorem new_size : Builder.new.rows.size = publicRows := by simp [Builder.new]

/-- The message `tag32 tag ‖ x` of a hash of `x`. -/
theorem msg_read {x : Array Src} (tag : List UInt8) (v : Nat → Bool) (X : List UInt8)
    (hX : ∀ k < 256, read v (x.getD k .zero) = bitOf X k) (p : Nat) (hp : p < 512) :
    read v ((tagBlock tag ++ x).getD p .zero) = tagMsg tag (bitOf X) p := by
  rw [array_append_getD, tagBlock_size, tagMsg]
  split
  · exact tagBlock_read tag v _ (by assumption)
  · exact hX _ (by omega)

/-- **A SHAKE256-320 block of the message `tag32 tag ‖ x` reads the hash**: wires that hold the block's
hash of the message's wires, under a satisfying valuation where `x` holds the bits of `X`, hold the
bits of `h40(tag, X)`. -/
theorem out_read {x : Array Src} {X : List UInt8} (hX : X.length = 32)
    (tag : List UInt8) (out : Array Src) (b : Builder)
    (hout : ∀ k < 320, Out True (fun v => PcsCircuit.ShakeBits.hash 64
      (fun p => read v ((tagBlock tag ++ x).getD p .zero)) k) (out.getD k .zero) b)
    (v : Nat → Bool) (hv : Sat v b) (hxv : ∀ k < 256, read v (x.getD k .zero) = bitOf X k) :
    ∀ k < 320, read v (out.getD k .zero) = bitOf (Spec.Frame.h40 tag X) k := by
  intro k hk
  rw [(hout k hk).2.2 v hv]
  have h64 : 32 + X.length = 64 := by rw [hX]
  rw [← h64]
  refine h40_bits _ _ (by omega) _ (fun p hp => ?_) k hk
  rw [msg_read tag v X hxv p (by omega), tagMsg]

/-- **The SHAKE256 block of `tag32("membership-x") ‖ x` read to 80 bytes reads `x`'s hash**: wires that hold the
block's output on the message's wires, under a satisfying valuation where `x` holds the bits of `X`, hold the bits of
`xhOf X`. -/
theorem xh_read {x : Array Src} {X : List UInt8} (hX : X.length = 32) (xh : Array Src) (b : Builder)
    (hout : ∀ k < 640, Out True (fun v => PcsCircuit.ShakeBits.hash 64
      (fun p => read v ((tagBlock Spec.Membership.xTag ++ x).getD p .zero)) k) (xh.getD k .zero) b)
    (v : Nat → Bool) (hv : Sat v b) (hxv : ∀ k < 256, read v (x.getD k .zero) = bitOf X k) :
    ∀ k < 640, read v (xh.getD k .zero) = bitOf (Spec.Membership.xhOf X) k := by
  intro k hk
  rw [(hout k hk).2.2 v hv]
  have h64 : 32 + X.length = 64 := by rw [hX]
  rw [← h64]
  refine xh_bits _ (by omega) _ (fun p hp => ?_) k hk
  rw [msg_read _ v X hxv p (by omega), tagMsg]

/-- Entry `k < n` of the first `n` entries is the array's. -/
theorem take_getD (a : Array Src) {n k : Nat} (hk : k < n) :
    (a.toList.take n).toArray.getD k .zero = a.getD k .zero := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_take, hk, ite_true,
    Array.getElem?_toList]

/-- Entry `k` after the first `n` entries is the array's entry `n + k`. -/
theorem drop_getD (a : Array Src) (n k : Nat) :
    (a.toList.drop n).toArray.getD k .zero = a.getD (n + k) .zero := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_drop, Array.getElem?_toList]

/-- The dummy path's `32` siblings are `40` bytes each. -/
theorem dummyPath_length : ∀ i < depth,
    ((List.replicate 32 (List.replicate 40 (0 : UInt8))).getD i []).length = 40 := fun i hi => by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, show i < 32 by unfold depth at hi; omega,
    ite_true, Option.getD_some, List.length_replicate]

/-- The membershipT rows from any well-formed builder of `8` rows and no inputs. -/
theorem spec_membershipBuild_from (b0 : Builder) (hb0 : WF b0) (hs0 : b0.rows.size = publicRows)
    (hi0 : b0.inputs = #[]) :
    ∃ msg bf, runB membershipBuild b0 = (msg, bf) ∧
    WF bf ∧ bf.rows.size ≤ buildRows ∧ bf.inputs.size = 256 + 321 * depth ∧
    (∀ k < 320, Valid bf (msg.getD k .zero)) ∧
    ∀ s : Secret, s.WellFormedK → ∀ v, Sat v bf → SecretInputs s v bf.inputs →
      ∀ k < 320, read v (msg.getD k .zero) = bitOf s.msg k := by
  have hfb : runB (freeBits 256) b0 =
      ((runB ((List.range 256).mapM fun _ => input) b0).1.toArray,
        (runB ((List.range 256).mapM fun _ => input) b0).2) := by
    unfold freeBits; rewrite [runB_bind, runB_pure]; rfl
  obtain ⟨h1ext, h1size, h1wf, h1inp, h1res, h1sat⟩ := spec_freeBits_list (List.range 256) b0 hb0
  obtain ⟨⟨l, b1⟩, hr1⟩ : ∃ r, runB ((List.range 256).mapM fun _ => input) b0 = r := ⟨_, rfl⟩
  rw [hr1] at h1ext h1size h1wf h1inp h1res h1sat hfb
  simp only at h1ext h1size h1wf h1inp h1res h1sat hfb
  simp only [List.length_range, hs0] at h1size h1inp h1res
  subst h1res
  -- `x`: the input rows `8 … 263`
  have hxs : (((List.range 256).map fun k => Src.row (publicRows + k)).toArray).size = 256 := by simp
  have hxv : ∀ k < 256, (((List.range 256).map fun k => Src.row (publicRows + k)).toArray).getD k .zero =
      .row (publicRows + k) := fun k hk => getD_map_range_toArray _ _ _ _ hk
  obtain ⟨x, hxdef⟩ : ∃ x, ((List.range 256).map fun k => Src.row (publicRows + k)).toArray = x := ⟨_, rfl⟩
  rw [hxdef] at hxs hxv hfb
  have hmsgs : ∀ tag : List UInt8, (tagBlock tag ++ x).size = 8 * 64 := fun tag => by
    rw [Array.size_append, tagBlock_size, hxs]
  have hmsg : ∀ (tag : List UInt8) (b : Builder), RowsExt b1 b → ∀ p < 512,
      Valid b ((tagBlock tag ++ x).getD p .zero) ∧
      (256 ≤ p → IsRow ((tagBlock tag ++ x).getD p .zero)) := by
    intro tag b he p hp
    rw [array_append_getD, tagBlock_size]
    split
    · exact ⟨tagBlock_valid tag b p (by assumption), fun h => absurd h (by omega)⟩
    · rw [hxv (p - 256) (by omega)]
      exact ⟨valid_row (by unfold publicRows; omega) (by have := he.size_le; omega), fun _ => isRow_row _⟩
  -- `x`'s hash, the leaf its first `320` wires and `y` its last `320`
  obtain ⟨hg2, hxh⟩ := spec_shakeBlock (msg := tagBlock Spec.Membership.xTag ++ x) Spec.Membership.xhBytes
    (by unfold Spec.Membership.xhBytes; omega) true h1wf (hmsgs _) (by norm_num)
    (fun p hp => (hmsg _ b1 (RowsExt.refl _) p hp).1)
    (fun _ => ⟨by norm_num, fun p h1 h2 => (hmsg _ b1 (RowsExt.refl _) p h2).2 h1⟩)
  obtain ⟨⟨xh, b2⟩, hr2⟩ : ∃ r, runB (shakeBlock (tagBlock Spec.Membership.xTag ++ x) Spec.Membership.xhBytes) b1 = r :=
    ⟨_, rfl⟩
  rw [hr2] at hg2 hxh
  simp only at hg2 hxh
  replace hxh : ∀ k < 640, Out True (fun v => PcsCircuit.ShakeBits.hash 64
      (fun p => read v ((tagBlock Spec.Membership.xTag ++ x).getD p .zero)) k) (xh.getD k .zero) b2 :=
    fun k hk => hxh k (by unfold Spec.Membership.xhBytes; omega)
  have hxh640 : xh.size = 640 := by
    have h := shakeBlock_size (tagBlock Spec.Membership.xTag ++ x) Spec.Membership.xhBytes b1
    rwa [hr2] at h
  obtain ⟨leaf, hleafdef⟩ : ∃ leaf, (xh.toList.take 320).toArray = leaf := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y, (xh.toList.drop 320).toArray = y := ⟨_, rfl⟩
  have hleafD : ∀ k < 320, leaf.getD k .zero = xh.getD k .zero := fun k hk => by rw [← hleafdef]; exact take_getD xh hk
  have hyD : ∀ k, y.getD k .zero = xh.getD (320 + k) .zero := fun k => by rw [← hydef]; exact drop_getD xh 320 k
  -- the path
  have hleafv : ∀ k < 320, Valid b2 (leaf.getD k .zero) ∧ IsRow (leaf.getD k .zero) :=
    fun k hk => by rw [hleafD k hk]; exact ⟨(hxh k (by omega)).2.1, (hxh k (by omega)).1 trivial⟩
  obtain ⟨e4, w4, z4, ⟨L, hL, hLs⟩, val4, -⟩ := spec_levels ⟨[], List.replicate 32 (List.replicate 40 0), 0⟩
    dummyPath_length (fun _ => False) depth (Nat.le_refl _) leaf (List.replicate 40 0) b2 hg2.wf (by simp) hleafv
    (fun _ _ h => h.elim)
  obtain ⟨⟨root, b4⟩, hr4⟩ : ∃ r, levelsRun depth leaf b2 = r := ⟨_, rfl⟩
  rw [hr4] at e4 w4 z4 hL val4
  simp only at e4 w4 z4 hL val4
  -- the message
  have hy320 : y.size = 320 := by
    rw [← hydef, List.size_toArray, List.length_drop, Array.length_toList, hxh640]
  have hroot320 : root.size = 320 := by
    have h := level_size (levelsRun 31 leaf b2).1 (levelsRun 31 leaf b2).2
    rwa [← levelsRun_succ, show 31 + 1 = depth from rfl, hr4] at h
  have hMs : (tagBlock Spec.Membership.msgTag ++ y ++ root).size = 8 * 112 := by
    rw [Array.size_append, Array.size_append, tagBlock_size, hy320, hroot320]
  have hsplit : ∀ p, (tagBlock Spec.Membership.msgTag ++ y ++ root).getD p .zero =
      if p < 256 then (tagBlock Spec.Membership.msgTag).getD p .zero
      else if p < 576 then y.getD (p - 256) .zero else root.getD (p - 576) .zero := by
    intro p
    rw [array_append_getD, Array.size_append, tagBlock_size, hy320, array_append_getD, tagBlock_size]
    by_cases h1 : p < 256
    · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_left h1]
    · by_cases h2 : p < 576
      · rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_right h1, ite_eq_left h2]
      · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2]
  obtain ⟨hg5, hmo⟩ := spec_shakeBlock (msg := tagBlock Spec.Membership.msgTag ++ y ++ root) 40 (by norm_num) true w4
    hMs (by norm_num)
    (fun p hp => by
      rw [hsplit]
      split
      · exact tagBlock_valid _ _ _ (by assumption)
      · split
        · rw [hyD]; exact (hxh _ (by omega)).2.1.of_rowsExt e4
        · exact (val4 (p - 576) (by omega)).1)
    (fun _ => ⟨by norm_num, fun p h1 h2 => by
      rw [hsplit, ite_eq_right (by omega), ite_eq_left (by omega), hyD]
      exact (hxh _ (by omega)).1 trivial⟩)
  obtain ⟨⟨msg, b5⟩, hr5⟩ : ∃ r, runB (shakeBlock (tagBlock Spec.Membership.msgTag ++ y ++ root) 40) b4 = r :=
    ⟨_, rfl⟩
  rw [hr5] at hg5 hmo
  simp only at hg5 hmo
  have heq : runB membershipBuild b0 = (msg, b5) := by
    unfold membershipBuild
    rewrite [runB_bind_of hfb, runB_bind_of hr2, hleafdef, hydef,
      runB_bind_of (m := (List.range depth).foldlM (fun node _ => level node) leaf) (b := b2) hr4]
    exact hr5
  have hin2 : b2.inputs = ((List.range 256).map (publicRows + ·)).toArray := by
    rw [hg2.ext.inputs_eq, h1inp, hi0]; simp
  have hin2s : b2.inputs.size = 256 := by rw [hin2]; simp
  refine ⟨msg, b5, heq, hg5.wf, ?_, ?_, fun k hk => (hmo k hk).2.1, fun s hs v hv hin k hk => ?_⟩
  · have := hg2.le; have := hg5.le
    unfold buildRows; omega
  · rw [hg5.ext.inputs_eq, hL, Array.size_append, hLs, hin2s]
  -- the semantics
  rw [hg5.ext.inputs_eq] at hin
  have hv4 : Sat v b4 := hv.of_rowsExt hg5.ext.toRowsExt
  have hx : ∀ k < 256, read v (x.getD k .zero) = bitOf s.x k := by
    intro k hk
    rw [hxv k hk, read_row, ← hin.1 k hk, hL, array_append_getD, ite_eq_left (by omega), hin2,
      getD_map_range_toArray _ _ _ _ hk]
  have hsat2 : Sat v b2 := hv4.of_rowsExt e4
  have hleafr : ∀ v, Sat v b2 → (∀ k < 256, read v (x.getD k .zero) = bitOf s.x k) →
      ∀ k < 320, read v (leaf.getD k .zero) = bitOf (Spec.Membership.leafOf s.x) k := fun v hv hq k hk => by
    rw [hleafD k hk, xh_read hs.1 xh b2 hxh v hv hq k (by omega), Spec.Membership.leafOf,
      bitOf_take _ _ _ (by omega)]
  have hyr : ∀ k < 320, read v (y.getD k .zero) = bitOf s.y k := fun k hk => by
    rw [hyD, xh_read hs.1 xh b2 hxh v hsat2 hx _ (by omega), PcsCircuit.Secret.y, Spec.Membership.yOf, bitOf_drop,
      show 8 * 40 + k = 320 + k by omega]
  have hlev := (spec_levels s hs.2 (fun v => ∀ k < 256, read v (x.getD k .zero) = bitOf s.x k) depth
    (Nat.le_refl _) leaf (Spec.Membership.leafOf s.x) b2 hg2.wf (leaf_length _) hleafv hleafr).2.2.2.2.2
  rw [hr4] at hlev
  have hroot : ∀ k < 320, read v (root.getD k .zero) = bitOf s.root k :=
    fun k hk => hlev v hv4 hx (by rw [hin2s]; exact hin.2) k hk
  have hyl : s.y.length = 40 := y_length _
  have hrl : s.root.length = 40 := path_length _ _ (leaf_length _) _
  rw [(hmo k hk).2.2 v hv, Secret.msg, Spec.Membership.msgOf]
  have h112 : 32 + (s.y ++ s.root).length = 112 := by rw [List.length_append, hyl, hrl]
  rw [← h112]
  refine h40_bits _ _ (by rw [List.length_append, hyl, hrl]; omega) _ (fun p hp => ?_) k hk
  rw [hsplit]
  by_cases h1 : p < 256
  · rw [ite_eq_left h1, ite_eq_left h1]
    exact tagBlock_read _ _ _ h1
  · rw [ite_eq_right h1, ite_eq_right h1, Base.Keccak.bitOf_append, hyl]
    by_cases h2 : p < 576
    · rw [ite_eq_left h2, ite_eq_left (show p - 256 < 8 * 40 by omega)]
      exact hyr (p - 256) (by omega)
    · rw [ite_eq_right h2, ite_eq_right (show ¬ p - 256 < 8 * 40 by omega),
        show p - 256 - 8 * 40 = p - 576 by omega]
      exact hroot _ (by omega)

/-- **The membershipT rows** (`membershipT` before `finishT`): well-formed, at most `4,010,312` rows,
`256 + 321 · 32` inputs, and, for every valuation satisfying them whose input bits are a well-formed
secret's, the message's wires hold the bits of `msg = h40("membership-msg", y ‖ root)`. -/
theorem spec_membershipBuild :
    ∃ msg bf, runB membershipBuild Builder.new = (msg, bf) ∧
    WF bf ∧ bf.rows.size ≤ buildRows ∧ bf.inputs.size = 256 + 321 * depth ∧
    (∀ k < 320, Valid bf (msg.getD k .zero)) ∧
    ∀ s : Secret, s.WellFormedK → ∀ v, Sat v bf → SecretInputs s v bf.inputs →
      ∀ k < 320, read v (msg.getD k .zero) = bitOf s.msg k :=
  spec_membershipBuild_from Builder.new wf_new new_size rfl

end Membership.F0.ChiCircuit

end
