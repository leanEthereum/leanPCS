-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- `formal/Implementation/Leaves.lean` for v5z's graph and calldata.
import Evm5.Calldata
import Implementation.Leaves

/-!
# v5z's leaves on calldata

On the calldata of a statement and a v5z proof (`calldata`), with the deployed Keccak-256 and the circuit's
commitment in storage (`Implementation.deployed`), the graph's leaves are the Statement's (`leafOK_calldata`, against
`chainVals`): the statement's eight words, the roots' halves, the out-of-domain answers and the other scalars, the
transcript's states (`values_seed`, the hashes) and challenges (the `low` nodes), byte for byte.
-/

set_option linter.unusedSectionVars false

namespace Evm5

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash PcsQuotient PcsQuotient.Transcript PcsQuotient5
  Implementation Evm5.Program Evm5.Emitted

local notation "W" => word limbsEquiv
local notation "EL" => elem limbsEquiv

/-- A hash node over a digest's state and scalars' words is the next state. -/
theorem values_hash_st {e : Env} (hH : e.H = keccakBytes) {k st : ℕ} {xs : List ℕ}
    (hk : nodes[k]? = some (.hash st xs)) {d : Digest} (hst : (values e).getD st 0 = beNat (digestBytes d))
    {ys : List E} (hxs : xs.map (fun x => (values e).getD x 0) = ys.map (word limbsEquiv)) :
    (values e).getD k 0 = beNat (digestBytes (stOf d ys)) := by
  rw [values_hash e hk, hst, beBytes32_digest, hH]
  have hf : xs.flatMap (fun x => beBytes 32 ((values e).getD x 0)) = ys.flatMap scalarBytes := by
    calc xs.flatMap (fun x => beBytes 32 ((values e).getD x 0))
        = (xs.map (fun x => (values e).getD x 0)).flatMap (beBytes 32) := by simp [List.flatMap_map]
      _ = (ys.map (word limbsEquiv)).flatMap (beBytes 32) := by rw [hxs]
      _ = ys.flatMap scalarBytes := by simp [List.flatMap_map, ← scalarBytes_eq]
  rw [hf]
  rfl

/-- A `low` node of a state is its challenge. -/
theorem values_low_st {e : Env} {k a : ℕ} (hk : nodes[k]? = some (.low a)) {d : Digest}
    (ha : (values e).getD a 0 = beNat (digestBytes d)) :
    (values e).getD k 0 = word limbsEquiv (challengeOf d) := by
  rw [values_low e hk, ha, word_challengeOf]

/-! ## The nodes the leaves are -/

theorem node_facts :
    nodes[0]? = some .seed ∧
    nodes[11]? = some (.root 0) ∧ nodes[12]? = some (.root 1) ∧ nodes[13]? = some (.input 0) ∧
    nodes[14]? = some (.hash 0 [11, 12, 13]) ∧ nodes[15]? = some (.low 14) ∧
    nodes[16]? = some (.root 2) ∧ nodes[17]? = some (.root 3) ∧ nodes[18]? = some (.input 1) ∧
    nodes[19]? = some (.hash 14 [16, 17, 18]) ∧ nodes[20]? = some (.low 19) ∧
    nodes[21]? = some (.input 2) ∧ nodes[22]? = some (.input 3) ∧ nodes[23]? = some (.input 4) ∧
    nodes[24]? = some (.input 5) ∧ nodes[25]? = some (.input 6) ∧ nodes[26]? = some (.input 7) ∧
    nodes[27]? = some (.hash 19 [21, 22, 23, 24, 25, 26]) ∧ nodes[28]? = some (.low 27) ∧
    nodes[29]? = some (.hash 27 []) ∧ nodes[30]? = some (.low 29) ∧
    nodes[31]? = some (.hash 29 []) ∧ nodes[32]? = some (.low 31) := by
  decide +kernel

theorem node_statement : ∀ k < 8, nodes[k + 3]? = some (.statement k) := by decide +kernel

/-! ## On calldata -/

/-- The calldata of a statement, a proof with these roots, and a frame's index (`calldata_some`). -/
def cdOf (stmt : Statement) (p : V5zCore.ReductionProof5) (frame : UInt8) (rw rt : Digest) : List UInt8 :=
  (stmt.y.toList ++ stmt.root.toList) ++
    ([rw, rt].flatMap digestBytes ++ ((scalarsOf p).flatMap elementBytes ++ [frame]))

section Calldata

variable (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) (frame : UInt8) (cd : List UInt8)
  (rw rt : Digest)

local notation "CD" => cdOf stmt p frame rw rt

local notation "E0" => deployed index CD

theorem length_scalars : ((scalarsOf p).flatMap elementBytes).length = 192 := by
  simp [scalarsOf, length_elementBytes, List.ofFn_succ]

theorem length_CD : (CD).length = 321 := by
  simp [cdOf, length_digestBytes, scalarsOf, length_elementBytes, List.ofFn_succ]

theorem wellFormed_CD : WellFormed CD := by
  rw [WellFormed, length_CD]
  rfl

theorem stmt_slice : (CD).take 64 = stmt.y.toList ++ stmt.root.toList := by
  rw [cdOf]
  exact List.take_left' (length_head stmt)

theorem word_slice (k : ℕ) (hk : k < 8) : ((CD).drop (8 * k)).take 8 =
    ((stmt.y.toList ++ stmt.root.toList).drop (8 * k)).take 8 := by
  rw [← stmt_slice stmt p frame rw rt, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

theorem roots_slice (j : ℕ) (hj : j < 2) :
    ((CD).drop (64 + 32 * j)).take 32 = digestBytes ([rw, rt][j]'(by simpa using hj)) := by
  rw [cdOf, drop_append_add (length_head stmt) (32 * j)]
  exact flatMap_chunk digestBytes 32 length_digestBytes _ j (by simpa using hj) _

theorem scalarsOf_length : (scalarsOf p).length = 8 := by
  simp [scalarsOf]

theorem scalars_slice (i : ℕ) (hi : i < 8) :
    ((CD).drop (128 + 24 * i)).take 24 =
      elementBytes ((scalarsOf p)[i]'(by rw [scalarsOf_length]; omega)) := by
  rw [cdOf, show 128 + 24 * i = 64 + (64 + 24 * i) by ring, drop_append_add (length_head stmt),
    drop_append_add (length_roots rw rt)]
  exact flatMap_chunk elementBytes 24 length_elementBytes _ i (by rw [scalarsOf_length]; omega) _

/-! ### Values of the leaves -/

local notation "VS" => values E0

theorem vals_seed : (VS).getD 0 0 = beNat (digestBytes (keccak256 (label5 index stmt))) := by
  rw [values_seed E0 node_facts.1]
  have hn : bytesOf name = protocolName5 := by decide +kernel
  have ho : (beBytes 32 (W index.ood)).drop 8 = elementBytes index.ood := by
    rw [← scalarBytes_eq]
    simp [scalarBytes, elementBytes]
  show beNat (digestBytes (keccak256 (bytesOf name ++ digestBytes index.root ++
    (beBytes 32 (W index.ood)).drop 8 ++ (CD).take 64))) = _
  rw [stmt_slice, hn, ho]
  simp only [label5, List.append_assoc]

theorem vals_stmt (k : ℕ) (hk : k < 8) : (VS).getD (k + 3) 0 = W (ofK (stmt.words.getD k 0)) := by
  have hl := length_CD stmt p frame rw rt
  rw [values_statement E0 (node_statement k hk), word_words stmt k hk, ← word_slice stmt p frame rw rt k hk]
  show cdWord (CD) (8 * k) >>> 192 = _
  rw [cdWord_slice _ _ (by omega), Nat.shiftRight_eq_div_pow]
  have h32 : (((CD).drop (8 * k)).take 32).length = 32 := by simp; omega
  rw [show (2 : ℕ) ^ 192 = 256 ^ ((((CD).drop (8 * k)).take 32).length - 8) by rw [h32]; norm_num,
    beNat_take_div _ _ (by omega), List.take_take, Nat.min_eq_left (by omega)]

theorem vals_input (i : ℕ) (hi : i < 8) (n : ℕ) (hn : nodes[n]? = some (.input i)) :
    (VS).getD n 0 = W ((scalarsOf p)[i]'(by rw [scalarsOf_length]; omega)) := by
  have hl := length_CD stmt p frame rw rt
  rw [values_input E0 hn]
  show cdWord (CD) (128 + 24 * i) >>> 64 = _
  rw [cdWord_shr _ _ (by omega), scalars_slice stmt p frame rw rt i hi, beNat_elementBytes]

theorem vals_root (j : ℕ) (hj : j < 2) (n : ℕ) (hn : nodes[n]? = some (.root (2 * j))) (n' : ℕ)
    (hn' : nodes[n']? = some (.root (2 * j + 1))) :
    (VS).getD n 0 = beNat ((digestBytes ([rw, rt][j]'(by simpa using hj))).take 16) ∧
      (VS).getD n' 0 = beNat ((digestBytes ([rw, rt][j]'(by simpa using hj))).drop 16) := by
  have hl := length_CD stmt p frame rw rt
  have hw : cdWord (CD) (64 + 32 * j) = beNat (digestBytes ([rw, rt][j]'(by simpa using hj))) := by
    rw [cdWord_slice _ _ (by omega), roots_slice stmt p frame rw rt j hj]
  constructor
  · rw [values_root E0 hn]
    show half (cdWord (CD) (64 + 32 * (2 * j / 2))) (2 * j) = _
    rw [show 2 * j / 2 = j by omega, hw, half, if_pos (by omega), beNat_top _ (length_digestBytes _)]
  · rw [values_root E0 hn']
    show half (cdWord (CD) (64 + 32 * ((2 * j + 1) / 2))) (2 * j + 1) = _
    rw [show (2 * j + 1) / 2 = j by omega, hw, half, if_neg (by omega), beNat_bot _ (length_digestBytes _)]

theorem ofFn_vals : List.ofFn p.vals = [p.vals 0, p.vals 1, p.vals 2, p.vals 3] := by
  simp [List.ofFn_succ]

variable {p rw rt} in
/-- **The leaves' values on calldata**, as the Statement's elements: the roots' halves, the other scalars, the
states and the challenges. -/
theorem vals_leaves (hw : rootOfHalves p.witness.root = some rw) (ht : rootOfHalves p.table.root = some rt) :
    let s := states index stmt p
    (VS).getD 11 0 = W p.witness.root.1 ∧ (VS).getD 12 0 = W p.witness.root.2 ∧
    (VS).getD 13 0 = W p.witness.ood ∧
    (VS).getD 16 0 = W p.table.root.1 ∧ (VS).getD 17 0 = W p.table.root.2 ∧ (VS).getD 18 0 = W p.table.ood ∧
    (VS).getD 21 0 = W (p.vals 0) ∧ (VS).getD 22 0 = W (p.vals 1) ∧
    (VS).getD 23 0 = W (p.vals 2) ∧ (VS).getD 24 0 = W (p.vals 3) ∧
    (VS).getD 25 0 = W p.nextU ∧ (VS).getD 26 0 = W p.nextV ∧
    (VS).getD 15 0 = W (challengeOf (s.getD 1 default)) ∧ (VS).getD 20 0 = W (challengeOf (s.getD 2 default)) ∧
    (VS).getD 28 0 = W (challengeOf (s.getD 3 default)) ∧ (VS).getD 30 0 = W (challengeOf (s.getD 4 default)) ∧
    (VS).getD 32 0 = W (challengeOf (s.getD 5 default)) := by
  intro s
  obtain ⟨n0, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29,
    n30, n31, n32⟩ := node_facts
  have r0 := vals_root index stmt p frame rw rt 0 (by norm_num) 11 n11 12 n12
  have r1 := vals_root index stmt p frame rw rt 1 (by norm_num) 16 n16 17 n17
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at r0 r1
  have b0 := rootOfHalves_bytes hw
  have b1 := rootOfHalves_bytes ht
  have i0 := vals_input index stmt p frame rw rt 0 (by norm_num) 13 n13
  have i1 := vals_input index stmt p frame rw rt 1 (by norm_num) 18 n18
  have i2 := vals_input index stmt p frame rw rt 2 (by norm_num) 21 n21
  have i3 := vals_input index stmt p frame rw rt 3 (by norm_num) 22 n22
  have i4 := vals_input index stmt p frame rw rt 4 (by norm_num) 23 n23
  have i5 := vals_input index stmt p frame rw rt 5 (by norm_num) 24 n24
  have i6 := vals_input index stmt p frame rw rt 6 (by norm_num) 25 n25
  have i7 := vals_input index stmt p frame rw rt 7 (by norm_num) 26 n26
  have hv := ofFn_vals p
  simp only [scalarsOf, hv, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]
    at i0 i1 i2 i3 i4 i5 i6 i7
  have hH : (E0).H = keccakBytes := rfl
  have v0 := vals_seed index stmt p frame rw rt
  have v14 := values_hash_st hH n14 v0 (ys := [p.witness.root.1, p.witness.root.2, p.witness.ood])
    (by simp only [List.map_cons, List.map_nil, r0.1, r0.2, i0, b0.1, b0.2])
  have v19 := values_hash_st hH n19 v14 (ys := [p.table.root.1, p.table.root.2, p.table.ood])
    (by simp only [List.map_cons, List.map_nil, r1.1, r1.2, i1, b1.1, b1.2])
  have v27 := values_hash_st hH n27 v19 (ys := List.ofFn p.vals ++ [p.nextU, p.nextV])
    (by
      rw [hv]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, i2, i3, i4, i5, i6, i7])
  have v29 := values_hash_st hH n29 v27 (ys := []) rfl
  have v31 := values_hash_st hH n31 v29 (ys := []) rfl
  refine ⟨r0.1.trans b0.1.symm, r0.2.trans b0.2.symm, i0, r1.1.trans b1.1.symm, r1.2.trans b1.2.symm, i1,
    i2, i3, i4, i5, i6, i7, values_low_st n15 v14, values_low_st n20 v19, values_low_st n28 v27,
    values_low_st n30 v29, values_low_st n32 v31⟩

variable {p rw rt} in
theorem leafOK_calldata (hw : rootOfHalves p.witness.root = some rw) (ht : rootOfHalves p.table.root = some rt) :
    LeafOK E0 (chainVals index stmt p) := by
  obtain ⟨-, -, -, -, -, -, x, c, y, v, nu, nv, cα, cs, c0, c23, cr⟩ := vals_leaves index stmt frame hw ht
  refine ⟨fun k hk => ?_, elem_of_word cα, elem_of_word cs, elem_of_word x, elem_of_word c, elem_of_word y,
    elem_of_word v, elem_of_word nu, elem_of_word nv, elem_of_word c0, elem_of_word c23, elem_of_word cr⟩
  have hs : leaves₀.s.getD k 0 = k + 3 := by
    simp only [leaves₀]
    interval_cases k <;> rfl
  rw [hs]
  exact elem_of_word (vals_stmt index stmt p frame rw rt k hk)

variable {p rw rt} in
theorem oods_calldata (hw : rootOfHalves p.witness.root = some rw) (ht : rootOfHalves p.table.root = some rt) :
    val limbsEquiv E0 13 = p.witness.ood ∧ val limbsEquiv E0 18 = p.table.ood := by
  obtain ⟨-, -, o0, -, -, o1, -⟩ := vals_leaves index stmt frame hw ht
  exact ⟨elem_of_word o0, elem_of_word o1⟩

theorem root_word (j : ℕ) (hj : j < 2) :
    beBytes 32 (wordOf E0 (values E0) (.calldata (64 + 32 * j))) =
      digestBytes ([rw, rt][j]'(by simpa using hj)) := by
  have hl := length_CD stmt p frame rw rt
  show beBytes 32 (cdWord (CD) (64 + 32 * j)) = _
  rw [cdWord_slice _ _ (by omega), roots_slice stmt p frame rw rt j hj, beBytes32_digest]

end Calldata

end Evm5
