module

public import VerifierCircuit.Proof.MerklePruned
import LeanPcs.Protocol.Rpm.Lanes

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.Verifier.Compile LeanPcs.Protocol.Compile
open LeanPcs.Protocol.Rpm (lanesBytes_ofFn_leLane)
open LeanPCS.Spec.Prover (sibling)

private theorem wordBytes_littleEndianLane {word : Bytes} (h : word.length = 8) :
    wordBytes (littleEndianLane word 0) = word :=
  (List.append_nil _).symm.trans (lanesBytes_ofFn_leLane word 1 h)

private theorem takeWords_bytes : ∀ (n : ℕ) {X Y : Bytes} {ws : List K},
    takeWords n X = some (ws, Y) → X = ws.flatMap K.toBytes ++ Y
  | 0, X, Y, ws, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | n + 1, X, Y, ws, h => by
    simp only [takeWords, bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨⟨w, X0⟩, hw, ⟨ws', X1⟩, hws, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    unfold takeWord at hw
    obtain ⟨⟨word, X2⟩, hb, h⟩ := Option.map_eq_some_iff.mp hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨hl, rfl⟩ := takeBytes_eq_some hb
    dsimp only at hws ⊢
    rw [takeWords_bytes n hws, List.flatMap_cons, List.append_assoc, K.toBytes,
      wordBytes_littleEndianLane hl]

private theorem takeRowBack_bytes {n : ℕ} {X Y : Bytes} {ws : List K}
    (h : takeRowBack n X = some (ws, Y)) : X = Y ++ ws.flatMap K.toBytes := by
  obtain ⟨-, pre, -, rfl, hw⟩ := takeRowBack_eq_some h
  rw [takeWords_bytes n hw, List.append_nil]

private theorem takeDigestBack_bytes {X Y : Bytes} {d : Digest256}
    (h : takeDigestBack X = some (d, Y)) : X = Y ++ digestBytes d := by
  unfold takeDigestBack at h
  obtain ⟨⟨pre, X0⟩, hb, h⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  obtain ⟨hl, rfl⟩ := takeBytesBack_eq_some hb
  exact congrArg (X0 ++ ·) (lanesBytes_ofFn_leLane pre 4 hl).symm

private theorem readLeaves_labelled (width row : ℕ) : ∀ (qs : List ℕ) (acc : List (ℕ × List K))
    (X : Bytes) {leaves : List (ℕ × List K)} {Y : Bytes},
    readLeaves width row qs acc X = some (leaves, Y) →
    ∃ new : List (ℕ × List K), leaves = acc ++ new ∧ new.map (·.1) = qs ∧
      (∀ x ∈ new, ∃ words : List K, words.length = row ∧
        x.2 = List.replicate (width - row) 0 ++ words) ∧
      X = Y ++ (new.map fun x ↦ (x.2.drop (x.2.length - row)).flatMap K.toBytes).reverse.flatten
  | [], acc, X, leaves, Y, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨[], (List.append_nil _).symm, rfl, fun _ hx ↦ absurd hx List.not_mem_nil,
      (List.append_nil _).symm⟩
  | q :: qs, acc, X, leaves, Y, h => by
    unfold readLeaves at h
    rw [List.foldlM_cons] at h
    rcases hw : takeRowBack row X with _ | ⟨ws, X0⟩
    · simp [hw] at h
    simp only [hw, Option.map_some, bind, Option.bind_some] at h
    obtain ⟨new, rfl, hidx, hform, rfl⟩ := readLeaves_labelled width row qs _ _ h
    have hlen := (takeRowBack_eq_some hw).1
    have hd : (List.replicate (width - row) 0 ++ ws).drop
        ((List.replicate (width - row) 0 ++ ws).length - row) = ws := by
      rw [List.length_append, List.length_replicate, hlen, Nat.add_sub_cancel,
        List.drop_left' (List.length_replicate ..)]
    refine ⟨(q, List.replicate (width - row) 0 ++ ws) :: new, by rw [List.append_assoc]; rfl,
      by rw [List.map_cons, hidx], fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨ws, hlen, rfl⟩
      · exact hform x hx
    · rw [takeRowBack_bytes hw, List.map_cons, List.reverse_cons, List.flatten_append,
        List.flatten_singleton, hd, List.append_assoc]

private theorem sibling_div_two (i : ℕ) : sibling i / 2 = i / 2 := by
  unfold sibling; split <;> omega

private theorem sibling_sibling (i : ℕ) : sibling (sibling i) = i := by
  unfold sibling; split <;> split <;> omega

private theorem siblingIn_cons {p : ℕ × Digest256 × Digest256}
    (pairs : List (ℕ × Digest256 × Digest256)) {i : ℕ} (h : p.1 ≠ i / 2) :
    siblingIn (p :: pairs) i = siblingIn pairs i := by
  unfold siblingIn
  rw [List.find?_cons_of_neg (by simpa using h)]

private theorem siblingIn_beside (i : ℕ) (d s : Digest256)
    (pairs : List (ℕ × Digest256 × Digest256)) : siblingIn (beside i d s :: pairs) i = s := by
  unfold siblingIn beside
  by_cases hi : i % 2 = 0 <;> simp only [hi, ↓reduceIte, List.find?_cons_of_pos, decide_true]

private theorem siblingIn_sibling {nodes : List (ℕ × Digest256)}
    {pairs : List (ℕ × Digest256 × Digest256)} (hp : Paired nodes pairs) {i p : ℕ}
    {l r : Digest256} (hm : (p, l, r) ∈ pairs) (hi : i / 2 = p) :
    siblingIn pairs (sibling i) = if i % 2 = 0 then l else r := by
  subst hi
  unfold siblingIn
  rw [sibling_div_two, show pairs.find? (·.1 = i / 2) = some (i / 2, l, r) from
    find?_of_pairwise hp.ascending hm]
  dsimp only
  by_cases hi : i % 2 = 0
  · simp only [sibling_even hi, show ¬ (i + 1) % 2 = 0 by omega, hi, ↓reduceIte]
  · simp only [sibling_odd hi, show (i - 1) % 2 = 0 by omega, hi, ↓reduceIte]

private theorem parentsOf_paired {nodes : List (ℕ × Digest256)}
    {pairs : List (ℕ × Digest256 × Digest256)} (hasc : (nodes.map (·.1)).Pairwise (· < ·))
    (hp : Paired nodes pairs) : pairs.map (·.1) = parentsOf (nodes.map (·.1)) :=
  hp.ascending.eq_of_mem_iff (parentsOf_pairwise hasc) fun p ↦ by
    rw [mem_parentsOf]
    constructor
    · intro hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      obtain ⟨n, hn, hn2⟩ := hp.over x hx
      exact ⟨n.1, List.mem_map_of_mem hn, hn2⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hq
      obtain ⟨l, r, hm, -⟩ := hp.holds n.1 n.2 hn
      exact List.mem_map_of_mem (f := (·.1)) hm

private theorem levelSiblings_pair (lookup : ℕ → Digest256) {i : ℕ} {tl : List ℕ}
    (hi : i % 2 = 0) (htl : ∀ k ∈ tl, i + 1 < k) :
    levelSiblings lookup (i :: (i + 1) :: tl) = levelSiblings lookup tl := by
  unfold levelSiblings
  congr 1
  rw [List.filter_cons_of_neg (by simp [sibling_even hi]),
    List.filter_cons_of_neg (by simp [sibling_odd (show ¬ (i + 1) % 2 = 0 by omega)])]
  refine List.filter_congr fun k hk ↦ ?_
  have hk1 := htl k hk
  have h1 : sibling k ≠ i := by unfold sibling; split <;> omega
  have h2 : sibling k ≠ i + 1 := by unfold sibling; split <;> omega
  simp [h1, h2]

private theorem levelSiblings_beside (lookup : ℕ → Digest256) {i j : ℕ} {tl : List ℕ}
    (hij : i < j) (hitl : ∀ k ∈ tl, i < k) (hjtl : ∀ k ∈ tl, j < k)
    (hc : ¬(i % 2 = 0 ∧ j = i + 1)) :
    levelSiblings lookup (i :: j :: tl) =
      digestBytes (lookup (sibling i)) :: levelSiblings lookup (j :: tl) := by
  have hsi : sibling i ∉ i :: j :: tl := by
    intro hm
    rcases List.mem_cons.mp hm with h | hm
    · exact sibling_ne i h
    · have hk : j ≤ sibling i := by
        rcases List.mem_cons.mp hm with h | hm
        · exact h.ge
        · exact (hjtl _ hm).le
      have hne : sibling i ≠ j := by
        intro h
        unfold sibling at h
        split at h
        · next hi => exact hc ⟨hi, h.symm⟩
        · omega
      unfold sibling at hk hne
      split at hk <;> omega
  unfold levelSiblings
  rw [List.filter_cons_of_pos (by simpa using hsi), List.map_cons]
  congr 2
  refine List.filter_congr fun k hk ↦ ?_
  have hne : sibling k ≠ i := by
    intro h
    apply hsi
    have : sibling i = k := by
      have hki : i < k := by
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hij
        · exact hitl k hk
      unfold sibling at h ⊢
      split at h <;> split <;> omega
    rw [this]
    exact List.mem_cons_of_mem _ hk
  simp [hne]

private theorem pairUp_bytes (lookup : ℕ → Digest256) : ∀ (nodes : List (ℕ × Digest256))
    (X : Bytes) {pairs : List (ℕ × Digest256 × Digest256)} {Y : Bytes},
    (nodes.map (·.1)).Pairwise (· < ·) → pairUp nodes X = some (pairs, Y) →
    (∀ i ∈ nodes.map (·.1), lookup (sibling i) = siblingIn pairs i) →
    X = Y ++ (levelSiblings lookup (nodes.map (·.1))).reverse.flatten
  | [], X, pairs, Y, _, h, _ => by
    rw [pairUp] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact (List.append_nil _).symm
  | [(i, d)], X, pairs, Y, _, h, hl => by
    rw [pairUp] at h
    obtain ⟨⟨s, X0⟩, hs, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have h1 : levelSiblings lookup [i] = [digestBytes (lookup (sibling i))] := by
      simp [levelSiblings, sibling_ne]
    rw [List.map_singleton, h1, hl i (List.mem_map_of_mem (List.mem_singleton_self (i, d))),
      siblingIn_beside, List.reverse_singleton, List.flatten_singleton]
    exact takeDigestBack_bytes hs
  | (i, d) :: (j, e) :: tl, X, pairs, Y, hasc, h, hl => by
    have hasc' := hasc
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hasc'
    obtain ⟨⟨hij, hitl⟩, hjtl, htl⟩ := hasc'
    rw [pairUp] at h
    split at h
    · next hc =>
      obtain ⟨hi, rfl⟩ := hc
      obtain ⟨⟨ps, X0⟩, hps, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [List.map_cons, List.map_cons, levelSiblings_pair lookup hi hjtl]
      refine pairUp_bytes lookup tl X htl hps fun k hk ↦ ?_
      have := hjtl k hk
      rw [hl k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk)), siblingIn_cons _ (by
        dsimp only; omega)]
    · next hc =>
      simp only [bind, Option.bind_eq_some_iff, pure] at h
      obtain ⟨⟨s, X0⟩, hs, ⟨ps, X1⟩, hps, h⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [List.map_cons, List.map_cons, levelSiblings_beside lookup hij hitl hjtl hc,
        hl i List.mem_cons_self, siblingIn_beside, List.reverse_cons, List.flatten_append,
        List.flatten_singleton, ← List.append_assoc, takeDigestBack_bytes hs]
      refine congrArg (· ++ digestBytes s) (pairUp_bytes lookup ((j, e) :: tl) X0
        (List.pairwise_cons.mp hasc).2 hps fun k hk ↦ ?_)
      have hk' : i < k ∧ j ≤ k := by
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨hij, le_rfl⟩
        · exact ⟨hitl k hk, (hjtl k hk).le⟩
      rw [hl k (List.mem_cons_of_mem _ hk), siblingIn_cons _ (by
        rw [beside_eq, Merkle.beside_fst]
        intro h
        by_cases hi : i % 2 = 0
        · exact hc ⟨hi, by omega⟩
        · omega)]
termination_by nodes => nodes.length

/-- The labelling that the levels of a climb give. Below the top, the node at `i` is the left or
the right digest of its pair. At the top, each node is `t`. -/
private def labelOf (t : Digest256) :
    List (List (ℕ × Digest256 × Digest256)) → ℕ → ℕ → Digest256
  | [], _, _ => t
  | pairs :: _, 0, i => siblingIn pairs (sibling i)
  | _ :: levels, k + 1, i => labelOf t levels k i

private theorem labelOf_length (t : Digest256) :
    ∀ (levels : List (List (ℕ × Digest256 × Digest256))) (i : ℕ),
      labelOf t levels levels.length i = t
  | [], _ => rfl
  | _ :: levels, i => labelOf_length t levels i

private theorem prunedSiblings_succ (node : ℕ → ℕ → Digest256) :
    ∀ (l h : ℕ) (is : List ℕ),
      prunedSiblings node (l + 1) h is = prunedSiblings (fun k ↦ node (k + 1)) l h is
  | _, 0, _ => rfl
  | l, h + 1, is => by
    rw [prunedSiblings, prunedSiblings, prunedSiblings_succ node (l + 1) h]

private theorem pathAt_succ (node : ℕ → ℕ → Digest256) (h q : ℕ) :
    pathAt node (h + 1) q = node 0 (sibling q) :: pathAt (fun k ↦ node (k + 1)) h (q / 2) := by
  rw [pathAt, pathAt, List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero, Nat.div_one]
  refine congrArg _ (List.map_congr_left fun k _ ↦ ?_)
  simp only [Function.comp_apply, pow_succ', Nat.div_div_eq_div_mul]

private theorem climbLevels_labelled (t : Digest256) : ∀ (height : ℕ)
    (nodes : List (ℕ × Digest256)) (X : Bytes) {levels : List (List (ℕ × Digest256 × Digest256))}
    {top : List (ℕ × Digest256)} {Y : Bytes},
    (nodes.map (·.1)).Pairwise (· < ·) →
    climbLevels (m := Id) keccakF1600 height nodes X = some (levels, top, Y) →
    (∀ x ∈ top, x.2 = t) →
    levels.length = height ∧ (∀ x ∈ nodes, labelOf t levels 0 x.1 = x.2) ∧
    (∀ k < height, ∀ q ∈ nodes.map (·.1), labelOf t levels (k + 1) (q / 2 ^ (k + 1)) =
      keccak256 (digestBytes (labelOf t levels k (2 * (q / 2 ^ (k + 1)))) ++
        digestBytes (labelOf t levels k (2 * (q / 2 ^ (k + 1)) + 1)))) ∧
    (∀ q ∈ nodes.map (·.1), siblingsOf levels q = pathAt (labelOf t levels) height q) ∧
    X = Y ++ (prunedSiblings (labelOf t levels) 0 height (nodes.map (·.1))).reverse.flatten
  | 0, nodes, X, levels, top, Y, _, h, htop => by
    rw [climbLevels] at h
    cases h
    exact ⟨rfl, fun x hx ↦ (htop x hx).symm, fun k hk ↦ absurd hk (Nat.not_lt_zero k),
      fun _ _ ↦ rfl, (List.append_nil _).symm⟩
  | height + 1, nodes, X, levels, top, Y, hasc, h, htop => by
    rw [climbLevels_succ_id] at h
    split at h
    · cases h
    next pairs X0 hpu =>
    split at h
    · cases h
    next levels' top' Y' hcl =>
    cases h
    generalize hu : pairs.map (fun p ↦ (p.1, keccak256 (digestBytes p.2.1 ++ digestBytes p.2.2)))
      = up at hcl
    have hp := pairUp_paired nodes X hasc hpu
    have hup : up.map (·.1) = parentsOf (nodes.map (·.1)) := by
      rw [← hu, List.map_map]
      exact parentsOf_paired hasc hp
    have hpar {q : ℕ} (hq : q ∈ nodes.map (·.1)) : q / 2 ∈ up.map (·.1) :=
      hup ▸ mem_parentsOf.mpr ⟨q, hq, rfl⟩
    obtain ⟨hlen, hlab, hhash, hpath, hbytes⟩ :=
      climbLevels_labelled t height up X0 (hup ▸ parentsOf_pairwise hasc) hcl htop
    refine ⟨congrArg (· + 1) hlen, fun x hx ↦ ?_, fun k hk q hq ↦ ?_, fun q hq ↦ ?_, ?_⟩
    · obtain ⟨l, r, hm, hd⟩ := hp.holds x.1 x.2 hx
      exact (siblingIn_sibling hp hm rfl).trans hd
    · cases k with
      | zero =>
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
        obtain ⟨l, r, hm, -⟩ := hp.holds x.1 x.2 hx
        rw [← hu] at hlab
        simp only [labelOf, Nat.zero_add, pow_one]
        rw [siblingIn_sibling hp hm (by omega), siblingIn_sibling hp hm (by omega),
          ite_eq_left (by omega), ite_eq_right (by omega)]
        exact hlab _ (List.mem_map_of_mem hm)
      | succ k =>
        have := hhash k (by omega) (q / 2) (hpar hq)
        rw [Nat.div_div_eq_div_mul, ← pow_succ'] at this
        exact this
    · rw [siblingsOf_cons, hpath (q / 2) (hpar hq), pathAt_succ]
      exact congrArg (· :: _) (congrArg (siblingIn pairs) (sibling_sibling q)).symm
    · have hX := pairUp_bytes (labelOf t (pairs :: levels') 0) nodes X hasc hpu fun i _ ↦
        congrArg (siblingIn pairs) (sibling_sibling i)
      rw [prunedSiblings, prunedSiblings_succ, List.reverse_append, List.flatten_append,
        ← List.append_assoc, hX, hbytes, hup]
      rfl

/-- The stock reader accepts only the pruned opening of a labelled tree. Its leaves, the nodes on
the paths and the bytes that it reads come from one labelling. -/
theorem openWith_labelled {root : Digest256} {height width row : ℕ} {ps : List ℕ}
    {bytes rest : Bytes} {openings : List Opening}
    (h : Id.run (openWith (m := Id) keccakF1600 root height width row ps bytes) =
      some (openings, rest)) :
    ∃ (node : ℕ → ℕ → Digest256) (leafAt : ℕ → List K),
      (∀ q ∈ ps, ∃ words : List K, words.length = row ∧
        leafAt q = List.replicate (width - row) 0 ++ words) ∧
      (∀ q ∈ ps, node 0 q = keccak256 ((leafAt q).flatMap K.toBytes)) ∧
      (∀ k < height, ∀ q ∈ ps, node (k + 1) (q / 2 ^ (k + 1)) =
        keccak256 (digestBytes (node k (2 * (q / 2 ^ (k + 1)))) ++
          digestBytes (node k (2 * (q / 2 ^ (k + 1)) + 1)))) ∧
      (∀ q ∈ ps, node height (q / 2 ^ height) = root) ∧
      openings = ps.map (fun q => ⟨q, leafAt q, pathAt node height q⟩) ∧
      bytes = rest ++ prunedBytes node leafAt height row ps := by
  have hasc := distinctPositions_pairwise ps
  have hmem {q : ℕ} : q ∈ distinctPositions ps ↔ q ∈ ps := mem_distinctPositions
  rw [Id.run, openWith_id_eq] at h
  split at h
  · cases h
  next leaves X hl =>
  split at h
  · cases h
  next levels top Y hc =>
  split at h
  swap
  · cases h
  next htop =>
  cases h
  obtain ⟨leaves, rfl, hidx, hform, hX⟩ := readLeaves_labelled width row _ _ _ hl
  have hfind {x : ℕ × List K} (hx : x ∈ leaves) :
      ((leaves.find? (·.1 = x.1)).map (·.2)).getD [] = x.2 := by
    rw [find?_of_pairwise (hidx ▸ hasc) hx]
    rfl
  have hin {q : ℕ} (hq : q ∈ ps) : ∃ x ∈ leaves, x.1 = q :=
    List.mem_map.mp (hidx ▸ hmem.mpr hq)
  have hnodes : (leaves.map fun p ↦ (p.1, keccak256 (p.2.flatMap K.toBytes))).map (·.1) =
      distinctPositions ps := by
    rw [List.map_map]
    exact hidx
  obtain ⟨hlen, hlab, hhash, hpath, hbytes⟩ := climbLevels_labelled root height _ X
    (hnodes ▸ hasc) hc fun x hx ↦ of_decide_eq_true (List.all_eq_true.mp htop x hx)
  refine ⟨labelOf root levels, fun q ↦ ((leaves.find? (·.1 = q)).map (·.2)).getD [],
    fun q hq ↦ ?_, fun q hq ↦ ?_, fun k hk q hq ↦ hhash k hk q (hnodes ▸ hmem.mpr hq),
    fun q _ ↦ hlen ▸ labelOf_length root levels _, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hin hq
    dsimp only
    rw [hfind hx]
    exact hform x hx
  · obtain ⟨x, hx, rfl⟩ := hin hq
    dsimp only
    rw [hfind hx]
    exact hlab _ (List.mem_map_of_mem hx)
  · exact List.map_congr_left fun q hq ↦ by rw [hpath q (hnodes ▸ hmem.mpr hq)]
  · have hrows : leafRows (fun q ↦ ((leaves.find? (·.1 = q)).map (·.2)).getD []) row
        (distinctPositions ps) =
        leaves.map fun x ↦ (x.2.drop (x.2.length - row)).flatMap K.toBytes := by
      rw [leafRows, ← hidx, List.map_map]
      exact List.map_congr_left fun x hx ↦ by rw [Function.comp_apply, hfind hx]
    rw [hX, hbytes, hnodes, prunedBytes, prunedTokens, hrows, List.reverse_append,
      List.flatten_append, List.append_assoc]

/-- Positions with the same members give the same pruned bytes. -/
theorem prunedBytes_members (node : ℕ → ℕ → Digest256) (leafAt : ℕ → List K) (height row : ℕ)
    {ps qs : List ℕ} (h : ∀ q, q ∈ ps ↔ q ∈ qs) :
    prunedBytes node leafAt height row ps = prunedBytes node leafAt height row qs := by
  rw [prunedBytes, prunedTokens, prunedBytes, prunedTokens,
    (distinctPositions_pairwise ps).eq_of_mem_iff (distinctPositions_pairwise qs) fun q ↦ by
      rw [mem_distinctPositions, mem_distinctPositions, h]]

end VerifierCircuit.Proof
