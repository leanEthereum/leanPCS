module

public import Spec.VerifierCircuit.Merkle
public import LeanVM.Protocol.OpenPruned
public import VerifierCircuit.Proof.MerklePruned

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile LeanPcs.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

theorem eraseDups_sublist : ∀ l : List ℕ, l.eraseDups.Sublist l
  | [] => .slnil
  | a :: l => by
    rw [List.eraseDups_cons]
    exact ((eraseDups_sublist _).trans List.filter_sublist).cons_cons a
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The bytes of the siblings that a climb of `height` levels from the nodes at `is` reads. -/
def siblingBytes : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | height + 1, is =>
    32 * (2 * (parentsOf is).length - is.length) + siblingBytes height (parentsOf is)

theorem foldl_siblingBytes : ∀ (xs : List ℕ) (is : List ℕ) (len : ℕ),
    (xs.foldl (fun b _ => ((b.1.map (· / 2)).eraseDups,
      b.2 + 32 * (2 * (b.1.map (· / 2)).eraseDups.length - b.1.length))) (is, len)).2 =
      len + siblingBytes xs.length is
  | [], _, _ => rfl
  | _ :: xs, is, len => by
    rw [List.foldl_cons, foldl_siblingBytes xs, List.length_cons, siblingBytes, parentsOf,
      Nat.add_assoc]

private theorem takeRowBack_reads {n : ℕ} {bytes rest : Bytes} {ws : List K}
    (h : takeRowBack n bytes = some (ws, rest)) : ∃ pre, bytes = rest ++ pre ∧
      pre.length = 8 * n ∧ ∀ r, takeRowBack n (r ++ pre) = some (ws, r) := by
  obtain ⟨-, pre, hl, rfl, hw⟩ := takeRowBack_eq_some h
  exact ⟨pre, rfl, hl, fun r => by
    simp only [takeRowBack, takeBytesBack_append r hl, bind, Option.bind_some, hw, pure]⟩

private theorem takeDigestBack_reads {bytes rest : Bytes} {d : Digest256}
    (h : takeDigestBack bytes = some (d, rest)) : ∃ pre, bytes = rest ++ pre ∧
      pre.length = 32 ∧ ∀ r, takeDigestBack (r ++ pre) = some (d, r) := by
  unfold takeDigestBack at h ⊢
  rcases hb : takeBytesBack 32 bytes with _ | ⟨pre, b⟩
  · simp [hb] at h
  · simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hl, rfl⟩ := takeBytesBack_eq_some hb
    exact ⟨pre, rfl, hl, fun r => by rw [takeBytesBack_append r hl]; rfl⟩

theorem readLeaves_reads (width : ℕ) : ∀ (qs : List ℕ) (acc : List (ℕ × List K))
    (bytes : Bytes) {leaves : List (ℕ × List K)} {rest : Bytes},
    readLeaves width qs acc bytes = some (leaves, rest) →
    leaves.map (·.1) = acc.map (·.1) ++ qs ∧ ∃ pre, bytes = rest ++ pre ∧
      pre.length = 8 * width * qs.length ∧
      ∀ r, readLeaves width qs acc (r ++ pre) = some (leaves, r)
  | [], acc, bytes, leaves, rest, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨by simp, [], by simp, rfl, fun r => by rw [List.append_nil]; rfl⟩
  | q :: qs, acc, bytes, leaves, rest, h => by
    unfold readLeaves at h
    rw [List.foldlM_cons] at h
    rcases hw : takeRowBack width bytes with _ | ⟨ws, b0⟩
    · simp [hw] at h
    simp only [hw, Option.map_some, bind, Option.bind_some] at h
    obtain ⟨p0, rfl, hl0, hr0⟩ := takeRowBack_reads hw
    obtain ⟨hidx, p1, rfl, hl1, hr1⟩ := readLeaves_reads width qs _ _ h
    refine ⟨by simp [hidx], p1 ++ p0, by simp, by simp [hl0, hl1, Nat.mul_succ], fun r => ?_⟩
    unfold readLeaves
    rw [List.foldlM_cons, ← List.append_assoc]
    simp only [hr0, Option.map_some, bind, Option.bind_some]
    exact hr1 r

private theorem parentsOf_pair {i : ℕ} (tl : List ℕ) (hi : i % 2 = 0) :
    parentsOf (i :: (i + 1) :: tl) = parentsOf (i :: tl) := by
  unfold parentsOf
  rw [List.map_cons, List.map_cons, List.map_cons, show (i + 1) / 2 = i / 2 by omega,
    List.eraseDups_cons, List.eraseDups_cons, List.filter_cons_of_neg (by simp)]

/-- A level reads one digest for each node whose sibling is not a node, and its pairs are at the
parents of the nodes. -/
theorem pairUp_reads : ∀ (nodes : List (ℕ × Digest256)) (bytes : Bytes)
    {pairs : List (ℕ × Digest256 × Digest256)} {rest : Bytes},
    (nodes.map (·.1)).Pairwise (· < ·) → pairUp nodes bytes = some (pairs, rest) →
    pairs.map (·.1) = parentsOf (nodes.map (·.1)) ∧ ∃ pre, bytes = rest ++ pre ∧
      pre.length + 32 * nodes.length = 64 * pairs.length ∧
      ∀ r, pairUp nodes (r ++ pre) = some (pairs, r)
  | [], bytes, pairs, rest, _, h => by
    rw [pairUp] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, [], by simp, rfl, fun r => by rw [List.append_nil, pairUp]⟩
  | [(i, node)], bytes, pairs, rest, _, h => by
    rw [pairUp] at h
    obtain ⟨⟨s, b0⟩, hs, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨pre, rfl, hl, hr⟩ := takeDigestBack_reads hs
    exact ⟨by simp [beside_eq, Merkle.beside_fst, parentsOf, List.eraseDups_cons], pre, rfl,
      by simp [hl], fun r => by rw [pairUp, hr]; rfl⟩
  | (i, node) :: (j, next) :: tl, bytes, pairs, rest, hasc, h => by
    have hasc' := hasc
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hasc'
    obtain ⟨⟨hij, hitl⟩, hjtl, htl⟩ := hasc'
    rw [pairUp] at h
    split at h
    · next hc =>
      obtain ⟨hi, rfl⟩ := hc
      obtain ⟨⟨ps, b0⟩, hps, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain ⟨hidx, pre, rfl, hl, hr⟩ := pairUp_reads tl bytes htl hps
      refine ⟨?_, pre, rfl, by simp only [List.length_cons]; omega,
        fun r => by rw [pairUp, ite_eq_left ⟨hi, rfl⟩, hr]; rfl⟩
      simp only [List.map_cons]
      rw [hidx, parentsOf_pair _ hi, parentsOf_cons_of_lt]
      intro k hk
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hk
      have := hjtl n hn
      omega
    · next hc =>
      simp only [bind, Option.bind_eq_some_iff, pure] at h
      obtain ⟨⟨s, b0⟩, hs, ⟨ps, b1⟩, hps, h⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨p0, rfl, hl0, hr0⟩ := takeDigestBack_reads hs
      obtain ⟨hidx, p1, rfl, hl1, hr1⟩ :=
        pairUp_reads ((j, next) :: tl) _ (List.pairwise_cons.mp hasc).2 hps
      refine ⟨?_, p1 ++ p0, by simp,
        by simp only [List.length_cons, List.length_append] at hl1 ⊢; omega, fun r => ?_⟩
      · simp only [List.map_cons, beside_eq, Merkle.beside_fst] at hidx ⊢
        rw [hidx, parentsOf_cons_of_lt (i := i)]
        intro k hk
        have hjk : j ≤ k := by
          rcases List.mem_cons.mp hk with rfl | hk
          · exact le_rfl
          · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hk
            exact (hjtl n hn).le
        by_cases hi : i % 2 = 0
        · have : j ≠ i + 1 := fun h ↦ hc ⟨hi, h⟩
          omega
        · omega
      · rw [pairUp, ite_eq_right hc, ← List.append_assoc, hr0]
        simp only [bind, Option.bind_some, hr1, pure]
termination_by nodes => nodes.length

theorem climbLevels_reads : ∀ (height : ℕ) (nodes : List (ℕ × Digest256)) (bytes : Bytes)
    {levels : List (List (ℕ × Digest256 × Digest256))} {top : List (ℕ × Digest256)}
    {rest : Bytes}, (nodes.map (·.1)).Pairwise (· < ·) →
    climbLevels (m := Id) keccakF1600 height nodes bytes = some (levels, top, rest) →
    ∃ pre, bytes = rest ++ pre ∧ pre.length = siblingBytes height (nodes.map (·.1)) ∧
      ∀ r, climbLevels (m := Id) keccakF1600 height nodes (r ++ pre) = some (levels, top, r)
  | 0, nodes, bytes, levels, top, rest, _, h => by
    rw [climbLevels] at h
    cases h
    exact ⟨[], by simp, rfl, fun r => by rw [List.append_nil, climbLevels]; rfl⟩
  | height + 1, nodes, bytes, levels, top, rest, hasc, h => by
    rw [climbLevels] at h
    dsimp only [bind] at h
    split at h
    · cases h
    next pairs b0 hpu =>
    split at h
    · cases h
    next levels' top' rest' hcl =>
    cases h
    rw [List.mapM_pure] at hcl
    obtain ⟨hidx, p0, rfl, hl0, hr0⟩ := pairUp_reads nodes bytes hasc hpu
    have hasc' := (pairUp_paired nodes _ hasc hpu).ascending
    obtain ⟨p1, rfl, hl1, hr1⟩ := climbLevels_reads height _ _
      (by
        change (List.map (fun x : ℕ × Digest256 => x.1) (List.map _ pairs)).Pairwise (· < ·)
        rw [List.map_map]
        exact hasc') hcl
    refine ⟨p1 ++ p0, by simp, ?_, fun r => ?_⟩
    · change p1.length =
        siblingBytes height (List.map (fun x : ℕ × Digest256 => x.1) (List.map _ pairs)) at hl1
      simp only [List.map_map, Function.comp_def, hidx] at hl1
      rw [List.length_append, hl1, siblingBytes, ← hidx, List.length_map, List.length_map]
      omega
    · rw [climbLevels, ← List.append_assoc, hr0]
      dsimp only [bind]
      rw [List.mapM_pure, hr1]
      rfl

theorem forIn_rows {width : ℕ}
    {f : ℕ → Bytes × Array (ℕ × List K) → Walk (ForInStep (Bytes × Array (ℕ × List K)))}
    (hf : ∀ q st ws tail, takeRowBack width st.1 = some (ws, tail) →
      f q st = pure (.yield (tail, st.2.push (q, ws)))) :
    ∀ (qs : List ℕ) (rows : Array (ℕ × List K)) (bytes : Bytes) {leaves : List (ℕ × List K)}
      {rest : Bytes}, readLeaves width qs rows.toList bytes = some (leaves, rest) →
    forIn qs (bytes, rows) f = pure (rest, leaves.toArray)
  | [], rows, bytes, leaves, rest, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp
  | q :: qs, rows, bytes, leaves, rest, h => by
    unfold readLeaves at h
    rw [List.foldlM_cons] at h
    rcases hw : takeRowBack width bytes with _ | ⟨ws, b0⟩
    · simp [hw] at h
    simp only [hw, Option.map_some, bind, Option.bind_some] at h
    rw [List.forIn_cons, hf q (bytes, rows) ws b0 hw, pure_bind]
    exact forIn_rows hf qs _ b0 (by rwa [Array.toList_push])

private theorem mapM_eq_pure {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    {f : α → m β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = pure (g a)) →
    l.mapM f = pure (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a List.mem_cons_self, pure_bind,
      mapM_eq_pure fun b hb => h b (List.mem_cons_of_mem a hb), pure_bind, List.map_cons]

theorem run_mapM {α β : Type} {f : α → Walk β} {g : α → β} (t : Transcript)
    (s : Builder) {l : List α} (h : ∀ a ∈ l, f a = pure (g a)) :
    ((l.mapM f).run t).run s = some ((l.map g, t), s) := by
  rw [mapM_eq_pure h]
  rfl

/-- The circuit reader of the Merkle paths returns the openings of the stock reader. It reads the
same bytes from the back of the proof and does not change the builder. -/
theorem readPaths_stock {s : Builder} {t : Transcript} (sorted : List Nat) (height width : Nat)
    (hsorted : sorted.Pairwise (· ≤ ·)) {root : LeanVM.Protocol.Digest256} {rest back : LeanVM.Protocol.Compile.Bytes}
    {openings : List LeanVM.Protocol.Compile.Opening} (hproof : t.cursor.proof = rest ++ back)
    (hopen : Id.run (LeanVM.Protocol.Compile.openWith (m := Id) LeanVM.Semantics.keccakF1600 root height width sorted
      (rest ++ back)) = some (openings, rest)) :
    ((Merkle.readPaths sorted height width).run t).run s =
      some ((openings, { t with cursor := { t.cursor with proof := rest } }), s) := by
  have hD : distinctPositions sorted = sorted.eraseDups :=
    List.mergeSort_of_pairwise ((hsorted.sublist (eraseDups_sublist sorted)).imp decide_eq_true)
  have hasc : sorted.eraseDups.Pairwise (· < ·) := hD ▸ distinctPositions_pairwise sorted
  unfold openWith at hopen
  dsimp only [Id.run, bind] at hopen
  split at hopen
  · cases hopen
  next leaves mid hl =>
  rw [List.mapM_pure] at hopen
  split at hopen
  · cases hopen
  next levels top tail hc =>
  split at hopen
  swap
  · cases hopen
  cases hopen
  obtain ⟨hidx, p1, hmid, hl1, hr1⟩ := readLeaves_reads width _ _ _
    (show readLeaves width sorted.eraseDups [] (rest ++ back) = some (leaves, mid) from hD ▸ hl)
  have hnodes : List.map (fun x : ℕ × Digest256 => x.1)
      (List.map (fun x => (x.1, merkleLeafDigestWith (m := Id) keccakF1600 x.2)) leaves) =
      sorted.eraseDups := by
    simp [List.map_map, Function.comp_def, hidx]
  obtain ⟨p2, rfl, hl2, hr2⟩ := climbLevels_reads height _ _
    (show List.Pairwise (· < ·) (List.map (fun x : ℕ × Digest256 => x.1)
      (List.map (fun x => (x.1, merkleLeafDigestWith (m := Id) keccakF1600 x.2)) leaves)) from
      hnodes ▸ hasc) hc
  change p2.length =
    siblingBytes height (List.map (fun x : ℕ × Digest256 => x.1) (List.map _ leaves)) at hl2
  rw [hnodes] at hl2
  obtain rfl : back = p2 ++ p1 := by simpa using hmid
  unfold Merkle.readPaths
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind]
  rw [foldl_siblingBytes, List.length_range']
  have hread : (Transcript.read .back (8 * width * sorted.eraseDups.length +
      siblingBytes height sorted.eraseDups)).run t =
      pure (p2 ++ p1, { t with cursor := { t.cursor with proof := rest } }) := by
    rw [← hl1, ← hl2, Nat.add_comm, ← List.length_append]
    simp [Transcript.read, Cursor.read, Side.take, hproof, takeBytesBack_append]
  have h2 : (climbLevels (m := Id) keccakF1600 height (leaves.toArray.toList.map fun x =>
      (x.1, (merkleLeafDigestWith (m := Id) keccakF1600 x.2).run)) p2).run =
      some (levels, top, []) := by
    rw [List.toList_toArray]
    exact hr2 []
  rw [StateT.run_bind, hread, pure_bind,
    forIn_rows ?_ sorted.eraseDups #[] (p2 ++ p1) (hr1 p2), pure_bind]
  rotate_left
  · intro q st ws tail h
    rw [h]
  simp only [h2, List.isEmpty_nil, guard_true, pure_bind]
  refine run_mapM _ _ fun q hq => ?_
  obtain ⟨x, hx⟩ : ∃ x, leaves.find? (fun x => decide (x.1 = q)) = some x := by
    refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp
      (show q ∈ leaves.map (·.1) by simpa [hidx, List.mem_eraseDups] using hq)
    exact ⟨y, hy, by simp⟩
  rw [show leaves.find? (fun x => x.1 == q) = some x from hx, hx]
  rfl

end VerifierCircuit.Proof
