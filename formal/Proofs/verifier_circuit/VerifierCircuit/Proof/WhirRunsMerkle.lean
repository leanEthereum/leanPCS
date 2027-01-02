module

public import VerifierCircuit.Proof.MerkleSteps
public import Mathlib.Algebra.CharP.Two
public import VerifierCircuit.Proof.MerkleParse
public import VerifierCircuit.Proof.WalkRecordNonzero
public import VerifierCircuit.Proof.WalkGateWires
import LeanPcs.Protocol.OpenWithHash

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanPcs.Protocol.Compile
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- A recording that succeeds from `s`, keeps the allocation and gives `P`. -/
def Records {α : Type} (s : Builder) (f : Build α) (P : α → Builder → Prop) : Prop :=
  ∃ a b, f.run s = some (a, b) ∧ Allocated b ∧ s.values.size ≤ b.values.size ∧ P a b

theorem Replay.records {α : Type} {s : Builder} {f : Build α} {P : α → Builder → Prop} (h : Replay s f P) :
    Records s f P :=
  let ⟨a, b, re, hb, e, p⟩ := h
  ⟨a, b, re, hb, e.size, p⟩

namespace Records

variable {α β : Type} {s : Builder} {f : Build α} {P Q : α → Builder → Prop}

theorem pure {P : α → Builder → Prop} (hs : Allocated s) {a : α} (h : P a s) : Records s (Pure.pure a) P :=
  ⟨a, s, rfl, hs, le_rfl, h⟩

theorem bind {g : α → Build β} {R : β → Builder → Prop} (hf : Records s f P)
    (hg : ∀ a b, Allocated b → s.values.size ≤ b.values.size → P a b → Records b (g a) R) :
    Records s (f >>= g) R := by
  obtain ⟨a, b, re, hb, sb, hp⟩ := hf
  obtain ⟨c, d, re', hd, bd, hr⟩ := hg a b hb sb hp
  exact ⟨c, d, by simp [StateT.run_bind, re, re'], hd, sb.trans bd, hr⟩

theorem imp (h : Records s f P) (hq : ∀ a b, Allocated b → s.values.size ≤ b.values.size → P a b → Q a b) :
    Records s f Q :=
  let ⟨a, b, re, hb, sb, hp⟩ := h
  ⟨a, b, re, hb, sb, hq a b hb sb hp⟩

theorem checked {B : α → Builder → Prop} {R : (Word → UInt64) → α → Prop} (h : Records s f P)
    (c : Checked s f B R) : Records s f (fun a b => P a b ∧ B a b) :=
  let ⟨a, b, re, hb, sb, hp⟩ := h
  ⟨a, b, re, hb, sb, hp, (c.check re).2.2.1⟩

theorem returns {R : α → Prop} (h : Records s f P) (r : BuildReturns f R) :
    Records s f (fun a b => P a b ∧ R a) :=
  let ⟨a, b, re, hb, sb, hp⟩ := h
  ⟨a, b, re, hb, sb, hp, r.run re⟩

theorem withRun {Q : α → Builder → Prop} (h : Records s f P) (q : ∀ a b, f.run s = some (a, b) → Q a b) :
    Records s f (fun a b => P a b ∧ Q a b) :=
  let ⟨a, b, re, hb, sb, hp⟩ := h
  ⟨a, b, re, hb, sb, hp, q a b re⟩

theorem stage {t : Transcript} (ht : Ready t s) (h : Records s f P) : RecordingStage s t (liftM f) P := by
  obtain ⟨a, b, re, hb, sb, hp⟩ := h
  refine ⟨a, t, b, ?_, hb, sb, ht.grow sb, hp⟩
  change (f >>= fun a => Pure.pure (a, t)).run s = _
  simp [re]

/-- A loop whose body keeps an invariant of the processed prefix. -/
theorem loop (xs : List α) (init : β) (body : α → β → Build (ForInStep β)) (I : List α → β → Builder → Prop)
    (hs : Allocated s) (h0 : I [] init s)
    (step : ∀ pre x rest b q, xs = pre ++ x :: rest → Allocated q → s.values.size ≤ q.values.size → I pre b q →
      Records q (body x b) (fun r q' => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b' q')) :
    Records s (forIn xs init body) (I xs) := by
  suffices h : ∀ ys pre b q, xs = pre ++ ys → Allocated q → s.values.size ≤ q.values.size → I pre b q →
      Records q (forIn ys b body) (I (pre ++ ys)) by simpa using h xs [] init s rfl hs le_rfl h0
  intro ys
  induction ys with
  | nil => intro pre b q _ hq _ hb; simpa using Records.pure hq hb
  | cons x ys ih =>
    intro pre b q hxs hq sq hb
    rw [List.forIn_cons]
    refine (step pre x ys b q hxs hq sq hb).bind fun r c hc qc ⟨b', hr, hb'⟩ => ?_
    subst hr
    simpa using ih (pre ++ [x]) b' c (by simp [hxs]) hc (sq.trans qc) hb'

end Records

theorem RecordingStage.loop {α β : Type} (xs : List α) {s : Builder} {t : Transcript} (init : β)
    (body : α → β → Walk (ForInStep β)) (I : List α → β → Builder → Prop) (hs : Allocated s) (ht : Ready t s)
    (h0 : I [] init s)
    (step : ∀ pre x rest b q u, xs = pre ++ x :: rest → Allocated q → s.values.size ≤ q.values.size → Ready u q →
      I pre b q → RecordingStage q u (body x b) (fun r q' => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b' q')) :
    RecordingStage s t (forIn xs init body) (I xs) := by
  suffices h : ∀ ys pre b q u, xs = pre ++ ys → Allocated q → s.values.size ≤ q.values.size → Ready u q →
      I pre b q → RecordingStage q u (forIn ys b body) (I (pre ++ ys)) by
    simpa using h xs [] init s t rfl hs le_rfl ht h0
  intro ys
  induction ys with
  | nil => intro pre b q u _ hq _ hu hb; simpa using (Stage.pure hq hu hb).recording
  | cons x ys ih =>
    intro pre b q u hxs hq sq hu hb
    rw [List.forIn_cons]
    refine (step pre x ys b q u hxs hq sq hu hb).bind fun r v c hc qc hv ⟨b', hr, hb'⟩ => ?_
    subst hr
    simpa using ih (pre ++ [x]) b' c v (by simp [hxs]) hc (sq.trans qc) hv hb'

theorem assertEq_records {s : Builder} (hs : Allocated s) {a b : Val} (ha : ValBound a s) (hb : ValBound b s)
    (ok : a.offset = b.offset ∨ a.cells.isSome ∨ b.cells.isSome) :
    Records s (a.assertEq b) (fun _ _ => True) := by
  suffices runs : ∃ d, (a.assertEq b).run s = some ((), d) by
    obtain ⟨d, re⟩ := runs
    have post := assertEq_spec hs a b ha hb
    rw [re] at post
    exact ⟨(), d, re, post.allocated, post.size, trivial⟩
  obtain ⟨ac, k⟩ := a
  obtain ⟨bc, l⟩ := b
  cases bc with
  | some y => obtain ⟨d, re, _⟩ := assertEq_cells hs ha (hb y rfl) l; exact ⟨d, re⟩
  | none =>
    cases ac with
    | some x =>
      obtain ⟨d, re, _⟩ := assertEq_cells hs hb (ha x rfl) k
      exact ⟨d, by simpa only [Val.assertEq, add_comm l k] using re⟩
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, or_self, or_false] at ok
      subst ok
      have zero : k + k = 0 := neg_add_cancel k
      exact ⟨s, by simp [Val.assertEq, zero]⟩

private theorem free_cells (v : E) : BuildReturns (Val.free v) (fun x => x.cells.isSome) := by
  unfold Val.free
  rw [← bind_pure_comp]
  exact BuildReturns.skip _ fun _ => BuildReturns.pure rfl

theorem shuffle_cells (rows : List (Val × Val)) (dest : List Nat) :
    BuildReturns (shuffle rows dest) (fun ys => ∀ y ∈ ys, y.1.cells.isSome ∧ y.2.cells.isSome) := by
  unfold shuffle assignShuffle
  refine BuildReturns.skip _ fun _ => (BuildReturns.mapList _ fun p _ => ?_).bind
    fun dst h => BuildReturns.skip _ fun _ => BuildReturns.pure h
  unfold freeRecord
  exact (free_cells p.1).bind fun x hx => (free_cells p.2).bind fun y hy => BuildReturns.pure ⟨hx, hy⟩

/-- The shuffle succeeds for each destination list. -/
theorem shuffle_records {s : Builder} (hs : Allocated s) (rows : List (Val × Val)) (dest : List Nat)
    (hr : ∀ r ∈ rows, PackedBound r s) :
    Records s (shuffle rows dest) (fun ys b => ys.length = rows.length ∧ (∀ y ∈ ys, PackedBound y b) ∧
      ∀ y ∈ ys, y.1.cells.isSome ∧ y.2.cells.isSome) := by
  have ext (b : Builder) (hb : Allocated b) (x : Val × Val) (hx : PackedBound x b) :
      Replay b (do pure (← x.1.limbs, ← x.2.limbs)) (fun _ _ => True) :=
    (limbs_replay hb _ hx.1).bind fun _ c hc e _ =>
      (limbs_replay hc _ (hx.2.lift e)).bind fun _ d hd _ _ => Replay.pure hd trivial
  have runs : Records s (shuffle rows dest) (fun _ _ => True) := by
    unfold shuffle assignShuffle recordShuffle
    refine Records.bind ⟨s, s, rfl, hs, le_rfl, rfl⟩ fun a b hb _ e => ?_
    subst e
    refine (Replay.listMap _ hb (P := PackedBound) (fun h e => ⟨h.1.lift e, h.2.lift e⟩)
      fun p _ c hc _ => (val_free_replay hc p.1).bind fun x d hd e hx =>
        (val_free_replay hd p.2).bind fun y u hu _ hy => Replay.pure hu ⟨hx.1.lift ‹_›, hy.1⟩).records.bind
      fun dst c hc sc hdst => ?_
    refine Records.bind (P := fun _ _ => True) ?_ fun _ u hu _ _ => Records.pure hu trivial
    dsimp only
    refine (Replay.listMap _ hc (P := fun _ _ => True) (fun _ _ => trivial)
      fun x hx d hd cd => ext d hd x ⟨valBound_grow (hr x hx).1 (by omega),
        valBound_grow (hr x hx).2 (by omega)⟩).records.bind fun a d hd cd _ => ?_
    refine (Replay.listMap _ hd (P := fun _ _ => True) (fun _ _ => trivial)
      fun x hx u hu du => ext u hu x ⟨valBound_grow (hdst x hx).1 (by omega),
        valBound_grow (hdst x hx).2 (by omega)⟩).records.bind fun a' u hu _ _ => ?_
    exact ⟨_, _, rfl, ⟨hu.size, hu.base, hu.zero, hu.one, hu.pin⟩, le_rfl, trivial⟩
  exact (runs.checked (shuffle_checked hs rows dest hr)).returns (shuffle_cells rows dest) |>.imp
    fun _ _ _ _ ⟨⟨_, h⟩, c⟩ => ⟨h.1, h.2, c⟩

theorem takeWords_some : ∀ (n : ℕ) (bytes : Bytes), 8 * n ≤ bytes.length → (takeWords n bytes).isSome
  | 0, _, _ => rfl
  | n + 1, bytes, h => by
    have hw : takeWord bytes = some (K.ofLane (littleEndianLane (bytes.take 8) 0), bytes.drop 8) := by
      simp [takeWord, takeBytes, show (bytes.take 8).length = 8 by simp; omega]
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (takeWords_some n (bytes.drop 8) (by simp; omega))
    simp [takeWords, hw, hr]

theorem takeRowBack_some {n : ℕ} {bytes : Bytes} (h : 8 * n ≤ bytes.length) : (takeRowBack n bytes).isSome := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (takeWords_some n (bytes.drop (bytes.length - 8 * n)) (by simp; omega))
  simp [takeRowBack, takeBytesBack, h, hr]

theorem readLeaves_some (width : ℕ) : ∀ (qs : List ℕ) (acc : List (ℕ × List K)) (bytes : Bytes),
    8 * width * qs.length ≤ bytes.length → (readLeaves width qs acc bytes).isSome
  | [], _, _, _ => rfl
  | q :: qs, acc, bytes, h => by
    obtain ⟨⟨ws, rest⟩, hw⟩ := Option.isSome_iff_exists.mp (takeRowBack_some (n := width) (bytes := bytes)
      (by simp [Nat.mul_succ] at h; omega))
    obtain ⟨-, pre, hl, rfl, -⟩ := takeRowBack_eq_some hw
    unfold readLeaves
    rw [List.foldlM_cons]
    simp only [hw, Option.map_some, bind, Option.bind_some]
    exact readLeaves_some width qs _ rest (by simp [Nat.mul_succ] at h; omega)

/-- The digests that `pairUp` reads for the nodes at the indices `is`. -/
def digestCount : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | i :: j :: rest => if i % 2 = 0 ∧ j = i + 1 then digestCount rest else digestCount (j :: rest) + 1

theorem pairUp_some : ∀ (nodes : List (ℕ × Digest256)) (bytes : Bytes),
    32 * digestCount (nodes.map (·.1)) ≤ bytes.length →
      (pairUp nodes bytes).map Prod.snd = some (bytes.take (bytes.length - 32 * digestCount (nodes.map (·.1))))
  | [], bytes, _ => by simp [pairUp, digestCount]
  | [(i, node)], bytes, h => by
    simp only [List.map_cons, List.map_nil, digestCount] at h ⊢
    rw [pairUp]
    simp [takeDigestBack, takeBytesBack, h]
  | (i, node) :: (j, next) :: tl, bytes, h => by
    rw [pairUp]
    by_cases hc : i % 2 = 0 ∧ j = i + 1
    · simp only [List.map_cons, digestCount, hc, and_self, ↓reduceIte] at h ⊢
      have hp := pairUp_some tl bytes h
      simp only [Option.map_map] at hp ⊢
      exact hp
    · simp only [List.map_cons, digestCount, hc, ↓reduceIte] at h ⊢
      have hp := pairUp_some ((j, next) :: tl) (bytes.take (bytes.length - 32)) (by simp; omega)
      simp only [List.map_cons, List.length_take] at hp
      obtain ⟨⟨pairs, r⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hp
      simp [takeDigestBack, takeBytesBack, show 32 ≤ bytes.length by omega, hp, List.take_take]
      omega
termination_by nodes => nodes.length

theorem digestCount_eq (nodes : List (ℕ × Digest256)) (hasc : (nodes.map (·.1)).Pairwise (· < ·)) :
    32 * digestCount (nodes.map (·.1)) + 32 * nodes.length = 64 * (parentsOf (nodes.map (·.1))).length := by
  obtain ⟨⟨pairs, r⟩, hp, hr⟩ := Option.map_eq_some_iff.mp
    (pairUp_some nodes (List.replicate (32 * digestCount (nodes.map (·.1))) 0) (by simp))
  obtain ⟨hidx, pre, hbytes, hlen, -⟩ := pairUp_reads nodes _ hasc hp
  simp only [List.length_replicate, Nat.sub_self, List.take_zero] at hr
  subst hr
  rw [← hidx, List.length_map, ← hlen, ← List.nil_append pre, ← hbytes, List.length_replicate]

theorem climbLevels_some : ∀ (height : ℕ) (nodes : List (ℕ × Digest256)) (bytes : Bytes),
    (nodes.map (·.1)).Pairwise (· < ·) → bytes.length = siblingBytes height (nodes.map (·.1)) →
    ∃ levels top, climbLevels (m := Id) keccakF1600 height nodes bytes = some (levels, top, [])
  | 0, nodes, bytes, _, h => ⟨[], nodes, by rw [List.eq_nil_of_length_eq_zero h]; rfl⟩
  | height + 1, nodes, bytes, hasc, h => by
    have hc := digestCount_eq nodes hasc
    rw [siblingBytes, List.length_map] at h
    obtain ⟨⟨pairs, rest⟩, hp, hr⟩ := Option.map_eq_some_iff.mp (pairUp_some nodes bytes (by omega))
    obtain ⟨hidx, -⟩ := pairUp_reads nodes bytes hasc hp
    have hasc' := (Merkle.pairUp_paired nodes bytes hasc (pairUp_eq_merkle _ _ ▸ hp)).ascending
    dsimp only at hr
    rw [climbLevels, hp]
    dsimp only [bind]
    rw [List.mapM_pure]
    obtain ⟨levels, top, hl⟩ := climbLevels_some height (pairs.map fun x =>
        (x.1, keccak256With (m := Id) keccakF1600 (digestBytes x.2.1 ++ digestBytes x.2.2))) rest
      (by rw [List.map_map]; exact hasc')
      (by
        rw [List.map_map, Function.comp_def, hidx, hr, List.length_take]
        omega)
    exact ⟨pairs :: levels, top, by erw [hl]; rfl⟩

/-- The path reader succeeds for each proof. A short read gives zero bytes of the asked length,
and the parsers consume them in full. -/
theorem readPaths_runs (sorted : List Nat) (height leaf : Nat) (hsorted : sorted.Pairwise (· ≤ ·))
    (t : Transcript) (s : Builder) : ∃ x, ((Merkle.readPaths sorted height leaf).run t).run s = some x := by
  have hD : distinctPositions sorted = sorted.eraseDups :=
    List.mergeSort_of_pairwise ((hsorted.sublist (eraseDups_sublist sorted)).imp decide_eq_true)
  have hasc : sorted.eraseDups.Pairwise (· < ·) := hD ▸ distinctPositions_pairwise sorted
  unfold Merkle.readPaths
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind]
  rw [foldl_siblingBytes, List.length_range']
  generalize hread : t.cursor.read .back (8 * leaf * sorted.eraseDups.length +
    siblingBytes height sorted.eraseDups) = r
  obtain ⟨bytes, c⟩ := r
  have hlen : bytes.length = 8 * leaf * sorted.eraseDups.length + siblingBytes height sorted.eraseDups := by
    unfold Cursor.read at hread
    split at hread
    · next tok rest h =>
      cases hread
      exact (takeBytesBack_eq_some h).1
    · cases hread
      simp
  have hrd : (Transcript.read .back (8 * leaf * sorted.eraseDups.length +
      siblingBytes height sorted.eraseDups)).run t = pure (bytes, { t with cursor := c }) := by
    simp [Transcript.read, hread]
  obtain ⟨⟨leaves, mid⟩, hl⟩ := Option.isSome_iff_exists.mp
    (readLeaves_some leaf sorted.eraseDups [] bytes (by omega))
  obtain ⟨hidx, pre, hsplit, hpre, -⟩ := readLeaves_reads leaf _ _ _ hl
  rw [StateT.run_bind, hrd, pure_bind, forIn_rows ?_ sorted.eraseDups #[] bytes hl, pure_bind]
  rotate_left
  · intro q st ws tail h
    rw [h]
  have hnodes : List.map (fun x : ℕ × Digest256 => x.1)
      (List.map (fun x => (x.1, merkleLeafDigestWith (m := Id) keccakF1600 x.2)) leaves) =
      sorted.eraseDups := by
    simp [List.map_map, Function.comp_def, hidx]
  obtain ⟨levels, top, hc⟩ := climbLevels_some height _ mid (hnodes ▸ hasc)
    (by rw [hnodes]; have := congrArg List.length hsplit; simp at this; omega)
  have h2 : (climbLevels (m := Id) keccakF1600 height (leaves.toArray.toList.map fun x =>
      (x.1, (merkleLeafDigestWith (m := Id) keccakF1600 x.2).run)) mid).run = some (levels, top, []) := by
    rw [List.toList_toArray]
    exact hc
  dsimp only
  simp only [h2, List.isEmpty_nil, guard_true, pure_bind]
  refine ⟨_, run_mapM (g := fun q => ⟨q, ((leaves.find? (·.1 == q)).map (·.2)).getD [],
    levels.zipIdx.map fun x => siblingIn x.1 (q / 2 ^ x.2)⟩) _ _ fun q hq => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, leaves.find? (fun x => x.1 == q) = some x := by
    refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp
      (show q ∈ leaves.map (·.1) by simpa [hidx, List.mem_eraseDups] using hq)
    exact ⟨y, hy, by simp⟩
  simp only [hx]
  rfl

theorem booleans_records {s : Builder} (hs : Allocated s) (bs : List Bool) :
    Records s (booleans bs) (fun vs b => ∃ ids : List Word, vs = ids.map Val.ofWord ∧ ids.length = bs.length ∧
      ∀ i ∈ ids, i < b.values.size) := by
  obtain ⟨ids, t, re, hids, chk⟩ := booleans_spec hs bs
  exact ⟨_, t, re, chk.allocated, chk.size, ids, rfl, hids.length_eq.symm,
    fun i hi => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
      exact (List.forall₂_iff_get.mp hids).2 k (by rw [hids.length_eq]; exact hk) hk |>.1⟩

end VerifierCircuit.Proof
