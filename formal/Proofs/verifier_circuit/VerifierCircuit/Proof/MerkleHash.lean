module

public import VerifierCircuit.Proof.MerkleAbsorb

public import VerifierCircuit.Proof.WalkAllocation
public import VerifierCircuit.Proof.WalkAlgebra
public import Spec.VerifierCircuit.Merkle
import Base.Keccak.Sponge

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanPcs.Protocol.Rpm (length_padBlockWith)
open LeanVM.RpmVcv (lanesBytes getD_lanesBytes leLane_lanesBytes lane_eq_getElem)

private theorem laneBytes_length (xs : List UInt64) : (lanesBytes xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (wordBytes x ++ lanesBytes xs).length = _
    rw [List.length_append, ih, List.length_cons, show (wordBytes x).length = 8 by rfl]
    omega

/-- Lane `j` of the padding after `r` words of a block. -/
def padLane (r j : Nat) : UInt64 := ((if j = r then 1 else 0) + (if j = 16 then 2 ^ 63 else 0) : Nat).toUInt64

/-- Lane `j` of a block of at most `17` words. The padding follows the words. -/
def blockLane (b : List UInt64) (j : Nat) : UInt64 := b[j]?.getD (padLane b.length j)

/-- The state XORed with the lanes `b` in its rate. -/
def absorbLanes (s : KeccakState) (b : Nat → UInt64) : KeccakState :=
  Vector.ofFn fun j => if j.val < 17 then LeanVM.Semantics.Keccak.lane s j ^^^ b j else LeanVM.Semantics.Keccak.lane s j

/-- The state after block `i` of the words `vs`. -/
def blockState (vs : List UInt64) (s : KeccakState) (i : Nat) : KeccakState :=
  keccakF1600 (absorbLanes s (blockLane ((vs.drop (17 * i)).take 17)))

/-- The state XORed with the lanes `b` in group `g` of three rate lanes. -/
def xorGroup (b : Nat → UInt64) (s : KeccakState) (g : Nat) : KeccakState :=
  Vector.ofFn fun l => if 3 * g ≤ l.val ∧ l.val < 3 * g + 3 ∧ l.val < 17 then s[l.val] ^^^ b l else s[l.val]

theorem absorbLanes_congr (s : KeccakState) {b c : Nat → UInt64} (h : ∀ j < 17, b j = c j) :
    absorbLanes s b = absorbLanes s c := by
  unfold absorbLanes
  congr 1
  funext j
  split <;> simp_all

private theorem padLane_bytes {r j t : Nat} (hr : r ≤ j) (hj : j < 17) (ht : t < 8) :
    (wordBytes (padLane r j)).getD t 0 =
      (if 8 * j + t = 8 * r then padFirst else 0) ^^^ (if 8 * j + t = 135 then (0x80 : UInt8) else 0) := by
  rcases (by omega : j = 16 ∨ j < 16) with rfl | h16 <;> rcases Nat.eq_or_lt_of_le hr with rfl | hr
  · simp only [padLane, ↓reduceIte, show (8 * 16 + t = 8 * 16) = (t = 0) from propext (by omega),
      show (8 * 16 + t = 135) = (t = 7) from propext (by omega)]
    revert t; decide
  · simp only [padLane, eq_false (by omega : 16 ≠ r), eq_false (by omega : 8 * 16 + t ≠ 8 * r), ↓reduceIte,
      show (8 * 16 + t = 135) = (t = 7) from propext (by omega)]
    revert t; decide
  · simp only [padLane, eq_false (by omega : r ≠ 16), eq_false (by omega : 8 * r + t ≠ 135), ↓reduceIte,
      show (8 * r + t = 8 * r) = (t = 0) from propext (by omega)]
    revert t; decide
  · simp only [padLane, eq_false (by omega : j ≠ r), eq_false (by omega : j ≠ 16),
      eq_false (by omega : 8 * j + t ≠ 8 * r), eq_false (by omega : 8 * j + t ≠ 135), ↓reduceIte]
    revert t; decide

private theorem pad_lanes {u : List UInt64} (hu : u.length < 17) :
    padBlock (lanesBytes u) = lanesBytes ((List.range 17).map (blockLane u)) := by
  have hl : (lanesBytes u).length < 136 := by simp; omega
  change padBlockWith padFirst (lanesBytes u) = _
  refine List.ext_getElem (by rw [length_padBlockWith _ _ hl]; simp) fun q h1 h2 => ?_
  have hq : q < 136 := by simpa using h2
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, Base.Keccak.padBlock_getD _ _ hl q hq,
    getD_lanesBytes ((List.range 17).map (blockLane u)) q (by simpa using hq)]
  simp only [List.getElem_map, List.getElem_range, laneBytes_length, blockLane]
  split
  · rw [getD_lanesBytes _ _ ‹_›, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · rw [List.getElem?_eq_none (by omega), Option.getD_none,
      padLane_bytes (by omega) (by omega) (Nat.mod_lt _ (by decide)), show 8 * (q / 8) + q % 8 = q by omega]

private theorem last_lane {u : List UInt64} (hu : u.length < 17) {j : Nat} (hj : j < 17) :
    littleEndianLane (padBlock (lanesBytes u)) j = blockLane u j := by
  rw [pad_lanes hu, leLane_lanesBytes ((List.range 17).map (blockLane u)) _ (by simpa using hj)]
  simp

private theorem whole_lane {u : List UInt64} (hu : 17 ≤ u.length) {j : Nat} (hj : j < 17) :
    littleEndianLane ((lanesBytes u).take 136) j = blockLane (u.take 17) j := by
  have e : (lanesBytes u).take 136 = lanesBytes (u.take 17) := by
    conv_lhs => rw [← List.take_append_drop 17 u]
    rw [show lanesBytes (u.take 17 ++ u.drop 17) = lanesBytes (u.take 17) ++ lanesBytes (u.drop 17) from
      List.flatMap_append]
    exact List.take_left' (by simp; omega)
  rw [e, leLane_lanesBytes (u.take 17) _ (by simp; omega), blockLane,
    List.getElem?_eq_getElem (by simp; omega), Option.getD_some]

private theorem absorbWith_fold (vs : List UInt64) : ∀ k j s, (vs.drop (17 * j)).length / 17 = k →
    Id.run (absorbWith (fun s => pure (keccakF1600 s)) k s (lanesBytes (vs.drop (17 * j)))) =
      (List.range' j (k + 1)).foldl (blockState vs) s := by
  intro k
  induction k with
  | zero =>
    intro j s hk
    have hu : (vs.drop (17 * j)).length < 17 := by omega
    change keccakF1600 (absorbLanes s (littleEndianLane (padBlock (lanesBytes (vs.drop (17 * j)))))) = _
    rw [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil, blockState, List.take_of_length_le hu.le]
    exact congrArg keccakF1600 (absorbLanes_congr s fun i hi => last_lane hu hi)
  | succ k ih =>
    intro j s hk
    have hu : 17 ≤ (vs.drop (17 * j)).length := by omega
    have hd : (lanesBytes (vs.drop (17 * j))).drop 136 = lanesBytes (vs.drop (17 * (j + 1))) := by
      let u := vs.drop (17 * j)
      have split : lanesBytes u = lanesBytes (u.take 17) ++ lanesBytes (u.drop 17) := by
        conv_lhs => rw [← List.take_append_drop 17 u]
        exact List.flatMap_append
      have len : (lanesBytes (u.take 17)).length = 136 := by
        rw [laneBytes_length, List.length_take, Nat.min_eq_left hu]
      rw [split, ← len, List.drop_left]
      unfold u
      rw [List.drop_drop, show 17 * j + 17 = 17 * (j + 1) by ring]
    change Id.run (absorbWith _ k
      (keccakF1600 (absorbLanes s (littleEndianLane ((lanesBytes (vs.drop (17 * j))).take 136))))
      ((lanesBytes (vs.drop (17 * j))).drop 136)) = _
    rw [hd, ih (j + 1) _ (by rw [List.length_drop] at hk ⊢; omega), absorbLanes_congr s fun i hi => whole_lane hu hi]
    conv_rhs => rw [List.range'_succ, List.foldl_cons]
    rfl

theorem keccak256_fold (vs : List UInt64) :
    keccak256 (vs.flatMap wordBytes) =
      let s := (List.range' 0 (vs.length / 17 + 1)).foldl (blockState vs) (Vector.replicate 25 0)
      #v[LeanVM.Semantics.Keccak.lane s 0, LeanVM.Semantics.Keccak.lane s 1, LeanVM.Semantics.Keccak.lane s 2,
          LeanVM.Semantics.Keccak.lane s 3] := by
  have e := absorbWith_fold vs (vs.length / 17) 0 (Vector.replicate 25 0) (by simp)
  simp only [Nat.mul_zero, List.drop_zero] at e
  have hl : (vs.flatMap wordBytes).length / rate = vs.length / 17 := by
    rw [show vs.flatMap wordBytes = lanesBytes vs from rfl, laneBytes_length, rate]
    omega
  simp only [keccak256, keccak256With, hl]
  rw [← e]
  rfl

private theorem groups_fold (b : Nat → UInt64) (s : KeccakState) :
    (List.range' 0 6).foldl (xorGroup b) s = absorbLanes s b := by
  have h (m l : Nat) (hl : l < 25) : ((List.range' 0 m).foldl (xorGroup b) s)[l] =
      if l < 3 * m ∧ l < 17 then s[l] ^^^ b l else s[l] := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, xorGroup, Vector.getElem_ofFn]
      simp only [ih]
      split_ifs <;> first | rfl | omega
  ext l hl
  rw [h 6 l hl, absorbLanes, Vector.getElem_ofFn, lane_eq_getElem _ _ hl]
  dsimp only
  split_ifs <;> first | rfl | omega

private theorem set_loop {n : Nat} (xs : Vector Word n) (start : Nat) (f : Nat → Word) (m l : Nat) (hl : l < n) :
    ((List.range' 0 m).foldl (fun acc j => acc.set! (start + j) (f j)) xs)[l] =
      if start ≤ l ∧ l < start + m then f (l - start) else xs[l] := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Vector.getElem_set! hl, ih]
    split_ifs <;> first | rfl | omega | (congr 1; omega)

private theorem limb_xor {w : Word → UInt64} {d a b : Ext} (h : readExt w d = readExt w a + readExt w b)
    (t : Nat) (ht : t < 3) : w d[t] = w a[t] ^^^ w b[t] := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
  · exact congrArg (fun x => x.c0.lane) h
  · exact congrArg (fun x => x.c1.lane) h
  · exact congrArg (fun x => x.c2.lane) h

private theorem skip_group {w : Word → UInt64} (hz : w 0 = 0) (input : Vector Word 17) (lanes : Lanes) (g : Nat)
    (hc : ¬((List.take 3 (List.drop (3 * g) input.toList)).any fun x => x != 0) = true) :
    lanes.map w = xorGroup (fun j => (input.map w).toList.getD j 0) (lanes.map w) g := by
  ext l hl
  simp only [xorGroup, Vector.getElem_ofFn, Vector.getElem_map]
  split
  · rename_i h
    have hx : input[l]'(by omega) = 0 := by
      simp only [Bool.not_eq_true, List.any_eq_false, bne_iff_ne, ne_eq, Decidable.not_not] at hc
      exact hc _ (List.mem_iff_getElem.mpr ⟨l - 3 * g, by simp; omega, by simp; congr; omega⟩)
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp [hx, hz]
  · rfl

private theorem xor_group {w : Word → UInt64} (input : Vector Word 17) (lanes : Lanes) (g : Nat) (sum : Ext)
    (hs : readExt w sum = readExt w (Vector.ofFn fun j : Fin 3 => (lanes.toList.take 17).getD (3 * g + j) 0) +
      readExt w (Vector.ofFn fun j : Fin 3 => input.toList.getD (3 * g + j) 0)) :
    ((List.range' 0 (min 3 (17 - 3 * g))).foldl (fun acc j => acc.set! (3 * g + j) sum[j]!) lanes).map w =
      xorGroup (fun j => (input.map w).toList.getD j 0) (lanes.map w) g := by
  ext l hl
  rw [Vector.getElem_map, set_loop _ _ _ _ _ hl, xorGroup, Vector.getElem_ofFn, Vector.getElem_map]
  dsimp only
  split_ifs with h1 h2 h2
  · rw [getElem!_pos sum (l - 3 * g) (by omega), limb_xor hs _ (by omega)]
    simp only [Vector.getElem_ofFn, show 3 * g + (l - 3 * g) = l by omega]
    simp [List.getD_eq_getElem?_getD, h2.2.2]
  · omega
  · omega
  · rfl

private theorem first_block {w : Word → UInt64} (hz : w 0 = 0) (input : Vector Word 17) :
    (Vector.ofFn fun j : Fin 25 => if h : j.val < 17 then input[j.val] else 0).map w =
      absorbLanes ((Vector.replicate 25 0).map w) (fun j => (input.map w).toList.getD j 0) := by
  ext l hl
  simp only [Vector.getElem_map, Vector.getElem_ofFn, absorbLanes, lane_eq_getElem _ _ hl,
    Vector.getElem_replicate, hz]
  split <;> simp_all [List.getD_eq_getElem?_getD]

private theorem absorb_input (st : KeccakState) (b : List UInt64) :
    absorbLanes st (fun j => ((Vector.finRange 17).map fun j : Fin 17 => blockLane b j).toList.getD j 0) =
      absorbLanes st (blockLane b) :=
  absorbLanes_congr st fun j hj => by simp [List.getD_eq_getElem?_getD, hj]

private theorem vector_mapM {n : Nat} {α β : Type} (f : α → Build β) (xs : Vector α n) :
    xs.toList.mapM f = (fun ys => ys.toList) <$> xs.mapM f := by
  rw [← show Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl, Functor.map_map]
  rfl

private theorem xor_reads (w : Word → UInt64) (base : BaseWords w) (x y : Ext) :
    Reads w (do let a ← (Val.fromLimbs x).add (Val.fromLimbs y); a.limbs)
      (fun d => readExt w d = readExt w x + readExt w y) := by
  apply (Emits.reads (add_emits w base.oneExt _ _)).bind (fun a => limbs_reads w base.oneExt a)
  intro a d ha hd
  rw [hd, ha]
  simp [eval, Val.fromLimbs]

namespace HashBlocks

theorem readSeq {α β : Type} {w : Word → UInt64} {f : Build α} {g : α → Build β}
    {P : α → Prop} {Q : β → Prop} (hf : Reads w f P)
    (hg : ∀ a, Reads w (g a) (fun b => P a → Q b)) : Reads w (f >>= g) Q :=
  hf.bind hg (fun _ _ hp hq => hq hp)

theorem mix_reads {w : Word → UInt64} (base : BaseWords w) (v : Vector Word 17) (a : Lanes) (g : Nat) :
    Reads w (Merkle.mix v a g) (fun out =>
      out.map w = xorGroup (fun j => (v.map w).toList.getD j 0) (a.map w) g) := by
  simp only [Merkle.mix]
  split
  · rename_i skip
    exact Reads.pure w _ (skip_group base.zero v a g (by simpa using skip))
  · rw [← bind_assoc]
    refine readSeq (xor_reads w base _ _) fun sum => Reads.pure w _ ?_
    intro hs
    rw [Merkle.write, List.range_eq_range']
    exact xor_group v a g sum hs

def stateAt (w : Word → UInt64) (a : Option Lanes) : KeccakState :=
  (a.getD (Vector.replicate 25 0)).map w

theorem absorb_reads {w : Word → UInt64} (base : BaseWords w) (a : Option Lanes) (v : Vector Word 17) :
    Reads w (Merkle.absorbBlock a v) (fun out => out.map w =
      keccakF1600 (absorbLanes (stateAt w a) fun j => (v.map w).toList.getD j 0)) := by
  cases a with
  | none =>
    simp only [Merkle.absorbBlock, pure_bind]
    refine (Emits.reads (keccak_f_emits _ w)).imp fun out h => ?_
    rw [h, first_block base.zero]
    rfl
  | some prev =>
    refine (Reads.fold w (Merkle.mix v) (fun l => l.map w)
      (xorGroup fun j => (v.map w).toList.getD j 0) (mix_reads base v) (List.range 6) prev).bind
        (fun mixed => Emits.reads (keccak_f_emits mixed w)) ?_
    intro mixed out h ho
    rw [ho, h, List.range_eq_range', groups_fold]
    rfl

private theorem fold_some (vs : List UInt64) (k : Nat) :
    (List.range' 0 (k + 1)).foldl (fun g i => some (blockState vs (g.getD (Vector.replicate 25 0)) i)) none =
      some ((List.range' 0 (k + 1)).foldl (blockState vs) (Vector.replicate 25 0)) := by
  have h (xs : List Nat) (v : KeccakState) :
      xs.foldl (fun g i => some (blockState vs (g.getD (Vector.replicate 25 0)) i)) (some v) =
        some (xs.foldl (blockState vs) v) := by
    induction xs generalizing v with
    | nil => rfl
    | cons a xs ih => rw [List.foldl_cons, List.foldl_cons, Option.getD_some, ih]
  rw [List.range'_succ, List.foldl_cons, List.foldl_cons, Option.getD_none, h]

def paddedValue (vs : List UInt64) (j : Nat) := vs[j]?.getD (Merkle.pad vs.length j)

def padded (vs : List UInt64) :=
  (List.range (17 * (vs.length / 17 + 1))).map (paddedValue vs)

private theorem padded_input {xs : List Word} {w : Word → UInt64} {vs : List UInt64}
    (he : xs.map w = padded vs) {i : Nat} (hi : i ≤ vs.length/17) :
    (input xs i).map w = (Vector.finRange 17).map fun j : Fin 17 =>
      blockLane ((vs.drop (17*i)).take 17) j := by
  have len : xs.length = 17*(vs.length/17+1) := by
    simpa [padded] using congrArg List.length he
  ext j hj
  have pos : 17*i+j < xs.length := by omega
  have hit := congrArg (fun l : List UInt64 => l[17*i+j]?) he
  simp only [padded, List.getElem?_eq_getElem (by simpa using pos : 17*i+j < (xs.map w).length),
    List.getElem?_eq_getElem (by simp; omega :
      17*i+j < ((List.range (17*(vs.length/17+1))).map (paddedValue vs)).length),
    List.getElem_map, List.getElem_range, Option.some.injEq] at hit
  have inBlock : j < ((xs.drop (17*i)).take 17).length := by simp; omega
  simp only [input, Vector.getElem_map, Vector.getElem_ofFn, Vector.getElem_finRange]
  rw [List.getD_eq_getElem _ _ inBlock, List.getElem_take, List.getElem_drop, hit]
  simp only [paddedValue, blockLane]
  by_cases real : 17*i+j < vs.length
  · rw [List.getElem?_eq_getElem real, List.getElem?_eq_getElem (by simp; omega),
      List.getElem_take, List.getElem_drop, Option.getD_some, Option.getD_some]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    simp only [Option.getD_none, Merkle.pad, padLane, List.length_take, List.length_drop]
    split_ifs <;> first | rfl | omega

private def transition (vs : List UInt64) (a : Option KeccakState) (i : Nat) :=
  some (blockState vs (a.getD (Vector.replicate 25 0)) i)

private def readState (w : Word → UInt64) (a : Option Lanes) := a.map (fun v => v.map w)

private theorem block_value {xs : List Word} {w : Word → UInt64} (hz : w 0 = 0)
    {vs : List UInt64} (he : xs.map w = padded vs) {i : Nat} (hi : i ≤ vs.length/17)
    (a : Option Lanes) :
    some (keccakF1600 (absorbLanes (stateAt w a) fun j => ((input xs i).map w).toList.getD j 0)) =
      transition vs (readState w a) i := by
  rw [padded_input he hi, absorb_input]
  have e : stateAt w a = (readState w a).getD (Vector.replicate 25 0) := by
    cases a with
    | some => rfl
    | none => ext j hj; simp [stateAt, readState, hz]
  rw [e]; rfl

private theorem blocks_read {w : Word → UInt64} (base : BaseWords w) (xs : List Word)
    (ks : List Nat) (a : Option Lanes) :
    Reads w (forIn ks a (hashRound xs)) (fun r => ∀ vs, xs.map w = padded vs →
      (∀ i ∈ ks, i ≤ vs.length/17) →
      readState w r = ks.foldl (transition vs) (readState w a)) := by
  induction ks generalizing a with
  | nil => exact Reads.pure w _ (fun _ _ _ => rfl)
  | cons i ks ih =>
    simp only [List.forIn_cons, hashRound, bind_assoc, pure_bind]
    refine (absorb_reads base a (input xs i)).bind (fun v => ih (some v)) ?_
    intro v r hv hr vs he hks
    rw [hr vs he (fun j hj => hks j (.tail _ hj)), List.foldl_cons]
    have step : readState w (some v) = transition vs (readState w a) i := by
      change some (v.map w) = _
      rw [hv, block_value base.zero he (hks i (by simp))]
    rw [step]

private theorem final_state (vs : List UInt64) :
    (List.range' 0 (vs.length/17+1)).foldl (transition vs) none =
      some ((List.range' 0 (vs.length/17+1)).foldl (blockState vs) (Vector.replicate 25 0)) :=
  fold_some vs _

private theorem result_map (w : Word → UInt64) (v : Lanes) (vs : List UInt64)
    (h : readState w (some v) = (List.range' 0 (vs.length/17+1)).foldl (transition vs) none) :
    (headDigest v).map w = keccak256 (vs.flatMap wordBytes) := by
  rw [final_state] at h
  have eq := Option.some.inj (show some (v.map w) = _ from h)
  rw [keccak256_fold, ← eq]
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [headDigest, LeanVM.Semantics.Keccak.lane, Array.getD]

private theorem pads_read (w : Word → UInt64) (ws : List Word) :
    Reads w (pads ws) (fun xs => xs.map w = padded (ws.map w)) := by
  unfold pads padded
  rw [List.length_map]
  apply Reads.mapList
  intro j
  simp only [padWord, paddedValue, List.getElem?_map, List.length_map]
  cases h : ws[j]? with
  | none => exact Emits.reads (const_emits w _)
  | some x => exact Reads.pure w x rfl

end HashBlocks

open HashBlocks

theorem hash_reads (w : Word → UInt64) (base : BaseWords w) (ws : List Word) :
    Reads w (Merkle.hash ws) (fun d => d.map w = keccak256 ((ws.map w).flatMap wordBytes)) := by
  rw [by_round]
  refine readSeq (pads_read w ws) fun xs => ?_
  refine readSeq (blocks_read base xs _ none) fun a => ?_
  cases a with
  | none => exact ⟨fun run => nomatch run⟩
  | some v =>
    refine Reads.pure w (headDigest v) ?_
    intro loop hp
    apply result_map w v (ws.map w)
    have last := loop (ws.map w) hp (by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hi
      simp only [List.length_map]
      omega)
    simpa only [List.length_map, readState, Option.map_none] using last

theorem pair_reads (w : Word → UInt64) (base : BaseWords w) (a b : Digest) :
    Reads w (Merkle.pair a b) (fun d => d.map w = keccak256 (digestBytes (a.map w) ++ digestBytes (b.map w))) := by
  simpa [Merkle.pair, digestBytes, List.flatMap_append, Vector.toList_map] using
    hash_reads w base (a.toList ++ b.toList)

theorem Replay.vector {n : Nat} {α β : Type} {f : α → Build β} {xs : Vector α n} {s : Builder}
    {P : List β → Builder → Prop} (h : Replay s (xs.toList.mapM f) P) :
    Replay s (xs.mapM f) (fun ys u => P ys.toList u) := by
  obtain ⟨ys, t, he, ht, st, hp⟩ := h
  rw [vector_mapM, StateT.run_map] at he
  cases r : (xs.mapM f).run s with
  | none => simp [r] at he
  | some z =>
    obtain ⟨zs, t'⟩ := z
    simp only [r, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨zs, t', r, ht, st, hp⟩

private theorem xor_replay {s : Builder} (hs : Allocated s) {x y : Ext} (hx : Bounded x s) (hy : Bounded y s) :
    Replay s (do let a ← (Val.fromLimbs x).add (Val.fromLimbs y); a.limbs)
      (fun d t => Bounded d t ∧ ∀ w, Agrees w t → readExt w d = readExt w x + readExt w y) := by
  by_cases e : x = y
  · subst y
    simp only [Val.add, Val.fromLimbs, beq_self_eq_true, ↓reduceIte, pure_bind, Val.limbs]
    apply (constants_replay _ hs).imp
    intro d t _ _ hd
    refine ⟨hd.1, fun w hw => ?_⟩
    rw [named_read hd hw, show readExt w x + readExt w x = 0 from neg_add_cancel _]
    rfl
  · simp only [Val.add, Val.fromLimbs, beq_iff_eq, e, ↓reduceIte, bind_assoc, map_eq_pure_bind]
    apply (gate_replay hs x oneExt y hx (base_bounds hs).1 hy).bind
    intro d t ht st hd
    simp only [pure_bind, Val.limbs, add_zero, ↓reduceIte]
    refine Replay.pure ht ⟨hd.1, fun w hw => ?_⟩
    have ha := st.agrees hw
    rw [named_read hd hw, ← read_agrees ha hx, ← read_agrees ha hy, ← read_agrees ha (base_bounds hs).1,
      (BaseWords.mk ((hw 1 (Nat.lt_of_lt_of_le hs.base st.size)).trans ht.one)
        ((hw 0 (Nat.lt_trans Nat.zero_lt_one (Nat.lt_of_lt_of_le hs.base st.size))).trans ht.zero)).oneExt, mul_one]

/-- The word of a list of allocated words at an index, with an allocated default, is allocated. -/
theorem word_getD_bound {ws : List Word} {pad : Word} {c : Builder} (hw : ∀ w ∈ ws, w < c.values.size)
    (hp : pad < c.values.size) (i : Nat) : ws.getD i pad < c.values.size := by
  rw [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => exact hp
  | some w => exact hw w (List.mem_of_getElem? h)

theorem word_bound {l : List Word} {u : Builder} (hu : Allocated u) (h : ∀ x ∈ l, x < u.values.size)
    (i : Nat) : l.getD i 0 < u.values.size :=
  word_getD_bound h (Nat.zero_lt_of_lt hu.base) i

theorem grab_bound {l : List Word} {u : Builder} (hu : Allocated u) (h : ∀ x ∈ l, x < u.values.size)
    (start : Nat) : Bounded (Vector.ofFn fun j : Fin 3 => l.getD (start + j) 0) u := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  simpa using word_bound hu h _

theorem set_bound {lanes : Lanes} {sum : Ext} {u : Builder} (hl : Bounded lanes u) (hs : Bounded sum u)
    (start m : Nat) (hm : m ≤ 3) :
    Bounded ((List.range' 0 m).foldl (fun acc j => acc.set! (start + j) sum[j]!) lanes) u := by
  intro x hx
  obtain ⟨l, hl', rfl⟩ := List.mem_iff_getElem.mp hx
  simp only [Vector.getElem_toList, Vector.length_toList] at hl' ⊢
  rw [set_loop _ _ _ _ _ hl']
  split_ifs
  · rw [getElem!_pos sum _ (by omega)]
    exact hs _ (by simp)
  · exact hl _ (by simp)

namespace HashBlocks

private theorem zero_agrees {w : Word → UInt64} {t : Builder} (ht : Allocated t) (hw : Agrees w t) :
    w 0 = 0 := (hw 0 (Nat.zero_lt_of_lt ht.base)).trans ht.zero

private theorem groups_replay {s : Builder} (hs : Allocated s) {v : Vector Word 17} (hv : Bounded v s)
    {l : Lanes} (hl : Bounded l s) (gs : List Nat) :
    Replay s (gs.foldlM (Merkle.mix v) l) (fun out t => Bounded out t ∧ ∀ w, Agrees w t →
      out.map w = gs.foldl (xorGroup fun j => (v.map w).toList.getD j 0) (l.map w)) := by
  induction gs generalizing s l with
  | nil => exact Replay.pure hs ⟨hl, fun _ _ => rfl⟩
  | cons g gs ih =>
    simp only [List.foldlM_cons, List.foldl_cons]
    have one : Replay s (Merkle.mix v l g) (fun out t => Bounded out t ∧ ∀ w, Agrees w t →
        out.map w = xorGroup (fun j => (v.map w).toList.getD j 0) (l.map w) g) := by
      simp only [Merkle.mix]
      split
      · rename_i skip
        exact Replay.pure hs ⟨hl,fun w hw => skip_group (zero_agrees hs hw) v l g (by simpa using skip)⟩
      · rw [← bind_assoc]
        have left : Bounded (Merkle.grab (l.toList.take 17) (3*g)) s :=
          grab_bound hs (fun x hx => hl x (List.mem_of_mem_take hx)) _
        have right : Bounded (Merkle.grab v.toList (3*g)) s := grab_bound hs hv _
        refine (xor_replay hs left right).bind fun sum t ht st hsum => ?_
        rw [Merkle.write, List.range_eq_range']
        exact Replay.pure ht ⟨set_bound (hl.lift st) hsum.1 _ _ (by omega),
          fun w hw => xor_group v l g sum (hsum.2 w hw)⟩
    refine one.bind fun m t ht st hm => ?_
    refine (ih ht (hv.lift st) hm.1).imp fun out u _ tu ho => ⟨ho.1,fun w hw => ?_⟩
    rw [ho.2 w hw, hm.2 w (tu.agrees hw)]

private theorem permute_values {s : Builder} (hs : Allocated s) {v : Lanes} (hv : Bounded v s) :
    Replay s (keccak_f v) (fun out t => Bounded out t ∧ ∀ w, Agrees w t →
      out.map w = keccakF1600 (v.map w)) := by
  refine (keccak_replay hs v hv).imp fun out t _ st h => ⟨h.1,fun w hw => ?_⟩
  rw [h.2 w hw]
  congr 1
  ext i hi
  simp only [Vector.getElem_map]
  exact (st.agrees hw _ (hv _ (by simp))).symm

theorem absorb_values {s : Builder} (hs : Allocated s) {a : Option Lanes}
    (ha : ∀ l, a = some l → Bounded l s) {v : Vector Word 17} (hv : Bounded v s) :
    Replay s (Merkle.absorbBlock a v) (fun out t => Bounded out t ∧ ∀ w, Agrees w t →
      out.map w = keccakF1600 (absorbLanes (stateAt w a) fun j => (v.map w).toList.getD j 0)) := by
  cases a with
  | none =>
    simp only [Merkle.absorbBlock, pure_bind]
    refine (permute_values hs ?_).imp fun out t ht _ h => ⟨h.1, fun w hw => ?_⟩
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [Vector.getElem_toList, Vector.getElem_ofFn]
      split
      · exact hv _ (by simp)
      · exact Nat.zero_lt_of_lt hs.base
    · rw [h.2 w hw, first_block (zero_agrees ht hw)]; rfl
  | some l =>
    refine (groups_replay hs hv (ha l rfl) (List.range 6)).bind fun m t ht _ hm => ?_
    refine (permute_values ht hm.1).imp fun out u _ tu h => ⟨h.1, fun w hw => ?_⟩
    rw [h.2 w hw, hm.2 w (tu.agrees hw), List.range_eq_range', groups_fold]
    rfl

private theorem blocks_replay {s : Builder} (hs : Allocated s) {xs : List Word}
    (hx : ∀ x ∈ xs, x < s.values.size) (ks : List Nat) (a : Option Lanes)
    (ha : ∀ l, a = some l → Bounded l s) :
    Replay s (forIn ks a (hashRound xs)) (fun r t => (∀ l, r = some l → Bounded l t) ∧
      ∀ w, Agrees w t → ∀ vs, xs.map w = padded vs → (∀ i ∈ ks, i ≤ vs.length/17) →
        readState w r = ks.foldl (transition vs) (readState w a)) := by
  induction ks generalizing s a with
  | nil => exact Replay.pure hs ⟨ha, fun _ _ _ _ _ => rfl⟩
  | cons i ks ih =>
    have hb : Bounded (input xs i) s := by
      intro x h
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
      simp only [input,Vector.getElem_toList,Vector.getElem_ofFn]
      exact word_bound hs (fun x h => hx x (List.mem_of_mem_drop (List.mem_of_mem_take h))) _
    simp only [List.forIn_cons, hashRound, bind_assoc, pure_bind]
    refine (absorb_values hs ha hb).bind fun v t ht st hv => ?_
    refine (ih ht (fun x h => (hx x h).trans_le st.size) (some v) (by rintro _ ⟨⟩; exact hv.1)).imp
      fun r u hu tu hr => ⟨hr.1,fun w hw vs he hks => ?_⟩
    rw [hr.2 w hw vs he (fun j hj => hks j (.tail _ hj)), List.foldl_cons]
    have step : readState w (some v) = transition vs (readState w a) i := by
      change some (v.map w) = _
      rw [hv.2 w (tu.agrees hw), block_value (zero_agrees hu hw) he (hks i (by simp))]
    rw [step]

private theorem pads_replay {s : Builder} (hs : Allocated s) (ws : List Word)
    (hw : ∀ i ∈ ws, i < s.values.size) :
    Replay s (pads ws) (fun xs t => (∀ x ∈ xs, x < t.values.size) ∧
      ∀ w, Agrees w t → xs.map w = padded (ws.map (hints s))) := by
  let vs := ws.map (hints s)
  have go (js : List Nat) {b : Builder} (hb : Allocated b) (sb : Extends s b) :
      Replay b (js.mapM (padWord ws)) (fun xs t => (∀ x ∈ xs, x < t.values.size) ∧
        ∀ w, Agrees w t → xs.map w = js.map (paddedValue vs)) := by
    induction js generalizing b with
    | nil => exact Replay.pure hb ⟨by simp, fun _ _ => rfl⟩
    | cons j js ih =>
      have one : Replay b (padWord ws j) (fun x t => x < t.values.size ∧ Names (paddedValue vs j) x t) := by
        simp only [padWord, paddedValue, vs, List.getElem?_map, List.length_map]
        cases e : ws[j]? with
        | none => exact constant_replay hb _
        | some x =>
          have bound := hw _ (List.mem_of_getElem? e)
          exact Replay.pure hb ⟨bound.trans_le sb.size,fun _ h => sb.agrees h _ bound⟩
      rw [List.mapM_cons]
      refine one.bind fun x t ht bt hx => ?_
      refine (ih ht (sb.trans bt)).bind fun xs u hu tu hu' => Replay.pure hu ⟨?_,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · exact hx.1.trans_le tu.size
        · exact hu'.1 _ h
      · intro w h; rw [List.map_cons, List.map_cons, hx.2 w (tu.agrees h), hu'.2 w h]
  unfold pads padded
  rw [List.length_map]
  exact go _ hs ⟨le_rfl,fun _ _ => rfl,fun _ => Iff.rfl,fun _ _ => id⟩

end HashBlocks

theorem hash_replay {s : Builder} (hs : Allocated s) (ws : List Word) (hw : ∀ i ∈ ws, i < s.values.size) :
    Replay s (Merkle.hash ws) (Named (keccak256 ((ws.map (hints s)).flatMap wordBytes))) := by
  rw [by_round]
  refine (pads_replay hs ws hw).bind fun xs t ht _ hx => ?_
  refine (blocks_replay ht hx.1 _ none (by simp)).bind fun r u hu tu hr => ?_
  let vs := ws.map (hints s)
  have state (w) (h : Agrees w u) : readState w r =
      (List.range' 0 (vs.length/17+1)).foldl (transition vs) none := by
    have loop := hr.2 w h vs (hx.2 w (tu.agrees h)) (by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hi
      simp [vs]; omega)
    simpa only [vs, List.length_map, readState, Option.map_none] using loop
  cases r with
  | none =>
    have bad := state (hints u) (fun _ _ => rfl)
    rw [final_state] at bad
    contradiction
  | some v =>
    refine Replay.pure hu ⟨?_,fun w h => result_map w v vs (state w h)⟩
    intro x hit
    change x ∈ [v[0],v[1],v[2],v[3]] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl <;> apply hr.1 v rfl <;> simp

theorem pair_replay {s : Builder} (hs : Allocated s) (a b : Digest) (ha : Bounded a s) (hb : Bounded b s) :
    Replay s (Merkle.pair a b)
      (Named (keccak256 (digestBytes (a.map (hints s)) ++ digestBytes (b.map (hints s))))) := by
  have h := hash_replay hs (a.toList ++ b.toList) fun i hi => (List.mem_append.mp hi).elim (ha i) (hb i)
  simpa [Merkle.pair, digestBytes, List.flatMap_append, Vector.toList_map] using h

end VerifierCircuit.Proof
