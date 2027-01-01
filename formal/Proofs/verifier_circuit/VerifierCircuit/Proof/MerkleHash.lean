module

public import VerifierCircuit.Proof.WalkAllocation
public import VerifierCircuit.Proof.WalkAlgebra
public import LeanPCS.Spec.VerifierCircuit.Merkle
import Base.Keccak.Sponge

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit
open LeanPcs.Protocol.Rpm (lanesBytes padBlockWith length_padBlockWith getD_lanesBytes leLane_lanesBytes
  drop_lanesBytes length_lanesBytes lane_eq_getElem)

/-- Lane `j` of the padding after `r` words of a block. -/
private def padLane (r j : Nat) : UInt64 := ((if j = r then 1 else 0) + (if j = 16 then 2 ^ 63 else 0) : Nat).toUInt64

/-- Lane `j` of a block of at most `17` words. The padding follows the words. -/
private def blockLane (b : List UInt64) (j : Nat) : UInt64 := b[j]?.getD (padLane b.length j)

/-- The state XORed with the lanes `b` in its rate. -/
private def absorbLanes (s : KeccakState) (b : Nat → UInt64) : KeccakState :=
  Vector.ofFn fun j => if j.val < 17 then F1600.lane s j ^^^ b j else F1600.lane s j

/-- The state after block `i` of the words `vs`. -/
private def blockState (vs : List UInt64) (s : KeccakState) (i : Nat) : KeccakState :=
  keccakF1600 (absorbLanes s (blockLane ((vs.drop (17 * i)).take 17)))

/-- The state XORed with the lanes `b` in group `g` of three rate lanes. -/
private def xorGroup (b : Nat → UInt64) (s : KeccakState) (g : Nat) : KeccakState :=
  Vector.ofFn fun l => if 3 * g ≤ l.val ∧ l.val < 3 * g + 3 ∧ l.val < 17 then s[l.val] ^^^ b l else s[l.val]

private theorem absorbLanes_congr (s : KeccakState) {b c : Nat → UInt64} (h : ∀ j < 17, b j = c j) :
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
  simp only [List.getElem_map, List.getElem_range, length_lanesBytes, blockLane]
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
      rw [show 136 = 8 * 17 from rfl, drop_lanesBytes, List.drop_drop,
        show 17 * j + 17 = 17 * (j + 1) by ring]
    change Id.run (absorbWith _ k
      (keccakF1600 (absorbLanes s (littleEndianLane ((lanesBytes (vs.drop (17 * j))).take 136))))
      ((lanesBytes (vs.drop (17 * j))).drop 136)) = _
    rw [hd, ih (j + 1) _ (by rw [List.length_drop] at hk ⊢; omega), absorbLanes_congr s fun i hi => whole_lane hu hi]
    conv_rhs => rw [List.range'_succ, List.foldl_cons]
    rfl

private theorem keccak256_fold (vs : List UInt64) :
    keccak256 (vs.flatMap wordBytes) =
      let s := (List.range' 0 (vs.length / 17 + 1)).foldl (blockState vs) (Vector.replicate 25 0)
      #v[F1600.lane s 0, F1600.lane s 1, F1600.lane s 2, F1600.lane s 3] := by
  have e := absorbWith_fold vs (vs.length / 17) 0 (Vector.replicate 25 0) (by simp)
  simp only [Nat.mul_zero, List.drop_zero] at e
  have hl : (vs.flatMap wordBytes).length / rate = vs.length / 17 := by
    rw [show vs.flatMap wordBytes = lanesBytes vs from rfl, length_lanesBytes, rate]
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

private theorem Reads.loop {α β γ : Type} {w : Word → UInt64} (value : β → γ) (step : γ → α → γ)
    {body : α → β → Build (ForInStep β)}
    (h : ∀ a b, Reads w (body a b) (fun r => ∃ c, r = .yield c ∧ value c = step (value b) a))
    (xs : List α) (init : β) : Reads w (forIn xs init body) (fun r => value r = xs.foldl step (value init)) := by
  induction xs generalizing init with
  | nil => exact Reads.pure w init rfl
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply (h a init).bind (Q := fun r y => ∀ c, r = .yield c → value y = xs.foldl step (value c))
    · intro r
      cases r with
      | done c => exact Reads.pure w c (fun _ e => nomatch e)
      | yield c => exact (ih c).imp fun y hy c' e => by cases e; exact hy
    · rintro r y ⟨c, rfl, hc⟩ hy
      simpa [hc] using hy c rfl

private theorem vector_mapM {n : Nat} {α β : Type} (f : α → Build β) (xs : Vector α n) :
    xs.toList.mapM f = (fun ys => ys.toList) <$> xs.mapM f := by
  rw [← show Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl, Functor.map_map]
  rfl

private theorem Reads.vector {n : Nat} {α : Type} {w : Word → UInt64} {f : α → Build Word} (v : α → UInt64)
    (hf : ∀ a, Reads w (f a) (fun x => w x = v a)) (xs : Vector α n) :
    Reads w (xs.mapM f) (fun ys => ys.map w = xs.map v) := by
  constructor
  intro s ys t e ht
  have e' : (xs.toList.mapM f).run s = some (ys.toList, t) := by
    rw [vector_mapM, StateT.run_map, e]
    rfl
  obtain ⟨hs, hy⟩ := (Reads.mapList v w hf xs.toList).read e' ht
  exact ⟨hs, by rw [← Vector.toList_inj, Vector.toList_map, Vector.toList_map]; exact hy⟩

private theorem xor_reads (w : Word → UInt64) (base : BaseWords w) (x y : Ext) :
    Reads w (do let a ← (Val.fromLimbs x).add (Val.fromLimbs y); a.limbs)
      (fun d => readExt w d = readExt w x + readExt w y) := by
  apply (Emits.reads (add_emits w base.oneExt _ _)).bind (fun a => limbs_reads w base.oneExt a)
  intro a d ha hd
  rw [hd, ha]
  simp [eval, Val.fromLimbs]

theorem hash_reads (w : Word → UInt64) (base : BaseWords w) (ws : List Word) :
    Reads w (Merkle.hash ws) (fun d => d.map w = keccak256 ((ws.map w).flatMap wordBytes)) := by
  simp only [Merkle.hash, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  refine (Reads.loop (fun o => (o.getD (Vector.replicate 25 0)).map w) (blockState (ws.map w)) (fun i o => ?_) _
    none).bind (Q := fun o d => ∃ l, o = some l ∧ d = #v[l[0], l[1], l[2], l[3]]) (fun o => ?_) ?_
  · refine (Reads.vector (fun j : Fin 17 => blockLane ((List.take 17 (List.drop (17 * i) ws)).map w) j)
      (fun j => ?elem) _).bind (fun input => ?body) (Q := fun input r => ∃ c, r = .yield c ∧
        (c.getD (Vector.replicate 25 0)).map w =
          keccakF1600 (absorbLanes ((o.getD (Vector.replicate 25 0)).map w) fun j => (input.map w).toList.getD j 0))
      ?post
    case elem =>
      split
      · rename_i x hx
        exact Reads.pure w x (by rw [blockLane, List.getElem?_map, hx]; rfl)
      · rename_i _ hn
        have hx := Option.eq_none_iff_forall_ne_some.mpr hn
        exact (Emits.reads (const_emits w _)).imp fun c h => by
          rw [h, blockLane, List.getElem?_map, hx, Option.map_none, Option.getD_none, List.length_map]; rfl
    case body =>
      cases o with
      | none =>
        apply (Emits.reads (keccak_f_emits _ w)).bind
          (fun out => Reads.pure w _ (P := (· = ForInStep.yield (some out))) rfl)
        rintro out _ h rfl
        exact ⟨_, rfl, by rw [Option.getD_some, h, first_block base.zero, Option.getD_none]⟩
      | some l =>
        refine (Reads.loop (fun lanes : Lanes => lanes.map w) (xorGroup fun j => (input.map w).toList.getD j 0)
          (fun g lanes => ?group) _ l).bind (fun lanes => (Emits.reads (keccak_f_emits lanes w)).bind
            (fun out => Reads.pure w _ (P := (· = ForInStep.yield (some out))) rfl)
            (R := fun r => ∃ c, r = ForInStep.yield c ∧
              (c.getD (Vector.replicate 25 0)).map w = keccakF1600 (lanes.map w)) fun out _ h e => ⟨_, e, h⟩) ?_
        case group =>
          split
          · rw [← bind_assoc]
            refine (xor_reads w base _ _).bind (fun sum => ?_) (Q := fun sum r => r = .yield
              ((List.range' 0 (min 3 (17 - 3 * g))).foldl (fun acc j => acc.set! (3 * g + j) sum[j]!) lanes)) ?_
            · rw [List.forIn_pure_yield_eq_foldl, pure_bind]
              exact Reads.pure w _ rfl
            · rintro sum r hs rfl
              exact ⟨_, rfl, xor_group input lanes g sum hs⟩
          · exact Reads.pure w _ ⟨lanes, rfl, skip_group base.zero input lanes g ‹_›⟩
        rintro lanes r hl ⟨c, rfl, hc⟩
        exact ⟨c, rfl, by rw [hc, hl, groups_fold, Option.getD_some]⟩
    case post =>
      rintro input r hin ⟨c, rfl, hc⟩
      refine ⟨c, rfl, ?_⟩
      rw [hc, hin, absorb_input]
      simp [blockState, List.map_take, List.map_drop]
  · cases o with
    | none => exact ⟨fun e => by simp [Option.failure_eq_none] at e⟩
    | some l => exact Reads.pure w _ ⟨l, rfl, rfl⟩
  · rintro o d ho ⟨l, rfl, rfl⟩
    have hz : (Vector.replicate 25 (0 : Word)).map w = Vector.replicate 25 0 := by ext; simp [base.zero]
    simp only [Option.getD_some, Option.getD_none, hz] at ho
    rw [keccak256_fold, List.length_map, ← ho]
    ext j hj
    interval_cases j <;> simp [lane_eq_getElem]

theorem pair_reads (w : Word → UInt64) (base : BaseWords w) (a b : Digest) :
    Reads w (Merkle.pair a b) (fun d => d.map w = keccak256 (digestBytes (a.map w) ++ digestBytes (b.map w))) := by
  simpa [Merkle.pair, digestBytes, List.flatMap_append, Vector.toList_map] using
    hash_reads w base (a.toList ++ b.toList)

private theorem Replay.vector {n : Nat} {α β : Type} {f : α → Build β} {xs : Vector α n} {s : Builder}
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

private theorem Replay.loop {α β γ : Type} (step : γ → α → γ) (I : γ → β → Builder → Prop)
    {body : α → β → Build (ForInStep β)}
    (h : ∀ a b g t, Allocated t → I g b t → Replay t (body a b) (fun r u => ∃ c, r = .yield c ∧ I (step g a) c u))
    (xs : List α) {s : Builder} (hs : Allocated s) {init : β} {g : γ} (hi : I g init s) :
    Replay s (forIn xs init body) (I (xs.foldl step g)) := by
  induction xs generalizing s init g with
  | nil => exact Replay.pure hs hi
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply (h a init g s hs hi).bind
    rintro r t ht _ ⟨c, rfl, hc⟩
    exact ih ht hc

private theorem Named.lift {n : Nat} {xs : Vector UInt64 n} {ys : Vector Word n} {t u : Builder}
    (h : Named xs ys t) (e : Extends t u) : Named xs ys u :=
  ⟨fun i hi => Nat.lt_of_lt_of_le (h.1 i hi) e.size, fun w hw => h.2 w (e.agrees hw)⟩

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

private theorem getD_bound {l : List Word} {u : Builder} (hu : Allocated u) (h : ∀ x ∈ l, x < u.values.size)
    (i : Nat) : l.getD i 0 < u.values.size := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => exact Nat.zero_lt_of_lt hu.base
  | some x => exact h x (List.mem_of_getElem? e)

private theorem grab_bound {l : List Word} {u : Builder} (hu : Allocated u) (h : ∀ x ∈ l, x < u.values.size)
    (start : Nat) : Bounded (Vector.ofFn fun j : Fin 3 => l.getD (start + j) 0) u := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  simpa using getD_bound hu h _

private theorem set_bound {lanes : Lanes} {sum : Ext} {u : Builder} (hl : Bounded lanes u) (hs : Bounded sum u)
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

/-- An input word of a block is a word of the block or a padding constant. -/
private def InputWord (block : List Word) (j : Fin 17) (x : Word) (u : Builder) : Prop :=
  block[j.val]? = some x ∨ (block[j.val]? = none ∧ x < u.values.size ∧ Names (padLane block.length j) x u)

private theorem InputWord.lift {block : List Word} {j : Fin 17} {x : Word} {t u : Builder}
    (e : Extends t u) (h : InputWord block j x t) : InputWord block j x u :=
  h.imp_right fun ⟨a, b, c⟩ => ⟨a, Nat.lt_of_lt_of_le b e.size, fun w hw => c w (e.agrees hw)⟩

private theorem input_named {ws block : List Word} {s t : Builder} (hb : ∀ x ∈ block, x ∈ ws)
    (ctx : ∀ x ∈ ws, x < t.values.size ∧ Names (hints s x) x t) {input : Vector Word 17}
    (h : List.Forall₂ (fun j x => InputWord block j x t) (Vector.finRange 17).toList input.toList) :
    Named ((Vector.finRange 17).map fun j : Fin 17 => blockLane (block.map (hints s)) j) input t := by
  have word (j : Nat) (hj : j < 17) :
      input[j] < t.values.size ∧ Names (blockLane (block.map (hints s)) j) input[j] t := by
    have hw := h.get (i := j) (by simp [hj]) (by simp [hj])
    simp only [List.get_eq_getElem, Vector.getElem_toList, Vector.getElem_finRange] at hw
    rcases hw with e | ⟨e, hl, hn⟩
    · obtain ⟨hl, hn⟩ := ctx _ (hb _ (List.mem_of_getElem? e))
      exact ⟨hl, fun w hw => (hn w hw).trans (by simp [blockLane, e])⟩
    · exact ⟨hl, fun w hw => (hn w hw).trans (by simp [blockLane, e])⟩
  refine ⟨fun x hx => ?_, fun w hw => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    simpa using (word j (by simpa using hj)).1
  · ext j hj
    simpa using (word j hj).2 w hw

theorem hash_replay {s : Builder} (hs : Allocated s) (ws : List Word) (hw : ∀ i ∈ ws, i < s.values.size) :
    Replay s (Merkle.hash ws) (Named (keccak256 ((ws.map (hints s)).flatMap wordBytes))) := by
  simp only [Merkle.hash, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  let Ctx (u : Builder) := ∀ x ∈ ws, x < u.values.size ∧ Names (hints s x) x u
  have lift {t u : Builder} (h : Ctx t) (e : Extends t u) : Ctx u := fun x hx =>
    ⟨Nat.lt_of_lt_of_le (h x hx).1 e.size, fun w hw => (h x hx).2 w (e.agrees hw)⟩
  refine (Replay.loop (fun g i => some (blockState (ws.map (hints s)) (g.getD (Vector.replicate 25 0)) i))
    (fun g o u => Ctx u ∧ (∀ l, o = some l → Bounded l u) ∧ ∀ w, Agrees w u → o.map (·.map w) = g)
    (fun i o g t ht hi => ?body) _ hs (init := none) (g := none)
      ⟨(fun x hx => ⟨hw x hx, fun w h => h x (hw x hx)⟩), (fun _ h => nomatch h), (fun _ _ => rfl)⟩).bind ?final
  case final =>
    rintro o t ht _ ⟨_, hb, hv⟩
    rw [fold_some] at hv
    obtain ⟨l, rfl, -⟩ := Option.map_eq_some_iff.mp (hv (hints t) fun _ _ => rfl)
    refine Replay.pure ht ⟨fun x hx => ?_, fun w hw => ?_⟩
    · simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact hb l rfl _ (by simp)
    · rw [keccak256_fold, List.length_map, ← Option.some.inj (hv w hw)]
      ext j hj
      interval_cases j <;> simp [lane_eq_getElem]
  case body =>
    obtain ⟨ctx, hb, hv⟩ := hi
    have hblock : ∀ x ∈ List.take 17 (List.drop (17 * i) ws), x ∈ ws :=
      fun x h => List.mem_of_mem_drop (List.mem_of_mem_take h)
    refine (Replay.vector (replay_list (p := InputWord (List.take 17 (List.drop (17 * i) ws)))
      (fun j u hu => ?elem) InputWord.lift _ ht)).bind (fun input t1 ht1 st1 hin => ?rest)
    case elem =>
      split
      · rename_i x hx
        exact Replay.pure hu (Or.inl hx)
      · rename_i _ hn
        exact (constant_replay hu _).imp fun x u _ _ h => Or.inr ⟨Option.eq_none_iff_forall_ne_some.mpr hn, h⟩
    case rest =>
      have hn := input_named hblock (lift ctx st1) hin
      have hz : (Vector.replicate 25 (0 : Word)).map (hints t1) = Vector.replicate 25 0 := by ext; simp [ht1.zero]
      cases o with
      | none =>
        obtain rfl : g = none := (hv (hints t) fun _ _ => rfl).symm
        simp only [Option.isNone_none, ↓reduceIte]
        refine (keccak_replay ht1 _ ?_).bind fun out t2 ht2 st2 ho =>
          Replay.pure ht2 ⟨_, rfl, lift (lift ctx st1) st2, ?_, fun w hw => ?_⟩
        · intro x hx
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
          simp only [Vector.getElem_toList, Vector.getElem_ofFn]
          split
          · exact hn.1 _ (by simp)
          · exact Nat.zero_lt_of_lt ht1.base
        · rintro _ ⟨⟩
          exact ho.1
        · rw [Option.map_some, ho.2 w hw, first_block ht1.zero, hz, hn.2 _ fun _ _ => rfl, absorb_input]
          simp [blockState, List.map_take, List.map_drop]
      | some l =>
        obtain rfl : g = some (l.map (hints t)) := (hv (hints t) fun _ _ => rfl).symm
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
        let vals := (Vector.finRange 17).map fun j : Fin 17 =>
          blockLane ((List.take 17 (List.drop (17 * i) ws)).map (hints s)) j
        refine (Replay.loop (xorGroup fun j => vals.toList.getD j 0)
          (fun gg lanes u => Named vals input u ∧ Named gg lanes u) (fun gi lanes gg u hu hI => ?group) _ ht1
            ⟨hn, (hb l rfl).lift st1, fun w hw => Option.some.inj (hv w (st1.agrees hw))⟩).bind
          (fun lanes u hu su hl => (keccak_replay hu _ hl.2.1).bind fun out u2 hu2 su2 ho =>
            Replay.pure hu2 ⟨_, rfl, lift (lift (lift ctx st1) su) su2, ?_, fun w hw => ?_⟩)
        case group =>
          obtain ⟨hin, hl⟩ := hI
          split
          · rw [← bind_assoc]
            refine (xor_replay hu (grab_bound hu (fun x hx => hl.1 x (List.mem_of_mem_take hx)) _)
              (grab_bound hu hin.1 _)).bind fun sum u' hu' su' hsum => ?_
            rw [List.forIn_pure_yield_eq_foldl, pure_bind]
            refine Replay.pure hu' ⟨_, rfl, hin.lift su', set_bound ((hl.lift su').1) hsum.1 _ _ (by omega),
              fun w hw => ?_⟩
            rw [xor_group input lanes gi sum (hsum.2 w hw), (hin.lift su').2 w hw, (hl.lift su').2 w hw]
          · refine Replay.pure hu ⟨_, rfl, hin, hl.1, fun w hw => ?_⟩
            have e := skip_group (base_reads hu hw).1 input lanes gi ‹_›
            rw [hin.2 w hw, hl.2 w hw] at e
            rw [hl.2 w hw]
            exact e
        · rintro _ ⟨⟩
          exact ho.1
        · rw [Option.map_some, ho.2 w hw, hl.2.2 _ fun _ _ => rfl, groups_fold, absorb_input]
          simp [blockState, List.map_take, List.map_drop]

theorem pair_replay {s : Builder} (hs : Allocated s) (a b : Digest) (ha : Bounded a s) (hb : Bounded b s) :
    Replay s (Merkle.pair a b)
      (Named (keccak256 (digestBytes (a.map (hints s)) ++ digestBytes (b.map (hints s))))) := by
  have h := hash_replay hs (a.toList ++ b.toList) fun i hi => (List.mem_append.mp hi).elim (ha i) (hb i)
  simpa [Merkle.pair, digestBytes, List.flatMap_append, Vector.toList_map] using h

end VerifierCircuit.Proof
