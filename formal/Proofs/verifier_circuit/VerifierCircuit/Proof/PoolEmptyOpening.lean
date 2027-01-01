module

public import VerifierCircuit.Proof.LeafSelectedReplay

public import VerifierCircuit.Proof.PoolEmptyQueriesValues
public import VerifierCircuit.Proof.PoolKept
public import VerifierCircuit.Proof.SizesUBase
public import VerifierCircuit.Proof.FinishPoolPorts
import VerifierCircuit.Proof.LeafClaimsHonest
import VerifierCircuit.Proof.LeafClaimsRecords
import Batteries.Control.Lemmas
import VerifierCircuit.Proof.FinishRecording
import Mathlib.Data.List.Chain
import LeanPcs.Field
import Mathlib.Algebra.CharP.Two

/-! # One opening of the pool at the recorded values

The universal circuit is recorded at the empty proof, whose values do not satisfy it. At the recorded values an opening
gives one record for each entry and takes the record of its root (`opening_values`). The record of a first entry is the
claim of its leaf at the level word of the height that the one-hot reads, times the activity bit. An entry that repeats
the index before it gives its claim at the level word zero. The record of a claim reads as the hint of its digest, index
and level (`record_kept`), and the words of a leaf read as its lanes (`leaf_kept`). Each other step keeps the values.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open HashPool (hintOf hintsAt)

attribute [local irreducible] KeptRun

namespace KeptRun

variable {α : Type} {s : Builder}

/-- A guard gives its condition and keeps the builder. -/
theorem ofGuard (p : Prop) [Decidable p] : KeptRun s (guard p : Build Unit) fun _ t => t = s ∧ p := by
  unfold KeptRun
  intro _ t run
  by_cases hp : p
  · simp only [_root_.guard, hp, ite_true] at run
    cases run
    exact ⟨Keeps.refl s, rfl, hp⟩
  · simp [_root_.guard, hp, StateT.run_failure] at run

/-- A lifted option gives its value and keeps the builder. -/
theorem ofOption (o : Option α) : KeptRun s (liftM o : Build α) fun a t => t = s ∧ o = some a := by
  unfold KeptRun
  intro a t run
  cases o with
  | none => cases run
  | some x =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj run)
    exact ⟨Keeps.refl s, rfl, rfl⟩

/-- A fold whose steps keep an invariant of the done prefix and the state. -/
theorem foldlM {γ σ : Type} (xs : List γ) (init : σ) (body : σ → γ → Build σ) (Inv : List γ → σ → Builder → Prop)
    (h0 : Inv [] init s)
    (step : ∀ done x rest b q, xs = done ++ x :: rest → Keeps s q → Inv done b q →
      KeptRun q (body b x) (Inv (done ++ [x]))) :
    KeptRun s (xs.foldlM body init) (Inv xs) := by
  suffices h : ∀ (ys done : List γ) (b : σ) (q : Builder), xs = done ++ ys → Keeps s q → Inv done b q →
      KeptRun q (ys.foldlM body b) (Inv xs) from h xs [] init s rfl (Keeps.refl s) h0
  intro ys
  induction ys with
  | nil =>
    intro done b q hxs _ hb
    rw [List.append_nil] at hxs
    subst hxs
    exact pure hb
  | cons x ys ih =>
    intro done b q hxs kq hb
    rw [List.foldlM_cons]
    exact bind (step done x ys b q hxs kq hb) fun b' c kc hb' =>
      ih (done ++ [x]) b' c (by simp [hxs]) (kq.trans kc) hb'

end KeptRun

/-- A one-hot that its entries read at the values of `s` reads so at each assignment that agrees with `s`. -/
theorem OneHotReads.agrees {o : OneHot} {s : Builder} {v : ℕ} (ho : OneHotBound o s) (h : OneHotReads (hints s) o v)
    {w : Word → UInt64} (hw : Agrees w s) : OneHotReads w o v :=
  ⟨h.1, h.2.1, by rw [← h.2.2]; exact List.map_congr_left fun x hx => eval_agrees (ho x hx) hw⟩

/-- A record reads a value as its limb 0. -/
private theorem word_kept {s : Builder} (hs : Allocated s) {v : Val} (hv : ValBound v s) :
    KeptRun s (do
        let limbs ← v.limbs
        let pad ← Word.constant 0
        guard (limbs[1] = pad ∧ limbs[2] = pad)
        return limbs[0])
      fun i t => Allocated t ∧ i < t.values.size ∧ ∀ w, Agrees w t → w i = (eval w v).c0.lane := by
  refine KeptRun.bind (KeptRun.ofReplayAllocated (limbs_value hs v hv)) fun limbs t _ ⟨ht, hb, hl⟩ => ?_
  refine KeptRun.bind (KeptRun.ofReplayAllocated (constant_replay ht 0)) fun _ u k ⟨hu, _⟩ => ?_
  refine KeptRun.bind (KeptRun.ofGuard _) fun _ x _ ⟨ex, _⟩ => ?_
  subst ex
  exact KeptRun.pure ⟨hu, (hb _ (by simp)).trans_le k.size, fun w hw => by rw [← hl w (k.agrees hw)]; rfl⟩

/-- The record of a claim reads as the hint of its digest and of limb 0 of its index and of its level. -/
theorem record_kept {s : Builder} (hs : Allocated s) {c : Universal.Merkle.Claim} (hd : Bounded c.digest s)
    (hi : ValBound c.index s) (hl : ValBound c.level s) :
    KeptRun s c.record fun r t => Allocated t ∧ PackedBound r t ∧ ∀ w, Agrees w t →
      hintOf (valPair w r) = ⟨c.digest.map w, (eval w c.index).c0.lane, (eval w c.level).c0.lane⟩ := by
  unfold Universal.Merkle.Claim.record
  dsimp only
  refine KeptRun.bind (word_kept hs hi) fun i t k ⟨ht, hit, ri⟩ => ?_
  refine KeptRun.bind (word_kept ht (valBound_grow hl k.size)) fun l u k' ⟨hu, hlu, rl⟩ => ?_
  have d (j : ℕ) (hj : j < 4) : c.digest[j] < u.values.size := (hd _ (by simp)).trans_le (k.trans k').size
  refine KeptRun.pure ⟨hu, ⟨fun x h => ?_, fun x h => ?_⟩, fun w hw => ?_⟩
  · cases h
    intro j hj
    simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    exacts [d 0 (by omega), d 1 (by omega), d 2 (by omega)]
  · cases h
    intro j hj
    simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    exacts [d 3 (by omega), hit.trans_le k'.size, hlu]
  · rw [← ri w (k'.agrees hw), ← rl w hw]
    simp only [hintOf, valPair, Prod.map, eval, Val.fromLimbs, Option.elim, readExt, add_zero]
    congr 1
    ext j hj
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp
    | _ + 4, h => omega

open LeafSelected
open Spec.VerifierCircuit.Universal.Merkle (Plan prepare hashSelected hashPrefix leaf opening entries readPaths «open»)
/-- The raw allocation preserves the hints and has structural length even on the empty path. -/
theorem leaf_kept {s : Builder} (hs : Allocated s) (path : LeanVM.Protocol.Compile.Opening) (o : OneHot) :
    KeptRun s (leaf path o) fun ws t => Allocated t ∧ ws.length = o.high ∧
      (∀ i ∈ ws, i < t.values.size) ∧ ∀ w, Agrees w t → ws.map w = (raw o.high path.leaf).map K.lane :=
  KeptRun.ofReplayAllocated (leaf_replay hs path o)
/-- The hint of the record that the entry `e` gives, with `levelLane` the level word of a first entry. -/
def entryHint (levelLane : UInt64) (e : Universal.Merkle.Entry) : Universal.Merkle.Hint :=
  ⟨keccak256 (e.path.leaf.flatMap K.toBytes), e.path.leafIndex.toUInt64, if e.repeat then 0 else levelLane⟩

theorem selected_kept
    {s : Builder} {o : OneHot} {p : Plan} {ws : List Word} (hs : Allocated s) (hp : PlanBound o p s)
    (len : ws.length = o.high) (bound : ∀ i ∈ ws, i < s.values.size) :
    KeptRun s (hashSelected p ws) fun d t => Allocated t ∧ Bounded d t ∧
      ∀ w, Agrees w t → ∀ n, PlanReads w n p →
        d.map w = keccak256 (((ws.map w).take n).flatMap wordBytes) := by
  intro d t run
  obtain ⟨k, ht, hd⟩ := KeptRun.ofReplayAllocated (selected_replay hs hp len bound) run
  exact ⟨k, ht, hd, selected_hints hs hp len bound run⟩

theorem hashPrefix_kept
    {s : Builder} {o : OneHot} {p : Option Plan} {ws : List Word} (hs : Allocated s) (hp : ScheduleBound o p s)
    (len : ws.length = o.high) (bound : ∀ i ∈ ws, i < s.values.size) :
    KeptRun s (hashPrefix p ws) fun d t => Allocated t ∧ Bounded d t ∧
      ∀ w, Agrees w t → ∀ n, ScheduleReads w o n p →
        d.map w = keccak256 (((ws.map w).take n).flatMap wordBytes) := by
  cases p with
  | some p => exact selected_kept hs hp len bound
  | none =>
    intro d t run
    obtain ⟨k, ht, hd, hv⟩ := KeptRun.ofReplayAllocated (hash_replay hs ws bound) run
    refine ⟨k, ht, hd, fun w hw n hn => ?_⟩
    have eq : ws.map w = ws.map (hints s) := List.map_congr_left fun i hi => k.agrees hw i (bound i hi)
    rw [singleton_take hp hn len, eq, hv w hw]

attribute [local irreducible] KeptRun

/-- One entry gives the record of the claim of its leaf, at the level word zero where it repeats the entry before it. -/
private theorem entry_values {s : Builder} (hs : Allocated s) (p : Universal.Merkle.Pool) (before : Val × Val)
    (rows : List (Val × Val)) (cells : List (Word × List Word × Val)) {rep : Val} (e : Universal.Merkle.Entry)
    (hrep : ValBound rep s) (hrepv : ∀ w, Agrees w s → eval w rep = bitE e.repeat) {rowWords : OneHot}
    {pl : Option Plan} {n : ℕ} (hp : ScheduleBound rowWords pl s) (len : e.path.leaf.length = n)
    (planv : ∀ w, Agrees w s → ScheduleReads w rowWords n pl) {leafLevel : Val} {L : E}
    (hlevel : ValBound leafLevel s) (hlevelv : ∀ w, Agrees w s → eval w leafLevel = L)
    {fold : List Word → Build Val} (hfold : ∀ ws, @KeepsPorts allocatedKept _ (fold ws)) :
    KeptRun s (do
        let index ← Word.free e.path.leafIndex.toUInt64
        let row ← leaf e.path rowWords
        assertEqIf rep (.ofWord index) before.1
        let value ← mux rep before.2 (← fold row)
        let p ← p.give ⟨← hashPrefix pl row, .ofWord index, ← (← (Val.constant 1).add rep).mul leafLevel⟩
        return (p, (Val.ofWord index, value), rows ++ [(Val.ofWord index, value)], cells ++ [(index, row, rep)]))
      fun st t => Allocated t ∧ ∃ g, st.1 = {p with gives := p.gives.push g} ∧ PackedBound g t ∧
        ∀ w, Agrees w t → hintOf (valPair w g) = entryHint L.c0.lane e := by
  simp only [Universal.Merkle.Pool.give, bind_assoc, pure_bind]
  refine KeptRun.bind (KeptRun.ofReplayAllocated (free_replay hs _)) fun index t₁ k₁ ⟨h₁, hi₁, ni⟩ => ?_
  refine KeptRun.bind (leaf_kept h₁ e.path rowWords) fun row t₂ k₂ ⟨h₂, hlen, hrb, hrv⟩ => ?_
  refine KeptRun.bind (KeptRun.ofAllocated (assertEqIf_ports (inv := allocatedKept) _ _ _) h₂) fun _ t₃ k₃ h₃ => ?_
  refine KeptRun.bind (KeptRun.ofAllocated (hfold row) h₃) fun _ t₄ k₄ h₄ => ?_
  refine KeptRun.bind (KeptRun.ofAllocated (mux_ports (inv := allocatedKept) _ _ _) h₄) fun _ t₅ k₅ h₅ => ?_
  have k₂₅ := k₃.trans (k₄.trans k₅)
  refine KeptRun.bind (hashPrefix_kept h₅ (hp.grow (k₁.trans (k₂.trans k₂₅)).size)
    hlen fun i hi => (hrb i hi).trans_le k₂₅.size)
    fun d t₆ k₆ ⟨h₆, hd⟩ => ?_
  have k₀₆ := k₁.trans (k₂.trans (k₂₅.trans k₆))
  refine KeptRun.bind (KeptRun.ofReplayAllocated (add_value h₆ (Val.constant 1) rep (constant_bound 1 t₆)
    (valBound_grow hrep k₀₆.size))) fun r₁ t₇ k₇ ⟨h₇, hr₁, hr₁v⟩ => ?_
  refine KeptRun.bind (KeptRun.ofReplayAllocated (mul_value h₇ r₁ leafLevel hr₁
    (valBound_grow hlevel (k₀₆.trans k₇).size))) fun lv t₈ k₈ ⟨h₈, hlv, hlvv⟩ => ?_
  refine KeptRun.bind (record_kept h₈ (c := ⟨d, .ofWord index, lv⟩)
    (fun i hi => (hd.1 i hi).trans_le (k₇.trans k₈).size)
    (ofWord_bound h₈ (hi₁.trans_le ((k₂.trans (k₂₅.trans k₆)).trans (k₇.trans k₈)).size)) hlv)
    fun g t₉ k₉ ⟨h₉, hg, hgv⟩ => KeptRun.pure ⟨h₉, g, rfl, hg, fun w hw => ?_⟩
  have w₈ := k₉.agrees hw
  have w₀ := (k₀₆.trans k₇).agrees (k₈.agrees w₈)
  have digest : d.map w = keccak256 (e.path.leaf.flatMap K.toBytes) := by
    have pn := planv w w₀
    have fits : n ≤ rowWords.high := hp.high pn
    have w₆ := k₇.agrees (k₈.agrees w₈)
    rw [hd.2 w w₆ n pn, hrv w (k₂₅.agrees (k₆.agrees w₆)), ← List.map_take, raw_take len fits, List.flatMap_map]
    rfl
  have index : (eval w (Val.ofWord index)).c0.lane = e.path.leafIndex.toUInt64 :=
    (congrArg K.lane (congrArg E.c0 (ofWord_eval w (base_reads h₉ hw).1 index))).trans
      (ni w ((k₂.trans (k₂₅.trans k₆)).agrees (k₇.agrees (k₈.agrees w₈))))
  have level : (eval w lv).c0.lane = if e.repeat then 0 else L.c0.lane := by
    rw [hlvv w w₈, hr₁v w (k₈.agrees w₈), eval_constant, hrepv w w₀, hlevelv w w₀]
    cases e.repeat
    · simp [bitE]
    · simp only [bitE, ↓reduceIte, CharTwo.add_self_eq_zero, zero_mul]
      rfl
  rw [hgv w hw, digest, index, level]
  rfl

/-- At the recorded values an opening gives one record for each entry and takes the record of the root. A first entry
gives the claim of its leaf at the level word of the height that the one-hot reads, times the activity bit. -/
theorem opening_values {s : Builder} (hs : Allocated s) {pool : Universal.Merkle.Pool}
    (hpool : HashPool.PoolBound pool s) {tree : Universal.Merkle.Tree} {queries : List Val}
    {es : List Universal.Merkle.Entry} {rowWords : OneHot} {fold : List Word → Build Val}
    (hfold : ∀ ws, @KeepsPorts allocatedKept _ (fold ws)) (hroot : Bounded tree.root s)
    (hactive : ValBound tree.active s) (hheight : OneHotBound tree.height s) {height : ℕ}
    (reads : OneHotReads (hints s) tree.height height)
    (bit : eval (hints s) tree.active = 0 ∨ eval (hints s) tree.active = 1)
    (first : ∀ e ∈ es.head?, e.repeat = false)
    (hrow : OneHotBound rowWords s) {n : ℕ} (rowAt : OneHotReads (hints s) rowWords n)
    (lengths : ∀ e ∈ es, e.path.leaf.length = n)
    {leafLevel top : K} (hleaf : Universal.Merkle.level tree.number height = some leafLevel)
    (htop : Universal.Merkle.level tree.number 0 = some top) :
    KeptRun s (opening pool tree queries es rowWords fold) fun r b =>
      r.2.nodes = pool.nodes ∧ r.2.units = pool.units ∧ HashPool.PoolBound r.2 b ∧
      hintsAt b r.2.gives = hintsAt s pool.gives ++
        es.map (entryHint (if eval (hints s) tree.active = 1 then leafLevel.lane else 0)) ∧
      hintsAt b r.2.takes = hintsAt s pool.takes ++
        [⟨tree.root.map (hints s), 0, if eval (hints s) tree.active = 1 then top.lane else 0⟩] := by
  have active (w : Word → UInt64) (hw : Agrees w s) (x : K) :
      eval w tree.active * ofK x = if eval (hints s) tree.active = 1 then ofK x else 0 := by
    rw [eval_agrees hactive hw]
    rcases bit with e | e <;> simp [e]
  have old (b : Builder) (k : Keeps s b) (rs : Array (Val × Val)) (hr : ∀ r ∈ rs, PackedBound r s) :
      hintsAt b rs = hintsAt s rs :=
    List.map_congr_left fun r hr' => by
      have hr := hr r (Array.mem_def.mpr hr')
      rw [eval_agrees hr.1 k.hints, eval_agrees hr.2 k.hints]
  unfold opening
  refine KeptRun.bind (KeptRun.ofGuard _) fun _ t₀ _ ⟨e₀, hne, hlen⟩ => ?_
  subst t₀
  refine KeptRun.bind (KeptRun.ofOption _) fun levels t₁ _ ⟨e₁, hlv⟩ => ?_
  subst t₁
  obtain ⟨hdepth, rfl⟩ := LeafClaims.levels_eq hlv
  have lo := reads.1
  have hi := reads.2.1
  have bounds := hdepth height (List.mem_range'_1.mpr ⟨lo, hi⟩)
  have hleaf' : HashPool.Encoding.field.level tree.number height = leafLevel := by
    rw [show Universal.Merkle.level tree.number height = some (HashPool.Encoding.field.level tree.number height) by
      simp [Universal.Merkle.level, HashPool.Encoding.field, bounds.1,
        show tree.number < 2147483648 from bounds.2]] at hleaf
    exact Option.some.inj hleaf
  refine KeptRun.bind (KeptRun.ofReplayAllocated (select_kept hs _ _ hheight (fun x hx => ?_) (by simp)
    (by simp only [ne_eq, List.map_eq_nil_iff, List.range'_eq_nil_iff]; omega)))
    fun sel t₂ k₂ ⟨h₂, hsel, hselv⟩ => ?_
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact constant_bound _ s
  refine KeptRun.bind (KeptRun.ofReplayAllocated (mul_value h₂ _ _ (valBound_grow hactive k₂.size) hsel))
    fun lvl t₃ k₃ ⟨h₃, hlvl, hlvlv⟩ => ?_
  have hL (w : Word → UInt64) (hw : Agrees w t₃) :
      eval w lvl = if eval (hints s) tree.active = 1 then ofK leafLevel else 0 := by
    have ws := (k₂.trans k₃).agrees hw
    have one := (reads.agrees hheight ws).2.2
    have sum : (tree.height.entries.map (eval w)).sum = 1 := by
      rw [one, indicator_sum, ite_eq_left_iff.mpr fun h => absurd (by omega) h]
    rw [hlvlv w hw, hselv w (k₃.agrees hw) sum, weighted_indicator w _ _ (height - tree.height.low)
      (by rw [one]; simp) (by simp; omega), List.getElem_map, List.getElem_range', Nat.one_mul,
      Nat.add_sub_cancel' lo, eval_constant, hleaf', active w ws]
  have kept : KeptRun t₃ (booleans ((es.drop 1).map (·.repeat))) fun r t => Allocated t ∧
      ∃ ids : List Word, r = ids.map Val.ofWord ∧ ids.length = ((es.drop 1).map (·.repeat)).length ∧
        (∀ i ∈ ids, i < t.values.size) ∧ ∀ w, Agrees w t → ids.map w = ((es.drop 1).map (·.repeat)).map
          fun b => if b then 1 else 0 := by
    obtain ⟨_, _, run, hb, kb, hB, -⟩ := booleans_honest h₃ ((es.drop 1).map (·.repeat)) (pre := fun _ => True)
    unfold KeptRun
    intro _ _ run'
    rw [run] at run'
    cases run'
    exact ⟨kb, hb, hB⟩
  refine KeptRun.bind kept fun reps t₄ k₄ ⟨h₄, ids, hids, hidl, hidb, hidv⟩ => ?_
  subst hids
  have bits := LeafClaims.repeats_read h₄ es ids first hidb fun w hw => by rw [hidv w hw, List.map_map]; rfl
  have snd : ((Val.constant 0 :: ids.map Val.ofWord).zip es).map Prod.snd = es :=
    List.map_snd_zip (by simp only [List.length_cons, List.length_map, hidl, List.length_drop]; omega)
  have k₀₄ := k₂.trans (k₃.trans k₄)
  refine KeptRun.bind (KeptRun.ofReplayAllocated (prepare_replay h₄ (hrow.grow k₀₄.size)))
    fun pl tp kp ⟨htp, hp, hpv⟩ => ?_
  refine KeptRun.bind (KeptRun.foldlM _ _ _ (fun done st t => Allocated t ∧ ∃ gs : List (Val × Val),
      st.1 = {pool with gives := pool.gives ++ gs.toArray} ∧ (∀ g ∈ gs, PackedBound g t) ∧
      ∀ w, Agrees w t → gs.map (fun g => hintOf (valPair w g)) =
        done.map fun x => entryHint (if eval (hints s) tree.active = 1 then ofK leafLevel else 0 : E).c0.lane x.2)
    ⟨htp, [], by simp, by simp, fun _ _ => rfl⟩ fun done x rest st q hxs kq ⟨hq, gs, hst, hgb, hgv⟩ => ?_)
    fun st t₅ k₅ ⟨h₅, gs, hst, hgb, hgv⟩ => ?_
  · obtain ⟨rep, e⟩ := x
    obtain ⟨p, before, rows, cells⟩ := st
    have hx : (rep, e) ∈ (Val.constant 0 :: ids.map Val.ofWord).zip es := by rw [hxs]; simp
    obtain ⟨hrb, hrv⟩ := bits _ hx
    refine (entry_values hq p before rows cells e (valBound_grow hrb (kp.trans kq).size)
      (fun w hw => hrv w ((kp.trans kq).agrees hw)) (hp.grow kq.size) (lengths e (List.of_mem_zip hx).2)
      (fun w hw => hpv w (kq.agrees hw) n (rowAt.agrees hrow ((k₀₄.trans (kp.trans kq)).agrees hw)))
      (valBound_grow hlvl (k₄.trans (kp.trans kq)).size)
      (fun w hw => hL w ((k₄.trans (kp.trans kq)).agrees hw)) hfold).imp fun st' t kt ⟨ht, g, hst', hg, hgv'⟩ =>
        ⟨ht, gs ++ [g], ?_, fun y hy => ?_, fun w hw => ?_⟩
    · dsimp only at hst
      rw [hst', hst]
      simp
    · rcases List.mem_append.mp hy with hy | hy
      · exact (hgb y hy).grow kt.size
      · rw [List.mem_singleton.mp hy]
        exact hg
    · rw [List.map_append, List.map_append, hgv w (kt.agrees hw), List.map_singleton, List.map_singleton,
        hgv' w hw]
  obtain ⟨p, before, rows, cells⟩ := st
  dsimp only at hst
  subst hst
  refine KeptRun.bind (KeptRun.ofOption _) fun top' t₆ _ ⟨e₆, htop'⟩ => ?_
  subst t₆
  rw [htop, Option.some.injEq] at htop'
  subst htop'
  have k₀₅ : Keeps s t₅ := k₀₄.trans (kp.trans k₅)
  refine KeptRun.bind (KeptRun.ofReplayAllocated (mul_value h₅ _ _ (valBound_grow hactive k₀₅.size)
    (constant_bound _ t₅))) fun lv t₇ k₇ ⟨h₇, hlv, hlvv⟩ => ?_
  simp only [Universal.Merkle.Pool.take, bind_assoc, pure_bind]
  refine KeptRun.bind (record_kept h₇ (c := ⟨tree.root, .constant 0, lv⟩)
    (fun i hi => (hroot i hi).trans_le (k₀₅.trans k₇).size) (constant_bound 0 t₇) hlv)
    fun rec t₈ k₈ ⟨h₈, hrb, hrv⟩ => ?_
  refine KeptRun.bind (KeptRun.ofPorts (shuffle_ports (inv := valuesKept) _ _)) fun moved t₉ k₉ _ => ?_
  have ports : @KeepsPorts valuesKept _ ((moved.zip queries).mapM fun ((index, value), query) => do
      index.assertEq query
      return value) := by
    let _ : BuilderInvariant := valuesKept
    change PortsKept (m := Build) _
    repeat port_step
  refine KeptRun.bind (KeptRun.ofPorts ports) fun values t₁₀ k₁₀ _ => ?_
  have k₈₁₀ := k₉.trans k₁₀
  have k₅₁₀ := k₇.trans (k₈.trans k₈₁₀)
  have k₀₁₀ := k₀₅.trans k₅₁₀
  refine KeptRun.pure ⟨rfl, rfl, ⟨fun r hr => ?_, fun r hr => ?_⟩, ?_, ?_⟩
  · rcases Array.mem_append.mp hr with hr | hr
    · exact (hpool.1 r hr).grow k₀₁₀.size
    · exact (hgb r (List.mem_toArray.mp hr)).grow k₅₁₀.size
  · rcases Array.mem_push.mp hr with hr | rfl
    · exact (hpool.2 r hr).grow k₀₁₀.size
    · exact hrb.grow k₈₁₀.size
  · have split : hintsAt t₁₀ (pool.gives ++ gs.toArray) =
        hintsAt t₁₀ pool.gives ++ gs.map fun g => hintOf (valPair (hints t₁₀) g) := by
      simp [hintsAt]
    have lane : (if eval (hints s) tree.active = 1 then ofK leafLevel else 0 : E).c0.lane =
        if eval (hints s) tree.active = 1 then leafLevel.lane else 0 := by
      split <;> rfl
    rw [split, old t₁₀ k₀₁₀ _ hpool.1, hgv _ k₅₁₀.hints, lane]
    conv_rhs => rw [← snd]
    rw [List.map_map]
    rfl
  · have split : hintsAt t₁₀ (pool.takes.push rec) =
        hintsAt t₁₀ pool.takes ++ [hintOf (valPair (hints t₁₀) rec)] := by
      simp [hintsAt]
      rfl
    rw [split, old t₁₀ k₀₁₀ _ hpool.2, hrv _ k₈₁₀.hints, ← Bounded.map_hints hroot k₀₁₀.hints, eval_constant,
      hlvv _ (k₈.trans k₈₁₀).hints, eval_constant, active _ k₀₁₀.hints]
    split <;> rfl

end VerifierCircuit.Proof
