module

public import VerifierCircuit.Proof.LeafSelectedChecked
public import VerifierCircuit.Proof.MerkleHonestSteps
public import VerifierCircuit.Proof.WhirLevelULadderReplay
public import VerifierCircuit.Proof.SizesUBaseReplay
public import VerifierCircuit.Proof.FinishRecording
import Batteries.Control.Lemmas
import Mathlib.Data.List.Chain
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-! # Replay of the selected leaf hash

The preparation of a plan and the hash of a selected row prefix succeed for any hints at bounded inputs
(`prepare_replay`, `selected_replay`, `hashPrefix_replay`). With the constraint readings of `LeafSelectedChecked`,
this gives the checked runs (`prepare_checked`, `selected_checked`, `hashPrefix_checked`). At each assignment that
satisfies the constraints, the digest is the Keccak hash of the first `n` words of the row. `leaf_replay` reads the
words of a leaf as its path padded with zeros (`raw`).

A switched-off recording can have unsatisfied joins before the hash, so the checked run does not apply in its
builder. `HintFrame.transfer` replays a hint-stable action in a copy of the builder that has the same values and pins
but no constraints and no joins. The checked run holds in this copy, and its reading carries back to each assignment
that agrees with the end of the run (`selected_hints`).
-/

@[expose] public section

namespace VerifierCircuit.Proof.LeafSelected

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Merkle (Block Plan flag threshold planBlock buildPlan inputAt fixEnd Acc round
  hashSelected prepare hashPrefix leaf)

/-! ## Total replay for arbitrary hint recordings -/

theorem BlockBound.grow {b : Block} {s t : Builder} (h : BlockBound b s)
    (g : s.values.size ≤ t.values.size) : BlockBound b t :=
  ⟨valBound_grow h.1 g, valBound_grow h.2.1 g, valBound_grow h.2.2 g⟩

theorem PlanBound.grow {o : OneHot} {p : Plan} {s t : Builder} (h : PlanBound o p s)
    (g : s.values.size ≤ t.values.size) : PlanBound o p t :=
  ⟨h.1, h.2.1, h.2.2.1.grow g, listBound_grow h.2.2.2.1 g, fun b hb => (h.2.2.2.2 b hb).grow g⟩

theorem laneGate_replay {s : Builder} (hs : Allocated s) {m c : Val} {x : Word}
    (hm : ValBound m s) (hx : x < s.values.size) (hc : ValBound c s) :
    Replay s (laneGate m x c) (fun y t => y < t.values.size) := by
  unfold laneGate
  refine (limbs_replay hs _ hm).bind fun a t ht st ha => ?_
  refine (limbs_replay ht _ (hc.lift st)).bind fun b u hu tu hb => ?_
  have word : Bounded #v[x,0,0] u := ofWord_bound hu (hx.trans_le (st.trans tu).size) _ rfl
  refine (gate_replay hu a _ b (ha.lift tu) word hb).bind fun d v hv _ hd => ?_
  exact Replay.pure hv (hd.1 _ (by simp))

theorem inputAt_replay {s : Builder} (hs : Allocated s) {o : OneHot} {p : Plan} (hp : PlanBound o p s)
    {row : List Word} (hr : ∀ x ∈ row, x < s.values.size) {b : Block} (hb : BlockBound b s)
    (i : Nat) (j : Fin 17) : Replay s (inputAt p row b i j) (fun y t => y < t.values.size) := by
  have ho : OneHotBound p.o s := hp.1.symm ▸ hp.2.2.1
  have hx := word_bound hs hr (17*i+j.val)
  simp only [inputAt]
  split
  · exact Replay.pure hs hx
  split
  · refine (limbs_replay hs _ ?_).bind fun a t ht _ ha => Replay.pure ht (ha _ (by simp))
    split
    · exact hb.2.2
    · exact flag_bound ho _
  · refine laneGate_replay hs ?_ hx ?_
    · split
      · exact flag_bound ho _
      · exact ListBound.getD hp.2.2.2.1 _ (constant_bound _ _)
    · split
      · exact hb.2.2
      · exact flag_bound ho _

theorem inputs_replay {s : Builder} (hs : Allocated s) {o : OneHot} {p : Plan} (hp : PlanBound o p s)
    {row : List Word} (hr : ∀ x ∈ row, x < s.values.size) {b : Block} (hb : BlockBound b s)
    (i : Nat) : Replay s ((Vector.finRange 17).mapM (inputAt p row b i)) Bounded := by
  refine (Replay.vector (Replay.mapM _ (fun y t => y < t.values.size) (fun h g => h.trans_le g)
    _ hs ?_)).imp fun _ _ _ _ h => h.2
  intro j _ t ht st
  exact inputAt_replay ht (hp.grow st) (fun x hx => (hr x hx).trans_le st) (hb.grow st) i j

theorem fixEnd_replay {s : Builder} (hs : Allocated s) (p : Plan) {b : Block} (hb : BlockBound b s)
    (i : Nat) {v : Vector Word 17} (hv : Bounded v s) : Replay s (fixEnd p b i v) Bounded := by
  unfold fixEnd
  split
  · refine (laneGate_replay hs (constant_bound _ _) (hv _ (by simp)) hb.2.1).bind fun z t ht st hz => ?_
    refine Replay.pure ht fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [Vector.getElem_toList, Vector.getElem_set]
    split
    · exact hz
    · exact hv.lift st _ (by simp)
  · exact Replay.pure hs hv

def PrevBound (a : Option Lanes) (s : Builder) := ∀ l, a = some l → Bounded l s

theorem absorb_replay {s : Builder} (hs : Allocated s) {a : Option Lanes} (ha : PrevBound a s)
    {v : Vector Word 17} (hv : Bounded v s) : Replay s (Merkle.absorbBlock a v) Bounded :=
  (HashBlocks.absorb_values hs ha hv).imp fun _ _ _ _ h => h.1

def AccBound (a : Acc) (s : Builder) :=
  PrevBound a.1 s ∧ ValBound a.2.1 s ∧ ValBound a.2.2 s

theorem lo_bound {l : Lanes} {s : Builder} (h : Bounded l s) :
    ValBound (.fromLimbs #v[l[0],l[1],l[2]]) s := by
  rintro _ ⟨⟩ i hi
  simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> exact h _ (by simp)

theorem round_replay {s : Builder} (hs : Allocated s) {o : OneHot} {p : Plan} (hp : PlanBound o p s)
    {row : List Word} (hr : ∀ x ∈ row, x < s.values.size) {a : Acc} (ha : AccBound a s)
    {b : Block} (hb : BlockBound b s) (i : Nat) :
    Replay s (round p row a (b,i)) AccBound := by
  unfold round
  refine (inputs_replay hs hp hr hb i).bind fun v t ht st hv => ?_
  refine (fixEnd_replay ht p (hb.grow st.size) i hv).bind fun input u hu tu hin => ?_
  have su := st.trans tu
  have prev : PrevBound a.1 u := fun l e => (ha.1 l e).lift su
  refine (absorb_replay hu prev hin).bind fun l r h₀ ur hl => ?_
  have sr := su.trans ur
  have stop := hb.1.lift sr
  refine (mul_replay h₀ _ _ stop (lo_bound hl)).bind fun x r₁ h₁ g₁ hx => ?_
  refine (add_replay h₁ _ _ (ha.2.1.lift (sr.trans g₁)) hx).bind fun low r₂ h₂ g₂ hlow => ?_
  have rr₂ := g₁.trans g₂
  have high := ofWord_bound h₂ (hl.lift rr₂ l[3] (by simp))
  refine (mul_replay h₂ _ _ (stop.lift rr₂) high).bind fun y r₃ h₃ g₃ hy => ?_
  refine (add_replay h₃ _ _ (ha.2.2.lift (sr.trans (rr₂.trans g₃))) hy).bind fun z r₄ h₄ g₄ hz => ?_
  refine Replay.pure h₄ ⟨?_, hlow.lift (g₃.trans g₄), hz⟩
  rintro _ ⟨⟩
  exact hl.lift (rr₂.trans (g₃.trans g₄))

theorem digest_replay {s : Builder} (hs : Allocated s) {a b : Val}
    (ha : ValBound a s) (hb : ValBound b s) : Replay s (Spec.VerifierCircuit.Merkle.digest (a,b)) Bounded := by
  unfold Spec.VerifierCircuit.Merkle.digest
  refine (limbs_replay hs a ha).bind fun x t ht st hx => ?_
  refine (limbs_replay ht b (hb.lift st)).bind fun y u hu tu hy => ?_
  refine Replay.pure hu fun i hi => ?_
  simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact hx.lift tu _ (by simp)
  · exact hx.lift tu _ (by simp)
  · exact hx.lift tu _ (by simp)
  · exact hy _ (by simp)

/-- The recorder is total even before a caller proves the structural row length. -/
theorem selected_replay_bound {s : Builder} (hs : Allocated s) {o : OneHot} {p : Plan}
    (hp : PlanBound o p s) {row : List Word} (hr : ∀ x ∈ row, x < s.values.size) :
    Replay s (hashSelected p row) Bounded := by
  have initial : AccBound start s := ⟨(fun _ h => nomatch h), constant_bound _ _, constant_bound _ _⟩
  unfold hashSelected
  refine (Replay.listFold p.blocks.zipIdx start hs initial ?_).bind fun a t ht _ ha =>
    digest_replay ht ha.2.1 ha.2.2
  rintro ⟨b,i⟩ mem t ht st a ha
  have planT := hp.grow st
  exact round_replay ht planT (fun x hx => (hr x hx).trans_le st) ha
    (planT.2.2.2.2 b (List.fst_mem_of_mem_zipIdx mem)) i

/-- The allocation proof is independent of the selector interpretation. -/
theorem selected_replay : SelectedReplay := by
  intro s o p row hs hp _ hr
  exact selected_replay_bound hs hp hr

theorem selected_checked {s : Builder} {o : OneHot} {p : Plan} {row : List Word}
    (hs : Allocated s) (hp : PlanBound o p s) (len : row.length = o.high) (hr : ∀ j ∈ row, j < s.values.size) :
    Checked s (hashSelected p row) Bounded
      (fun w d => ∀ n, PlanReads w n p → d.map w = keccak256 (((row.map w).take n).flatMap wordBytes)) :=
  selected_checked_of selected_replay selected_reads hs hp len hr

/-- Only the recording hints use zero extension. -/
def raw (H : ℕ) (xs : List K) : List K := (List.range H).map fun j => xs.getD j 0

@[simp] theorem raw_length (H : ℕ) (xs : List K) : (raw H xs).length = H := by simp [raw]

theorem raw_take {xs : List K} {n H : ℕ} (len : xs.length = n) (fits : n ≤ H) :
    (raw H xs).take n = xs := by
  refine List.ext_getElem (by simp [len, Nat.min_eq_left fits]) fun j h₁ h₂ => ?_
  simp only [raw, List.getElem_take, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]

theorem leaf_raw (path : LeanVM.Protocol.Compile.Opening) (o : OneHot) :
    leaf path o = (raw o.high path.leaf).mapM fun k => Word.free k.lane := by
  unfold leaf raw
  rw [List.mapM_map]
  congr 1
  funext j
  simp only [Function.comp_apply, List.getD_eq_getElem?_getD]
  cases path.leaf[j]? <;> rfl

def ScheduleBound (o : OneHot) (q : Option Plan) (s : Builder) : Prop :=
  match q with
  | none => o.low = o.high
  | some p => PlanBound o p s

def ScheduleReads (w : Word → UInt64) (o : OneHot) (n : Nat) : Option Plan → Prop
  | none => OneHotReads w o n
  | some p => PlanReads w n p

theorem ScheduleBound.grow {o : OneHot} {q : Option Plan} {s t : Builder} (h : ScheduleBound o q s)
    (g : s.values.size ≤ t.values.size) : ScheduleBound o q t := by
  cases q with
  | none => exact h
  | some p => exact PlanBound.grow h g

theorem ScheduleBound.high {o : OneHot} {q : Option Plan} {s : Builder} (h : ScheduleBound o q s)
    {w : Word → UInt64} {n : ℕ} (reads : ScheduleReads w o n q) : n ≤ o.high := by
  cases q with
  | none => exact OneHotReads.high reads
  | some p =>
    change PlanBound o p s at h
    change PlanReads w n p at reads
    exact h.1 ▸ reads.1.high

theorem prepare_checked {s : Builder} (hs : Allocated s) {o : OneHot} (ho : OneHotBound o s) :
    Checked s (Spec.VerifierCircuit.Universal.Merkle.prepare o) (ScheduleBound o)
      (fun w q => ∀ n, OneHotReads w o n → ScheduleReads w o n q) := by
  unfold Spec.VerifierCircuit.Universal.Merkle.prepare
  split
  · exact Checked.pure hs ‹o.low = o.high› (fun _ _ _ h => h)
  · refine Checked.seq (plan_checked hs ho) fun p t ht _ hp => ?_
    exact Checked.pure ht hp fun _ _ h => h

theorem singleton_take {w : Word → UInt64} {o : OneHot} {n : Nat}
    (fixed : o.low = o.high) (read : OneHotReads w o n)
    {row : List Word} (len : row.length = o.high) : (row.map w).take n = row.map w := by
  apply List.take_of_length_le
  rw [List.length_map, len, ← fixed]
  exact read.1

theorem hashPrefix_checked {s : Builder} (hs : Allocated s)
    {o : OneHot} {q : Option Plan} (hq : ScheduleBound o q s) {row : List Word}
    (len : row.length = o.high) (hr : ∀ j ∈ row, j < s.values.size) :
    Checked s (hashPrefix q row) Bounded (fun w d => ∀ n, ScheduleReads w o n q →
      d.map w = keccak256 (((row.map w).take n).flatMap wordBytes)) := by
  cases q with
  | some p => exact selected_checked hs hq len hr
  | none =>
    refine Checked.ofReplay ((hash_replay hs row hr).imp fun _ _ _ _ h => h.1) fun w base => ?_
    refine (hash_reads w base row).imp fun d hd n read => ?_
    rw [singleton_take hq read len, hd]

/-- Hint reading needs no starting constraint satisfaction. In particular a switched-off
recording can have unsatisfied joins before the selected hash. -/
def SelectedLeafValue : Prop :=
  ∀ {s t : Builder} {o : OneHot} {p : Plan} {row : List Word} {d : Digest},
    Allocated s → PlanBound o p s → row.length = o.high → (∀ j ∈ row, j < s.values.size) →
    (hashSelected p row).run s = some (d,t) →
    ∀ w, Agrees w t → ∀ n, PlanReads w n p →
      d.map w = keccak256 (((row.map w).take n).flatMap wordBytes)

theorem leaf_replay {s : Builder} (hs : Allocated s) (path : LeanVM.Protocol.Compile.Opening) (o : OneHot) :
    Replay s (leaf path o) (fun ws t => ws.length = o.high ∧ (∀ i ∈ ws, i < t.values.size) ∧
      ∀ w, Agrees w t → ws.map w = (raw o.high path.leaf).map K.lane) := by
  rw [leaf_raw path o]
  refine (replay_list (f := fun k : K => Word.free k.lane)
    (p := fun k i t => i < t.values.size ∧ Names k.lane i t)
    (fun k _ ht => free_replay ht k.lane) (fun e h => ⟨h.1.trans_le e.size, fun w hw => h.2 w (e.agrees hw)⟩)
    _ hs).imp ?_
  intro ws t _ _ h
  refine ⟨h.length_eq.symm.trans (raw_length _ _), fun i hi => ?_, fun w hw => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
    exact (h.get (by rwa [h.length_eq]) hj).1
  · refine List.ext_getElem (by simp [h.length_eq]) fun j hj hk => ?_
    simp only [List.getElem_map]
    exact (h.get (by simpa using hk) (by simpa using hj)).2 w hw

private def maskVal (w : Word → UInt64) (p : List Val × Val) := (p.1.map (eval w), eval w p.2)
private def maskStep (w : Word → UInt64) (p : List E × E) (x : Val) :=
  ((p.2 + eval w x) :: p.1, p.2 + eval w x)

private theorem sums_replay (xs : List Val) {s : Builder} (hs : Allocated s) (hx : ListBound xs s)
    (p : List Val × Val) (hp : ListBound p.1 s ∧ ValBound p.2 s) :
    Replay s (xs.foldlM (fun (m, a) x => do
        let b ← a.add x
        return (b :: m, b)) p)
      (fun r t => ListBound r.1 t ∧ ValBound r.2 t ∧
        ∀ w, Agrees w t → maskVal w r = xs.foldl (maskStep w) (maskVal w p)) := by
  induction xs generalizing s p with
  | nil => exact Replay.pure hs ⟨hp.1, hp.2, fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨m, a⟩ := p
    rw [List.foldlM_cons, bind_assoc]
    refine (add_value hs a x hp.2 (hx x List.mem_cons_self)).bind fun b t ht st ⟨hb, hv⟩ => ?_
    rw [pure_bind]
    refine (ih ht (fun y hy => (hx y (List.mem_cons_of_mem _ hy)).lift st) (b :: m, b)
      ⟨fun y hy => ?_, hb⟩).imp fun r u _ tu h => ⟨h.1, h.2.1, fun w hw => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hb
      · exact (hp.1 y hy).lift st
    · rw [h.2.2 w hw, List.foldl_cons]
      simp only [maskVal, maskStep, List.map_cons, hv w (tu.agrees hw)]

theorem mask_hints {s : Builder} (hs : Allocated s) {o : OneHot} (ho : OneHotBound o s) :
    Replay s o.mask (fun m t => ListBound m t ∧ ∀ w, Agrees w t → ∀ n, OneHotReads w o n →
      m.map (eval w) = (List.range o.high).map fun j => if j < n then 1 else 0) := by
  unfold OneHot.mask
  refine (sums_replay (o.entries.drop 1).reverse hs
    (fun x hx => ho x (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
    ([], .constant 0) ⟨by simp [ListBound], constant_bound _ _⟩).bind fun p t ht _ ⟨hm, _, h⟩ => ?_
  refine Replay.pure ht ⟨fun x hx => ?_, fun w hw n hn => ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · obtain rfl := List.eq_of_mem_replicate h
      exact constant_bound _ _
    · exact hm x h
  · have key : (o.entries.drop 1).reverse.foldl (maskStep w) (maskVal w ([], Val.constant 0)) =
        (suffixSums ((o.entries.map (eval w)).drop 1), ((o.entries.map (eval w)).drop 1).sum) := by
      rw [← foldl_sums, ← List.map_drop, ← List.map_reverse, List.foldl_map]
      simp only [maskVal, List.map_nil, eval_constant]
      rfl
    have eq := congrArg Prod.fst ((h w hw).trans key)
    obtain ⟨lo, hi, he⟩ := hn
    have top : o.low + (o.entries.length - 1) = o.high := by unfold OneHot.high; omega
    simp only [maskVal] at eq
    rw [List.map_append, List.map_replicate, eval_constant, eq, he,
      mask_of_indicator _ _ _ (by omega), top, Nat.add_sub_cancel' lo]

/-- The shared selector plan is constructed once, including its hint equations. -/
theorem plan_replay {s : Builder} (hs : Allocated s) {o : OneHot} (ho : OneHotBound o s) :
    Replay s (buildPlan o) (fun p t => PlanBound o p t ∧
      ∀ w, Agrees w t → ∀ n, OneHotReads w o n → PlanReads w n p) := by
  unfold buildPlan
  refine (mask_hints hs ho).bind fun m t ht st ⟨hm, hv⟩ => ?_
  let R := fun i b u => BlockBound b u ∧ ∀ w, Agrees w u → ∀ n, OneHotReads w o n →
    m.map (eval w) = (List.range o.high).map (fun j => if j < n then 1 else 0) → BlockReads w n i b
  refine (Replay.mapM₂ (P := R) _ ht ?_ ?_).bind fun bs u hu tu hb => ?_
  · intro i b a c h e
    exact ⟨⟨h.1.1.lift e, h.1.2.1.lift e, h.1.2.2.lift e⟩, fun w hw => h.2 w (e.agrees hw)⟩
  · intro i _ a ha ta
    unfold planBlock
    have hma := listBound_grow hm ta
    refine (add_value ha _ _ (threshold_bound hma _) (threshold_bound hma _)).bind fun x b hb ab hx => ?_
    refine (mul_value hb _ _ hx.1 (constant_bound _ _)).bind fun y c hc bc hy => ?_
    refine (add_value hc _ _ (flag_bound (ho.grow (((st.size.trans ta).trans ab.size).trans bc.size)) _)
      hy.1).bind fun z d hd cd hz => ?_
    refine Replay.pure hd ⟨⟨hx.1.lift (bc.trans cd), hy.1.lift cd, hz.1⟩, fun w hw n hn mask => ?_⟩
    have sx : eval w x = stop n i := by
      rw [hx.2 w ((bc.trans cd).agrees hw)]
      exact congrArg₂ (· + ·) (threshold_reads mask hn.high _) (threshold_reads mask hn.high _)
    have sy := hy.2 w (cd.agrees hw)
    rw [sx, eval_constant] at sy
    refine ⟨sx, sy, ?_⟩
    change eval w z = _
    rw [hz.2 w hw, sy]
    exact congrArg (· + _) (flag_reads hn (17*i+16))
  · refine Replay.pure hu ⟨⟨rfl, hb.length_eq.symm.trans List.length_range, ho.grow (st.trans tu).size,
      listBound_grow hm tu.size, fun b h => ?_⟩, fun w hw n hn =>
        ⟨hn, hv w (tu.agrees hw) n hn, hb.imp fun _ _ h => h.2 w hw n hn (hv w (tu.agrees hw) n hn)⟩⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
    exact (hb.get (by rwa [hb.length_eq]) hj).1

theorem prepare_replay {s : Builder} (hs : Allocated s) {o : OneHot} (ho : OneHotBound o s) :
    Replay s (Spec.VerifierCircuit.Universal.Merkle.prepare o) (fun q t => ScheduleBound o q t ∧
      ∀ w, Agrees w t → ∀ n, OneHotReads w o n → ScheduleReads w o n q) := by
  unfold Spec.VerifierCircuit.Universal.Merkle.prepare
  split
  · exact Replay.pure hs ⟨‹o.low = o.high›, fun _ _ _ h => h⟩
  · refine (plan_replay hs ho).bind fun p t ht _ hp => ?_
    exact Replay.pure ht hp

theorem hashPrefix_replay {s : Builder} (hs : Allocated s)
    {o : OneHot} {q : Option Plan} (hq : ScheduleBound o q s) {row : List Word}
    (len : row.length = o.high) (hr : ∀ j ∈ row, j < s.values.size) :
    Replay s (hashPrefix q row) Bounded := by
  cases q with
  | some p => exact selected_replay hs hq len hr
  | none => exact (hash_replay hs row hr).imp fun _ _ _ _ h => h.1

namespace HintFrame

def Same (a b : Builder) : Prop := a.values = b.values ∧ a.constants = b.constants

structure Stable {α : Type} (f : Build α) : Prop where
  run : ∀ {s s' : Builder}, Same s s' → ∀ {a t}, f.run s = some (a, t) →
    ∃ t', f.run s' = some (a, t') ∧ Same t t'

variable {α β : Type}

theorem ret (x : α) : Stable (Pure.pure x) := by
  constructor
  intro s s' h a t run
  cases run
  exact ⟨s', rfl, h⟩

theorem seq {f : Build α} {g : α → Build β} (hf : Stable f) (hg : ∀ a, Stable (g a)) :
    Stable (f >>= g) := by
  constructor
  intro s s' h x t run
  rw [StateT.run_bind] at run
  obtain ⟨⟨a, u⟩, first, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨u', left, same⟩ := hf.run h first
  obtain ⟨t', right, same'⟩ := (hg a).run same rest
  exact ⟨t', by simp [left, right], same'⟩

theorem observe {f : Builder → Build α} (eq : ∀ s s', Same s s' → f s = f s')
    (hf : ∀ s, Stable (f s)) : Stable (get >>= f) := by
  constructor
  intro s s' h x t run
  change (f s).run s = _ at run
  rw [eq s s' h] at run
  exact (hf s').run h run

theorem update (f : Builder → Builder) (hf : ∀ a b, Same a b → Same (f a) (f b)) :
    Stable (modify f) := by
  constructor
  intro s s' h a t run
  cases run
  exact ⟨f s', rfl, hf s s' h⟩

theorem fmap {f : Build α} {g : α → β} (hf : Stable f) : Stable (g <$> f) := by
  rw [← bind_pure_comp]
  exact seq hf fun _ => ret _

theorem list {f : α → Build β} (xs : List α) (hf : ∀ a, Stable (f a)) : Stable (xs.mapM f) := by
  induction xs with
  | nil => exact ret _
  | cons a xs ih =>
    rw [List.mapM_cons]
    exact seq (hf a) fun _ => seq ih fun _ => ret _

theorem vector {f : α → Build β} {n : Nat} (xs : Vector α n) (hf : ∀ a, Stable (f a)) :
    Stable (xs.mapM f) := by
  constructor
  intro s s' h a t run
  have eq : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM, Array.toList_mapM]
    rfl
  have hl : (xs.toList.mapM f).run s = some (a.toList, t) := by
    rw [← eq]
    simp only [StateT.run_map, run]
    rfl
  obtain ⟨t', out, same⟩ := (list xs.toList hf).run h hl
  rw [← eq] at out
  simp only [StateT.run_map] at out
  cases run' : (xs.mapM f).run s' with
  | none => simp [run'] at out
  | some pair =>
    obtain ⟨v, u⟩ := pair
    simp [run'] at out
    obtain ⟨ev, rfl⟩ := out
    have va : v = a := Vector.toList_inj.mp ev
    exact ⟨u, by rw [va], same⟩

theorem fold {f : β → α → Build β} (xs : List α) (b : β) (hf : ∀ y a, Stable (f y a)) :
    Stable (xs.foldlM f b) := by
  induction xs generalizing b with
  | nil => exact ret _
  | cons a xs ih =>
    rw [List.foldlM_cons]
    exact seq (hf b a) ih

theorem free (v : UInt64) : Stable (Word.free v) := by
  constructor
  intro s s' h a t run
  cases run
  exact ⟨{s' with values := s'.values.push v, parent := s'.parent.push s'.values.size},
    by rw [h.1]; rfl, congrArg (·.push v) h.1, h.2⟩

theorem pin (v : UInt64) : Stable (Word.constant v) := by
  unfold Word.constant
  refine observe (fun s s' h => by rw [h.2]) fun b => ?_
  split
  · exact ret _
  refine seq (free _) fun i => seq ?_ fun _ => ret _
  apply update
  exact fun a b h => ⟨h.1, congrArg (fun c => c.insert v i) h.2⟩

theorem gate_stable (a b c : Ext) : Stable (gate a b c) := by
  unfold gate
  refine observe (fun s s' h => by rw [h.1]) fun q => ?_
  dsimp only
  split
  · refine seq (free _) fun _ => seq (ret _) fun _ => seq ?_ fun _ => ret _
    apply update
    exact fun _ _ h => h
  · refine seq (vector _ free) fun _ => seq ?_ fun _ => ret _
    apply update
    exact fun _ _ h => h

theorem perm (a : Lanes) : Stable (keccak_f a) := by
  unfold keccak_f
  refine observe (fun s s' h => by rw [h.1, h.2]) fun q => ?_
  dsimp only
  split
  · exact vector _ pin
  refine seq (vector _ free) fun _ => seq ?_ fun _ => ret _
  apply update
  exact fun _ _ h => h

theorem limbs (v : Val) : Stable v.limbs := by
  unfold Val.limbs
  split
  · exact vector _ pin
  split
  · exact ret _
  exact seq (vector _ pin) fun _ => gate_stable ..

theorem add (a b : Val) : Stable (a.add b) := by
  unfold Val.add
  dsimp only
  repeat first
    | with_reducible apply seq | with_reducible apply ret | with_reducible apply fmap
    | with_reducible apply gate_stable | intro _ | split

theorem scale (x : Ext) (k l : E) : Stable (Val.scale x k l) := by
  unfold Val.scale
  split
  · exact ret _
  split
  · exact ret _
  exact seq (limbs _) fun _ => seq (gate_stable ..) fun _ => ret _

theorem mul (a b : Val) : Stable (a.mul b) := by
  unfold Val.mul
  dsimp only
  repeat first
    | with_reducible apply seq
    | with_reducible apply ret
    | with_reducible apply scale
    | with_reducible apply gate_stable
    | with_reducible apply limbs
    | intro _ | split

theorem selected_stable (p : Plan) (row : List Word) : Stable (hashSelected p row) := by
  have one (m : Val) (x : Word) (q : Val) : Stable (laneGate m x q) := by
    unfold laneGate
    exact seq (limbs _) fun _ => seq (limbs _) fun _ => seq (gate_stable ..) fun _ => ret _
  have input (b : Block) (i : Nat) (j : Fin 17) : Stable (inputAt p row b i j) := by
    unfold inputAt
    dsimp only
    split
    · exact ret _
    split
    · exact seq (limbs _) fun _ => ret _
    · exact one ..
  have fixed (b : Block) (i : Nat) (v : Vector Word 17) : Stable (fixEnd p b i v) := by
    unfold fixEnd
    split
    · exact seq (one ..) fun _ => ret _
    · exact ret _
  have mix (v : Vector Word 17) (l : Lanes) (i : Nat) : Stable (Merkle.mix v l i) := by
    unfold Merkle.mix
    dsimp only
    split
    · exact ret _
    · exact seq (add ..) fun _ => seq (limbs _) fun _ => ret _
  have block (s : Option Lanes) (v : Vector Word 17) : Stable (Merkle.absorbBlock s v) := by
    unfold Merkle.absorbBlock
    cases s
    · exact seq (ret _) perm
    · exact seq (fold _ _ (mix _)) perm
  unfold hashSelected round Merkle.digest
  refine seq (fold _ _ fun a x => ?_) fun d => seq (limbs _) fun _ => seq (limbs _) fun _ => ret _
  exact seq (vector _ (input _ _)) fun _ => seq (fixed ..) fun _ => seq (block ..) fun _ =>
    seq (mul ..) fun _ => seq (add ..) fun _ => seq (mul ..) fun _ => seq (add ..) fun _ => ret _

/-- Replay a stable action in a builder with the same values and pins but
no prior constraints or copy edges. This also covers inconsistent hints. -/
theorem transfer {s t : Builder} {f : Build α} {a : α} {B : α → Builder → Prop}
    {P : (Word → UInt64) → α → Prop}
    (stable : Stable f) (hs : Allocated s) (run : f.run s = some (a,t))
    (replay : ∀ s', Allocated s' → s.values = s'.values → Replay s' f B)
    (checked : ∀ s', Allocated s' → s.values = s'.values → Checked s' f B P) :
    ∀ w, Agrees w t → P w a := by
  let q : Builder := {s with circuit := {}, parent := Array.range s.values.size}
  have hq : Allocated q := ⟨by simp [q], hs.base, hs.zero, hs.one, hs.pin⟩
  have honest : Honest q := by
    intro w agrees
    refine ⟨⟨⟨by simp [q], by simp [q], by simp [q]⟩,
      fun k i p => (agrees i (hq.pin k i p).1).trans (hq.pin k i p).2⟩, ?_⟩
    intro i hi edge
    simp [q] at edge
  obtain ⟨v, eq, same⟩ := stable.run (s := s) (s' := q) ⟨rfl, rfl⟩ run
  obtain ⟨x, u, action, hu, ext, _⟩ := replay q hq rfl
  rw [eq] at action
  cases action
  intro w hw
  have wv : Agrees w v := by unfold Agrees; rw [← same.1]; exact hw
  have holds : Holds w v := by
    have prior := honest w (ext.agrees wv)
    exact ⟨ext.raw w wv prior.1, (ext.copies w).mpr prior.2⟩
  exact ((checked q hq rfl).check eq).2.2.2 w (baseWords_of_agrees hu wv) holds |>.2

end HintFrame

/-- The empty path needs only the same conditional digest interface as the honest one. -/
theorem selected_hints : SelectedLeafValue := by
  intro s t o p row d hs hp len bound run
  refine HintFrame.transfer (B := Bounded)
    (P := fun w d => ∀ n, PlanReads w n p → d.map w = keccak256 (((row.map w).take n).flatMap wordBytes))
    (HintFrame.selected_stable p row) hs run ?_ ?_
  · intro q hq eq
    have size := (congrArg Array.size eq).le
    exact selected_replay hq (hp.grow size) len fun i hi => (bound i hi).trans_le size
  · intro q hq eq
    have size := (congrArg Array.size eq).le
    exact selected_checked hq (hp.grow size) len fun i hi => (bound i hi).trans_le size

end VerifierCircuit.Proof.LeafSelected
