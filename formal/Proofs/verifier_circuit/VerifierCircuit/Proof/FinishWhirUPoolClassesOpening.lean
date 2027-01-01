module

public import VerifierCircuit.Proof.LeafSelectedDependencies

public import VerifierCircuit.Proof.FinishWhirUPoolClasses
public import VerifierCircuit.Proof.FinishTerminalClasses
import VerifierCircuit.Proof.FinishPoolReady
import VerifierCircuit.Proof.FinishPoolClasses
import VerifierCircuit.Proof.FinishDescriptorClasses

/-! # Copy classes of one opening of the Merkle pool with the query slots of the walk

The query slots of a WHIR level are gate outputs, so they come to an opening as data values of no offset. The last
step of an opening, `index.assertEq query`, joins each slot cell with a covered cell of a moved index, so each slot cell
ends in a covered class or is a covered word. The activity words and the height entries after entry 0 of the opening
come as `W` words of the walk and stay `W` words. One opening keeps the classes and the evidence `PoolReachedU W` of
the pool and returns values in covered classes.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Merkle
attribute [local instance] growthInvariant

private theorem Classes.withRun {α : Type} {s : Builder} {f : Build α} {P : α → Builder → Prop} {Q : α → Prop}
    (h : Classes s f P) (q : ∀ {x t}, f.run s = some (x,t) → Q x) : Classes s f (fun x b => P x b ∧ Q x) :=
  ⟨fun run => let ⟨g,k,p⟩ := h.run run; ⟨g,k,p,q run⟩⟩

private theorem guard_classes {s : Builder} (hs : ForestReady s) (c : Prop) [Decidable c] :
    Classes s (guard c : Build Unit) (fun _ _ => c) :=
  Classes.action hs (ClassAction.quiet (keepPorts_guard _) (Pins.Quietly.guard _)) fun run => by
    by_cases h : c
    · exact h
    · simp [guard,h,StateT.run_failure,Option.failure_eq_none] at run

private theorem mapM_length {α β : Type} (f : α → Build β) :
    ∀ (xs : List α) {s t : Builder} {ys : List β}, (xs.mapM f).run s = some (ys,t) → ys.length = xs.length
  | [], _, _, _, run => by cases run; rfl
  | x :: xs, s, t, ys, run => by
    rw [List.mapM_cons,StateT.run_bind] at run
    obtain ⟨⟨y,u⟩,-,rest⟩ := Option.bind_eq_some_iff.mp run
    rw [StateT.run_bind] at rest
    obtain ⟨⟨zs,e⟩,tail,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    simp [mapM_length f xs tail]

private theorem shuffle_length {rows : List (Val × Val)} {dest : List Nat} {s t : Builder} {out : List (Val × Val)}
    (run : (shuffle rows dest).run s = some (out,t)) : out.length = rows.length := by
  change (((shuffleHints rows dest (s.values[·]!)).mapM freeRecord).run s).bind _ = _ at run
  obtain ⟨⟨dst,u⟩,fresh,tail⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨⟨⟩,v⟩,-,last⟩ := Option.bind_eq_some_iff.mp tail
  cases last
  rw [mapM_length _ _ fresh,shuffleHints_length]

private theorem booleans_length {s t : Builder} (hs : ForestReady s) {bs : List Bool} {vs : List Val}
    (run : (booleans bs).run s = some (vs,t)) : vs.length = bs.length := by
  obtain ⟨ids,_,spec,bounds,-⟩ := booleans_spec (show Allocated s from {hs.allocated with}) bs
  rw [run] at spec
  injection spec with spec; injection spec with hvs
  rw [hvs,List.length_map]
  exact bounds.length_eq.symm

private theorem fold_length {α β : Type} (len : α → Nat) {f : α → β → Build α}
    (step : ∀ v x {s y t}, (f v x).run s = some (y,t) → len y = len v + 1) :
    ∀ (xs : List β) (a : α) {s y t}, (xs.foldlM f a).run s = some (y,t) → len y = len a + xs.length
  | [], a, s, y, t, run => by cases run; rfl
  | x :: xs, a, s, y, t, run => by
    rw [List.foldlM_cons,StateT.run_bind] at run
    obtain ⟨⟨v,b⟩,head,tail⟩ := Option.bind_eq_some_iff.mp run
    rw [fold_length len step xs v tail,step a x head,List.length_cons]
    omega

/-- A join of a word of a covered class with an allocated word puts the second word into the covered class. -/
private theorem join_covered {s t : Builder} {x y : Word} (hx : CoveredClass s x) (hy : y < s.parent.size)
    (run : (join x y).run s = some ((),t)) : CoveredClass t y := by
  obtain ⟨-,k,hk,cover,eq⟩ := hx
  have size := join_size run
  refine ⟨size ▸ hy,k,size ▸ hk,(growthInvariant.join run).covered cover,?_⟩
  rw [Pins.root_join run k,Pins.root_join run y,eq]
  rcases Nat.le_total (root s.parent x) (root s.parent y) with h | h
  · rw [Nat.max_eq_right h,Nat.min_eq_left h]
    by_cases e : root s.parent x = root s.parent y <;> simp [e]
  · rw [Nat.max_eq_left h,Nat.min_eq_right h]
    by_cases e : root s.parent y = root s.parent x <;> simp [e]

private theorem joins_covered (ps : List (Word × Word)) {s t : Builder} (hs : ForestReady s)
    (hits : ∀ p ∈ ps, CoveredClass s p.1) (run : (joins ps).run s = some ((),t)) :
    RecordingGrowth s t ∧ ∀ p ∈ ps, p.2 < s.parent.size → CoveredClass t p.2 := by
  induction ps generalizing s with
  | nil => cases run; exact ⟨growthInvariant.refl _,by simp⟩
  | cons p ps ih =>
    have form : joins (p::ps) = (join p.1 p.2 >>= fun _ => joins ps) := by cases p; simp [joins]
    rw [form,StateT.run_bind] at run
    obtain ⟨⟨⟨⟩,b⟩,one,tail⟩ := Option.bind_eq_some_iff.mp run
    have g : RecordingGrowth s b := growthInvariant.join one
    obtain ⟨g',rest⟩ := ih (g.forest hs) (fun x h => (hits x (.tail _ h)).grow hs g) tail
    refine ⟨growthInvariant.trans g g',fun q hq bound => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (join_covered (hits q (by simp)) bound one).grow (g.forest hs) g'
    · exact rest q hq (bound.trans_eq (join_size one).symm)

/-- An assertion of a covered vector against a data value of no offset leaves each cell of the value in a covered
class or a covered word. -/
private theorem slot_assertion {s t : Builder} (hs : ForestReady s) {x : Ext} {q : Val}
    (hx : ∀ j ∈ x.toList, CoveredClass s j) (hq : DataValue s q) (zero : q.offset = 0)
    (run : ((Val.fromLimbs x).assertEq q).run s = some ((),t)) :
    ∀ c ∈ q.cells, ∀ i ∈ c.toList, Reached t i ∨ CoveredWord t i := by
  obtain ⟨cells,k⟩ := q
  cases cells with
  | none => intro c hc; cases hc
  | some y =>
    change k = 0 at zero
    subst zero
    rintro c ⟨⟩ i hi
    have form : (Val.fromLimbs x).assertEq ⟨some y,0⟩ = joins (x.toList.zip y.toList) := by
      simp [Val.assertEq,Val.fromLimbs,Val.limbs,joins]
    rw [form] at run
    obtain ⟨g,covered⟩ := joins_covered _ hs (fun p hp => hx p.1 (List.of_mem_zip hp).1) run
    have ht := g.forest hs
    have reached {j : Word} (c : CoveredClass t j) : Reached t j ∨ CoveredWord t j :=
      .inl ⟨ht.allocated.size ▸ c.1,.inl c⟩
    obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem hi
    have pair : (x.toList[n]'(by simpa using hn),y.toList[n]) ∈ x.toList.zip y.toList :=
      List.mem_iff_getElem.mpr ⟨n,by simpa using hn,by simp⟩
    rcases hq y rfl _ hi with h | ⟨gate,hg,m⟩ | cw | cc
    · exact h.elim
    · refine reached (covered _ pair (hs.allocated.size ▸ hs.outputBound _ ?_))
      simp only [rawOutputs,List.mem_append]
      exact .inl (.inl (List.mem_flatMap.mpr ⟨gate,Array.mem_toList_iff.mpr hg,m⟩))
    · exact .inr (g.covered cw)
    · exact reached (cc.grow hs g)

/-- The last step of an opening keeps the classes, returns the moved values and leaves each cell of each query slot in
a covered class or a covered word. -/
private theorem slots_classes {f : (Val × Val) × Val → Build Val}
    (hf : ∀ index value query, f ((index,value),query) = do index.assertEq query; return value)
    (xs : List ((Val × Val) × Val)) {s : Builder} (hs : ForestReady s)
    (covered : ∀ z ∈ xs, ∃ a c : Ext, z.1 = (Val.fromLimbs a,Val.fromLimbs c) ∧
      ∀ j ∈ a.toList ++ c.toList, CoveredClass s j)
    (data : ∀ z ∈ xs, DataValue s z.2 ∧ z.2.offset = 0) :
    Classes s (xs.mapM f) (fun vs b => (∀ v ∈ vs, ∃ x, v = Val.fromLimbs x ∧ ∀ j ∈ x.toList, CoveredClass b j) ∧
      ∀ z ∈ xs, ∀ c ∈ z.2.cells, ∀ i ∈ c.toList, Reached b i ∨ CoveredWord b i) := by
  induction xs generalizing s with
  | nil => exact Classes.pure ⟨by simp,by simp⟩
  | cons z xs ih =>
    obtain ⟨a,c,eq,cover⟩ := covered z (by simp)
    obtain ⟨⟨_,_⟩,query⟩ := z
    cases eq
    rw [List.mapM_cons,hf]
    obtain ⟨dq,zq⟩ := data _ (.head _)
    have assert : Classes s ((Val.fromLimbs a).assertEq query)
        (fun _ b => ∀ x ∈ query.cells, ∀ i ∈ x.toList, Reached b i ∨ CoveredWord b i) :=
      ⟨fun run => ⟨(show KeepsPorts _ from KeepsPorts.assertEq _ _).eq run,
        covered_assertion_classes hs a query (fun j hj => cover j (List.mem_append_left _ hj)) run,
        slot_assertion hs (fun j hj => cover j (List.mem_append_left _ hj)) dq zq run⟩⟩
    refine Classes.bind hs (Classes.bind hs assert fun _ b hb g k slot => Classes.pure (P := fun v b =>
        v = Val.fromLimbs c ∧ ∀ x ∈ query.cells, ∀ i ∈ x.toList, Reached b i ∨ CoveredWord b i) ⟨rfl,slot⟩)
      fun v b hb g k ⟨hv,slot⟩ => ?_
    refine Classes.bind hb (ih hb (fun z hz => ?_) fun z hz => ?_) fun vs b' hb' g' k' ⟨hvs,slots⟩ => ?_
    · obtain ⟨a',c',e,cv⟩ := covered z (.tail _ hz)
      exact ⟨a',c',e,fun j hj => (cv j hj).grow hs g⟩
    · exact ⟨(data z (.tail _ hz)).1.grow hs g,(data z (.tail _ hz)).2⟩
    refine Classes.pure ⟨fun w hw => ?_,fun z hz x hx i hi => ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨c,hv,fun j hj => ((cover j (List.mem_append_right _ hj)).grow hs g).grow hb g'⟩
      · exact hvs w hw
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact (slot x hx i hi).imp (·.grow hb g' k') g'.covered
      · exact slots z hz x hx i hi

/-- The entries of an opening keep the front words of the transcript. -/
private theorem entries_front (tr : Transcript) (pool : Pool) (tree : Tree) (queries : List Val) (rowWords : Nat) :
    WalkPost (fun _ t => t.front = tr.front) (fun _ t => t.front = tr.front)
      (entries pool tree queries rowWords) := by
  let _ := preserving fun (_ : Builder) (t : Transcript) => t.front = tr.front
  have paths (sorted : List Nat) (height row : Nat) :
      PortsKept (Universal.Merkle.readPaths sorted height row) := by
    change WalkPost _ _ _
    unfold Universal.Merkle.readPaths
    refine WalkPost.bind ⟨fun h run => by cases run; exact h⟩ fun r => ?_
    split
    · exact ⟨fun h run => by cases run; exact h⟩
    · exact ⟨fun h run => (readPaths_transcript run).2.symm.trans h⟩
  exact entries_effect (fun _ => WalkPost.liftBuild fun h _ => h) paths pool tree queries rowWords

section
variable {W : Builder → Word → Prop}
  (hW : ∀ {i : Word} {s t : Builder}, W s i → ForestReady s → RecordingGrowth s t → InputClassesKept s t → W t i)
include hW

/-- One opening keeps the classes and the evidence `PoolReachedU W` of the pool and returns values in covered classes,
when its activity words and height entries after entry 0 are `W` words and its query slots are data values of no
offset. -/
theorem opening_classesU {s : Builder} (hs : ForestReady s) {pool : Pool} (hp : PoolReachedU W pool s) (tree : Tree)
    (queries : List Val) (entries : List Entry) (rowWords : OneHot) {fold : List Word → Build Val}
    (walk : ∀ v ∈ tree.active :: tree.height.entries.drop 1, ∀ c ∈ v.cells, ∀ i ∈ c.toList, W s i)
    (slots : ∀ q ∈ queries, DataValue s q ∧ q.offset = 0) (hf : ∀ ws, ClassAction (fold ws)) :
    Classes s (opening pool tree queries entries rowWords fold) (fun r b => PoolReachedU W r.2 b ∧
      ∀ v ∈ r.1, ∃ x, v = Val.fromLimbs x ∧ ∀ j ∈ x.toList, CoveredClass b j) := by
  have input {b c : Builder} (k : ClassesKept b c) : InputClassesKept b c := fun j _ h => k j h
  let Walked := fun (b : Builder) =>
    (∀ v ∈ tree.active :: tree.height.entries.drop 1, ∀ c ∈ v.cells, ∀ i ∈ c.toList, W b i) ∧
      ∀ q ∈ queries, DataValue b q ∧ q.offset = 0
  have walkGrow {b c : Builder} (h : Walked b) (hb : ForestReady b) (g : RecordingGrowth b c)
      (k : ClassesKept b c) : Walked c :=
    ⟨fun v hv x hx i hi => hW (h.1 v hv x hx i hi) hb g (input k),fun q hq => ⟨(h.2 q hq).1.grow hb g,(h.2 q hq).2⟩⟩
  unfold opening
  refine Classes.bind hs (guard_classes hs _) fun _ b₁ h₁ g₁ k₁ ⟨nonempty,length⟩ => ?_
  refine Classes.bind h₁ (option_classes h₁ _) fun levels b₂ h₂ g₂ k₂ hlev => ?_
  refine Classes.bind h₂ (Classes.quiet h₂ (OneHot.select_ports _ _) (Pins.OneHot.select_quiet _ _))
    fun _ b₃ h₃ g₃ k₃ _ => ?_
  refine Classes.bind h₃ (Classes.quiet h₃ (KeepsPorts.mul _ _) (Pins.Val.mul_quiet _ _))
    fun leafLevel b₄ h₄ g₄ k₄ _ => ?_
  refine Classes.bind h₄ ((booleans_classes h₄ _).withRun fun run => booleans_length h₄ run)
    fun repeats b₅ h₅ g₅ k₅ ⟨hr,hlen⟩ => ?_
  have hp₅ := ((((hp.grow @hW hs g₁ (input k₁)).grow @hW h₁ g₂ (input k₂)).grow @hW h₂ g₃ (input k₃)).grow @hW h₃ g₄
    (input k₄)).grow @hW h₄ g₅ (input k₅)
  have hw₅ := walkGrow (walkGrow (walkGrow (walkGrow (walkGrow ⟨walk,slots⟩ hs g₁ k₁) h₁ g₂ k₂) h₂ g₃ k₃) h₃ g₄ k₄)
    h₄ g₅ k₅
  have wires : ∀ r ∈ Val.constant 0 :: repeats, RepeatWire b₅ r := by
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact .inl rfl
    · exact hr r hr'
  refine Classes.bind h₅ (Classes.action h₅
    (ClassAction.quiet (prepare_ports _) (LeafSelected.prepare_quiet _))
    (P := fun q _ => LeafSelected.Schedule rowWords q) (LeafSelected.prepare_shape _).run)
    fun sched bp hp' gp kp shape => ?_
  have hp₅ := hp₅.grow @hW h₅ gp (input kp)
  have hw₅ := walkGrow hw₅ h₅ gp kp
  have wires : ∀ r ∈ Val.constant 0 :: repeats, RepeatWire bp r := fun r hr => (wires r hr).grow gp
  let I := fun (v : Pool × (Val × Val) × List (Val × Val) × List (Word × List Word × Val)) (b : Builder) =>
    PoolReachedU W v.1 b ∧ (∀ e ∈ v.2.2.2, EntryFold b e ∧ ∃ x, (Val.ofWord e.1,x) ∈ v.2.2.1) ∧
      (∀ r ∈ Val.constant 0 :: repeats, RepeatWire b r) ∧ Walked b
  refine Classes.bind hp' ((Classes.fold I hp' ⟨hp₅,by simp,wires,hw₅⟩ ?_).withRun fun run =>
    fold_length (fun v => v.2.2.1.length) ?_ _ _ run) ?_
  · rintro ⟨r,entry⟩ hx ⟨q,before,rows,cells⟩ b hb ⟨hq,hcells,hrep,hw⟩
    have rw := hrep r (List.of_mem_zip hx).1
    dsimp only
    refine Classes.bind hb (free_bound hb _) fun index b₁ h₁ g₁ k₁ hi => ?_
    refine Classes.bind h₁ (rawLeaf_classes h₁ _ _) fun row b₂ h₂ g₂ k₂ ⟨len,hrow⟩ => ?_
    refine Classes.bind h₂ (Classes.action h₂ (assertEqIf_classes _ _ fun h => absurd h rw.ne_one) fun _ => trivial)
      fun _ b₃ h₃ g₃ k₃ _ => ?_
    refine Classes.bind h₃ (Classes.action h₃ (hf row) fun _ => trivial) fun _ b₄ h₄ g₄ k₄ _ => ?_
    refine Classes.bind h₄ (Classes.action h₄ (mux_classes _ _ _) fun _ => trivial) fun value b₅ h₅ g₅ k₅ _ => ?_
    refine Classes.bind h₅ (Classes.action h₅ (quiet_action (hashPrefix_ports _ _) (LeafSelected.hashPrefix_quiet _ _))
      fun run => LeafSelected.hashPrefix_dependencies row h₅ shape len run) fun _ b₆ h₆ g₆ k₆ deps => ?_
    refine (Classes.action (P := fun (y : Pool × (Val × Val) × List (Val × Val) × List (Word × List Word × Val)) _ =>
        (y.1.units = q.units ∧ y.1.openings = q.openings) ∧ y.2.2.1 = rows ++ [(.ofWord index,value)] ∧
          y.2.2.2 = cells ++ [(index,row,r)]) h₆ ?_ ?_).post ?_
    · exact ClassAction.bind (quiet_action (KeepsPorts.add _ _) (Pins.Val.add_quiet _ _)) fun _ =>
        ClassAction.bind (quiet_action (KeepsPorts.mul _ _) (Pins.Val.mul_quiet _ _)) fun _ =>
        ClassAction.bind (quiet_action (Pool.give_ports _ _) (Pins.Pool.give_quiet _ _)) fun _ => ClassAction.pure _
    · intro y t run
      refine (?_ : BuildReturns _ fun (y : Pool × (Val × Val) × List (Val × Val) × List (Word × List Word × Val)) =>
        (y.1.units = q.units ∧ y.1.openings = q.openings) ∧ y.2.2.1 = rows ++ [(.ofWord index,value)] ∧
          y.2.2.2 = cells ++ [(index,row,r)]).run run
      exact (BuildReturns.any _).bind fun _ _ => (BuildReturns.any _).bind fun _ _ =>
        (give_fields _ _).bind fun _ h => BuildReturns.pure ⟨⟨h.1,h.2.1⟩,rfl,rfl⟩
    · rintro ⟨q',_,rows',cells'⟩ t g k ⟨⟨units,openings⟩,rfl,rfl⟩
      have G₆ : RecordingGrowth b₂ t :=
        growthInvariant.trans g₃ (growthInvariant.trans g₄ (growthInvariant.trans g₅ (growthInvariant.trans g₆ g)))
      have K₆ : ClassesKept b₂ t := fun j h => k j (k₆ j (k₅ j (k₄ j (k₃ j h))))
      have G : RecordingGrowth b t := growthInvariant.trans g₁ (growthInvariant.trans g₂ G₆)
      have K : ClassesKept b t := fun j h => K₆ j (k₂ j (k₁ j h))
      refine ⟨⟨fun o ho => (hq.1 o (openings ▸ ho)).grow @hW hb G (input K),
        fun u hu => (hq.2 u (units ▸ hu)).grow hb G K⟩,
        fun e he => ?_,fun r' hr' => (hrep r' hr').grow G,walkGrow hw hb G K⟩
      rcases List.mem_append.mp he with he | he
      · obtain ⟨fold,x,hx'⟩ := hcells e he
        exact ⟨fold.grow hb G K,x,List.mem_append_left _ hx'⟩
      · simp only [List.mem_singleton] at he
        subst he
        refine ⟨⟨hi.1.trans_le (g₂.size.trans G₆.size),fun j hj => ?_,rw.grow G⟩,value,by simp⟩
        obtain ⟨lt,d,src⟩ := hrow j hj
        exact ⟨lt.trans_le G₆.size, .inr (.inr ⟨g.dependency (deps j hj),K₆ _ d,G₆.sourceWord src⟩)⟩
  · rintro ⟨q,before,rows,cells⟩ ⟨r,entry⟩ s y t run
    dsimp only at run
    refine (?_ : BuildReturns _ fun (y : Pool × (Val × Val) × List (Val × Val) × List (Word × List Word × Val)) =>
      y.2.2.1.length = rows.length + 1).run run
    repeat (refine (BuildReturns.any _).bind fun _ _ => ?_)
    exact BuildReturns.pure (by simp)
  rintro ⟨q,_,rows,cells⟩ b₆ h₆ _ _ ⟨⟨hq,hcells,_,hw⟩,hrows⟩
  dsimp only at hrows ⊢
  refine (Classes.post (P := fun (r : List Val × Pool) b => (r.2.units = q.units ∧
      r.2.openings = q.openings.push ⟨tree,rowWords,queries,cells⟩ ∧ tree.number < 2 ^ 31) ∧
      (∀ e ∈ cells, CoveredWord b e.1) ∧
      (∀ v ∈ r.1, ∃ x, v = Val.fromLimbs x ∧ ∀ j ∈ x.toList, CoveredClass b j) ∧
      ∀ v ∈ queries, ∀ c ∈ v.cells, ∀ i ∈ c.toList, Reached b i ∨ CoveredWord b i) ?_ ?_)
  · refine Classes.bind h₆ (option_classes h₆ _) fun _ b₇ h₇ g₇ _ htop => ?_
    refine Classes.bind h₇ (Classes.quiet h₇ (KeepsPorts.mul _ _) (Pins.Val.mul_quiet _ _))
      fun _ b₈ h₈ g₈ _ _ => ?_
    refine Classes.bind h₈ (Classes.action h₈ (quiet_action (Pool.take_ports _ _) (Pins.Pool.take_quiet _ _))
      (take_fields _ _).run) fun q' b₉ h₉ g₉ _ ⟨units,openings,_⟩ => ?_
    refine Classes.bind h₉ ((shuffle_classes h₉ _ _).withRun shuffle_length)
      fun moved b₁₀ h₁₀ g₁₀ _ ⟨⟨covered,sources⟩,hmoved⟩ => ?_
    have G : RecordingGrowth b₆ b₁₀ :=
      growthInvariant.trans g₇ (growthInvariant.trans g₈ (growthInvariant.trans g₉ g₁₀))
    have enough : queries.length ≤ moved.length := by
      have := List.length_pos_of_ne_nil nonempty
      simp only [hmoved,hrows,List.length_zip,List.length_cons,hlen,List.length_map,List.length_drop,length,
        List.length_nil]
      omega
    refine Classes.bind h₁₀ (slots_classes (fun _ _ _ => rfl) (moved.zip queries) h₁₀
      (fun z hz => covered z.1 (List.of_mem_zip hz).1)
      fun z hz => ⟨(hw.2 z.2 (List.of_mem_zip hz).2).1.grow h₆ G,(hw.2 z.2 (List.of_mem_zip hz).2).2⟩)
      fun _ _ _ g₁₁ _ ⟨hv,hslots⟩ => Classes.pure ⟨⟨units,by simp only [openings],(level_bound htop).1⟩,
        fun e he => let ⟨_,hx⟩ := (hcells e he).2
          g₁₁.covered (sources _ hx (x := #v[e.1,0,0]) (.inl rfl) e.1 (by simp)),hv,fun v hv => ?_⟩
    have mem : v ∈ (moved.zip queries).map Prod.snd := by rw [List.map_snd_zip enough]; exact hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    exact hslots z hz
  rintro ⟨_,q'⟩ t g k ⟨⟨units,openings,number⟩,indices,post,qslots⟩
  have ht := g.forest h₆
  refine ⟨⟨fun o ho => ?_,fun u hu => (hq.2 u (units ▸ hu)).grow h₆ g k⟩,post⟩
  rw [openings,Array.mem_push] at ho
  rcases ho with ho | rfl
  · exact (hq.1 o ho).grow @hW h₆ g (input k)
  refine ⟨fun v hv c hc i hi => .inr (.inr (hW (hw.1 v hv c hc i hi) h₆ g (input k))),fun v hv c hc i hi => ?_,
    fun e he => ⟨covered_reached ht ((hcells e he).1.1.trans_le g.size) (indices e he),
      fun j hj => ((hcells e he).1.2.1 j hj).grow h₆ g k⟩,number,levels_bound hlev⟩
  rcases List.mem_append.mp hv with hv | hv
  · exact qslots v hv c hc i hi
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    exact .inl (((hcells e he).1.2.2.grow g).cells ht c hc i hi)

/-- An opening on the walk keeps the classes of the input words, the sponge, the front words and the evidence
`PoolReachedU W` of the pool, and returns data values of no offset, when its activity words and height entries after
entry 0 are `W` words, its query slots are data values of no offset and the fold of a row is a quiet step. -/
theorem open_classesU {s : Builder} (tr : Transcript) (pool : Pool) (tree : Tree) (queries : List Val)
    (rowWords : OneHot) (fold : List Word → Build Val) (hs : ForestReady s)
    (hp : PoolReachedU W pool s)
    (walk : ∀ v ∈ tree.active :: tree.height.entries.drop 1, ∀ c ∈ v.cells, ∀ i ∈ c.toList, W s i)
    (slots : ∀ q ∈ queries, DataValue s q ∧ q.offset = 0) (keep : ∀ ws, KeepsPorts (fold ws))
    (quiet : ∀ ws, Pins.Quietly (fold ws)) :
    InputWalk s tr («open» pool tree queries rowWords fold)
      (fun r u b => u.sponge = tr.sponge ∧ u.front = tr.front ∧ PoolReachedU W r.2 b ∧
        ∀ v ∈ r.1, DataValue b v ∧ v.offset = 0) := by
  unfold «open»
  refine InputWalk.bind (P := fun x u b => b = s ∧ u.sponge = tr.sponge ∧ u.front = tr.front ∧
      x.2 = { pool with nodes := x.2.nodes })
    ⟨fun run => by
      obtain ⟨rfl,sponge,eq⟩ := entries_run run
      exact ⟨growthInvariant.refl _,fun _ _ => id,rfl,sponge,(entries_front ..).run rfl run,eq⟩⟩
    ?_
  rintro ⟨es,q⟩ u b - ⟨rfl,sponge,front,eq⟩
  have hq : PoolReachedU W q b := by dsimp only at eq; rw [eq]; exact hp
  refine ⟨fun run => ?_⟩
  change ((opening q tree queries es rowWords fold).run b).bind _ = _ at run
  obtain ⟨⟨r,c⟩,first,last⟩ := Option.bind_eq_some_iff.mp run
  cases last
  obtain ⟨g,k,pool,values⟩ := (opening_classesU @hW hs hq tree queries es rowWords walk slots
    fun ws => ClassAction.quiet (keep ws) (quiet ws)).run first
  exact ⟨g,fun j _ h => k j h,sponge,front,pool,fun v hv => let ⟨x,ex,cx⟩ := values v hv
    ⟨ex ▸ ComputedVal.fromLimbs fun w hw => .inr (.inr (.inr (cx w hw))),ex ▸ rfl⟩⟩

/-- `Pool.close` on the walk keeps the classes and the evidence `PoolReachedU W` of the pool. -/
theorem Pool.close_inputU {s : Builder} (tr : Transcript) (p : Pool) (sizes : Sizes) (hs : ForestReady s)
    (hp : PoolReachedU W p s) : InputWalk s tr (liftM (p.close sizes)) (fun q _ b => PoolReachedU W q b) := by
  refine ⟨fun run => ?_⟩
  change ((p.close sizes).run s).bind _ = _ at run
  obtain ⟨⟨q,c⟩,first,last⟩ := Option.bind_eq_some_iff.mp run
  cases last
  obtain ⟨g,k,post⟩ := (Pool.close_classesU @hW hs hp sizes).run first
  exact ⟨g,fun j _ h => k j h,post⟩

end

end VerifierCircuit.Proof
