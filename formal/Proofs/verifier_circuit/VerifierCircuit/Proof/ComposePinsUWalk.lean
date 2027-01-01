module

public import VerifierCircuit.Proof.ComposePinsUKeccak
public import VerifierCircuit.Proof.ComposePinsUBus
public import VerifierCircuit.Proof.ComposePinsUTable
public import VerifierCircuit.Proof.ComposePinsUSizesAnnounced
public import VerifierCircuit.Proof.ComposePinsUSizesLayOutCall
public import VerifierCircuit.Proof.ComposePinsUSizesPlace
public import VerifierCircuit.Proof.ComposePinsWhirRead
public import VerifierCircuit.Proof.FinishUBasisQuiet
public import VerifierCircuit.Proof.FinishPrefixPins
public import VerifierCircuit.Proof.SizesUClass
public import VerifierCircuit.Proof.FinishUReadyAnnounced
public import VerifierCircuit.Proof.FinishUReadyPlace
public import VerifierCircuit.Proof.FinishTracePrefixReady
public import VerifierCircuit.Proof.AsmUWalkRecordsSteps
import VerifierCircuit.Proof.ComposePins
import Batteries.Control.Lemmas

/-! # The pins of the universal front

The walk of a range keeps the pin separation. Before the root, the sizes and the placements reach their end from the
start of the walk. After the root, the phases read the one-hots of the sizes as selectors, so they keep the reach with
the words before the root as old words. The root words stay alone, and the basis of the opening performs no join.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen opKeccak)

/-- Exposing the limbs of a value performs no join. -/
theorem exposeCalm (v : Val) : Calm (do
    let limbs ← (liftM v.limbs : Walk Ext)
    for w in limbs do (liftM (Word.expose w) : Walk Unit)
    return limbs) := by
  refine Calm.bind (Calm.lift (Val.limbs_quiet v)) fun e => ?_
  let step (i : Word) (_ : PUnit) : Walk (ForInStep PUnit) := do liftM (Word.expose i); pure (.yield ())
  change Calm (do let _ ← forIn e.toArray PUnit.unit step; pure e)
  rw [← Array.forIn_toList]
  exact Calm.bind (Calm.loop fun i _ => Calm.bind (Calm.lift (Word.expose_quiet i)) fun _ => Calm.pure _)
    fun _ => Calm.pure _

section
variable {s₀ : Builder}

/-- The placements of the announced sizes are fenced by the words before the root. -/
theorem placements_before_root {s s1 b u : Builder} {tr tr1 : Transcript} {r : Range}
    {l : LeanVM.Protocol.Verifier.Layout} {counts : Counts} {rows : List (List Val)} {p : Placements}
    (hr : FinishReady s) (ht : SpongeBound tr.sponge s)
    (a : ((Universal.readAnnounced l r).run tr).run s = some (((counts,rows),tr1),s1))
    (pl : (Placements.new counts.stacking l).run s1 = some (p,b)) (le : b.parent.size ≤ u.parent.size) :
    PlacementMarks (old := List.range b.parent.size) (s₀ := s₀) p u := by
  obtain ⟨hr1,_,_,hc,_,_⟩ := (readAnnouncedU_ready l r s tr).run hr ht a
  obtain ⟨hr2,_,hp⟩ := (Placements.new_ready hc.2.2.2 l).run hr1 pl
  have mark {v : Val} (h : ValBound v b) : PV (List.range b.parent.size) s₀ v u := by
    apply Marked.fence_below (s := b) _ le_rfl le
    intro x hx i
    rw [hr2.allocated.size]
    exact h x hx _ (Vector.mem_toList_iff.mpr (by simp))
  have ms {xs : List Val} (h : ListBound xs b) : PL (List.range b.parent.size) s₀ xs u :=
    fun v m => mark (h v m)
  refine ⟨fun src k e => ms (hp.kappas src k e).1,fun src xs e => ms (hp.above src xs e),
    fun gs m g n i => ms (hp.groups gs m g n i),fun side m ps n place o => ?_,
    fun pt sel e xs m => ms ((hp.pushed pt sel e).2 xs m)⟩
  have h := hp.sides side m ps n place o
  cases place with
  | fixed => exact ms h
  | grouped => exact ⟨ms h.1,mark h.2⟩

/-- The public input words are fenced by the words before the root. -/
theorem input_before_root {s b u : Builder} {input : Digest}
    (hr : FinishReady s) (hw : Bounded input s) (z : s.parent.size ≤ b.parent.size)
    (le : b.parent.size ≤ u.parent.size) :
    ∀ i : Fin 4, PV (List.range b.parent.size) s₀ (Val.ofWord input[i]) u := by
  intro i
  apply Marked.fence_below (s := s) _ z le
  intro x hx j
  rw [hr.allocated.size]
  have hi : input[i] < s.values.size := hw _ (Vector.mem_toList_iff.mpr (by simp))
  exact valBound_ofWord hi x hx _ (Vector.mem_toList_iff.mpr (by simp))

end

/-- After the public words and the transcript seed, the builder is ready, the sponge is bounded and the public words
are allocated. -/
theorem seed_before_walk {i : Vector UInt8 32} {u : LeanVM.Protocol.Compile.Bytes}
    {iv : LeanVM.Protocol.Digest256} {ws : Digest} {b t a}
    (pub : (publicWords i).run {} = some (ws,b)) (seed : (Transcript.new u iv ws).run b = some (t,a)) :
    FinishReady a ∧ SpongeBound t.sponge a ∧ Bounded ws a := by
  obtain ⟨ready,sp⟩ := recorded_seed_ready pub seed
  obtain ⟨rb,_,hw⟩ := (publicWords_ready i {}).run initial_ready pub
  have q := Transcript.new_quiet _ _ _ seed rb.allocated.size
  have le := q.size
  rw [ready.allocated.size,rb.allocated.size] at le
  exact ⟨ready,sp,fun w m => (hw w m).trans_le le⟩

/-- The walk of a range from a separate builder and a transcript without a held challenge ends with separate pins,
alone root words and a basis that performs no join. The stack log below 64 keeps the exponents of the block powers
below the order of `x` (`StackingFresh`), and the layout gives it (`range_layout_window`). -/
theorem walkU_pins {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {ws : Digest} {tr tr' : Transcript} {s t : Builder}
    {res : Universal.WalkResult} {code : List K} (hr : r.layout code = some l)
    (hrdy : FinishReady s) (hsp : SpongeBound tr.sponge s) (hwin : Bounded ws s)
    (st : PinState s) (g : tr.sponge.ground = none)
    (run : ((Universal.walk l r ws).run tr).run s = some ((res,tr'),t)) :
    PinState t ∧ (∀ w ∈ res.opening.root.toList, Alone t w) ∧ ∀ x, Quietly (res.opening.basis x) := by
  have basis := walkU_basis_quiet run
  have stack : l.stackLog < 64 := by
    have h := (range_layout_window hr).1.2
    unfold LeanVM.Parameters.Whir.maxLogStack at h
    omega
  unfold Universal.walk at run
  obtain ⟨⟨counts,rows⟩,tr1,s1,h1,k1⟩ := walk_bind run
  obtain ⟨r1,_,g1,hc,hrows,hin,_,_⟩ := readAnnouncedU_steps stackingFresh l r stack _ _ _ h1 (Reach.refl st) g
  obtain ⟨placements,tr2,s2,h2,k2⟩ := walk_bind k1
  obtain ⟨h2,e2⟩ := lift_run h2
  obtain ⟨r2,le2,_⟩ := placementsU_steps (s₀ := s) l hin _ _ h2 r1
  obtain ⟨root,tr3,s3,h3,k3⟩ := walk_bind k2
  obtain ⟨q3,cells,g3⟩ := (Pins.Whir.nextDigest_frame r2.state).run h3
  obtain ⟨ood,tr4,s4,h4,k4⟩ := walk_bind k3
  clear run k1 k2 k3
  have M := fenced_mark (List.range s2.parent.size) s3.parent.size
  have o := fencedOk (List.range s2.parent.size) (n := s3.parent.size)
  obtain ⟨r4,le4,g4,q4⟩ := Steps.calm (readOodU_calm _) _ _ _ h4 (Reach.refl (q3.state r2.state)) g3
  have fb {v : Val} (h : Marked (Late s.parent.size) s1 v) :
      Marked (Fenced (List.range s2.parent.size) s3.parent.size) s4 v :=
    (h.imp fun _ h => h.2).fence_below le2 (q3.size.trans q4.size)
  obtain ⟨len,pos⟩ := positive_of_layout hr h1
  have pp := placements_before_root (s₀ := s3) hrdy hsp h1 h2 (q3.size.trans q4.size)
  have hw := input_before_root (s₀ := s3) hrdy hwin (r1.size.trans le2) (q3.size.trans q4.size)
  have depth : Marks (Fenced (List.range s2.parent.size) s3.parent.size) s4 counts.stacking.depth.entries :=
    fun v m => fb (hc.depth v m)
  have hh : ∀ o ∈ counts.heights, Marks (Fenced (List.range s2.parent.size) s3.parent.size) s4 o.entries :=
    fun o m v mv => fb (hc.heights o m v mv)
  have hs := busU_steps (tr := tr4) l counts placements rows ws hw depth (fun v m => fb (hc.memory v m))
    hh pp (fun row m v mv => fb (hrows row m v mv))
  refine (?_ : Steps (List.range s2.parent.size) s3 s4 tr4 _ fun _ res => res.opening.root = root) _ _ _ k4 r4 g4
    |>.elim fun r6 ⟨_,_,er⟩ => ?_
  · refine busTablesU_steps counts _ hs len pos hh fun u9 tr9 bus ev le9 hpt hev => ?_
    have sel : Marks (Fenced (List.range s2.parent.size) s3.parent.size) u9 ev[opKeccak]!.1 ∧
        Marks (Fenced (List.range s2.parent.size) s3.parent.size) u9 ev[opKeccak]!.2 := by
      by_cases hin : opKeccak < ev.length
      · rw [getElem!_pos ev _ hin]; exact hev _ (List.getElem_mem hin)
      · rw [getElem!_neg ev _ hin]; constructor <;> intro _ m <;> cases m
    generalize ev[opKeccak]! = e at sel ⊢
    obtain ⟨pt,vs⟩ := e
    refine Steps.bind (Steps.markQ (keccakClaims_quiet _ _) (fun u le => o u le) (keccakClaims_marked M
      (fun v m => (sel.2 v (List.mem_of_mem_drop (List.mem_of_mem_take m))))
      (fun v m => (sel.2 v (List.mem_of_mem_drop (List.mem_of_mem_take m))))))
      fun u12 tr12 ⟨⟨out,ov⟩,ins,iv⟩ le12 ⟨q12,hk⟩ => ?_
    dsimp only
    split
    · next height hh =>
      have hm : Marks (Fenced (List.range s2.parent.size) s3.parent.size) u12 height.entries := fun v m =>
        (fb (hc.heights height (List.mem_of_getElem? hh) v m)).fenced_grow (by omega)
      refine Steps.bind (keccakU_steps height _ hm (sel.1.quiet M q12) hk.1 hk.2.1 hk.2.2.2)
        fun u13 tr13 ks le13 _ => ?_
      refine Steps.bind (Steps.calm (ringSwitchU_calm _ _ _)) fun u14 tr14 rs le14 _ => ?_
      refine Steps.bind (Steps.calm (by exact Calm.list fun v => exposeCalm v)) fun u15 tr15 bp le15 _ => ?_
      refine Steps.bind (Steps.calm (exposeCalm _)) fun u16 tr16 bv le16 _ => ?_
      refine Steps.bind (Steps.calm (Calm.guard _)) fun u17 tr17 _ le17 _ => ?_
      refine Steps.bind (Steps.calm Calm.sample) fun u18 tr18 a le18 _ => ?_
      refine Steps.bind (Steps.calm (Calm.lift (powers_quiet _ _))) fun u19 tr19 scales le19 _ => ?_
      refine Steps.bind (Steps.calm (Calm.lift (dot_quiet _ _))) fun u20 tr20 target le20 _ => ?_
      exact Steps.pure rfl
    · intro _ _ _ run; simp [StateT.run_failure,Option.failure_eq_none] at run
  · subst er
    exact ⟨r6.state,fun w m => r6.alone w (cells w m).2 fun mr => absurd (List.mem_range.mp mr) (by
      have := (cells w m).1; omega),basis⟩

/-- The recording of the public words, the transcript seed and the walk of a range with its layout keeps the pins
separate and the root words alone, and the basis of the opening performs no join, as `recordedFront_fixed_pins` does for
the fixed front. -/
theorem recordedFrontU_pins {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K} {i : Vector UInt8 32}
    {u : LeanVM.Protocol.Compile.Bytes} {res : Universal.WalkResult} {tr : Transcript} {b : Builder}
    (layout : r.layout code = some l)
    (front : ((do
      let ws ← publicWords i
      let t ← Transcript.new u (LeanVM.Protocol.Verifier.fiatShamirIv code) ws
      (Universal.walk l r ws).run t : Build _).run {}) = some ((res,tr),b)) :
    PinState b ∧ (∀ w ∈ res.opening.root.toList, Alone b w) ∧ ∀ x, Quietly (res.opening.basis x) := by
  obtain ⟨⟨ws,b1⟩,pub,run⟩ := Option.bind_eq_some_iff.mp front
  obtain ⟨⟨t,b2⟩,seed,run⟩ := Option.bind_eq_some_iff.mp run
  have p1 := (publicWords_pins i pub initial_pinState).state
  have g : t.sponge.ground = none := by
    unfold Transcript.new at seed
    obtain ⟨sp,_,hsp,e⟩ := build_bind seed
    cases e
    unfold Sponge.new at hsp
    obtain ⟨_,_,_,hsp⟩ := build_bind hsp
    obtain ⟨_,_,_,hsp⟩ := build_bind hsp
    cases hsp; rfl
  obtain ⟨hs,ht,hw⟩ := seed_before_walk pub seed
  exact walkU_pins layout hs ht hw ((Transcript.new_quiet _ _ _ seed p1.size).state p1) g run

end VerifierCircuit.Proof.Pins.Front
