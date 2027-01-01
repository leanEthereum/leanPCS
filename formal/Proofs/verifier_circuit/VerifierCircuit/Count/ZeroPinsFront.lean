module

public import VerifierCircuit.Count.ZeroPinsBus
public import VerifierCircuit.Count.ZeroPinsKeccak
public import VerifierCircuit.Count.ZeroPinsSizes
public import VerifierCircuit.Proof.AsmUBase
public import VerifierCircuit.Proof.FinishWhirUProductRecorded
public import VerifierCircuit.Proof.ComposePinsUWalk
import Batteries.Control.Lemmas

/-! # The copy class of word 0 after the front

The recording of the public words, the transcript seed and the walk of a range keeps `ZeroPins`. The walk follows
`Pins.Front.walkU_pins`; each phase with assertions supplies `ZeroSafe` or plain cells at its assertions.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal Proof Proof.Pins
open Proof.Pins.Front
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

theorem vector_inv {α β : Type} {n : Nat} (v : Vector α n) (f : α → Build β) {I : Builder → Prop}
    (h : ∀ x, ∀ {s y t}, (f x).run s = some (y,t) → I s → I t) :
    ∀ {s y t}, (v.mapM f).run s = some (y,t) → I s → I t := by
  intro s y t run hs
  have eq : Array.toList <$> (Vector.toArray <$> v.mapM f) = v.toList.mapM f := by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl
  have list : (v.toList.mapM f).run s = some (y.toList,t) := by rw [← eq]; simp only [StateT.run_map,run]; rfl
  clear run eq
  generalize v.toList = xs at list
  generalize y.toList = ys at list
  induction xs generalizing s ys with
  | nil => simp at list; obtain ⟨-,rfl⟩ := list; exact hs
  | cons x xs ih =>
    rw [List.mapM_cons] at list
    obtain ⟨z, u, hx, rest⟩ := build_bind list
    obtain ⟨zs, u', hxs, done⟩ := build_bind rest
    cases done
    exact ih (h x hx hs) zs hxs

theorem publicWords_zero {i : Vector UInt8 32} {ws : Digest} {b : Builder}
    (run : (publicWords i).run {} = some (ws,b)) :
    ZeroPins b := by
  refine (vector_inv _ _ (I := fun s => PinState s ∧ ZeroPins s) (fun k s y t run ⟨st, hs⟩ => ?_) run
    ⟨initial_pinState, ZeroPins.initial⟩).2
  obtain ⟨w, s1, hw, run⟩ := build_bind run
  obtain ⟨_, s2, he, run⟩ := build_bind run
  obtain ⟨bs, s3, hb, run⟩ := build_bind run
  obtain ⟨p, s4, hp, run⟩ := build_bind run
  obtain ⟨l, s5, hl, done⟩ := build_bind run
  cases done
  have q1 := Pins.Word.free_quiet _ hw st.size
  have st1 := q1.state st
  have fresh : w = s.parent.size ∧ s1.constants = s.constants ∧ s1.parent.size = s.parent.size + 1 := by
    simp only [Word.free, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind] at hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
    exact ⟨st.size.symm, rfl, by simp⟩
  have al1 : Alone s1 w := alone_new q1 st (Nat.le_of_eq fresh.1.symm)
    (by rw [fresh.2.2, fresh.1]; exact Nat.lt_succ_self _)
    (fun k hk => by rw [fresh.2.1] at hk; have := st.cached k w hk; rw [fresh.1] at this; exact Nat.lt_irrefl _ this)
  have q2 := Pins.Word.expose_quiet _ he st1.size
  have st2 := q2.state st1
  have st3 := (bits_reach (old := [w]) hb st2 (by simp)).1.state
  have z3 := bits_zero hb st2 ((hs.quiet st q1).quiet st1 q2) (al1.quiet q2)
  have q4 := Pins.pack_quiet _ _ hp st3.size
  have q5 := Pins.Val.limbs_quiet _ hl (q4.state st3).size
  exact ⟨(q4.trans q5).state st3, z3.quiet st3 (q4.trans q5)⟩

private theorem exposeCalm (v : Val) : Calm (do
    let limbs ← (liftM v.limbs : Walk Ext)
    for w in limbs do (liftM (Word.expose w) : Walk Unit)
    return limbs) := by
  refine Calm.bind (Calm.lift (Val.limbs_quiet v)) fun e => ?_
  let step (i : Word) (_ : PUnit) : Walk (ForInStep PUnit) := do liftM (Word.expose i); pure (.yield ())
  change Calm (do let _ ← forIn e.toArray PUnit.unit step; pure e)
  rw [← Array.forIn_toList]
  exact Calm.bind (Calm.loop fun i _ => Calm.bind (Calm.lift (Word.expose_quiet i)) fun _ => Calm.pure _)
    fun _ => Calm.pure _

set_option warningAsError false in
/-- The walk of a range from a separate builder with `ZeroPins` and a transcript without a held challenge ends with
`ZeroPins`. The steps follow `Pins.Front.walkU_pins`. -/
theorem walkU_zero {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {ws : Digest} {tr tr' : Transcript} {s t : Builder}
    {res : Universal.WalkResult} {code : List K} (hr : r.layout code = some l)
    (hrdy : FinishReady s) (hsp : SpongeBound tr.sponge s) (hwin : Bounded ws s)
    (st : PinState s) (z : ZeroPins s)
    (g : tr.sponge.ground = none) (run : ((Universal.walk l r ws).run tr).run s = some ((res,tr'),t)) :
    ZeroPins t := by sorry  -- STUBBED_PROOF
-- Needs the port of `walk467_zero` (TRIAL-PINS `Short.lean:1703`) with `bus_zero` and the new `busTablesU_zero`.

set_option warningAsError false in
/-- The front recording of a range with its layout ends with `ZeroPins`, for any input and proof hints. -/
theorem recordedFrontU_zeroPins {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K} {i : Vector UInt8 32}
    {u : LeanVM.Protocol.Compile.Bytes} {f : FrontTraceU} (hr : r.layout code = some l)
    (front : recordedFrontU l r code i u f) : ZeroPins f.builder := by sorry  -- STUBBED_PROOF
-- Needs the readiness facts after the seed for the new `walkU_zero`, as `recordedFrontU_pins`.

end VerifierCircuit.Count
