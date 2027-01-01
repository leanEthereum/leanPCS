module

public import VerifierCircuit.Proof.ComposePinsFrontBus
import LeanPcs.Field
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

section
variable {ok : Builder → Prop} {G : Builder → Ext → Prop} {s s₀ t : Builder} {tr : Transcript}

theorem trip_get (n : Nat) (i : Fin 3) : (trip n)[i] = n + i := by
  match i with
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl

theorem trip_zero (n : Nat) : (trip n)[0] = n := rfl

theorem three_off {n m : Nat} (h : n + 3 ≤ m) : Marked (Off (· ≠ (trip n)[0])) s (three m) := fun x hx i => by
  obtain rfl : trip m = x := Option.some.inj (hx : some (trip m) = some x)
  rw [trip_get,trip_zero]; have := i.isLt; word_omega

theorem Ext.not_mem {x : Ext} {w : Word} (h : ∀ j : Fin 3, x[j] ≠ w) : w ∉ x.toList := fun m => by
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp m
  exact h ⟨j,by simpa using hj⟩ (by simpa using e)

/-- An assertion keeps alone cells whose words are on neither side. -/
theorem AloneCells.assert {a b : Val} {y : Ext} (al : AloneCells s y) (run : (a.assertEq b).run s = some ((),t))
    (st : PinState s) (ha : ∀ x, a.cells = some x → ∀ i : Fin 3, y[i] ≠ 0 → y[i] ∉ x.toList)
    (hb : ∀ x, b.cells = some x → ∀ i : Fin 3, y[i] ≠ 0 → y[i] ∉ x.toList) : AloneCells t y := fun i =>
  (al i).imp_right fun ⟨a,d⟩ => ⟨assertEq_alone run st a (fun x hx => ha x hx i a.ne_zero)
    (fun x hx => hb x hx i a.ne_zero),d⟩

theorem combine_marked (M : Mark ok G) {beta a b c : Val} (hbeta : Marked G s beta) (ha : Marked G s a)
    (hb : Marked G s b) (hc : Marked G s c) :
    WEnds ok s tr (do a.add (← beta.mul (← b.add (← beta.mul c))) : Walk Val) fun t v => Marked G t v := by
  refine WEnds.bind M (WalkQuietly.lift (Val.mul_quiet _ _)) (WEnds.lift (Ends.mul M hbeta hc))
    fun u1 tr1 x1 q1 h1 => ?_
  refine WEnds.bind M (WalkQuietly.lift (Val.add_quiet _ _)) (WEnds.lift (Ends.add M (hb.quiet M q1) h1))
    fun u2 tr2 x2 q2 h2 => ?_
  refine WEnds.bind M (WalkQuietly.lift (Val.mul_quiet _ _)) (WEnds.lift (Ends.mul M (hbeta.quiet M (q1.trans q2)) h2))
    fun u3 tr3 x3 q3 h3 => ?_
  exact WEnds.lift (Ends.add M (ha.quiet M ((q1.trans q2).trans q3)) h3)

/-- A combination whose first value is alone and whose other values avoid its first word is alone. -/
theorem combine_alone {beta a b c v : Val} {tr' : Transcript}
    (run : ((do a.add (← beta.mul (← b.add (← beta.mul c))) : Walk Val).run tr).run s = some ((v,tr'),t))
    (st : PinState s) {y : Ext} (ha : a.cells = some y) (al : AloneCells s y) (o : Up (· ≠ y[0]) s)
    (hbeta : Marked (Off (· ≠ y[0])) s beta) (hb : Marked (Off (· ≠ y[0])) s b) (hc : Marked (Off (· ≠ y[0])) s c) :
    AloneVal t v := by
  have O := off_mark (· ≠ y[0])
  obtain ⟨x1,tr1,u1,r1,run⟩ := walk_bind run
  obtain ⟨x2,tr2,u2,r2,run⟩ := walk_bind run
  obtain ⟨x3,tr3,u3,r3,r4⟩ := walk_bind run
  obtain ⟨r1,-⟩ := lift_run r1
  obtain ⟨r2,-⟩ := lift_run r2
  obtain ⟨r3,-⟩ := lift_run r3
  obtain ⟨r4,-⟩ := lift_run r4
  have q1 := Val.mul_quiet _ _ r1 st.size
  have q2 := Val.add_quiet _ _ r2 (q1.values st.size)
  have q3 := Val.mul_quiet _ _ r3 (q2.values (q1.values st.size))
  have h1 := mul_marked O r1 st o hbeta hc
  have h2 := add_marked O r2 (q1.state st) (O.ok_quiet q1 o) (hb.quiet O q1) h1
  have h3 := mul_marked O r3 ((q1.trans q2).state st) (O.ok_quiet (q1.trans q2) o) (hbeta.quiet O (q1.trans q2)) h2
  exact (add_alone_left r4 (((q1.trans q2).trans q3).state st) ha (al.quiet ((q1.trans q2).trans q3))
    fun x hx => Off.ne (h3 x hx)).1

/-- A dot product with scalers on the right has marked cells, whatever the left side holds. -/
theorem dot_scaled_right (M : Mark ok G) {left right : List Val} (hr : ∀ v ∈ right, Scaler G s v) :
    Ends ok s (dot left right) fun t v => Marked G t v := by
  unfold dot
  refine Ends.bind M (Quietly.guard _) (Ends.guard _) fun u _ q _ => ?_
  refine Ends.fold M (fun _ _ => by repeat quiet_step) (Marked.constant 0) fun u2 b ⟨x,y⟩ m q2 hb => ?_
  have hy := (hr y (List.of_mem_zip m).2).quiet M (q.trans q2)
  exact Ends.bind M (Val.mul_quiet _ _) (fun _ _ run st o => mul_scaled_right M run st o hy) fun u3 p q3 hp =>
    Ends.add M (hb.quiet M q3) hp

end

end VerifierCircuit.Proof.Pins.Front
