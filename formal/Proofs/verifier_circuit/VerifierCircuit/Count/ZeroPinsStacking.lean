module

public import VerifierCircuit.Count.ZeroPinsOneHot
import Batteries.Control.Lemmas

/-! # The copy class of word 0 through stacking

The minimum stack log and the number of bus blocks ensure that both size checks use at least one bit.
When the power has cells, the check pairs the new output of `powerOf` with the older cells of the scaled power.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal Proof Proof.Pins Proof.Pins.Front
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem power_safe {s u : Builder} {a b : Val} (st : PinState s) (q : Quiet s u)
    (ha : GateOut s.parent.size u a) (hb : AloneVal s b) : ZeroSafe u a b := by
  obtain ⟨x,hx,ax,_,new⟩ := ha
  obtain ⟨y,hy,ay⟩ := hb
  have old := AloneCells.bound ay st
  have fx := ax.fresh (q.state st)
  unfold ZeroSafe
  rw [hx,hy]
  refine ⟨fun i => ⟨(fx i).1,Nat.lt_of_lt_of_le (old i) q.size⟩,fun _ => ?_,fun _ _ i _ => (fx i).2⟩
  intro n hn _
  by_cases z : (x.toList.zip y.toList)[n].1 = 0
  · have n3 : n < 3 := by simpa using hn
    let i : Fin 3 := ⟨n,n3⟩
    simp only [List.getElem_zip,Vector.getElem_toList] at z ⊢
    rcases ay.quiet q i with h | ⟨al,dist⟩
    · left
      change root u.parent x[i] = root u.parent y[i]
      rw [h,show x[i] = 0 from z]
    refine .inr ⟨y[i],.inr rfl,al.plain,fun m hm ne => ?_⟩
    have m3 : m < 3 := by simpa using hm
    let j : Fin 3 := ⟨m,m3⟩
    refine ⟨fun e => ?_,fun e => dist j (fun h => ne (congrArg Fin.val h)) (al.only _ e)⟩
    have eq : x[j] = y[i] := al.only _ e
    have h := new j
    rw [eq] at h
    exact Nat.not_le_of_lt (old i) (h.resolve_left al.ne_zero)
  · exact .inr (fresh_pairs ax new old hn z)

private theorem exponent_zero {s t : Builder} {p : Val} {e stop : Nat} {bits : List Val}
    (run : (exponentBits p e 0 stop).run s = some (bits,t)) (st : PinState s) (z : ZeroPins s)
    (hp : p.cells = none ∨ AloneVal s p) (pos : 0 < stop ∨ 0 < e) : PinState t ∧ ZeroPins t := by
  unfold exponentBits at run
  obtain ⟨c,u,hv,run⟩ := build_bind run
  cases hv
  split at run
  · have q := (by repeat quiet_step : Quietly _) run st.size
    exact ⟨q.state st,z.quiet st q⟩
  rename_i ne
  have al := hp.resolve_left fun h => ne (by
    obtain ⟨cells,k⟩ := p
    cases h
    simp [Val.constant,Val.assigned])
  obtain ⟨bs,u1,h1,run⟩ := build_bind run
  obtain ⟨r1,lt,vs,eq,len,words⟩ := hints_run h1 st
  have z1 : ZeroPins u1 := by
    unfold Universal.hints at h1
    obtain ⟨_,_,hg,k⟩ := build_bind h1
    obtain ⟨-,rfl⟩ := guard_run hg
    obtain ⟨_,_,hb,ret⟩ := build_bind k
    cases ret
    exact booleans_zero hb st z
  simp only [List.replicate_zero,List.nil_append] at eq
  subst bs
  obtain ⟨v,u2,h2,run⟩ := build_bind run
  obtain ⟨q,-,fresh⟩ := powerOf_run (fun b m => by
    obtain ⟨w,h,_,hi⟩ := words b m
    exact .inr ⟨w,h,hi⟩) h2 r1.state
  have nonempty : vs ≠ [] := by
    rintro rfl
    simp only [List.length_nil,Nat.sub_zero] at len
    rw [← len,pow_zero] at lt
    omega
  obtain ⟨b,m⟩ := List.exists_mem_of_ne_nil vs nonempty
  obtain ⟨w,rfl,-⟩ := words b m
  have gate := fresh ⟨_,m,by intro h; cases h⟩
  obtain ⟨_,_,ha,ret⟩ := build_bind run
  cases ret
  have st2 := q.state r1.state
  exact ⟨assertEq_state ha st2 (.inl (gate.alone.fresh st2)),
    ZeroPins.assertEq ha (z1.quiet r1.state q) st2 (power_safe r1.state q gate (AloneVal.reach al r1))⟩

private theorem logSize_zero {s t : Builder} {total : Total} {floor : Nat} {out : OneHot × List Val}
    (run : (logSize total floor).run s = some (out,t)) (st : PinState s) (z : ZeroPins s)
    (pos : 0 < floor ∨ 1 < total.value) : PinState t ∧ ZeroPins t := by
  unfold logSize at run
  dsimp only at run
  obtain ⟨p,u,h1,run⟩ := build_bind run
  have q := Val.mul_quiet _ _ h1 st.size
  have hp : p.cells = none ∨ AloneVal u p := by
    rcases mul_none_right h1 rfl with ⟨_,rfl,_⟩ | ⟨_,_,hs⟩
    · exact .inl rfl
    rcases scale_cells hs st with ⟨_,rfl,_⟩ | ⟨h,_⟩ | ⟨_,al,_⟩
    · exact .inl rfl
    · exact absurd h (show gen⁻¹ ≠ 1 by rw [Ne,inv_eq_one]; decide)
    · exact .inr al
  obtain ⟨_,u2,h2,run⟩ := build_bind run
  obtain ⟨st2,z2⟩ := exponent_zero h2 (q.state st) (z.quiet st q) hp (by omega)
  have q2 := (by repeat quiet_step : Quietly _) run st2.size
  exact ⟨q2.state st2,z2.quiet st2 q2⟩

private theorem fixed_quiet (d value : Nat) : Quietly (OneHot.new d d value) := by
  unfold OneHot.new
  refine Quietly.bind (Quietly.guard _) fun _ => ?_
  refine Quietly.bind (Quietly.guard _) fun _ => ?_
  rw [Nat.sub_self]
  rintro s _ _ ⟨⟩ _
  exact Quiet.refl s

private theorem lanes_quiet (stack : OneHot) (bits : List Val) (total : Total) :
    Quietly (Universal.lanes stack bits total) := by
  unfold Universal.lanes
  repeat first | apply fixed_quiet | quiet_step

attribute [local instance] lexOrd

private theorem order_quiet (memory : OneHot) (heights : List OneHot) (sources : Std.TreeSet Source) :
    Quietly (Order.new memory heights sources) := by
  dsimp only [Order.new,Universal.power]
  repeat first | apply fixed_quiet | quiet_step

private theorem greater_quiet (a b : Source) : StateQuietly (Order.greater a b) := by
  unfold Order.greater
  have modify_quiet (f : Order → Order) : StateQuietly (modify f : StateT Order Build PUnit) :=
    fun o => Quietly.pure ((),f o)
  simp only [liftM,monadLift,MonadLift.monadLift]
  repeat first
    | apply StateQuietly.get | apply modify_quiet | apply StateQuietly.option | apply StateQuietly.list
    | apply StateQuietly.pure | apply StateQuietly.bind | apply StateQuietly.lift | quiet_step

private theorem layOut_quiet (kappas : List Source) : StateQuietly (Order.layOut kappas) := by
  let _ : PortActions (StateT Order Build) := ⟨StateQuietly,StateQuietly.pure,StateQuietly.bind⟩
  simp only [Order.layOut,Std.Legacy.Range.forIn_eq_forIn_range',Universal.power,liftM,monadLift,MonadLift.monadLift]
  repeat first
    | apply StateQuietly.get | apply greater_quiet | apply StateQuietly.option | apply StateQuietly.list
    | apply StateQuietly.pure | apply StateQuietly.bind | apply StateQuietly.lift
    | apply keepPorts_for (m := StateT Order Build) | apply keepPorts_fold (m := StateT Order Build) | quiet_step

private theorem layOut_length {kappas : List Source} {s t : Builder} {o o' : Order} {res : List Block × Total}
    (run : ((Order.layOut kappas).run o).run s = some ((res,o'),t)) : kappas.length ≤ res.2.value := by
  have lower {ks : List Source} {os : List OneHot} {P : Source → OneHot → Prop} (h : List.Forall₂ P ks os) :
      ks.length ≤ (os.map fun k => 2 ^ k.value).sum := by
    induction h with
    | nil => exact Nat.le_refl _
    | cons _ _ ih =>
      rw [List.length_cons,List.map_cons,List.sum_cons,Nat.add_comm]
      exact Nat.add_le_add (Nat.two_pow_pos _) ih
  simp only [Order.layOut,StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨⟨sizes,_⟩,_⟩,h,run⟩ := Option.bind_eq_some_iff.mp run
  have found : (kappas.mapM fun k => (·.oneHot) <$> o.kappas[k]?) = some sizes := by
    revert h
    cases (kappas.mapM fun k => (·.oneHot) <$> o.kappas[k]?) <;> intro h <;> cases h
    rfl
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  exact lower (mapM_some found)

private theorem bus_length (l : LeanVM.Protocol.Verifier.Layout) :
    1 < ((blockKappaSources l.logBytecode).splitAt (4 + l.push.length)).1.length := by
  simp only [List.splitAt_eq,List.length_take,blockKappaSources,List.length_append,List.length_cons,List.length_nil]
  omega

/-- Stacking the columns and bus blocks keeps nonzero constants out of the class of word 0. -/
theorem stackingU_zero {old : List Word} {s₀ s : Builder} {memory : OneHot} {heights : List OneHot}
    (l : LeanVM.Protocol.Verifier.Layout) (hm : memory.low ≤ memory.value ∧ Marks (Late s₀.parent.size) s
                                            memory.entries)
    (hh : ∀ o ∈ heights, o.low ≤ o.value ∧ Marks (Late s₀.parent.size) s o.entries) :
    ZBKeeps old s₀ s (Stacking.new memory heights l) := by
  intro result t run r z
  unfold Stacking.new at run
  dsimp only at run
  obtain ⟨_,u0,hg,run0⟩ := build_bind run
  obtain ⟨-,e⟩ := guard_run hg
  subst u0
  obtain ⟨o,u1,ho,run⟩ := build_bind run0
  have st1 := (order_new_steps _ hm hh _ _ ho r).1.state
  have z1 := z.quiet r.state (order_quiet _ _ _ ho r.state.size)
  obtain ⟨⟨⟨_,_,_,busTotal,_⟩,_⟩,u2,hl,run⟩ := build_bind run
  have q2 := (StateQuietly.bind (layOut_quiet _) fun _ =>
    StateQuietly.bind (layOut_quiet _) fun _ =>
    StateQuietly.bind (layOut_quiet _) fun _ => StateQuietly.pure _) o hl st1.size
  have bus : 1 < busTotal.value := by
    simp only [StateT.run_bind] at hl
    obtain ⟨_,_,hl⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨⟨⟨_,_⟩,_⟩,h,hl⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨_,_,hl⟩ := Option.bind_eq_some_iff.mp hl
    cases hl
    exact Nat.lt_of_lt_of_le (bus_length l) (layOut_length h)
  obtain ⟨_,u3,h3,run⟩ := build_bind run
  obtain ⟨st3,z3⟩ := logSize_zero h3 (q2.state st1) (z1.quiet st1 q2) (.inl (by decide))
  obtain ⟨_,u4,h4,run⟩ := build_bind run
  have q4 := lanes_quiet _ _ _ h4 st3.size
  obtain ⟨_,u5,h5,run⟩ := build_bind run
  obtain ⟨st5,z5⟩ := logSize_zero h5 (q4.state st3) (z3.quiet st3 q4) (.inr bus)
  have slot (k : Option Nat) {f : Nat → Build Block} (h : ∀ i, Quietly (f i)) : Quietly (k.mapM f) := by
    cases k
    · exact Quietly.pure _
    · exact Quietly.map _ (h _)
  exact z5.quiet st5 ((by repeat first | apply slot | quiet_step : Quietly _) run st5.size)

end VerifierCircuit.Count
