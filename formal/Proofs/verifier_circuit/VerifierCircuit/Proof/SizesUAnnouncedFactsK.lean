module

public import VerifierCircuit.Proof.WhirLevelULadderK

/-! # The announced sizes in `K`

From a builder whose cell zero is the constant zero, the size gadget `Universal.readAnnounced` keeps it, and the
activity bit and the tree heights of each level of its ladder are in `K` (`readAnnouncedU_inK`). The entries of the
one-hots of the rate (`OneHot.new_inK`) and of the stack log (`logSize_inK`) are in `K`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeafClaims

attribute [local instance high] LeafClaims.zeroInvariant
attribute [local instance] statePortActions

/-- One step that keeps the ports. -/
local macro "zero_step" : tactic => `(tactic| first
  | monad_port | with_reducible apply OneHot.new_ports | with_reducible apply OneHot.select_ports
  | with_reducible apply rowCountU_ports | with_reducible apply Order.new_ports
  | with_reducible apply logSize_ports | with_reducible apply lanes_ports
  | with_reducible apply keepPorts_optionMap | with_reducible apply statePorts_run
  | exact Order.layOut_ports _ _ | exact KeepsPorts.pure _ | port_step)

/-- The steps that keep the ports. -/
local macro "zero_port" : tactic => `(tactic| repeat zero_step)

private theorem kept {α : Type} {f : Build α} (k : PortsKept f) : ZeroKept f (fun _ => True) :=
  ZeroKept.ofPorts k ⟨fun _ => trivial⟩

private theorem booleans_inK (bs : List Bool) : ZeroKept (booleans bs) (fun vs => ∀ v ∈ vs, InK v) := by
  unfold booleans
  refine (kept (by zero_port)).bind fun words _ => (kept (by zero_port)).bind fun _ _ => .pure ?_
  simp only [List.mem_map]
  rintro _ ⟨i, _, rfl⟩
  exact InK.ofWord i

private theorem eqKernel_inK {point : List Val} (hp : ∀ x ∈ point, InK x) :
    ZeroKept (eqKernel point) (fun vs => ∀ v ∈ vs, InK v) := by
  unfold eqKernel
  refine ZeroKept.foldlM (I := fun low : List Val => ∀ v ∈ low, InK v) point (fun low r hl hr => ?_) _
    (by simpa using InK.constant ⟨rfl, rfl⟩)
  refine (zeroKept_mapM low (P := fun p : Val × Val => InK p.1 ∧ InK p.2) fun v hv => ?_).bind
    fun pairs hpairs => .pure fun x hx => ?_
  · exact (InK.mul (hl v hv) (hp r hr)).bind fun hi hhi => (InK.add (hl v hv) hhi).bind fun _ ha => .pure ⟨ha, hhi⟩
  · simp only [List.mem_append, List.mem_map] at hx
    rcases hx with ⟨p, hp', rfl⟩ | ⟨p, hp', rfl⟩
    exacts [(hpairs p hp').1, (hpairs p hp').2]

/-- The entries of a one-hot are in `K`. -/
theorem OneHot.new_inK (low high value : Nat) :
    ZeroKept (OneHot.new low high value) (fun o => ∀ x ∈ o.entries, InK x) := by
  unfold OneHot.new
  refine (ZeroKept.guard _).bind fun _ _ => (ZeroKept.guard _).bind fun _ _ => ?_
  refine (booleans_inK _).bind fun bits hb => (eqKernel_inK hb).bind fun entries he => ?_
  exact (kept (by zero_port)).bind fun _ _ => .pure fun x hx => he x (List.mem_of_mem_take hx)

private theorem hints_inK (value start stop : Nat) :
    ZeroKept (Universal.hints value start stop) (fun vs => ∀ v ∈ vs, InK v) := by
  unfold Universal.hints
  refine (ZeroKept.guard _).bind fun _ _ => (booleans_inK _).bind fun bits hb => .pure fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx
  · exact (List.eq_of_mem_replicate hx) ▸ InK.constant ⟨rfl, rfl⟩
  · exact hb x hx

private theorem exponentBits_inK (power : Val) (exponent start stop : Nat) :
    ZeroKept (Universal.exponentBits power exponent start stop) (fun vs => ∀ v ∈ vs, InK v) := by
  unfold Universal.exponentBits
  refine (kept (keepPorts_valValue _)).bind fun _ _ => ?_
  split
  · refine (kept (keepPorts_valValue _)).bind fun _ _ => (ZeroKept.guard _).bind fun _ _ => .pure ?_
    simp only [List.mem_map]
    rintro _ ⟨k, _, rfl⟩
    split <;> exact InK.constant ⟨rfl, rfl⟩
  · exact (hints_inK _ _ _).bind fun bits hb => (kept (powerOf_ports _)).bind fun _ _ =>
      (kept (keepPorts_assert _ _)).bind fun _ _ => .pure hb

/-- The entries of the one-hot of the log size of a total are in `K`. -/
theorem logSize_inK (total : Universal.Total) (floor : Nat) :
    ZeroKept (Universal.logSize total floor) (fun p => ∀ x ∈ p.1.entries, InK x) := by
  unfold Universal.logSize
  dsimp only
  refine (kept (keepPorts_mul _ _)).bind fun _ _ => (exponentBits_inK _ _ _ _).bind fun bits hb => ?_
  refine (ZeroKept.foldlM (I := fun st : List Val × Val => (∀ x ∈ st.1, InK x) ∧ InK st.2) _
    (fun st k hst _ => ?_) _ ⟨by simp, InK.constant ⟨rfl, rfl⟩⟩).bind fun st hst => ?_
  · obtain ⟨below, product⟩ := st
    exact (zeroKept_lift _).bind fun bit hbit =>
      (InK.add (InK.constant ⟨rfl, rfl⟩) (hb bit (List.mem_of_getElem? hbit))).bind fun _ ha =>
      (InK.mul hst.2 ha).bind fun p hp => .pure ⟨fun x hx => (List.mem_cons.mp hx).elim (· ▸ hp) (hst.1 x), hp⟩
  obtain ⟨below, _⟩ := st
  have all : ∀ x ∈ below ++ [Val.constant 1], InK x := fun x hx =>
    (List.mem_append.mp hx).elim (hst.1 x) fun e => (List.mem_singleton.mp e) ▸ InK.constant ⟨rfl, rfl⟩
  refine (zeroKept_lift _).bind fun first hfirst => ?_
  refine (zeroKept_mapM _ (P := InK) fun ab hab => ?_).bind fun entries he => .pure fun x hx => ?_
  · obtain ⟨a, b⟩ := ab
    exact InK.add (all a (List.of_mem_zip hab).1) (all b (List.mem_of_mem_tail (List.of_mem_zip hab).2))
  · rcases List.mem_cons.mp hx with rfl | hx
    exacts [all _ (List.mem_of_mem_head? hfirst), he x hx]

/-- The entries of the one-hot of the stack log of the stacking are in `K`. -/
theorem Stacking.new_inK (memory : OneHot) (heights : List OneHot) (layout : LeanVM.Protocol.Verifier.Layout) :
    ZeroKept (Universal.Stacking.new memory heights layout) (fun st => ∀ x ∈ st.stack.entries, InK x) := by
  unfold Universal.Stacking.new
  dsimp only
  refine (ZeroKept.guard _).bind fun _ _ => (kept (by zero_port)).bind fun order _ => ?_
  refine (kept (by zero_port)).bind fun laid _ => ?_
  obtain ⟨⟨stacked, stackTotal, push, busTotal, count⟩, order⟩ := laid
  refine (logSize_inK _ _).bind fun sized hs => ?_
  obtain ⟨stack, bits⟩ := sized
  exact (kept (by zero_port)).bind fun _ _ => (kept (by zero_port)).bind fun _ _ =>
    (kept (by zero_port)).bind fun _ _ => (kept (by zero_port)).bind fun _ _ =>
    (kept (by zero_port)).bind fun _ _ => (kept (by zero_port)).bind fun _ _ => .pure hs

private theorem announcedSize_inK (low high value : Nat) (announced : Val) :
    ZeroKept (announcedSize low high value announced) (fun o => ∀ x ∈ o.entries, InK x) := by
  unfold announcedSize
  exact (OneHot.new_inK _ _ _).bind fun _ h => (kept (by zero_port)).bind fun _ _ =>
    (kept (by zero_port)).bind fun _ _ => .pure h

private theorem sizesOf_inK (l : LeanVM.Protocol.Verifier.Layout) (r : Universal.Range) (announced : List Val) (c :
                                                                                                                 Shape)
                                                                                                                     :
    ZeroKept (sizesOf l r announced c)
      (fun x => ∀ slot ∈ x.1.ladder.levels, InK slot.active ∧ ∀ y ∈ slot.height.entries, InK y) := by
  unfold sizesOf
  refine (announcedSize_inK _ _ _ _).bind fun memory _ => (announcedSize_inK _ _ _ _).bind fun rate hr => ?_
  refine (kept (by zero_port)).bind fun heights _ => (kept (by zero_port)).bind fun rows _ => ?_
  rw [counts_form]
  simp only [bind_assoc, pure_bind]
  exact (Stacking.new_inK _ _ _).bind fun st hst => (ladderOf_inK hst hr).bind fun _ hl => .pure hl

private theorem chooseClass_same {r : Universal.Range} {announced : List Val} {bytecode : List K}
    {tr u : Transcript} {s t : Builder} {c : Shape}
    (run : ((chooseClass r announced bytecode).run tr).run s = some ((c, u), t)) : t = s := by
  unfold chooseClass at run
  rw [StateT.run_bind] at run
  change ((((r.find announced bytecode) >>= fun x => pure (x, tr)) >>= _).run s) = _ at run
  rw [bind_assoc, StateT.run_bind] at run
  obtain ⟨⟨x, b⟩, found, run⟩ := Option.bind_eq_some_iff.mp run
  obtain rfl := rangeFind_run found
  simp only [pure_bind] at run
  cases x <;> cases run <;> rfl

/-- Each run of `readAnnounced` from a builder whose cell zero is the constant zero keeps it, and the activity bit and
the tree heights of each level of its ladder are in `K`. -/
theorem readAnnouncedU_inK (l : LeanVM.Protocol.Verifier.Layout) (r : Universal.Range) {s b : Builder} {t u :
                                                                                                         Transcript}
    {x : Universal.Counts × List (List Val)}
    (zero : s.constants[(0 : UInt64)]? = some 0)
    (run : ((Universal.readAnnounced l r).run t).run s = some ((x, u), b)) :
    b.constants[(0 : UInt64)]? = some 0 ∧
      ∀ slot ∈ x.1.ladder.levels, LeafClaims.InK slot.active ∧ ∀ y ∈ slot.height.entries, LeafClaims.InK y := by
  rw [readAnnouncedU_form, StateT.run_bind] at run
  obtain ⟨⟨⟨announced, y⟩, b₁⟩, read, run⟩ := Option.bind_eq_some_iff.mp run
  have scalars : PortsKept (Transcript.nextScalars (2 + LeanVM.Protocol.Verifier.tables.length)) :=
    keepPorts_list _ fun _ => scalar_ports
  have zero₁ := (scalars t).eq read zero
  dsimp only at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨⟨c, z⟩, b₂⟩, chosen, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain rfl := chooseClass_same chosen
  change ((sizesOf l r announced c >>= fun x => pure (x, z)).run b₂) = _ at rest
  rw [StateT.run_bind] at rest
  obtain ⟨⟨x', e⟩, sized, rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  exact (sizesOf_inK l r announced c).run zero₁ sized

end VerifierCircuit.Proof
