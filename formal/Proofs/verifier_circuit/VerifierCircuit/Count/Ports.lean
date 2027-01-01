module

public import Spec.Pi1.Layout
public import VerifierCircuit.Count.Bus
public import VerifierCircuit.Proof.AsmUWalkFacts
public import VerifierCircuit.Proof.ComposeUVerifier

/-!
# Public ports of the universal circuit

The front exposes the public input, then the limbs of the bytecode point and value.
The bus depth covers the bytecode, and the share sumcheck adds four coordinates.
The opening and the final renumbering preserve the number of ports.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)
open Spec.Pi1 (inputPorts)
open Statement (Admitted circuit)
open Proof

variable {p : LeanIsaProgram} {cap : Security.Pi1.Capacity} {c : Circuit} {e : Universal.PoolEncoding}

/-- The circuit comes from the front and opening recorded with empty hints. -/
theorem circuit_recorded (ha : Admitted p cap) (hc : circuit (bytecodeWords p) cap = some (c, e)) :
    ∃ r l f o, Universal.Range.ofCapacity (bytecodeWords p) cap = some r ∧ r.layout (bytecodeWords p) = some l ∧
      recordedFrontU l r (bytecodeWords p) (Vector.replicate 32 0) [] f ∧ recordedOpeningU f o ∧
      c = o.builder.finishWithWires.circuit := by
  obtain ⟨r, l, range, layout⟩ := capacityRange_of_admitted ha.1 ha.2
  obtain ⟨f, front⟩ := walkU_records range layout (Vector.replicate 32 0) []
  obtain ⟨o, opening⟩ := recordedOpeningU_empty range layout front
  have built := ComposeU.circuit_of_trace layout (ComposeU.trace_of_phases front opening)
  rw [Statement.circuit, range] at hc
  exact ⟨r, l, f, o, range, layout, front, opening, (Prod.mk.inj (Option.some.inj (hc.symm.trans built))).1⟩

private theorem logBytecode {r : Universal.Range} {l : LeanVM.Protocol.Verifier.Layout}
    (hr : r.layout (bytecodeWords p) = some l) : l.logBytecode = p.logSize := by
  obtain ⟨-, -, -, -, top, built, rfl⟩ := range_layout_facts hr
  obtain ⟨n, hn, -, -, -, -, -, -, -, -, -, eq, -⟩ := buildLayout_parts built
  have length : (bytecodeWords p).length = 2 ^ (p.logSize + 4) := by
    simp [bytecodeWords, List.length_flatMap, pow_add]
    omega
  rw [LeanVM.Protocol.Verifier.log2Strict, length] at hn
  split at hn
  · cases hn
    change top.logBytecode = _
    simp [eq, bitLength, LeanVM.Protocol.Verifier.busBits]
  · contradiction

private theorem stacking_depth (l : LeanVM.Protocol.Verifier.Layout) (memory : OneHot) (heights : List OneHot) (push :
                                                                                                                 l.push.length = (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum) :
    BuildReturns (Universal.Stacking.new memory heights l) fun st => l.logBytecode ≤ st.depth.high := by
  constructor
  intro s t st run
  obtain ⟨_, _, -, depth⟩ := stacking_highs push run
  rw [depth]
  refine Nat.le_trans ?_ ((Nat.le_max_right _ _).trans (Nat.le_max_left _ _))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine Nat.le_trans ?_ ((log2Ceil_le _ _).mp le_rfl)
  rw [pushTotal_value]
  iterate 6 apply Nat.le_add_right_of_le
  exact Nat.le_add_left _ _

private theorem announced_depth {r : Universal.Range} {l : LeanVM.Protocol.Verifier.Layout} {code : List K}
    (hr : r.layout code = some l) :
    WalkReturns (Universal.readAnnounced l r) fun x => l.logBytecode ≤ x.1.stacking.depth.high := by
  rw [readAnnouncedU_form]
  refine WalkReturns.skip _ fun _ => WalkReturns.skip _ fun _ => BuildReturns.liftWalk ?_
  unfold Proof.sizesOf
  refine BuildReturns.skip _ fun memory => BuildReturns.skip _ fun rate => BuildReturns.skip _ fun heights =>
    BuildReturns.skip _ fun rows => ?_
  rw [counts_form, bind_assoc]
  refine (stacking_depth l memory heights (range_layout_window hr).2.1).bind fun st h => ?_
  rw [bind_assoc]
  exact BuildReturns.skip _ fun _ => by rw [pure_bind]; exact BuildReturns.pure h

open Pins.Front (walk_bind lift_run)

private theorem after_gkr {l : LeanVM.Protocol.Verifier.Layout} {point : List Val} (hpt : l.logBytecode ≤ point.length)
    (counts : Universal.Counts) (ws : List Val) (beta count : Val) (trees : List Val) :
    WalkReturns (busFrontTail l counts ws beta count point trees)
      fun r => r.1.bytecodePoint.length = l.logBytecode + 4 := by
  unfold busFrontTail
  iterate 8 refine WalkReturns.skip _ fun _ => ?_
  unfold bytecodeShare
  rw [bind_assoc]
  refine WalkReturns.skip _ fun share => ?_
  have slots : WalkReturns (sumcheck share 3 (List.replicate LeanVM.Protocol.Verifier.busBits none))
      fun x => x.1.length = 4 := by
    constructor
    rintro _ _ _ _ ⟨pt, v⟩ h
    exact (sumcheck_length _ _ _ h).trans (List.length_replicate ..)
  rw [bind_assoc]
  refine slots.bind fun ⟨xs, v⟩ len => ?_
  repeat first | rw [bind_assoc] | rw [pure_bind] | refine WalkReturns.skip _ fun _ => ?_
  exact WalkReturns.pure (by simp only [List.length_append, List.length_take, Nat.min_eq_left hpt, len])

private theorem bus_length {l : LeanVM.Protocol.Verifier.Layout} {counts : Universal.Counts}
    {placements : Universal.Placements} {rows : List (List Val)} {input : Digest} {s b : Builder} {t u : Transcript}
    {bus : BusResult}
    (depth : l.logBytecode ≤ counts.stacking.depth.high) (hs : Balanced s) (ht : Ready t)
    (run : ((Universal.verifyBusBalance l counts placements rows input).run t).run s = some ((bus, u), b)) :
    bus.bytecodePoint.length = l.logBytecode + 4 := by
  rw [busU_split] at run
  obtain ⟨⟨v, m⟩, _, _, front, body⟩ := walk_bind run
  unfold busFrontU at front
  obtain ⟨ws, _, _, samples, more⟩ := walk_bind front
  obtain ⟨beta, _, _, sample, more⟩ := walk_bind more
  obtain ⟨x, _, _, new, more⟩ := walk_bind more
  obtain ⟨⟨count, pt, trees⟩, _, _, steps, tail⟩ := walk_bind more
  obtain ⟨-, h₁, r₁, -⟩ := samples_costs _ t ht hs samples
  obtain ⟨-, h₂, r₂, -⟩ := sample_costs _ r₁ h₁ sample
  obtain ⟨-, h₃, r₃, high, active⟩ := lift_costs (slots_costs _) _ r₂ h₂ new
  have len := (verifyGkrGrandProducts_costs x _ r₃ h₃ steps).2.2.2
  change pt.length = _ at len
  have result := (after_gkr (l := l) (point := pt) (by omega) counts ws beta count trees).run tail
  have out := (lift_run body).1
  unfold busBodyU at out
  iterate 4 obtain ⟨_, _, -, out⟩ := run_bind out
  cases out
  exact result

/-- The builder operations before the opening keep the list of shuffles. -/
@[instance_reducible] def sameShuffles : BuilderInvariant where
  rel s t := s.circuit.shuffles = t.circuit.shuffles
  refl _ := rfl
  trans := Eq.trans
  free := by rintro _ _ _ _ ⟨⟩; rfl
  constant := by
    intro s t v i h
    cases eq : s.constants[v]? <;> simp [Word.constant, eq, Word.free] at h <;> obtain ⟨-, rfl⟩ := h <;> rfl
  join := by rintro _ _ _ _ ⟨⟩; rfl
  gate _ same _ _ := same

attribute [local instance] sameShuffles

instance : PermutationInvariant sameShuffles := ⟨fun _ _ _ => rfl⟩

theorem seed_shuffles {i iv u ws s t a} (pub : (publicWords i).run {} = some (ws,s))
    (seed : (Transcript.new u iv ws).run s = some (t,a)) : a.circuit.shuffles = #[] := by
  have expose (w : Word) : PortsKept (Word.expose w) := ⟨fun run => by cases run; rfl⟩
  have words : PortsKept (publicWords i) := by
    unfold publicWords
    apply keepPorts_vec
    intro _
    refine PortActions.bind (keepPorts_free _) fun w => PortActions.bind (expose w) fun _ => ?_
    exact PortActions.bind (keepPorts_bits _ _) fun _ => PortActions.bind (keepPorts_pack _ _) fun x =>
      PortActions.bind (keepPorts_limbs x) fun _ => PortActions.pure _
  have start : PortsKept (Transcript.new u iv ws) := by
    unfold Transcript.new Sponge.new
    refine PortActions.bind ?_ fun _ => PortActions.pure _
    exact PortActions.bind (keepPorts_vec iv keepPorts_constant) fun _ =>
      PortActions.bind (keepPorts_keccak _) fun _ => PortActions.pure _
  have eq : ({} : Builder).circuit.shuffles = a.circuit.shuffles :=
    Eq.trans (KeepsPorts.eq words pub) (KeepsPorts.eq start seed)
  exact eq.symm

private theorem walk_length {r : Universal.Range} {l : LeanVM.Protocol.Verifier.Layout} {code : List K}
    {s b : Builder} {t u : Transcript} {res : Universal.WalkResult} {ws : Digest}
    (hr : r.layout code = some l) (hs : Balanced s) (ht : QueueOk t.sponge)
    (walk : ((Universal.walk l r ws).run t).run s = some ((res, u), b)) :
    res.bytecodePoint.length = l.logBytecode + 4 := by
  unfold Universal.walk at walk
  obtain ⟨⟨counts, rows⟩, _, _, read, more⟩ := walk_bind walk
  obtain ⟨placements, _, _, places, more⟩ := walk_bind more
  obtain ⟨root, _, _, digest, more⟩ := walk_bind more
  obtain ⟨ood, _, _, hOod, more⟩ := walk_bind more
  obtain ⟨bus, _, d, balance, tail⟩ := walk_bind more
  have step {α : Type} {f : Walk α} {x t u s b} (run : (f.run t).run s = some ((x, u), b))
      (kept : PortsKept f) (queue : QueueKept f) (h : Balanced s ∧ QueueOk t.sponge) :
      Balanced b ∧ QueueOk u.sponge := by
    have eq : s.circuit.shuffles = b.circuit.shuffles := (kept t).eq run
    exact ⟨fun sh m => h.1 sh (eq ▸ m), queue.run h.2 run⟩
  have a₁ := step read (readAnnouncedU_ports l r) (readAnnouncedU_ports (act := queueActions) l r) ⟨hs, ht⟩
  have a₂ := step places (keepPorts_lift (Placements.new_ports _ _)) (SpongePost.lift _) a₁
  have a₃ := step digest digest_ports (digestU (act := queueActions)) a₂
  have a₄ := step hOod (readOodU_ports _) (readOodU_ports (act := queueActions) _) a₃
  have len := bus_length ((announced_depth hr).run read) a₄.1 a₄.2.1 balance
  refine WalkReturns.run (P := fun r : Universal.WalkResult => r.bytecodePoint.length = l.logBytecode + 4) ?_ tail
  refine WalkReturns.skip _ fun _ => WalkReturns.skip _ fun _ => WalkReturns.skip _ fun _ =>
    WalkReturns.skip _ fun _ => WalkReturns.skip _ fun _ => WalkReturns.skip _ fun _ =>
    WalkReturns.skip _ fun ⟨⟨_, _⟩, _, _⟩ => ?_
  dsimp only
  split
  · refine WalkReturns.skip _ fun ⟨_, _⟩ => WalkReturns.skip _ fun ⟨_, _⟩ => ?_
    have expose (f : Val → Walk Ext) :
        WalkReturns (bus.bytecodePoint.mapM f) (fun pt => pt.length = l.logBytecode + 4) :=
      ⟨fun run => (walkMapM_length _ _ _ _ run).trans len⟩
    refine (expose _).bind fun _ h => ?_
    repeat first | exact WalkReturns.pure h | refine WalkReturns.skip _ fun _ => ?_
  · exact ⟨fun run => by simp [StateT.run_failure, Option.failure_eq_none] at run⟩

private theorem finish_ports (b : Builder) :
    b.finishWithWires.circuit.ports.size = b.circuit.ports.size := by
  simp only [Builder.finishWithWires, Id.run, bind, pure, renumber, Array.size_map]

/-- The public ports hold the input words and three limbs per coordinate and value. -/
theorem ports (ha : Admitted p cap) (hc : circuit (bytecodeWords p) cap = some (c, e)) :
    c.ports.size = inputPorts + 3 * (p.logSize + 4 + 1) := by
  obtain ⟨r, l, f, o, -, layout, front, opening, rfl⟩ := circuit_recorded ha hc
  obtain ⟨ws, _, _, a, pub, seed, walk⟩ := frontU_parts front
  have queue := (seed_backed seed).queue
  have balanced : Balanced a := by
    intro sh mem
    rw [seed_shuffles pub seed] at mem
    exact False.elim (List.not_mem_nil (Array.mem_toList_iff.mpr mem))
  have point := walk_length layout balanced ⟨queue.rate, queue.ground⟩ walk
  obtain ⟨len, order⟩ := ComposeU.port_order front
  rw [finish_ports, ComposeU.opening_ports front opening, order, List.size_toArray]
  simp [publicPortList, len, List.length_flatMap, point, logBytecode layout, inputPorts, Nat.mul_comm, Nat.mul_add]

end VerifierCircuit.Count

end
