module

public import VerifierCircuit.Proof.BusSidesUFront
public import VerifierCircuit.Proof.BusForwardFront
public import VerifierCircuit.Proof.BusGkrUForward

/-! # The front of the bus balance of a range from an accepting stock run

At hints that read the one-hots of the bus depth and of the memory height as those of the class `lc`, the front of the
universal bus balance replays the stock front of the class (`busFrontU_forward`). The slots of the bus depth come
first and have no stock step. The GKR at these slots replays the stock GKR of the class
(`verifyGkrGrandProductsU_forward`), and the front after the GKR replays the stock front after the GKR at the point of
the class (`busFrontTail_forward`). A lifted step that only an extract lemma reads replays with
`ForwardU.liftChecked`. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout busBits)
open Spec.VerifierCircuit.Universal (Counts GkrSlots Bus.masked)

/-- A lifted recorder step that records for any hints replays a pure stock program. Its result reads as its extract
lemma says at each assignment that agrees with the end. -/
theorem ForwardU.liftChecked {α β : Type} {s : Builder} {t : Transcript} (f : Build α) (y : β)
    {B C : α → Builder → Prop} {P : (Word → UInt64) → α → Prop} {R : (Word → UInt64) → α → β → Prop}
    (recd : Allocated s → Replay s f B) (check : Allocated s → Checked s f C P)
    (read : ∀ w a, Agrees w s → P w a → R w a y) : ForwardU s t (liftM f) (Pure.pure y) B R := by
  constructor
  intro q q' z sync run
  cases run
  obtain ⟨a, b, re, hb, e, ha⟩ := recd sync.allocated
  have honest := e.honest sync.honest
  refine ⟨a, t, b, by simp [re], ForwardPrefixU.same e t, ⟨hb, sync.ready.lift e, honest, sync.proof, sync.live,
    fun w hw => sync.sponge w (e.agrees hw)⟩, ha, fun w hw => read w a (e.agrees hw) ?_⟩
  exact (((check sync.allocated).check re).2.2.2 w ⟨(base_reads hb hw).2, (base_reads hb hw).1⟩ (honest w hw)).2

/-- A lifted recorder step with no stock program, then a continuation that has the readings of the step. -/
theorem ForwardU.liftThen {α β δ : Type} {s : Builder} {t : Transcript} {f : Build α} {g : α → Walk β}
    {p : VerifierProgram δ} {B : α → Builder → Prop} {C : β → Builder → Prop} (P : (Word → UInt64) → α → Prop)
    {S : (Word → UInt64) → β → δ → Prop} (hf : ForwardU s t (liftM f) (Pure.pure ()) B fun w a _ => P w a)
    (hg : ∀ a u b, ForwardPrefixU s t b u → B a b → (∀ w, Agrees w b → P w a) → ForwardU b u (g a) p C S) :
    ForwardU s t (liftM f >>= g) p C S :=
  hf.bind (k := fun _ => p) fun a u b _ pre hb hp => hg a u b pre hb hp

set_option warningAsError false in
/-- The front after the GKR replays the stock front after the GKR at the point of the class, the first `d`
coordinates of the point. The point stays zero after `d`, and the masked memory point reads as its first `logMemory`
coordinates, then zeros. -/
theorem busFrontTail_forward {s : Builder} (t : Transcript) (l lc : Layout) (counts : Counts)
    (slotPoint ws : List Val) (beta count : Val) (point trees : List Val) (sp' : List E) (beta' count' : E)
    (pt' trees' : List E) (hsp : ListBound slotPoint s) (hw : ListBound ws s) (nw : ws.length = 2 ^ busBits)
    (hb : ValBound beta s) (hc : ValBound count s)
    (hp : ListBound point s) (htr : ListBound trees s) (memoryBound : ∀ x ∈ counts.memory.entries, ValBound x s)
    (bytecode : l.logBytecode = lc.logBytecode) {d : Nat} (memoryLe : lc.logMemory ≤ d)
    (bytecodeLe : lc.logBytecode ≤ d) (long : d ≤ point.length)
    (memory : ∀ w, Agrees w s → OneHotAt w counts.memory lc.logMemory)
    (values : ∀ w, Agrees w s → slotPoint.map (eval w) = sp' ∧
      ws.map (eval w) = LeanVM.Protocol.Verifier.eqKernel sp' ∧ eval w beta = beta' ∧ eval w count = count' ∧
      (point.map (eval w)).take d = pt' ∧ trees.map (eval w) = trees')
    (zeros : ∀ w, Agrees w s → (point.map (eval w)).drop d = List.replicate (point.length - d) 0)
    (input : Digest) (digest : LeanVM.Protocol.Digest256) (hi : Bounded input s)
    (named : ∀ w, Agrees w s → input.map w = digest) :
    ForwardU s t (busFrontTail l counts slotPoint ws beta count point trees input)
      (stockFrontTail lc sp' beta' count' pt' trees' digest)
      (fun r b => FrontBound r.1 b ∧ ListBound r.2 b ∧ r.1.weights = ws ∧ r.1.point = point)
      (fun w r v => r.1.classValues w d = v ∧ (point.map (eval w)).drop d = List.replicate (point.length - d) 0 ∧
        r.2.map (eval w) = (point.map (eval w)).take lc.logMemory ++ List.replicate (r.2.length - lc.logMemory) 0) := by
  -- needs the forward steps of `value`, the input terms and `ii` in place of `bytecodeShare_forward`
  sorry  -- STUBBED_PROOF

set_option warningAsError false in
/-- Where the transcript reads proof bytes, at hints that read the one-hots of the bus depth and of the memory height
as those of the class `lc`, the front replays the stock front of the class. Its point is zero after the bus depth of
the class, and the masked memory point is the first `logMemory` coordinates of the point, then zeros. -/
theorem busFrontU_forward {s : Builder} (t : Transcript) (reads : t.reads = true) (l lc : Layout) (counts : Counts)
    (depthBound : ∀ x ∈ counts.stacking.depth.entries, ValBound x s)
    (memoryBound : ∀ x ∈ counts.memory.entries, ValBound x s) (bytecode : l.logBytecode = lc.logBytecode)
    (classes : ∀ w, Agrees w s → OneHotAt w counts.stacking.depth (busDepth lc) ∧
      OneHotAt w counts.memory lc.logMemory) (input : Digest) (digest : LeanVM.Protocol.Digest256) (hi : Bounded input s)
    (named : ∀ w, Agrees w s → input.map w = digest) :
    ForwardU s t (busFrontU l counts input) (stockBusFront lc digest)
      (fun r b => FrontBound r.1 b ∧ ListBound r.2 b ∧ r.1.weights.length = 2 ^ busBits ∧
        r.1.point.length = counts.stacking.depth.high)
      (fun w r v => r.1.classValues w (busDepth lc) = v ∧
        (r.1.point.map (eval w)).drop (busDepth lc) = List.replicate (counts.stacking.depth.high - busDepth lc) 0 ∧
        r.2.map (eval w) = (r.1.point.map (eval w)).take lc.logMemory ++
          List.replicate (r.2.length - lc.logMemory) 0) := by
  -- needs the forward step of `samples busBits` and of `eqKernel` before `busFrontTail_forward`
  sorry  -- STUBBED_PROOF

end VerifierCircuit.Proof
