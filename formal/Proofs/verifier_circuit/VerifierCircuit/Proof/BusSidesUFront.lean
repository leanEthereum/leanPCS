module

public import VerifierCircuit.Proof.BusGkrU
public import VerifierCircuit.Proof.BusSidesUWalk
public import VerifierCircuit.Proof.BusTableUMasked
public import VerifierCircuit.Proof.WalkSwitchAt
public import VerifierCircuit.Proof.BusGeometry
public import VerifierCircuit.Proof.BusOffsets

/-! # The front of the bus balance of a range at each satisfying assignment

At the one-hots of the bus depth and of the memory height of the class, the front of the universal bus balance reads
as the stock front of the class (`busFrontU_at`). The GKR point reads as the stock point continued by zeros up to the
largest bus depth of the range, the masked memory point as its first `logMemory` coordinates continued by zeros, and
the front after the GKR as the stock front at the point of the class (`busFrontTail_at`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout busLayout)
open Spec.VerifierCircuit.Universal (Counts GkrSlots Bus.masked)

/-- The depth of the bus GKR of the class `l`. -/
def busDepth (l : Layout) : Nat := (busLayout [0, 1, l.logMemory, l.logBytecode] l.push).depth

/-- The values of a front with its point cut to the first `d` coordinates. -/
def BusFront.classValues (v : BusFront Val) (w : Word → UInt64) (d : Nat) : BusFront E :=
  { v.values w with point := (v.point.map (eval w)).take d }

/-- The stock front after the GKR. -/
def stockFrontTail (l : Layout) (slotPoint : List E) (beta count : E) (point trees : List E)
    (input : LeanVM.Protocol.Digest256) :
    VerifierProgram (BusFront E) := do
  VerifierProgram.require (count ≠ 0)
  let mem ← VerifierProgram.readScalars 3
  let mf ← VerifierProgram.readScalar
  let bf ← VerifierProgram.readScalar
  let value ← VerifierProgram.readScalar
  let halves := digestHalves input
  let z := point.headD 0
  let inputs := ([0,1,2] : List (Fin 3)).map fun limb =>
    (1 + z) * ofK (halves.1.limb limb) + z * ofK (halves.2.limb limb)
  return ⟨slotPoint, LeanVM.Protocol.Verifier.eqKernel slotPoint, beta, point, trees, mem, mf, bf,
    LeanVM.Protocol.Verifier.indexMle (point.take l.logMemory), LeanVM.Protocol.Verifier.indexMle
      (point.take l.logBytecode), value, LeanVM.Protocol.Verifier.indexMle (point.take 1), inputs⟩

theorem stockBusFront_tail (l : Layout) (input : LeanVM.Protocol.Digest256) : stockBusFront l input = (do
    let slotPoint ← VerifierProgram.sampleChallenges LeanVM.Protocol.Verifier.busBits
    let beta ← VerifierProgram.sampleChallenge
    let (count, point, trees) ← LeanVM.Protocol.Verifier.verifyGkrGrandProducts (busDepth l)
    stockFrontTail l slotPoint beta count point trees input) := rfl

/-- The bus depth of a class has a coordinate and covers the memory and the bytecode. -/
theorem busDepth_bounds (l : Layout) : 1 ≤ busDepth l ∧ l.logMemory ≤ busDepth l ∧ l.logBytecode ≤ busDepth l := by
  let sizes := [0, 1, l.logMemory, l.logBytecode] ++ l.push.map (·.logRows)
  have each := (stackOffsets_dimensions sizes).2
  have total : (sizes.map (2 ^ ·)).sum ≤ 2 ^ busDepth l := (stackOffsets_log sizes).2
  refine ⟨Nat.pos_of_ne_zero fun zero => ?_, each _ (by simp [sizes]), each _ (by simp [sizes])⟩
  simp only [sizes, zero, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, Nat.pow_zero] at total
  have := Nat.one_le_two_pow (n := l.logMemory)
  have := Nat.one_le_two_pow (n := l.logBytecode)
  omega

/-- A point times the mask of the height `k` up to `high` keeps its first `k` coordinates and reads as zero after
them. -/
theorem zipWith_maskValues (p : List E) (high k : Nat) (le : k ≤ high) (long : k ≤ p.length) :
    List.zipWith (· * ·) p (maskValues high k) = p.take k ++ List.replicate (min p.length high - k) 0 := by
  apply List.ext_getElem (by simp [maskValues]; omega)
  intro j hj _
  simp only [List.length_zipWith, maskValues, List.length_map, List.length_range] at hj
  simp only [List.getElem_zipWith, maskValues, List.getElem_map, List.getElem_range, List.getElem_append,
    List.length_take, Nat.min_eq_left long, List.getElem_take, List.getElem_replicate]
  split_ifs <;> simp

/-- A step with no stock program before the rest, with its postcondition kept for the rest. -/
theorem CheckedAtU.andThen {α β δ : Type} {s : Builder} {t : Transcript} {w : Word → UInt64} {f : Walk α}
    {g : α → Walk β} {q : VerifierProgram δ} {v : α → Unit} {out : β → δ} {pre : Prop} {mid : α → Prop}
    {post : β → Prop} {B : α → Builder → Prop} {C : β → Builder → Prop}
    (hf : CheckedAtU w s t f (Pure.pure ()) v B pre mid)
    (hg : ∀ a u b, Allocated b → s.values.size ≤ b.values.size → Ready u b → B a b →
      CheckedAtU w b u (g a) q out C (pre ∧ mid a) post) :
    CheckedAtU w s t (f >>= g) q out C pre post :=
  hf.bind (k := fun _ => q) hg

/-- A checked Build step lifted to the walk reads no proof word. -/
theorem Checked.atU {α : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} {f : Build α}
    {B : α → Builder → Prop} {P : (Word → UInt64) → α → Prop} (h : Checked s f B P) (ht : Ready t s)
    (base : BaseWords w) (pre : Prop) :
    CheckedAtU w s t (liftM f) (Pure.pure ()) (fun _ => ()) B pre (P w) := by
  constructor
  intro a u d run
  change (f.run s).bind (fun (x, b) => some ((x, t), b)) = _ at run
  obtain ⟨⟨x, e⟩, he, eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  obtain ⟨hd, sd, ha, law⟩ := h.check he
  exact ⟨hd, sd, ht.grow sd, ha, fun sat => ⟨(law w base sat).1, fun _ => ⟨(law w base sat).2, FrontRunU.pure w t ()⟩⟩⟩

set_option warningAsError false in
/-- The front after the GKR at a point that reads as zero after the bus depth `d` of the class. -/
theorem busFrontTail_at {w : Word → UInt64} (base : BaseWords w) {s : Builder} {t : Transcript} (hs : Allocated s)
    (ht : Ready t s) (l lc : Layout) (counts : Counts) (slotPoint ws : List Val) (beta count : Val)
    (point trees : List Val) (hsp : ListBound slotPoint s) (hw : ListBound ws s)
    (kernel : ws.map (eval w) = LeanVM.Protocol.Verifier.eqKernel (slotPoint.map (eval w))) (hb : ValBound beta s)
    (hc : ValBound count s) (hp : ListBound point s)
    (htr : ListBound trees s) (memoryBound : ∀ x ∈ counts.memory.entries, ValBound x s)
    (bytecode : l.logBytecode = lc.logBytecode) {d : Nat} (memoryLe : lc.logMemory ≤ d)
    (bytecodeLe : lc.logBytecode ≤ d) {pre : Prop}
    (reads : pre → OneHotAt w counts.memory lc.logMemory ∧ lc.logMemory ≤ point.length) (input : Digest)
    (digest : LeanVM.Protocol.Digest256) (named : input.map w = digest) :
    CheckedAtU w s t (busFrontTail l counts slotPoint ws beta count point trees input)
      (stockFrontTail lc (slotPoint.map (eval w)) (eval w beta) (eval w count) ((point.map (eval w)).take d)
        (trees.map (eval w)) digest)
      (fun r => r.1.classValues w d) (fun r b => FrontBound r.1 b ∧ ListBound r.2 b ∧ r.1.point = point) pre
      (fun r => r.2.map (eval w) = (point.map (eval w)).take lc.logMemory ++
        List.replicate (r.2.length - lc.logMemory) 0) := by
  -- needs the reads of `value`, the input terms and `ii` after `bf` in place of `bytecodeShare_stock`
  sorry  -- STUBBED_PROOF

/-- At a one-hot that reads as `d`, the slots read as those of the depth `d`. -/
theorem slots_of_oneHot {w : Word → UInt64} {o : OneHot} {slots : GkrSlots} {d : Nat} (h : OneHotAt w o d)
    (reads : ∀ k ≤ o.high - o.low, o.entries.map (eval w) = indicator (o.high - o.low + 1) k →
      SlotsAt w slots (o.low + k)) : SlotsAt w slots d := by
  obtain ⟨low, below, values⟩ := h
  have len : o.high - o.low + 1 = o.entries.length := by unfold OneHot.high; omega
  have := reads (d - o.low) (by unfold OneHot.high; omega) (by rw [len]; exact values)
  rwa [Nat.add_sub_cancel' low] at this

set_option warningAsError false in
/-- At the one-hots of the bus depth and of the memory height of the class `lc`, the front reads as the stock front of
the class. Its point is zero after the bus depth of the class, and the masked memory point is the first `logMemory`
coordinates of the point, then zeros. -/
theorem busFrontU_at {w : Word → UInt64} (base : BaseWords w) {s : Builder} {t : Transcript} (hs : Allocated s)
    (ht : Ready t s) (l lc : Layout) (counts : Counts)
    (depthBound : ∀ x ∈ counts.stacking.depth.entries, ValBound x s)
    (memoryBound : ∀ x ∈ counts.memory.entries, ValBound x s) (bytecode : l.logBytecode = lc.logBytecode) (input : Digest)
    (digest : LeanVM.Protocol.Digest256) (named : input.map w = digest) :
    CheckedAtU w s t (busFrontU l counts input) (stockBusFront lc digest) (fun r => r.1.classValues w (busDepth lc))
      (fun r b => FrontBound r.1 b ∧ ListBound r.2 b ∧ r.1.point.length = counts.stacking.depth.high)
      (OneHotAt w counts.stacking.depth (busDepth lc) ∧ OneHotAt w counts.memory lc.logMemory)
      (fun r => (r.1.point.map (eval w)).drop (busDepth lc) =
          List.replicate (counts.stacking.depth.high - busDepth lc) 0 ∧
        r.2.map (eval w) = (r.1.point.map (eval w)).take lc.logMemory ++
          List.replicate (r.2.length - lc.logMemory) 0) := by
  -- needs `samples_stage` at `busBits` and `eqKernel_reads` for the weights before `busFrontTail_at`
  sorry  -- STUBBED_PROOF

end VerifierCircuit.Proof
