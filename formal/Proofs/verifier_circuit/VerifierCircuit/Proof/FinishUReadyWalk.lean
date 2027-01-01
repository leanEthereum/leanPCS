module

public import VerifierCircuit.Proof.FinishUReadyTable
public import VerifierCircuit.Proof.FinishUReadyAnnounced
public import VerifierCircuit.Proof.FinishUReadyKeccak
public import VerifierCircuit.Proof.FinishURingWeightReady
public import VerifierCircuit.Proof.FinishUPortsGrowth
public import Spec.VerifierCircuit.Universal.Walk
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.AsmUWalkRecordsSteps

/-! # Readiness of the walk of a range

The walk of a range keeps the builder ready for the finisher, for any hints. It bounds the root, the ladder, the
target and the bytecode claim of its result, and the basis of its opening is a ready step with a bounded value at each
later bounded point. The Keccak reduction needs facts of the runs besides bounds (`KeccakRunsU`). The slots of a ready
builder cover the permutation inputs, so the end of the walk also meets `PermutationsReady`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout tables opKeccak)
open Spec.VerifierCircuit.Universal (Range Counts Placements)

/-- Facts of the runs of the walk of `r` at the layout `l` that the Keccak reduction needs besides bounds. -/
structure KeccakRunsU (l : Layout) (r : Range) : Prop where
  /-- The Keccak reduction takes the instance from the first four coordinates of its point. -/
  four : 4 ≤ l.tableLogHeights[opKeccak]!
  /-- The one-hot of the Keccak height has an entry, and its top is the Keccak height of `l`. -/
  heights : WalkReturns (Universal.readAnnounced l r) fun x =>
    ∀ o ∈ x.1.heights[opKeccak]?, 0 < o.entries.length ∧ o.high = l.tableLogHeights[opKeccak]!
  /-- The Keccak point of the table sumcheck has one coordinate for each row bit below the top of the one-hot. -/
  points : ∀ counts forms fp point target,
    WalkReturns (Universal.tableSumcheck tables counts forms fp point target) fun ev =>
      ∀ o ∈ counts.heights[opKeccak]?, 0 < o.entries.length → (ev[opKeccak]!).1.length = o.high

private theorem ReadyWalk.withReturns {α : Type} {s : Builder} {t : Transcript} {f : Walk α}
    {P : α → Builder → Prop} {R : α → Prop} (h : ReadyWalk s t f P) (w : WalkReturns f R) :
    ReadyWalk s t f (fun x b => P x b ∧ R x) :=
  ⟨fun hs ht run => let ⟨a, b, c, d⟩ := h.run hs ht run; ⟨a, b, c, d, w.run run⟩⟩

private theorem ReadyWalk.bindSponge {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} {S R : Sponge → Prop} (a : ReadyWalk s t f P)
    (sr : SpongeRuns f S R) (hS : S t.sponge)
    (b : ∀ x u c, s.values.size ≤ c.values.size → P x c → R u.sponge → ReadyWalk c u (g x) Q) :
    ReadyWalk s t (f >>= g) Q := by
  constructor; intro _ _ _ hs ht run
  change ((f.run t).run s).bind _ = _ at run
  obtain ⟨⟨⟨x, u⟩, c⟩, one, two⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨hc, sz, hu, hx⟩ := a.run hs ht one
  obtain ⟨hd, more, hv, hy⟩ := (b x u c sz hx (sr.run one hS)).run hc hu two
  exact ⟨hd, sz.trans more, hv, hy⟩

private theorem ReadyWalk.of_recording {α : Type} {s : Builder} {t : Transcript} {f : Walk α}
    {P : α → Builder → Prop} (h : FinishReady s → SpongeBound t.sponge s → FinishRecordingStage s t f P) :
    ReadyWalk s t f P := by
  constructor; intro x u b hs ht run
  obtain ⟨a, v, c, run', hc, sz, ⟨hv, -⟩, p⟩ := h hs ht
  rw [run] at run'
  cases run'
  exact ⟨hc, sz, hv, p⟩

private theorem ReadyWalk.failure {α : Type} {s : Builder} {t : Transcript} {P : α → Builder → Prop} :
    ReadyWalk s t (failure : Walk α) P :=
  ⟨fun _ _ run => by simp [StateT.run_failure, Option.failure_eq_none] at run⟩

private theorem walkGuard (p : Prop) [Decidable p] (s : Builder) (t : Transcript) :
    ReadyWalk s t (guard p) (fun _ _ => True) := by
  by_cases h : p
  · simpa [h] using ReadyWalk.pure (s := s) (t := t) (a := ()) (P := fun _ _ => True) trivial
  · constructor; intro _ _ _ _ _ run; simp [h, StateT.run_failure, Option.failure_eq_none] at run

private theorem countsGrow {counts : Counts} {s b : Builder} (h : CountsBound counts s)
    (z : s.values.size ≤ b.values.size) : CountsBound counts b :=
  ⟨h.1.grow z, fun o m => (h.2.1 o m).grow z, h.2.2.1.grow z, h.2.2.2.grow z⟩

private theorem ladderGrow {ladder : Universal.Whir.Ladder} {b c : Builder} (h : LadderBound ladder b)
    (z : b.values.size ≤ c.values.size) : LadderBound ladder c := by
  obtain ⟨hs, hr, hl, hv, ho⟩ := h
  refine ⟨hs.grow z, hr.grow z, hl.grow z, fun l m => ?_, listBound_grow ho z⟩
  obtain ⟨a, x, n, t, sm, q, o, bl⟩ := hv l m
  exact ⟨valBound_grow a z, valBound_grow x z, valBound_grow n z, t.grow z, listBound_grow sm z, listBound_grow q z,
    listBound_grow o z, listBound_grow bl z⟩

private theorem rowsIndex {rows : List TableEvaluations} {s : Builder} (h : RowsBound rows s) (i : Nat) :
    ListBound rows[i]!.1 s ∧ ListBound rows[i]!.2 s := by
  by_cases hi : i < rows.length
  · rw [getElem!_pos rows i hi]
    exact h _ (List.getElem_mem hi)
  · rw [getElem!_neg rows i hi]
    exact ⟨(fun _ m => nomatch m), (fun _ m => nomatch m)⟩

private theorem exposeWalk_ready (v : Val) {s : Builder} (t : Transcript) (hv : ValBound v s) :
    ReadyWalk s t (do
      let limbs ← v.limbs
      for w in limbs do Word.expose w
      return limbs : Walk Ext) Bounded := by
  refine (ReadyWalk.liftBuild (readyLimbs v hv)).bind fun limbs u b z bounds => ?_
  change ReadyWalk b u (do
    let _ ← forIn limbs.toArray PUnit.unit (fun i _ => do Word.expose i; return .yield PUnit.unit)
    pure limbs) _
  rw [← Array.forIn_toList]
  refine (ReadyWalk.forList _ _ _ (fun _ _ => True) trivial fun i hit _ c u' zc _ => ?_).bind
    fun _ _ d zd _ => .pure (bounds.grow zd)
  have ex : ReadyStep c (Word.expose i) (fun _ _ => True) := by
    constructor; rintro ⟨⟩ e hc re
    exact ⟨expose_ready hc (hc.allocated.size ▸ (bounds i hit).trans_le zc) re, by cases re; rfl, trivial⟩
  exact (ReadyWalk.liftBuild ex).bind fun _ _ _ _ _ => .pure trivial

-- Needs the walk without the public phase (#1298) and the table phase with `powers xc nTrees` (#1237).
set_option warningAsError false in
/-- The walk of a range keeps the builder ready for the finisher and bounds the root, the ladder, the target and the
bytecode claim. The basis of the opening is a ready step with a bounded value at each later bounded point. -/
theorem walkU_ready (l : Layout) (r : Range) {ws : Digest} (s : Builder) (t : Transcript) (hw : Bounded ws s)
    (runs : KeccakRunsU l r) :
    ReadyWalk s t (Universal.walk l r ws) (fun res b => Bounded res.opening.root b ∧
      LadderBound res.opening.ladder b ∧ ValBound res.opening.target b ∧ (∀ p ∈ res.bytecodePoint, Bounded p b) ∧
      Bounded res.bytecodeValue b ∧
      ∀ pt c, b.values.size ≤ c.values.size → ListBound pt c → ReadyStep c (res.opening.basis pt) ValBound) := by sorry  -- STUBBED_PROOF

end VerifierCircuit.Proof
