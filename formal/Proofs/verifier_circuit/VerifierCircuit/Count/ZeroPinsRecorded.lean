module

public import VerifierCircuit.Count.ZeroPinsFront
public import VerifierCircuit.Count.ZeroPinsWhir
public import VerifierCircuit.Proof.AsmUTraceBounds
public import VerifierCircuit.Count.Ports

/-! # The copy class of word 0 after a complete recording

The front and WHIR on the pool keep `ZeroPins`, so the class of word 0 holds no cached word of a nonzero constant.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit Proof
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)

theorem recordedU_zero {p : LeanIsaProgram} {cap : Security.Pi1.Capacity} {r : Universal.Range}
    {l : LeanVM.Protocol.Verifier.Layout}
    (hc : Universal.Range.ofCapacity (bytecodeWords p) cap = some r)
    (hr : r.layout (bytecodeWords p) = some l) {f : FrontTraceU} {o : OpeningTraceU}
    (front : recordedFrontU l r (bytecodeWords p) (Vector.replicate 32 0) [] f)
    (opening : recordedOpeningU f o) :
    ∀ (k : UInt64) (i : Word), o.builder.constants[k]? = some i → root o.builder.parent i = 0 → k = 0 := by
  obtain ⟨st, -, quiet⟩ := Pins.Front.recordedFrontU_pins hr front
  obtain ⟨-, ready, -, -, target, -, cells, -⟩ := recordedFrontU_state hc hr front
  obtain ⟨ws, b, t, a, pub, seed, walk⟩ := frontU_parts front
  obtain ⟨alloc, readyA, -, -, -⟩ := initial_prefix pub seed rfl
  obtain ⟨counts, rows, t₁, a₁, sizes, ladderEq⟩ := walk_ladder walk
  obtain ⟨final, slots⟩ :=
    readAnnouncedU_ladderPins hr alloc readyA sizes ((readAnnouncedU_constantStack l r).run sizes)
  rw [← ladderEq] at final slots
  exact recordedOpeningU_zeroPins (recordedFrontU_zeroPins hr front) st ready.2 quiet
    (below_of_bound target st.size)
    (fun lv m => ⟨below_of_bound (cells.2.2.2.1 lv m).1 st.size,
      fun q mq => below_of_bound ((cells.2.2.2.1 lv m).2.2.2.2.2.1 q mq) st.size⟩)
    (fun x m => below_of_bound (cells.2.2.2.2 x m) st.size) final slots opening

end VerifierCircuit.Count
