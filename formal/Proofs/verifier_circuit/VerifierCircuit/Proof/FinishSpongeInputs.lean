module

public import VerifierCircuit.Proof.FinishArithmeticReady

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Protocol.KeccakHash
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Parameters (keccakRC keccakRho keccakPi)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- Ordinary arithmetic and joins can extend the allocation without emitting a permutation. -/
@[instance_reducible] def arithmeticRecording : BuilderInvariant where
  rel s t := RecordingGrowth s t ∧ t.circuit.permutations = s.circuit.permutations
  refl s := ⟨growthInvariant.refl s,rfl⟩
  trans a b := ⟨growthInvariant.trans a.1 b.1,b.2.trans a.2⟩
  free run := ⟨growthInvariant.free run,by cases run; rfl⟩
  constant {s t v i} run := ⟨growthInvariant.constant run,by
    cases h : s.constants[v]? <;> simp [Word.constant,h,Word.free] at run <;> obtain ⟨_,rfl⟩ := run <;> rfl⟩
  join run := ⟨growthInvariant.join run,by cases run; rfl⟩
  gate g prior bounded fresh := ⟨growthInvariant.gate g prior.1 bounded fresh,prior.2⟩

attribute [local instance] arithmeticRecording

private theorem inputOfDuplex {s : Builder} {st : Lanes} (hs : Allocated s) (hl : Bounded st s) (xs : List Word)
    (hx : ∀ i ∈ xs, i < s.values.size) : Bounded (Sponge.duplexLanes 0 st xs) s := by
  intro k h
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
  simp only [Vector.getElem_toList,Sponge.duplexLanes,Vector.getElem_ofFn]
  split
  · rw [List.getD_eq_getElem?_getD]
    cases e : xs[j]? with
    | none => exact Nat.zero_lt_of_lt hs.base
    | some x => exact hx _ (List.mem_of_getElem? e)
  · exact hl _ (by simp)

private def spongeGroup (x : Val × UInt64) : Build (List Word) := do
  return (← x.1.limbs).toList ++ [← Word.constant x.2]

private theorem groupStep {I : Builder → Prop} [HashInputSteps I] {q : Builder} (x : Val × UInt64)
    (hx : ValBound x.1 q) :
    StateStep I q (spongeGroup x) (fun ws b => ∀ j ∈ ws, j < b.values.size) := by
  unfold spongeGroup
  apply (HashInputSteps.limbs _ hx).bind
  intro limbs t _ _ h
  apply (HashInputSteps.constant _ _).bind
  intro w b _ growth bound
  exact .pure (fun j hj => (List.mem_append.mp hj).elim (fun m => (h j m).trans_le growth)
    (fun m => (List.mem_singleton.mp m) ▸ bound))

theorem spongeBound_grow {p : Sponge} {s t : Builder} (hp : SpongeBound p s) (sz : s.values.size ≤ t.values.size) :
    SpongeBound p t := ⟨fun j h => (hp.state j h).trans_le sz,
      fun x h => valBound_grow (hp.pending x h) sz,fun x h => valBound_grow (hp.ground x h) sz⟩

/-- Every padded lane of an actual duplex is in range when its permutation is emitted. -/
theorem duplex_inputs {I : Builder → Prop} [HashInputSteps I] {s : Builder} {p : Sponge} (hp : SpongeBound p s) :
    StateStep I s p.duplex (fun q b => SpongeBound q b) := by
  change StateStep _ _ (p.pending.mapM spongeGroup >>= _) _
  apply (StateStep.mapList p.pending (P := fun (ws : List Word) t => ∀ j ∈ ws, j < t.values.size)
    (fun h sz j hj => (h j hj).trans_le sz)
    (fun x e b sz => groupStep (I := I) x (valBound_grow (hp.pending x e) sz))).bind
  intro gs b hb sb words
  apply (HashInputSteps.permutation (inputOfDuplex (HashInputSteps.allocated hb)
      (fun j hj => (hp.state j hj).trans_le sb) gs.flatten
    (fun j h => by obtain ⟨ws,atGroup,hit⟩ := List.mem_flatten.mp h; exact words ws atGroup j hit))).bind
  intro out t _ sz ho
  exact .pure ⟨ho,by simp,fun x e => valBound_grow (hp.ground x e) (sb.trans sz)⟩

/-- The IV words, four public words and zero lanes of the seed permutation are in range. -/
theorem seed_inputs {I : Builder → Prop} [HashInputSteps I] {s : Builder} (iv : Digest256) (ws : Digest)
    (hw : Bounded ws s) :
    StateStep I s (Sponge.new iv ws) (fun p b => SpongeBound p b) := by
  apply (StateStep.mapVector iv (P := fun j b => j < b.values.size) (fun h z => h.trans_le z)
    (fun v _ t _ => HashInputSteps.constant (I := I) v t)).bind
  intro input b hb sz h
  have lanes : Bounded (Sponge.seedLanes 0 input ws) b := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hj
    simp only [Sponge.seedLanes,Vector.getElem_toList,Vector.getElem_ofFn]
    split
    · exact h _ (by simp)
    · split
      · exact (hw _ (by simp)).trans_le sz
      · exact Nat.zero_lt_of_lt (HashInputSteps.allocated hb).base
  apply (HashInputSteps.permutation lanes).bind; intro out t _ _ ho
  exact .pure ⟨ho,by simp,by simp⟩

end VerifierCircuit.Proof
