module

public import VerifierCircuit.Proof.ComposePinsWhirBase
public import VerifierCircuit.Proof.FinishShuffleSources
public import VerifierCircuit.Proof.WhirRunsMerkle
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Whir

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- A word cached at `s` or new since `s`. -/
def Made (s : Builder) (w : Word) : Prop := (∃ k : UInt64, s.constants[k]? = some w) ∨ s.parent.size ≤ w

section
variable {old : List Word} {s₀ s t : Builder}

theorem Made.quiet {w : Word} (q : Quiet s t) (h : Made t w) : Made s w := by
  rcases h with ⟨k,hk⟩ | big
  · rcases q.pins k w hk with old | ⟨lo,_⟩
    · exact .inl ⟨k,old⟩
    · exact .inr lo
  · exact .inr (Nat.le_trans q.size big)

theorem Made.fine {w : Word} (r : Reach old s₀ s) (h : Made s w) : Fine old s₀ w := by
  rcases h with ⟨k,hk⟩ | big
  · exact (reach_closed r).cached k w hk
  · exact (reach_closed r).new w big

theorem keccak_words {input out : Lanes} (run : (keccak_f input).run s = some (out,t))
    (size : s.parent.size = s.values.size) : ∀ w ∈ out.toList, Made s w := by
  unfold keccak_f at run
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · exact constant_vector_words run size
  · obtain ⟨⟨o,q2⟩,ho,run⟩ := Option.bind_eq_some_iff.mp run
    simp only [modify,modifyGet,MonadStateOf.modifyGet,pure] at run
    cases run
    obtain ⟨hd,-,-⟩ := vector_frees ho
    intro w m
    right
    rw [hd,List.mem_range'_1] at m
    omega

end

section
variable {α β : Type} {old : List Word} {s₀ s t : Builder} {tr : Transcript}

end

section
variable {old : List Word} {s₀ s t : Builder} {tr : Transcript}

theorem aloneVal_vec {q : Builder} {b : Word} (a0 : Alone q b) (a1 : Alone q (b + 1)) (a2 : Alone q (b + 2)) :
    AloneVal q (Val.fromLimbs #v[b,b + 1,b + 2]) := by
  refine ⟨_,rfl,fun i => .inr ?_⟩
  match i with
  | ⟨0,_⟩ => exact ⟨a0,fun j ne => by match j with | ⟨0,_⟩ => exact absurd rfl ne | ⟨1,_⟩ | ⟨2,_⟩ => simp⟩
  | ⟨1,_⟩ => exact ⟨a1,fun j ne => by match j with | ⟨1,_⟩ => exact absurd rfl ne | ⟨0,_⟩ | ⟨2,_⟩ => simp⟩
  | ⟨2,_⟩ => exact ⟨a2,fun j ne => by match j with | ⟨2,_⟩ => exact absurd rfl ne | ⟨0,_⟩ | ⟨1,_⟩ => simp⟩

/-- The values that an opening returns are the second halves of the first `m` fresh records from word `lo` on. -/
def OpenedValues (s t : Builder) (vs : List Val) : Prop :=
  ∃ lo m, s.parent.size ≤ lo ∧ vs = (List.range m).map (fun k => (slot lo k).2) ∧
    ∀ k < m, ∀ j < 3, Alone t (lo + 6 * k + 3 + j)

end

end VerifierCircuit.Proof.Pins.Whir
