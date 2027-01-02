module

public import Spec.VerifierCircuit.Transcript
public import VerifierCircuit.Proof.Values

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

private theorem readSeed (w : Word → UInt64) (zeroCell : Word) (hz : w zeroCell = 0) (iv input : Digest) :
    (Sponge.seedLanes zeroCell iv input).map w = LeanVM.Protocol.Compile.seedInput (iv.map w) (input.map w) := by
  ext i hi
  simp only [Vector.getElem_map, Sponge.seedLanes, LeanVM.Protocol.Compile.seedInput, Vector.getElem_ofFn]
  split <;> (first | simp | split <;> simp [hz])

private theorem getD_map {α β : Type} (f : α → β) (xs : List α) (z : α) (i : Nat) :
    f (xs.getD i z) = (xs.map f).getD i (f z) := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih => cases i <;> simp

theorem duplexLanes_map (w : Word → UInt64) (zeroCell : Word) (hz : w zeroCell = 0)
    (input : Lanes) (pending : List Word) (queue : List (E × Nat))
    (hq : pending.map w = LeanVM.Protocol.Compile.pendingLanes queue) :
    (Sponge.duplexLanes zeroCell input pending).map w =
      LeanVM.Protocol.Compile.duplexInput ⟨input.map w, queue, none⟩ := by
  ext i hi
  simp only [Vector.getElem_map, Sponge.duplexLanes, LeanVM.Protocol.Compile.duplexInput, Vector.getElem_ofFn]
  split
  · rw [getD_map w pending zeroCell i, hq, hz]
  · simp [LeanVM.Semantics.Keccak.lane, hi]

theorem seed_reads (w : Word → UInt64) (hz : w 0 = 0) (iv : Digest256) (input : Digest) :
    Reads w (Sponge.new iv input) (fun s => s.state.map w =
      keccakF1600 (LeanVM.Protocol.Compile.seedInput iv (input.map w)) ∧ s.pending = [] ∧ s.ground = none) := by
  apply Reads.bind (Emits.reads (constants_emits w iv))
    (Q := fun ws s => s.state.map w = keccakF1600 (LeanVM.Protocol.Compile.seedInput (ws.map w) (input.map w)) ∧
      s.pending = [] ∧ s.ground = none)
  · intro ws
    apply Reads.bind (Emits.reads (keccak_f_emits (Sponge.seedLanes 0 ws input) w))
      (fun out => Reads.pure w _ (P := (· = (⟨out,[],none⟩ : Sponge))) rfl)
    rintro out s hout rfl
    exact ⟨hout.trans (congrArg keccakF1600 (readSeed w 0 hz ws input)), rfl, rfl⟩
  · intro ws s h he
    simpa [h] using he

theorem challenge_emits (s : Sponge) (w : Word → UInt64) (hz : w 0 = 0) (ho : w 1 = 1) :
    Emits w s.challenge (fun v => eval w v = LeanVM.Protocol.Compile.challengeOf (s.state.map w)) := by
  intro b x t h
  have h1 : readExt w oneExt = 1 := by simp [readExt, oneExt, hz, ho]; rfl
  rw [add_emits w h1 _ _ h]
  apply and_congr_right
  intro _
  apply (congrArg (fun e => eval w x = e) _).to_iff
  simp only [eval, Val.fromLimbs, Option.elim_some, add_zero]
  apply E.ext_c <;> simp [LeanVM.Protocol.Compile.challengeOf, LeanVM.Semantics.Keccak.lane, readExt, E.add_def, hz]
      <;> rfl

end VerifierCircuit.Proof
