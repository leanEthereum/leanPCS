module

public import VerifierCircuit.Proof.WhirFrontBasisDimensions
import Batteries.Control.Lemmas
import VerifierCircuit.Proof.MerkleGadgets

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def bitsRow (p : Val × Array Val) (v : Val × Val) : Build (Val × Array Val) := do
  let a ← (← (Val.constant 1).add v.1).add v.2
  let prod ← p.1.mul a
  return (prod,p.2.push (← v.1.mul v.1))

def frobRow (point : List Val) (p : Val × List Val) (c : Val) : Build (Val × List Val) := do
  let (prod,next) ← (p.2.zip point).foldlM bitsRow (c,#[])
  return (← p.1.add prod,next.toList)

/-- The ring weight replays at a point of the length of `r`. -/
theorem ringWeight_replay {s : Builder} (hs : Allocated s) (r point cs : List Val)
    (hr : ListBound r s) (hp : ListBound point s) (hc : ListBound cs s) (dim : r.length = point.length) :
    Replay s (ringWeight r point cs) ValBound := by
  have inner (xs : List Val) (c : Val) := forIn_fold (m := Build) bitsRow (xs.zip point) (c,#[])
  simp only [bitsRow,bind_assoc,pure_bind] at inner
  have outer := forIn_fold (m := Build) (frobRow point) cs (.constant 0,r)
  simp only [frobRow,bind_assoc,pure_bind] at outer
  simp only [ringWeight,dim,guard_true,pure_bind,inner,outer]
  apply (Replay.listFold cs _ (f := frobRow point) (P := fun p b => ValBound p.1 b ∧ ListBound p.2 b)
    hs ⟨constant_bound _ _,hr⟩ ?_).bind
  · exact fun _ _ hb _ h => Replay.pure hb h.1
  intro c member b hb sb acc bounded
  unfold frobRow
  apply (Replay.listFold _ _ (f := bitsRow) (P := fun p b => ValBound p.1 b ∧ ListBound p.2.toList b)
    hb ⟨valBound_grow (hc _ member) sb,by simp [ListBound]⟩ ?_).bind
  · rintro ⟨v,vs⟩ t ht bt ⟨hv,hvs⟩
    apply (add_replay ht acc.1 v (bounded.1.lift bt) hv).bind
    exact fun z q hq tq hz => Replay.pure hq ⟨hz,hvs.lift tq⟩
  rintro ⟨x,y⟩ hit t ht bt ⟨v,vs⟩ ⟨hv,hvs⟩
  obtain ⟨fromX,fromY⟩ := List.of_mem_zip hit
  have xBound := valBound_grow (bounded.2 x fromX) bt
  have yBound := valBound_grow (hp y fromY) (sb.trans bt)
  apply (add_replay ht (.constant 1) x (constant_bound _ _) xBound).bind
  intro zx q hq tq hzx
  apply (add_replay hq zx y hzx (yBound.lift tq)).bind
  intro a d hd qd ha
  apply (mul_replay hd v a (hv.lift (tq.trans qd)) ha).bind
  intro prod e he de hprod
  have tm := (tq.trans qd).trans de
  apply (mul_replay he x x (xBound.lift tm) (xBound.lift tm)).bind
  intro v' u hu eu hv'
  apply Replay.pure hu
  exact ⟨hprod.lift eu,fun z hz => (Array.mem_push.mp (Array.mem_toList_iff.mp hz)).elim
    (fun old => (hvs z (Array.mem_toList_iff.mpr old)).lift (tm.trans eu)) (fun same => same ▸ hv')⟩

end VerifierCircuit.Proof
