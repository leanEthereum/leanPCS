module

public import VerifierCircuit.Proof.WalkChecks
import Batteries.Control.Lemmas
import Mathlib.Data.Option.Basic

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private def line (r a b : Val) : Build Val := do a.add (← r.mul (← a.add b))

private theorem line_replay {s : Builder} (hs : Allocated s) (r a b : Val)
    (hr : ValBound r s) (ha : ValBound a s) (hb : ValBound b s) :
    Replay s (line r a b) ValBound := by
  apply (add_replay hs a b ha hb).bind
  intro ab t ht st hab
  apply (mul_replay ht r ab (hr.lift st) hab).bind
  intro x u hu tu hx
  exact add_replay hu a x ((ha.lift st).lift tu) hx

private theorem pairs_replay (n : Nat) {s : Builder} (hs : Allocated s) (r : Val) (hr : ValBound r s)
    (xs : List Val) (hx : ListBound xs s) (hn : xs.length = 2*n) :
    Replay s (foldPairs (line r) xs) (fun ys t => ListBound ys t ∧ ys.length = n) := by
  induction n generalizing s xs with
  | zero =>
    obtain rfl : xs = [] := by simpa using hn
    exact Replay.pure hs ⟨by intro x hx; contradiction,rfl⟩
  | succ n ih =>
    match xs with
    | [] => simp at hn
    | [a] => simp at hn; omega
    | a :: b :: xs =>
      apply (line_replay hs r a b hr (hx a (by simp)) (hx b (by simp))).bind
      intro v t ht st hv
      apply (ih ht (hr.lift st) xs (fun x h => (hx x (by simp [h])).lift st) (by simp at hn; omega)).bind
      rintro ys u hu tu ⟨hy,hl⟩
      apply Replay.pure hu
      exact ⟨fun x h => (List.mem_cons.mp h).elim (fun e => e ▸ hv.lift tu) (hy x),by simp [hl]⟩

theorem multilinearEval_replay {s : Builder} (hs : Allocated s) (xs pt : List Val)
    (hx : ListBound xs s) (hp : ListBound pt s) (hn : xs.length = 2^pt.length) :
    Replay s (multilinearEval xs pt) ValBound := by
  let fold := fun xs r => foldPairs (line r) xs
  have go (pt : List Val) (xs : List Val) (s : Builder) (hs : Allocated s) (hx : ListBound xs s)
      (hp : ListBound pt s) (hn : xs.length = 2^pt.length) :
      Replay s (pt.foldlM fold xs) (fun ys t => ListBound ys t ∧ ys.length = 1) := by
    induction pt generalizing s xs with
    | nil => exact Replay.pure hs ⟨hx,by simpa using hn⟩
    | cons r rs ih =>
      apply (pairs_replay (2^rs.length) hs r (hp r (by simp)) xs hx (by simpa [pow_succ,Nat.mul_comm] using hn)).bind
      rintro ys t ht st ⟨hy,hl⟩
      exact ih ys t ht hy (fun x h => (hp x (by simp [h])).lift st) hl
  simp only [multilinearEval,hn,guard_true,pure_bind]
  apply (go pt xs s hs hx hp hn).bind
  rintro ys t ht _ ⟨hy,hl⟩
  cases ys with
  | nil => contradiction
  | cons v vs => exact Replay.pure ht (hy v (by simp))

end VerifierCircuit.Proof
