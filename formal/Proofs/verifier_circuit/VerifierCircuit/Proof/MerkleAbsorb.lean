module

public import VerifierCircuit.Proof.WalkFolds
public import Spec.VerifierCircuit.Merkle
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof.HashBlocks

open Spec.VerifierCircuit

def padWord (ws : List Word) (j : Nat) : Build Word := do
  if let some w := ws[j]? then return w
  Word.constant (Merkle.pad ws.length j)

def pads (ws : List Word) := (List.range (17 * (ws.length / 17 + 1))).mapM (padWord ws)

def input (xs : List Word) (i : Nat) : Vector Word 17 :=
  Vector.ofFn fun j => ((xs.drop (17*i)).take 17).getD j.val 0

def headDigest (v : Lanes) : Digest := #v[v[0],v[1],v[2],v[3]]

def hashRound (xs : List Word) (i : Nat) (st : Option Lanes) : Build (ForInStep (Option Lanes)) := do
  return .yield (some (← Merkle.absorbBlock st (input xs i)))

def hashResult (st : Option Lanes) : Build Digest := liftM (st.map headDigest)

def collect (xs : List Word) (i : Nat) (a : Option Lanes × Array Digest) :
    Build (ForInStep (Option Lanes × Array Digest)) := do
  let next ← Merkle.absorbBlock a.1 (input xs i)
  return .yield (some next, a.2.push (headDigest next))

/-- Collecting every intermediate digest leaves the same last digest as retaining just the state. -/
private theorem last_block (xs : List Word) (ks : List Nat) (st : Option Lanes) (ds : Array Digest)
    (last : ds.toList.getLast? = st.map headDigest) :
    (do let a ← forIn ks (st, ds) (collect xs); liftM a.2.toList.getLast? : Build Digest) =
      (forIn ks st (hashRound xs) >>= hashResult) := by
  induction ks generalizing st ds with
  | nil => simp only [List.forIn_nil, pure_bind, hashResult, last]
  | cons k ks ih =>
    simp only [List.forIn_cons, collect, hashRound, bind_assoc, pure_bind]
    apply congrArg (Bind.bind (Merkle.absorbBlock st (input xs k)))
    funext v
    exact ih (some v) (ds.push (headDigest v)) (by simp)

/-- The nested range loops in absorption perform the six group additions of a block. -/
theorem absorb_blocks (xs : List Word) (n : Nat) (len : xs.length = 17*n) :
    Merkle.absorb xs = (do
      let a ← forIn (List.range' 0 n) (none, #[]) (collect xs)
      return a.2.toList) := by
  have div : xs.length / 17 = n := by omega
  have rem : xs.length % 17 = 0 := by omega
  simp only [Merkle.absorb, div, rem, guard, ↓reduceIte, pure_bind,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  congr 1
  congr 1
  funext i a
  rcases a with ⟨_ | prev, ds⟩
  · simp only [collect, Merkle.absorbBlock, Option.isNone_none, ite_true, pure_bind]
    simp only [input, headDigest]
  · simp only [collect, Merkle.absorbBlock, Option.isNone_some, Bool.false_eq_true, ite_false,
      Option.getD_some, bind_assoc]
    rw [← forIn_fold, List.range_eq_range']
    simp only [headDigest]
    refine congrArg (· >>= _) (congrArg (forIn _ _) (funext fun g ↦ funext fun a ↦ ?_))
    simp [Merkle.mix, Merkle.grab, Merkle.write, input, List.range_eq_range',
      List.forIn_pure_yield_eq_foldl]
    split_ifs with active zero
    · exact absurd zero (by simpa using active)
    · simp only [map_bind, Functor.map_map]
    · simp
    · simp_all

theorem by_round (ws : List Word) : Merkle.hash ws =
    (do let xs ← pads ws
        forIn (List.range' 0 (ws.length/17+1)) none (hashRound xs) >>= hashResult) := by
  change (pads ws >>= fun xs => do liftM (← Merkle.absorb xs).getLast?) = _
  refine StateT.ext fun s => ?_
  simp only [StateT.run_bind]
  cases h : (pads ws).run s with
  | none => simp
  | some pair =>
    obtain ⟨xs,t⟩ := pair
    have len : xs.length = 17*(ws.length/17+1) := by
      simpa only [List.length_range] using mapM_run_length (padWord ws) _ h
    have eq : (do liftM (← Merkle.absorb xs).getLast? : Build Digest) =
        (forIn (List.range' 0 (ws.length/17+1)) none (hashRound xs) >>= hashResult) := by
      rw [absorb_blocks xs _ len, bind_assoc]
      simp only [pure_bind]
      exact last_block xs _ none #[] rfl
    have run := congrArg (fun f : Build Digest => f.run t) eq
    simp only [StateT.run_bind, Option.bind_eq_bind] at run
    simpa only [Option.bind_eq_bind, Option.bind_some] using run

end VerifierCircuit.Proof.HashBlocks
