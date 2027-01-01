module

public import Pi1.Proof.HonestGame
import Base.Facts

/-!
# The staged prover, flat

The staged prover (`proveG`) with its stream (`streamWith`) and its openings (`openingWith`) opened up is
**`proveF`**. In it each commitment and each opening is one step, and the stream after `C2`'s commitment is one step
(`streamTail`). The staged prover is its flat form (**`proveG_eq`**). Each opening's game is cut out of the flat form.
-/

@[expose] public section

namespace Pi1.Proof.Game

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Pi1.Statement Pi1.Proof.Honest
open Pi1.Proof.FiatShamir Security
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Security.Pi1
open Spec.Transcript (KeccakChannel)
open Spec.VerifierCircuit (Circuit)
open Pi1.Proof.Knowledge (chainLayout tailChalsOf)
open PcsUse.Honest (someOr run_someOr_bind)

section Flat

variable {M : Type → Type} [Monad M] (fs : KeccakState → M KeccakState) (s : Setup) (c : Circuit) (w : Array UInt64)

/-- A point as leanPCS's vector of `n` coordinates. -/
def pointOf (point : List E) (n : ℕ) : Vector E n := Vector.ofFn fun i ↦ point.getD i 0

/-- **The stream after `C2`'s commitment** is `streamWith` from its second round on. It takes the roots `r1` of `C1`
and `r2` of `C2`, the first five challenges and the channel after them. -/
noncomputable def streamTail (r1 r2 : Spec.LeanPcs.Commitment) (front : List E) (ch : KeccakChannel) : M Bytes := do
  let L := s.layout
  let ports := portsOf c w
  let (tw, ch) ← writeRound fs (Spec.LeanPcs.digestBytes r2.root) [] (.wide 2) ch
  let t := tailAt s ports (c1Words s c w) (c2At s c w) (front ++ tw)
  let start : Done := [((some (rootHalves (Spec.LeanPcs.digestBytes r1.root)), ports.drop inputPorts), front),
    ((some (rootHalves (Spec.LeanPcs.digestBytes r2.root)), []), tw)]
  let (done, ch) ← writeRounds fs chainLayout (fun d ↦ Tail.honest t (tailChalsOf d))
    (7 + L.rows + L.packs.tables.length + L.slots) start ch
  let values := (List.range 3).map fun g ↦ rowValue (t.stack g) ((t.point (tailChalsOf done)).take (t.vars g))
  pure (writeBytes ch (values.flatMap Spec.Chain.scalarBytes)).stream.toList

variable (wit : Input → Bytes → Option (Array UInt64)) (bytecode : List UInt64) (shape : Bytes)

/-- **The staged prover, flat**, with each commitment and each opening one step. -/
noncomputable def proveF (root : Root) (choice : Choice) : ExceptT IOut M Security.Pi1.Proof := do
  let iv ← (Spec.Chain.chainStateWith fs (ivInput c shape root) : M _)
  let some s := Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) | throw (stopAt root choice .prover)
  let some w := wit choice.1 choice.2 | throw (stopAt root choice .prover)
  let first ← someOr (Spec.LeanPcs.Prover.commit fs (stackShape s.layout c1) (stackVector _ (c1Words s c w)))
    (stopAt root choice .prover)
  let seed ← (Spec.Pi1.seedWith fs iv choice.1.toList : M _)
  let x ← (writeRound fs (Spec.LeanPcs.digestBytes first.commitment.root) ((portsOf c w).drop inputPorts) (.wide 5)
    (KeccakChannel.start seed []) : M _)
  let second ← someOr (Spec.LeanPcs.Prover.commit fs (stackShape s.layout c2) (stackVector _ (c2At s c w x.1)))
    (stopAt root choice .prover)
  let stream ← (streamTail fs s c w first.commitment second.commitment x.1 x.2 : M _)
  let fixed ← someOr (Spec.LeanPcs.Prover.commit fs (stackShape s.layout f) (stackVector _ (s.fixed.getD · 0)))
    (stopAt root choice .prover)
  let k ← someOr (three <$> claimsOf fs s.layout iv choice.1.toList stream) (stopAt root choice .prover)
  let pf1 ← someOr (Spec.LeanPcs.Prover.prove fs first (pointOf k.1.point _)) (stopAt root choice (.opening 0))
  let pf2 ← someOr (Spec.LeanPcs.Prover.prove fs second (pointOf k.2.1.point _)) (stopAt root choice (.opening 1))
  let pf3 ← someOr (Spec.LeanPcs.Prover.prove fs fixed (pointOf k.2.2.point _)) (stopAt root choice (.opening 2))
  pure ⟨stream, #v[(Spec.LeanPcs.claimBytes _ first.commitment (first.claimAt (pointOf k.1.point _)), pf1),
    (Spec.LeanPcs.claimBytes _ second.commitment (second.claimAt (pointOf k.2.1.point _)), pf2),
    (Spec.LeanPcs.claimBytes _ fixed.commitment (fixed.claimAt (pointOf k.2.2.point _)), pf3)]⟩

end Flat

section Eq

variable {M : Type → Type} [Monad M] [LawfulMonad M] (fs : KeccakState → M KeccakState) (s : Setup) (c : Circuit)
  (w : Array UInt64)

/-- **The stream, its commitments one step each.** -/
theorem streamWith_eq (iv publicInput : Bytes) :
    streamWith fs fs s c w iv publicInput = (do
      let some first ← Spec.LeanPcs.Prover.commit fs (stackShape s.layout c1) (stackVector _ (c1Words s c w))
        | pure none
      let seed ← Spec.Pi1.seedWith fs iv publicInput
      let x ← writeRound fs (Spec.LeanPcs.digestBytes first.commitment.root) ((portsOf c w).drop inputPorts) (.wide 5)
        (KeccakChannel.start seed [])
      let some second ← Spec.LeanPcs.Prover.commit fs (stackShape s.layout c2) (stackVector _ (c2At s c w x.1))
        | pure none
      let stream ← streamTail fs s c w first.commitment second.commitment x.1 x.2
      pure (some (stream, first, second))) := by
  unfold streamWith frontWith streamTail
  simp only [bind_assoc]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | first
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun seed ↦ bind_congr fun x ↦ ?_
  obtain ⟨front, ch⟩ := x
  rw [pure_bind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | second
  · rfl
  simp only [pure_bind]

/-- **The stream, staged**, with its commitments one step each. -/
theorem someOr_streamWith_bind {ε β : Type} (e : ε) (iv publicInput : Bytes)
    (K : Bytes × Spec.LeanPcs.Prover.Committed (stackShape s.layout c1) ×
      Spec.LeanPcs.Prover.Committed (stackShape s.layout c2) → ExceptT ε M β) :
    someOr (streamWith fs fs s c w iv publicInput) e >>= K =
      someOr (Spec.LeanPcs.Prover.commit fs (stackShape s.layout c1) (stackVector _ (c1Words s c w))) e >>= fun first ↦
        (monadLift (Spec.Pi1.seedWith fs iv publicInput) : ExceptT ε M _) >>= fun seed ↦
          (monadLift (writeRound fs (Spec.LeanPcs.digestBytes first.commitment.root) ((portsOf c w).drop inputPorts)
            (.wide 5) (KeccakChannel.start seed [])) : ExceptT ε M _) >>= fun x ↦
            someOr (Spec.LeanPcs.Prover.commit fs (stackShape s.layout c2) (stackVector _ (c2At s c w x.1))) e >>=
              fun second ↦ (monadLift (streamTail fs s c w first.commitment second.commitment x.1 x.2) :
                ExceptT ε M _) >>= fun stream ↦ K (stream, first, second) := by
  apply ExceptT.ext
  rw [run_someOr_bind, streamWith_eq, run_someOr_bind]
  simp only [bind_assoc]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | first
  · simp only [pure_bind]
  simp only [bind_assoc, Base.run_lift_bind, run_someOr_bind]
  refine bind_congr fun seed ↦ bind_congr fun x ↦ bind_congr fun o ↦ ?_
  rcases o with _ | second
  · simp only [pure_bind]
  simp only [bind_assoc, pure_bind]

/-- An opening, staged, is leanPCS's proof at the point, then the claim's bytes. -/
theorem someOr_openingWith_bind {ε β : Type} {sh : Spec.LeanPcs.Shape} (com : Spec.LeanPcs.Prover.Committed sh)
    (pt : List E) (e : ε) (K : Bytes × Bytes → ExceptT ε M β) :
    someOr (openingWith fs com pt) e >>= K =
      someOr (Spec.LeanPcs.Prover.prove fs com (pointOf pt sh.n)) e >>= fun pf ↦
        K (Spec.LeanPcs.claimBytes sh com.commitment (com.claimAt (pointOf pt sh.n)), pf) := by
  apply ExceptT.ext
  rw [run_someOr_bind, run_someOr_bind]
  unfold openingWith
  rw [bind_assoc]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | pf
  · simp only [pure_bind]
  · simp only [pure_bind]
    rfl

variable (wit : Input → Bytes → Option (Array UInt64)) (bytecode : List UInt64) (shape : Bytes)

/-- **The staged prover is its flat form.** -/
theorem proveG_eq (root : Root) (choice : Choice) :
    proveG fs wit c bytecode shape root choice = proveF fs c wit bytecode shape root choice := by
  unfold proveG proveF
  refine bind_congr fun iv ↦ ?_
  rcases Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) with _ | s
  · rfl
  rcases wit choice.1 choice.2 with _ | w
  · rfl
  dsimp only
  rw [someOr_streamWith_bind]
  refine bind_congr fun first ↦ bind_congr fun seed ↦ bind_congr fun x ↦ bind_congr fun second ↦
    bind_congr fun stream ↦ bind_congr fun fixed ↦ bind_congr fun k ↦ ?_
  obtain ⟨k1, k2, k3⟩ := k
  dsimp only
  rw [someOr_openingWith_bind]
  refine bind_congr fun pf1 ↦ ?_
  rw [someOr_openingWith_bind]
  refine bind_congr fun pf2 ↦ ?_
  rw [someOr_openingWith_bind]

end Eq

end Pi1.Proof.Game

end
