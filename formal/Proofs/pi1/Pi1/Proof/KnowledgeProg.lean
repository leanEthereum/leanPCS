module

public import Pi1.Proof.FiatShamir.Prog
public import Pi1.Proof.KnowledgeRounds

/-!
# π1's verifier as a chain program

`prog s pw` is π1's verifier at the setup `s` and the public input's words `pw` as a chain program on π1's rounds
(`roundsOf`) laid out by `chainLayout`. Its tail is the three values of the stacks at the point. Its last check is
the tail model's verifier (`Tail.verify` of `tailOf`) on the transcript, and its result is the three claims on `C1`,
`C2` and `F`.
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open LeanVM.Parameters Spec.Pi1 Pi1.Statement Pi1.Proof.FiatShamir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Pi2.Rounds (RoundSpec)

/-- **π1's layout in the stream.** It has no integer and no scalar before a root, a wide draw of five in round `0`, of
two in rounds `1` to `7`, and one challenge after. -/
def chainLayout : ChainLayout :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun j ↦ if j = 0 then .wide 5 else if j < 8 then .wide 2 else .plain⟩

/-- The tail's message `i` of a transcript. -/
def tailMsg (done : Done) (i : ℕ) : List E := (done.getD (2 + tailRound i) default).1.2

/-- The tail's challenges of a transcript. -/
def tailChalsOf (done : Done) : List E := (done.drop 2).flatMap (·.2)

/-- The ports of a transcript, the public input's words and round `0`'s values. -/
def portsOf (pw : List E) (done : Done) : List E := pw ++ (done.getD 0 default).1.2

/-- The tail model of a transcript. -/
def modelOf (s : Setup) (pw : List E) (done : Done) : Tail :=
  tailOf s (portsOf pw done) (fun _ _ ↦ 0) ((done.getD 0 default).2 ++ (done.getD 1 default).2)

/-- **The last check** of a transcript with the stacks' values `tl` at the point. -/
def check (s : Setup) (pw : List E) (done : Done) (tl : List E) : Bool :=
  (modelOf s pw done).verify (fun i ↦ tailMsg done ((tailChalsOf done).take i).length) (tailChalsOf done)
    (fun g ↦ tl.getD g 0)

/-- **The claims** of a transcript, at the roots of `C1`, `C2` and `F`, the point cut to each stack and the values. -/
def claimsOf (s : Setup) (pw : List E) (done : Done) (tl : List E) : List (Claim E) :=
  let roots := [(done.getD 0 default).1.1.getD (0, 0), (done.getD 1 default).1.1.getD (0, 0),
    rootHalves s.layout.fixed]
  let r := (modelOf s pw done).point (tailChalsOf done)
  (List.range 3).map fun g ↦ ⟨roots[g]!, r.take s.layout.stacks[g]!, tl[g]!⟩

/-- **π1's verifier as a chain program.** -/
noncomputable def prog (s : Setup) (pw : List E) : ChainProg (List (Claim E)) where
  rounds := roundsOf s.layout
  zeros _ _ := []
  tail := 3
  tailZeros done tl := [if check s pw done tl then 0 else 1]
  out := claimsOf s pw

end Pi1.Proof.Knowledge

end
