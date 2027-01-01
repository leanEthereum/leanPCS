module

public import LeanPcs.Zk.Step.FirstCoeff
public import LeanPcs.Zk.Step.IdealOpening
public import LeanPcs.Zk.Step.Fresh

/-!
# The run against the ideal opening: the definitions

What the comparison of the Merkle-lazy run on the honest table with the ideal opening is stated with, that is
not of the layout; the events of the run (`runHas`, `EvAtt`, `EvTail`, `Hit`) are
`LeanPcs.Zk.Masked.Step.RunIdealDefs`'s.

* **The error terms** (`freshError`, `grindError`).
* **The states of the two random oracles**: their size with the simulator's rooted states
  (`Sized3`); the invariant of the simulator that the opening's first challenge needs (`SimInv`);
  the seed of an opening as an edge (`SeedAt`); and the fresh start of an opening
  (`FreshStartAt`): every input of `π` that holds the first round message's coefficient of `X²`
  beside the sponge's capacity is new and answered by `F` (`FreshF`).
* **The ideal challenges of level `0`** (`idealCoins`), and the law of the opened positions when every
  challenge is fresh (`sampleRun`, `zkQueries`). `announceOf`: the point and value a move of the game is
  answered by.
* **The error terms of the steps** (`invErr`, `plantErr`, `announceErr`, `hitErr`, `openErr`), from the costs
  of `plant` and of `announce` (`plantCost`, `openCost`).
-/

@[expose] public section

namespace LeanPcs.Zk

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanVM.Protocol.Verifier LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Protocol.Compile
  LeanPcs.Protocol.Rpm
open LeanVM.Prover (grindTries)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The error terms -/

/-- **The freshness term**, for a distinguisher of at most `Q` calls. Its first part pays the
terms over `2^192`: the challenge of a fresh answer to a call that the distinguisher may have made
is zero; an input of the permutation asked before holds the first round message's coefficient of
`X²`, uniform given the commitment and the point; each at most the calls of the permutation before
the opening's first round message over `2^192`, with the constants of the prover's own calls (at
most `2^34.4 / 2^192` in all). Its second part pays the coincidences of fresh answers, each linear in
the calls: two answers of one capacity of 512 bits (the square of the calls over `2^512`, at most the
calls over `2^319`), and the term over `2^380`. -/
noncomputable def freshError (Q : Nat) : ℝ :=
  ((Q : ℝ) + 2 ^ 34) / 2 ^ 191 + ((Q : ℝ) + 2 ^ 36) / 2 ^ 309

/-- **A proof of work of the opening finds no nonce**: each of the `grindTries = 2^25` nonces of
a search gives a fresh answer, which passes a proof of work of at most 17 bits with probability
at least `2^-17`; a search fails with probability at most `(1 - 2^-17)^(2^25) ≤ 2^-369`, and an
opening makes fewer than `2^6` searches. -/
noncomputable def grindError : ℝ := 1 / 2 ^ 200

/-! ## The states of the two random oracles -/

/-- **The states have size at most `N`, the rooted states counted**: `Sized`, and the simulator
holds at most `N + 1` rooted states. -/
def Sized3 (N : Nat) (s : RomSim) (c : RomCache) : Prop := Sized N s c ∧ s.chains.length ≤ N + 1

theorem Sized3.mono {N N' : Nat} {s : RomSim} {c : RomCache} (h : Sized3 N s c) (hN : N ≤ N') :
    Sized3 N' s c :=
  ⟨h.1.mono hN, h.2.trans (by omega)⟩

/-- The scalar in the lanes `4` to `6` of an input of `π`: where a duplex input holds the second
scalar that waits to be absorbed. -/
def secondOf (x : Common.KState320) : E :=
  E.ofLimbs (K.ofLane (LeanVM.Semantics.Keccak.lane (state320Equiv.symm x) 4))
    (K.ofLane (LeanVM.Semantics.Keccak.lane (state320Equiv.symm x) 5))
    (K.ofLane (LeanVM.Semantics.Keccak.lane (state320Equiv.symm x) 6))

/-- An input of `π` whose first sixteen lanes are zero, as the duplex input of a sponge with no
scalar waiting. -/
def SqueezeLike (x : Common.KState320) : Prop := ∀ i < 16, LeanVM.Semantics.Keccak.lane (state320Equiv.symm x) i = 0

/-- An input of `π` whose lanes from the sixth on are zero, as the seed input of an opening. -/
def SeedLike (x : Common.KState320) : Prop :=
  ∀ i, 5 ≤ i → i < 25 → LeanVM.Semantics.Keccak.lane (state320Equiv.symm x) i = 0

/-- The last lane of the rate of SHAKE256 of a state, which a duplex input keeps. -/
def lastRate (x : Common.KState320) : UInt64 := LeanVM.Semantics.Keccak.lane (state320Equiv.symm x) 16

/-- **The invariant of the simulator that the opening's first challenge needs.**

* `F` holds an answer only at inputs that are edges.
* The answer to an input that is seed-like or squeeze-like shares its capacity only with rooted
  states that have its last rate lane: the inputs that continue its sponge are asked of `F`.
* A squeeze-like edge whose capacity only such rooted states share was answered by `F`.
* No answer of `F` to a squeeze-like input has a zero challenge.

Every call keeps the first clause. The others fail only by a coincidence of a fresh answer: two
capacities equal, an inverse answer that is seed-like or squeeze-like, a zero challenge
(`simInv_kept_proved`). -/
def SimInv (s : RomSim) (c : RomCache) : Prop :=
  (∀ x : Common.KState320, c (.inr x) ≠ none → Common.forwardLookup s.edges x ≠ none) ∧
  (∀ x y : Common.KState320, Common.forwardLookup s.edges x = some y → SqueezeLike x ∨ SeedLike x →
    ∀ r ∈ s.chains, r.1.2 = y.2 → lastRate r.1 = lastRate y) ∧
  (∀ x y : Common.KState320, Common.forwardLookup s.edges x = some y → SqueezeLike x →
    (∀ r ∈ s.chains, r.1.2 = x.2 → lastRate r.1 = lastRate x) → c (.inr x) = some y) ∧
  ∀ x y : Common.KState320, c (.inr x) = some y → SqueezeLike x →
    challengeOf (state320Equiv.symm y) ≠ 0

/-- **The seed of an opening is held by the simulator**: the answer to a seed-like edge. -/
def SeedAt (s : RomSim) (seed : KeccakState) : Prop :=
  ∃ x, SeedLike x ∧ Common.forwardLookup s.edges x = some (state320Equiv seed)

/-- **A new input of `π` that `F` answers**: it is no edge of the simulator, the simulator asks
`F` at it, and `F` holds no answer there. Calls of `H` and programmed points keep it. -/
def FreshF (s : RomSim) (c : RomCache) (x : Common.KState320) : Prop :=
  Common.forwardLookup s.edges x = none ∧ simKey s x = .inr x ∧ c (.inr x) = none

/-- Such an input is new. -/
theorem FreshF.freshAt {s : RomSim} {c : RomCache} {x : Common.KState320} (h : FreshF s c x) :
    FreshAt s c x :=
  ⟨h.1, by rw [h.2.1]; exact h.2.2⟩

/-- **The fresh start of an opening**, at the state `state` of the sponge, its seed, and the scalar
`g` that the prover sends second: every input of `π` with the last nine lanes of `state` and `g` in
its lanes `4` to `6` is new and answered by `F` (`FreshF`). The input of the first duplex call of
the opening, which holds the prover's first message, is such. -/
def FreshStartAt (s : RomSim) (c : RomCache) (state : KeccakState) (g : E) : Prop :=
  ∀ x : Common.KState320,
    (∀ i, 16 ≤ i → i < 25 →
      LeanVM.Semantics.Keccak.lane (state320Equiv.symm x) i = LeanVM.Semantics.Keccak.lane state i) →
      secondOf x = g → FreshF s c x

/-! ## The challenges a history is within -/

/-- **A program of the verifier that only samples, run on uniform challenges**; none if it does
anything else. -/
noncomputable def sampleRun {α : Type} : VerifierProgram α → ProbComp (Option α)
  | .ret a => pure (some a)
  | .sample k => ($ᵗ E) >>= fun c ↦ sampleRun (k c)
  | _ => pure none

/-- **The law of the opened positions of level `0` when every challenge is fresh**: the
verifier's sampling of the queries of the first level on uniform challenges, in the tree of
level `0`. -/
noncomputable def zkQueries (n logInvRate : Nat) : ProbComp (List Nat) :=
  match (zkLevels n logInvRate).head? with
  | none => pure []
  | some first =>
    (fun r : Option (List Nat) ↦ (r.getD []).map (· % 2 ^ zkHeight n logInvRate)) <$>
      sampleRun (sampleQueries (n + 2 - first.whir.fold + first.whir.logInvRate)
        first.whir.queries)

/-- **The ideal challenges of level `0`** at a point `p`: whether six uniform fold challenges and
positions of the law `zkQueries` are in `B`. -/
noncomputable def idealCoins {n : Nat} (logInvRate : Nat) (B : Vector E n → Level0Coins → Prop)
    (p : Vector E n) : ProbComp Prop :=
  ($ᵗ (Fin LeanVM.Parameters.Whir.initialFold → E)) >>= fun a ↦
    zkQueries n logInvRate >>= fun positions ↦ pure (B p ⟨List.ofFn a, positions⟩)

/-! ## The events of the strategy's histories -/

/-- The point and value that a move of the game is answered by, if it is `announce`. -/
def announceOf {n : Nat} : (q : GMove n) → q.Answer → Option (Vector E n × E)
  | .announce, r => r
  | _, _ => none

/-! ## The error terms of the steps -/

/-- **The invariant of the simulator is lost**, in `M` calls from states of size `N`: a fresh
answer of `F` has a zero challenge, `1 / 2^192` a call; or its capacity is that of an earlier
answer or rooted state, or an inverse answer is seed-like or squeeze-like, at most
`(2 N + 2 M + 3) / 2^512` a call. -/
noncomputable def invErr (N M : Nat) : ℝ :=
  (M : ℝ) / 2 ^ 192 + (M : ℝ) * (2 * N + 2 * M + 3) / 2 ^ 512

/-- The cost of `plant` on an admitted layout is at most this: the hashes of a tree of at most
`2^30` leaves. -/
def plantCost : Nat := 2 ^ 32

/-- The cost of `announce` beside the distinguisher's is at most this: the seed of the claim. -/
def openCost : Nat := 2 ^ 10

/-- **The error of `plant`** from states of size `N`: the invariant of the simulator is lost. -/
noncomputable def plantErr (N : Nat) : ℝ := invErr N plantCost

/-- **The error of `announce`** from states of size `N`, for a distinguisher that chooses its
point in at most `Q₂` calls: the invariant of the simulator is lost. -/
noncomputable def announceErr (N Q₂ : Nat) : ℝ := invErr N (Q₂ + openCost)

/-- **An edge holds the first round message**: the edges at the opening's first challenge, at
most `N + Q₂ + 2^34` from states of size `N`, over `2^192`. -/
noncomputable def hitErr (N Q₂ : Nat) : ℝ := ((N : ℝ) + Q₂ + 2 ^ 34) / 2 ^ 192

/-- **The error of the opening after its first challenge** from states of size `N`: an input of
`π` is not new, its capacity that of an earlier input, at one of the calls of the opening, of
which the driver's budget allows fewer than `2^81`. -/
noncomputable def openErr (N : Nat) : ℝ := ((N : ℝ) + 2 ^ 40) / 2 ^ 380

end LeanPcs.Zk

end
