-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins). The computations are leanerVM `mumbai`'s
-- (6175f1a0, MIT OR Apache-2.0: `Statement/Keccak.lean`, `Statement/Prover/Run.lean`,
-- `Statement/LeanVmVerifier.lean`) and the Statement's (`formal/Statement/PcsQuotient`).
import PlainZkTable.CoinsDefs
import Zk5FS.OpeningAltCProg

/-!
# The coins' computation under a change of monad

The opening's computations are written once for every monad and permutation `F`. A **monad morphism** `φ` (`IsHom`:
`pure` and `>>=` preserved) carries each of them over `F` to the same computation over `φ ∘ F` (`IsHom.coinsM` and
one lemma per helper). `simulateQ impl` is one (`isHom_simulateQ`).
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.Coins

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **A monad morphism**: `pure` and `>>=` preserved. -/
structure IsHom {m n : Type → Type} [Monad m] [Monad n] (φ : ∀ {α : Type}, m α → n α) : Prop where
  pure : ∀ {α : Type} (a : α), φ (pure a) = pure a
  bind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a)

namespace IsHom

variable {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n] {φ : ∀ {α : Type}, m α → n α}
  (h : IsHom (m := m) (n := n) @φ)
include h

theorem map {α β : Type} (f : α → β) (x : m α) : φ (f <$> x) = f <$> φ x := by
  rw [map_eq_bind_pure_comp, h.bind, map_eq_bind_pure_comp]
  simp only [Function.comp_apply, h.pure]
  rfl

theorem listMapM {α β : Type} (f : α → m β) : ∀ l : List α, φ (l.mapM f) = l.mapM fun a ↦ φ (f a)
  | [] => by simp [h.pure]
  | a :: l => by
    simp only [List.mapM_cons, h.bind, h.pure, listMapM f l]

variable (F : KeccakState → m KeccakState)

theorem absorbWith : ∀ (b : ℕ) (st : KeccakState) (d : List UInt8),
    φ (KeccakHash.absorbWith F b st d) = KeccakHash.absorbWith (fun x ↦ φ (F x)) b st d
  | 0, st, d => rfl
  | b + 1, st, d => by
    simp only [KeccakHash.absorbWith, h.bind]
    exact bind_congr fun st' ↦ absorbWith b st' _

theorem keccak (d : List UInt8) : φ (KeccakHash.keccak256With F d) = KeccakHash.keccak256With (fun x ↦ φ (F x)) d := by
  simp only [KeccakHash.keccak256With, h.bind, h.pure, h.absorbWith]

theorem arrayMapM {α β : Type} (f : α → m β) (arr : Array α) :
    φ (arr.mapM f) = arr.mapM fun a ↦ φ (f a) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList, h.map, h.listMapM]

theorem parents (lv : Array Digest) (k : ℕ) : φ (parentsM F lv k) = parentsM (fun x ↦ φ (F x)) lv k := by
  simp only [parentsM, h.arrayMapM, h.keccak]

theorem levels : ∀ (k : ℕ) (lv : Array Digest), φ (levelsM F k lv) = levelsM (fun x ↦ φ (F x)) k lv
  | 0, lv => by simp only [levelsM, h.pure]
  | k + 1, lv => by
    simp only [levelsM, h.bind, h.pure, h.parents, levels k]

theorem buildTree (ht : ℕ) (w : Compile.Word) : φ (buildTreeM F ht w) = buildTreeM (fun x ↦ φ (F x)) ht w := by
  simp only [buildTreeM, leafDigestsM, h.bind, h.pure, h.arrayMapM, h.keccak, h.levels]

theorem ood (k : ℕ) (r : Digest) : φ (oodPointWith F k r) = oodPointWith (fun x ↦ φ (F x)) k r := by
  simp only [oodPointWith, h.listMapM, h.bind, h.pure, h.keccak]

theorem sponge (c : Commitment) (cl : Claim) : φ (pcsSpongeWith F c cl) = pcsSpongeWith (fun x ↦ φ (F x)) c cl := by
  simp only [pcsSpongeWith, h.bind, h.pure, h.keccak]

theorem duplex' (sp : Sponge) : φ (Compile.duplex F sp) = Compile.duplex (fun x ↦ φ (F x)) sp := by
  simp only [Compile.duplex, h.bind, h.pure]

theorem absorb' (sp : Sponge) (x : E) (tag : ℕ) :
    φ (Compile.absorb F sp x tag) = Compile.absorb (fun x ↦ φ (F x)) sp x tag := by
  simp only [Compile.absorb, h.bind, h.pure, apply_ite φ, h.duplex']

theorem squeeze' (sp : Sponge) : φ (Compile.squeeze F sp) = Compile.squeeze (fun x ↦ φ (F x)) sp := by
  simp only [Compile.squeeze, h.bind, h.pure, h.duplex']

theorem powStep (sp : Sponge) (x : E) : φ (powStepM F sp x) = powStepM (fun x ↦ φ (F x)) sp x := by
  simp only [powStepM, h.bind, h.absorb', h.squeeze']

theorem search (bits : ℕ) (sp : Sponge) : ∀ (k c : ℕ),
    φ (searchM F bits sp k c) = searchM (fun x ↦ φ (F x)) bits sp k c
  | _, 0 => by simp only [searchM, h.pure]
  | k, c + 1 => by
    simp only [searchM, h.bind, h.powStep, apply_ite φ, h.pure, search bits sp (k + 1) c]

theorem findNonce (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    φ (findNonceM F bits sp fuel) = findNonceM (fun x ↦ φ (F x)) bits sp fuel := by
  simp only [findNonceM, apply_ite φ, h.pure, h.search]

theorem read (sp : Sponge) (S : Option (Script Unit)) : φ (readM F sp S) = readM (fun x ↦ φ (F x)) sp S := by
  simp only [readM, h.bind, h.pure, h.absorb']

theorem reads : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)),
    φ (readsM F k sp S) = readsM (fun x ↦ φ (F x)) k sp S
  | 0, sp, S => by simp only [readsM, h.pure]
  | k + 1, sp, S => by simp only [readsM, h.bind, h.read, reads k]

theorem sample (sp : Sponge) (S : Option (Script Unit)) :
    φ (sampleM F sp S) = sampleM (fun x ↦ φ (F x)) sp S := by
  simp only [sampleM, h.bind, h.pure, h.squeeze']

theorem laneRounds : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)),
    φ (laneRoundsM F k sp S) = laneRoundsM (fun x ↦ φ (F x)) k sp S
  | 0, sp, S => by simp only [laneRoundsM, h.pure]
  | k + 1, sp, S => by simp only [laneRoundsM, h.bind, h.pure, h.sample, h.reads, laneRounds k]

theorem samples : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)),
    φ (samplesM F k sp S) = samplesM (fun x ↦ φ (F x)) k sp S
  | 0, sp, S => by simp only [samplesM, h.pure]
  | k + 1, sp, S => by simp only [samplesM, h.bind, h.sample, samples k]

theorem queries (depth : ℕ) : ∀ (fuel rem : ℕ) (sp : Sponge),
    φ (queriesM F depth fuel rem sp) = queriesM (fun x ↦ φ (F x)) depth fuel rem sp
  | 0, _, _ => by simp only [queriesM, h.pure]
  | fuel + 1, rem, sp => by
    simp only [queriesM, apply_ite φ, h.pure, h.bind, h.squeeze', queries depth fuel]

theorem prefix' (k : ℕ) (t : Array K) (point : List E) (dg : Array Digest) :
    φ (coinPrefix F k t point dg) = coinPrefix (fun x ↦ φ (F x)) k t point dg := by
  simp only [coinPrefix, h.bind, h.levels, h.ood, h.sponge, h.absorb', h.sample, h.reads, h.laneRounds,
    h.buildTree, h.samples, h.findNonce]
  repeat (refine bind_congr fun _ ↦ ?_)
  split <;> simp only [h.bind, h.pure, h.powStep, h.queries]

theorem leaves (k : ℕ) (t : Table k) : φ (leafDigs F k t) = leafDigs (fun x ↦ φ (F x)) k t := by
  simp only [leafDigs, h.arrayMapM, h.keccak]

theorem coins (L : Layout) (nq : ℕ) (p : Fin L.dv → E) (t : Table L.n) :
    φ (coinsM F L nq p t) = coinsM (fun x ↦ φ (F x)) L nq p t := by
  simp only [coinsM, h.bind, h.pure, h.leaves, h.prefix']

end IsHom

/-! ## `simulateQ` and the edges with an extra component -/

/-- **`simulateQ impl` is a monad morphism.** -/
theorem isHom_simulateQ {ι : Type} {spec : OracleSpec ι} {M : Type → Type} [Monad M] [LawfulMonad M]
    (impl : QueryImpl spec M) : IsHom (m := OracleComp spec) (n := M) fun {α} (x : OracleComp spec α) ↦ simulateQ impl x :=
  ⟨fun a ↦ simulateQ_pure impl a, fun x f ↦ simulateQ_bind impl x f⟩

open PcsQuotient.EndToEnd in
/-- **The model's oracles on the edges with an extra component** are the lazily sampled permutation's, the extra
component untouched. -/
theorem run_simulateQ_edgeOracle {A α : Type} (X : OracleComp RandomPermutationOracles α) (E : Edges) (a : A) :
    (simulateQ (edgeOracle (A := A)) X).run (E, a) =
      (fun p ↦ (p.1, (p.2, a))) <$> (simulateQ lazyRandomPermutationOracles X).run E := by
  induction X using OracleComp.inductionOn generalizing E with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [show (edgeOracle (A := A) t).run (E, a) = (fun p ↦ (p.1, (p.2, a))) <$> (lazyRandomPermutationOracles t).run E
      from rfl, bind_map_left, map_bind]
    exact bind_congr fun p ↦ ih p.1 p.2

open PcsQuotient.EndToEnd in
/-- **The bridge**: the coins' computation run in the random-permutation model, and run with `edgePerm` on the
edges with any extra component from no edge, give the coins with the same law. -/
theorem coinsM_bridge {A : Type} (a : A) (L : Layout) (nq : ℕ) (p : Fin L.dv → E) (t : Table L.n)
    (B : OpenCoins L.n 1 nq → Prop) :
    Pr{let c ← runWithRandomPermutation (coinsM queryPermutation L nq p t)}[B c] =
      Pr{let r ← (coinsM (m := StateT (Edges × A) ProbComp) edgePerm L nq p t).run ([], a)}[B r.1] := by
  have he : coinsM (m := StateT (Edges × A) ProbComp) edgePerm L nq p t =
      simulateQ (edgeOracle (A := A)) (coinsM queryPermutation L nq p t) :=
    ((isHom_simulateQ (edgeOracle (A := A))).coins queryPermutation L nq p t).symm
  rw [he, run_simulateQ_edgeOracle, prEvent_map, runWithRandomPermutation, StateT.run'_eq, prEvent_map]

/-! ## The Merkle tree's top call -/

section Top

variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)

/-- **The levels below the top**: `lowM F j lv` gives the levels from `lv` up to the level of two nodes (excluded),
and that level. -/
def lowM : ℕ → Array Digest → m (List (Array Digest) × Array Digest)
  | 0, lv => pure ([], lv)
  | j + 1, lv => do
    let up ← parentsM F lv (2 ^ (j + 1))
    let r ← lowM j up
    pure (lv :: r.1, r.2)

theorem parentsM_one (lv : Array Digest) :
    parentsM F lv 1 = (do
      let d ← KeccakHash.keccak256With F (digestBytes (lv.getD 0 default) ++ digestBytes (lv.getD 1 default))
      pure #[d]) := by
  simp [parentsM, Array.mapM_eq_mapM_toList]

/-- **The levels split at the top call**: the levels below, the two-node level, then the root's level. -/
theorem levelsM_split : ∀ (j : ℕ) (lv : Array Digest),
    levelsM F (j + 1) lv = (do
      let r ← lowM F j lv
      let top ← KeccakHash.keccak256With F (digestBytes (r.2.getD 0 default) ++ digestBytes (r.2.getD 1 default))
      pure (r.1 ++ [r.2, #[top]]))
  | 0, lv => by
    simp [levelsM, lowM, parentsM_one]
  | j + 1, lv => by
    rw [levelsM]
    simp only [levelsM_split j, lowM, bind_assoc, pure_bind, List.cons_append]

/-- **A Merkle tree split at its top call.** -/
theorem buildTreeM_split (j : ℕ) (w : Compile.Word) :
    buildTreeM F (j + 1) w = (do
      let leaves ← leafDigestsM F (j + 1) w
      let r ← lowM F j leaves
      let top ← KeccakHash.keccak256With F (digestBytes (r.2.getD 0 default) ++ digestBytes (r.2.getD 1 default))
      pure (⟨j + 1, w, (r.1 ++ [r.2, #[top]]).toArray⟩ : Tree)) := by
  simp [buildTreeM, levelsM_split]

open PcsQuotient.EndToEnd in
/-- **Keccak-256 of a short message is one call**: its padded block XORed into the zero state. -/
theorem keccak256With_short (d : List UInt8) (hd : d.length < 136) :
    KeccakHash.keccak256With F d = PcsQuotient.EndToEnd.digestOf <$> F (blockIn zeroSt (padBlock d)) := by
  have h0 : d.length / rate = 0 := Nat.div_eq_of_lt (by simpa [rate] using hd)
  simp only [KeccakHash.keccak256With, h0, absorbWith, absorbBlockWith, map_eq_bind_pure_comp]
  rfl

end Top

end V5zCore.PlainZkTable.Coins

/-- info: 'V5zCore.PlainZkTable.Coins.coinsM_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.Coins.coinsM_bridge

/-- info: 'V5zCore.PlainZkTable.Coins.buildTreeM_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.Coins.buildTreeM_split

/-- info: 'V5zCore.PlainZkTable.Coins.keccak256With_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.Coins.keccak256With_short
