module

public import Pi1.Proof.HonestGame
public import Pi1.Proof.HonestLink
public import Pi1.Proof.FiatShamir.Verifier
public import LeanPcs.Natural
public import Common.MonadMorphism
import Base.Facts

/-!
# The honest tail through a monad morphism

The honest tail (`tailG`) is written over a permutation in any monad. A monad morphism `φ` commutes with it. The tail
over `π`, mapped by `φ`, is the tail over `φ ∘ π` (**`tailG_natural`**). Its parts are the writer's draws and rounds,
the commitments and openings (`LeanPcs.Natural`), π1's verifier reading and the recorded graph's run.

π1's verifier reads the stream through its chain program (`VerifierProg`, `Knowledge.prog` laid out by
`Knowledge.chainLayout`). A chain program's run commutes with `φ` (`NatC`, `natC_runW`), so the verifier reading
does too (`claimsOf_natural`).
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
open Spec.Transcript (KeccakChannel ChannelM)
open Spec.Scalar (Error)
open Spec.VerifierCircuit (Circuit)
open Pi2.Rounds (RoundSpec)
open PcsUse.Honest (someOr mergeE)

/-- **π1's verifier is its chain program** at the setup `s` in every lawful monad (`Knowledge.obsEq_prog`). -/
def VerifierProg (s : Setup) : Prop :=
  ∀ (publicInput : Bytes) (n : Type → Type) [Monad n] [LawfulMonad n],
    ObsEq (m := n) (Spec.Pi1.verify s.layout (Spec.Record.publicWords publicInput))
      (runW (Knowledge.prog s (Spec.Record.publicWords publicInput)) Knowledge.chainLayout)

/-- **π1's verifier is its chain program** at each setup of a deployment of π1. -/
theorem verifierProg_of {m : Protocol} {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
    (hm : IsPi1 m c bytecode shape) (root : Root) (s : Setup)
    (hs : Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s) : VerifierProg s :=
  fun publicInput n _ _ ↦ by
    obtain ⟨s', hs', hfits, -⟩ := hm.setup root
    obtain rfl := Option.some.inj (hs.symm.trans hs')
    exact Knowledge.obsEq_prog hs hfits publicInput n

section Reading

variable {M : Type → Type} [Monad M] [LawfulMonad M] (fs : KeccakState → M KeccakState)

/-- **The verifier reading is the claims' bytes.** -/
theorem claimsWith_eq_claimsOf (layout : Layout) (iv publicInput stream : Bytes) :
    claimsWith fs layout iv publicInput stream =
      (·.map (·.map claimBytes)) <$> claimsOf fs layout iv publicInput stream := by
  rw [claimsWith_eq, Honest.claimsOf_eq, map_bind]
  refine bind_congr fun seed ↦ ?_
  rw [Functor.map_map]

/-- **An observationally equal program gives the same claims.** -/
theorem claimsOf_eq_of_obsEq {layout : Layout} {publicInput : Bytes} {q : ChannelM M (List (Claim E))}
    (h : ObsEq (Spec.Pi1.verify layout (Spec.Record.publicWords publicInput)) q) (iv stream : Bytes) :
    claimsOf fs layout iv publicInput stream =
      Spec.Pi1.seedWith fs iv publicInput >>= fun seed ↦
        (fun x ↦ acc (obsOf x)) <$> runC q fs (KeccakChannel.start seed stream) := by
  rw [Honest.claimsOf_eq]
  refine bind_congr fun seed ↦ ?_
  simpa only [Functor.map_map, Function.comp_def] using
    congrArg ((fun o ↦ acc o) <$> ·) (h fs (KeccakChannel.start seed stream))

end Reading

variable {M N : Type → Type} [Monad M] [Monad N] [LawfulMonad M] [LawfulMonad N]
  (φ : ∀ {α : Type}, M α → N α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : M α) (f : α → M β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → M KeccakState)

include hpure hbind

/-! ## The writer -/

theorem seedWith_natural (iv publicInput : Bytes) :
    φ (Spec.Pi1.seedWith π iv publicInput) = Spec.Pi1.seedWith (fun x ↦ φ (π x)) iv publicInput :=
  PcsUse.chainStateWith_natural φ hpure hbind π _

theorem drawWith_natural (d : Draw) (c : KeccakChannel) :
    φ (drawWith π d c) = drawWith (fun x ↦ φ (π x)) d c := by
  cases d with
  | plain =>
    simp only [drawWith, HashSig.OverPermutation.map_natural φ hpure hbind, KeccakChannel.sampleWith, hbind,
      PcsUse.chainStateWith_natural φ hpure hbind, hpure]
  | wide n =>
    simp only [drawWith, KeccakChannel.sampleWideWith, hbind, PcsUse.chainRateWith_natural φ hpure hbind, hpure]

theorem writeRound_natural (root : Bytes) (values : List E) (d : Draw) (c : KeccakChannel) :
    φ (writeRound π root values d c) = writeRound (fun x ↦ φ (π x)) root values d c :=
  drawWith_natural φ hpure hbind π _ _

theorem writeRounds_natural (L : ChainLayout) (msg : Done → List E) :
    ∀ (n : ℕ) (done : Done) (c : KeccakChannel),
      φ (writeRounds π L msg n done c) = writeRounds (fun x ↦ φ (π x)) L msg n done c
  | 0, _, _ => hpure _
  | n + 1, done, c => by
    simp only [writeRounds, hbind, writeRound_natural φ hpure hbind]
    exact bind_congr fun r ↦ writeRounds_natural L msg n _ _

theorem frontWith_natural (fs : KeccakState → M KeccakState) (s : Setup) (c : Circuit) (w : Array UInt64)
    (iv publicInput : Bytes) :
    φ (frontWith π fs s c w iv publicInput) =
      frontWith (fun x ↦ φ (π x)) (fun x ↦ φ (fs x)) s c w iv publicInput := by
  unfold frontWith
  rw [hbind, LeanPcs.Natural.commit_natural φ hpure hbind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | first
  · exact hpure _
  simp only [hbind, seedWith_natural φ hpure hbind, writeRound_natural φ hpure hbind, hpure]

theorem streamWith_natural (fs : KeccakState → M KeccakState) (s : Setup) (c : Circuit) (w : Array UInt64)
    (iv publicInput : Bytes) :
    φ (streamWith π fs s c w iv publicInput) =
      streamWith (fun x ↦ φ (π x)) (fun x ↦ φ (fs x)) s c w iv publicInput := by
  unfold streamWith
  rw [hbind, frontWith_natural φ hpure hbind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | ⟨first, front, ch⟩
  · exact hpure _
  dsimp only
  rw [hbind, LeanPcs.Natural.commit_natural φ hpure hbind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | second
  · exact hpure _
  simp only [hbind, writeRound_natural φ hpure hbind, writeRounds_natural φ hpure hbind, hpure]

theorem openingWith_natural {shape : Spec.LeanPcs.Shape} (com : Spec.LeanPcs.Prover.Committed shape)
    (point : List E) : φ (openingWith π com point) = openingWith (fun x ↦ φ (π x)) com point := by
  unfold openingWith
  rw [hbind, LeanPcs.Natural.prove_natural φ hpure hbind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | proof <;> exact hpure _

/-! ## Chain programs -/

omit hpure hbind in
/-- **A channel program through `φ`.** From every permutation and channel, its run mapped by `φ` is `q`'s run over the
permutation mapped by `φ`. -/
def NatC {α : Type} (p : ChannelM M α) (q : ChannelM N α) : Prop :=
  ∀ (π : KeccakState → M KeccakState) c, φ (runC p π c) = runC q (fun x ↦ φ (π x)) c

omit [LawfulMonad M] [LawfulMonad N] hbind in
theorem natC_pure {α : Type} (a : α) : NatC @φ (pure a : ChannelM M α) (pure a) := fun _ _ ↦ hpure _

omit [LawfulMonad M] [LawfulMonad N] in
theorem natC_bind {α β : Type} {x : ChannelM M α} {y : ChannelM N α} {f : α → ChannelM M β}
    {g : α → ChannelM N β} (hx : NatC @φ x y) (hf : ∀ a, NatC @φ (f a) (g a)) : NatC @φ (x >>= f) (y >>= g) := by
  intro π c
  rw [runC_bind, runC_bind, hbind, hx π c]
  refine bind_congr fun r ↦ ?_
  obtain ⟨_ | a, c'⟩ := r
  · exact hpure _
  · exact hf a π c'

theorem natC_map {α β : Type} (f : α → β) {x : ChannelM M α} {y : ChannelM N α} (hx : NatC @φ x y) :
    NatC @φ (f <$> x) (f <$> y) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact natC_bind @φ hpure hbind hx fun _ ↦ natC_pure @φ hpure _

omit [LawfulMonad M] [LawfulMonad N] hbind in
/-- A program that does not read `π`. -/
theorem natC_of_runC {α : Type} {p : ChannelM M α} {q : ChannelM N α}
    (r : KeccakChannel → Except Error α × KeccakChannel) (h : ∀ π c, runC p π c = pure (r c))
    (h' : ∀ π c, runC q π c = pure (r c)) : NatC @φ p q := fun π c ↦ by
  rw [h, h', hpure]

theorem natC_mapM {α β : Type} {f : α → ChannelM M β} {g : α → ChannelM N β} (hf : ∀ a, NatC @φ (f a) (g a)) :
    ∀ l : List α, NatC @φ (l.mapM f) (l.mapM g)
  | [] => natC_pure @φ hpure _
  | a :: l => by
    simp only [List.mapM_cons]
    exact natC_bind @φ hpure hbind (hf a) fun _ ↦ natC_bind @φ hpure hbind (natC_mapM hf l) fun _ ↦
      natC_pure @φ hpure _

theorem natC_nextScalars (n : ℕ) :
    NatC @φ (Spec.Scalar.nextScalars (S := E) (M := ChannelM M) n)
      (Spec.Scalar.nextScalars (S := E) (M := ChannelM N) n) :=
  natC_mapM @φ hpure hbind (fun _ ↦ natC_of_runC @φ hpure _ (runC_nextScalar) (runC_nextScalar)) _

omit hbind in
theorem natC_requireZeros (zs : List E) : NatC @φ (requireZeros (m := M) zs) (requireZeros zs) :=
  natC_of_runC @φ hpure _ (runC_requireZeros zs) (runC_requireZeros zs)

theorem natC_draw : ∀ d : Draw, NatC @φ (d.run (m := M)) d.run
  | .plain => fun π c ↦ by
    rw [runC_drawPlain, runC_drawPlain, HashSig.OverPermutation.map_natural φ hpure hbind,
      PcsUse.chainStateWith_natural φ hpure hbind]
  | .wide n => fun π c ↦ by
    rw [runC_drawWide, runC_drawWide, HashSig.OverPermutation.map_natural φ hpure hbind,
      PcsUse.chainRateWith_natural φ hpure hbind]

theorem natC_readRound (L : ChainLayout) (j : ℕ) (s : RoundSpec) :
    NatC @φ (readRound (m := M) L j s) (readRound L j s) := by
  unfold readRound
  refine natC_bind @φ hpure hbind (natC_mapM @φ hpure hbind (fun _ ↦ natC_of_runC @φ hpure _
    (runC_nextInteger 4) (runC_nextInteger 4)) _) fun _ ↦ natC_bind @φ hpure hbind (natC_nextScalars @φ hpure hbind _)
      fun _ ↦ ?_
  cases s.root <;> refine natC_bind @φ hpure hbind ?_ fun _ ↦ natC_bind @φ hpure hbind
    (natC_nextScalars @φ hpure hbind _) fun _ ↦ natC_pure @φ hpure _
  · exact natC_pure @φ hpure _
  · exact natC_map @φ hpure hbind _ (natC_of_runC @φ hpure _ runC_nextRoot runC_nextRoot)

theorem natC_runRoundsW {α : Type} (P : ChainProg α) (L : ChainLayout) :
    ∀ (rs : List RoundSpec) (done : Done), NatC @φ (runRoundsW (m := M) P L rs done) (runRoundsW P L rs done)
  | [], _ => natC_pure @φ hpure _
  | s :: rs, done => by
    simp only [runRoundsW_cons]
    exact natC_bind @φ hpure hbind (natC_readRound @φ hpure hbind L _ s) fun _ ↦
      natC_bind @φ hpure hbind (natC_requireZeros @φ hpure _) fun _ ↦
        natC_bind @φ hpure hbind (natC_draw @φ hpure hbind _) fun _ ↦ natC_runRoundsW P L rs _

/-- **A chain program's run commutes with `φ`.** -/
theorem natC_runW {α : Type} (P : ChainProg α) (L : ChainLayout) : NatC @φ (runW (m := M) P L) (runW P L) :=
  natC_bind @φ hpure hbind (natC_runRoundsW @φ hpure hbind P L _ _) fun _ ↦
    natC_bind @φ hpure hbind (natC_nextScalars @φ hpure hbind _) fun _ ↦
      natC_bind @φ hpure hbind (natC_requireZeros @φ hpure _) fun _ ↦ natC_pure @φ hpure _

/-! ## The readings -/

/-- **The verifier's claims commute with `φ`**, π1's verifier its chain program. -/
theorem claimsOf_natural {s : Setup} (hv : VerifierProg s) (iv publicInput stream : Bytes) :
    φ (claimsOf π s.layout iv publicInput stream) = claimsOf (fun x ↦ φ (π x)) s.layout iv publicInput stream := by
  rw [claimsOf_eq_of_obsEq π (hv _ M) iv stream, claimsOf_eq_of_obsEq _ (hv _ N) iv stream, hbind,
    seedWith_natural φ hpure hbind]
  refine bind_congr fun seed ↦ ?_
  rw [HashSig.OverPermutation.map_natural φ hpure hbind, natC_runW @φ hpure hbind]

theorem claimsWith_natural {s : Setup} (hv : VerifierProg s) (iv publicInput stream : Bytes) :
    φ (claimsWith π s.layout iv publicInput stream) = claimsWith (fun x ↦ φ (π x)) s.layout iv publicInput stream := by
  rw [claimsWith_eq_claimsOf, claimsWith_eq_claimsOf, HashSig.OverPermutation.map_natural φ hpure hbind,
    claimsOf_natural φ hpure hbind π hv]

omit [LawfulMonad M] [LawfulMonad N] in
theorem foldlM_natural {α β : Type} (f : β → α → M β) :
    ∀ (l : List α) (b : β), φ (l.foldlM f b) = l.foldlM (fun b a ↦ φ (f b a)) b
  | [], b => hpure b
  | a :: l, b => by
    simp only [List.foldlM_cons, hbind]
    exact bind_congr fun b' ↦ foldlM_natural f l b'

/-- **A recorded graph's run commutes with `φ`.** -/
theorem runWith_natural (g : Spec.Record.Graph) (iv publicInput stream : Bytes) :
    φ (g.runWith π iv publicInput stream) = g.runWith (fun x ↦ φ (π x)) iv publicInput stream := by
  unfold Spec.Record.Graph.runWith
  split_ifs
  · exact hpure _
  have hn : ∀ (values : Array Spec.Record.Value) (n : Spec.Record.Node),
      φ (n.evalWith π g (g.name ++ iv) publicInput stream values) =
        n.evalWith (fun x ↦ φ (π x)) g (g.name ++ iv) publicInput stream values := by
    intro values n
    cases n <;> simp only [Spec.Record.Node.evalWith, hpure, hbind, PcsUse.chainRateWith_natural φ hpure hbind]
  simp only [← Array.foldlM_toList, hbind, foldlM_natural φ hpure hbind, hpure, hn]
  refine bind_congr fun values ↦ ?_
  split_ifs <;> exact hpure _

/-! ## The tail -/

theorem checkClaimsG_natural (a : Attempt) (o : Option (List Bytes)) :
    φ (checkClaimsG π a o) = checkClaimsG (fun x ↦ φ (π x)) a o := by
  cases o with
  | none => exact hpure _
  | some claims =>
    simp only [checkClaimsG]
    split_ifs
    · exact hpure _
    · rw [hbind, HashSig.OverPermutation.mapM_natural φ hpure hbind]
      simp only [PcsUse.Honest.verifyBytesWith_natural φ hpure hbind, hpure]

theorem frameG_natural {c : Circuit} {bytecode : List UInt64} {shape : Bytes} (root : Root)
    (hv : ∀ s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s → VerifierProg s)
    (a : Attempt) : φ (frameG π c bytecode shape root a) = frameG (fun x ↦ φ (π x)) c bytecode shape root a := by
  unfold frameG
  split
  · exact hpure _
  next s hs =>
  simp only [hbind, PcsUse.chainStateWith_natural φ hpure hbind, claimsWith_natural φ hpure hbind π (hv s hs),
    runWith_natural φ hpure hbind, checkClaimsG_natural φ hpure hbind, hpure]

omit hpure hbind in
/-- **A staged computation through `φ`.** -/
def NatE {ε α : Type} (x : ExceptT ε M α) (y : ExceptT ε N α) : Prop := φ x.run = y.run

omit [LawfulMonad M] [LawfulMonad N] in
theorem natE_bind {ε α β : Type} {x : ExceptT ε M α} {y : ExceptT ε N α} {f : α → ExceptT ε M β}
    {g : α → ExceptT ε N β} (hx : NatE @φ x y) (hf : ∀ a, NatE @φ (f a) (g a)) : NatE @φ (x >>= f) (y >>= g) := by
  unfold NatE at *
  rw [ExceptT.run_bind, ExceptT.run_bind, hbind, hx]
  refine bind_congr fun r ↦ ?_
  rcases r with e | a
  · exact hpure _
  · exact hf a

omit [LawfulMonad M] [LawfulMonad N] hbind in
theorem natE_pure {ε α : Type} (a : α) : NatE @φ (pure a : ExceptT ε M α) (pure a) := hpure _

omit [LawfulMonad M] [LawfulMonad N] hbind in
theorem natE_throw {ε α : Type} (e : ε) : NatE @φ (throw e : ExceptT ε M α) (throw e) := hpure _

theorem natE_lift {ε α : Type} {x : M α} {y : N α} (h : φ x = y) :
    NatE @φ (monadLift x : ExceptT ε M α) (monadLift y) := by
  unfold NatE
  rw [PcsUse.Honest.run_lift, PcsUse.Honest.run_lift, HashSig.OverPermutation.map_natural φ hpure hbind, h]

theorem natE_someOr {ε α : Type} {x : M (Option α)} {y : N (Option α)} (h : φ x = y) (e : ε) :
    NatE @φ (someOr x e) (someOr y e) := by
  unfold someOr
  refine natE_bind @φ hpure hbind (natE_lift @φ hpure hbind h) fun o ↦ ?_
  rcases o with _ | a
  · exact natE_throw @φ hpure e
  · exact natE_pure @φ hpure a

theorem proveG_natural (wit : Input → Bytes → Option (Array UInt64)) (c : Circuit) (bytecode : List UInt64)
    (shape : Bytes) (root : Root) (choice : Choice)
    (hv : ∀ s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s → VerifierProg s) :
    NatE @φ (proveG π wit c bytecode shape root choice)
      (proveG (fun x ↦ φ (π x)) wit c bytecode shape root choice) := by
  unfold proveG
  refine natE_bind @φ hpure hbind (natE_lift @φ hpure hbind (PcsUse.chainStateWith_natural φ hpure hbind π _))
    fun iv ↦ ?_
  rcases hs : Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) with _ | s
  · exact natE_throw @φ hpure _
  rcases wit choice.1 choice.2 with _ | w
  · exact natE_throw @φ hpure _
  refine natE_bind @φ hpure hbind (natE_someOr @φ hpure hbind (streamWith_natural φ hpure hbind π π s c w _ _) _)
    fun x ↦ ?_
  refine natE_bind @φ hpure hbind (natE_someOr @φ hpure hbind (LeanPcs.Natural.commit_natural φ hpure hbind π _ _) _)
    fun fixed ↦ ?_
  refine natE_bind @φ hpure hbind (natE_someOr @φ hpure hbind (by
    rw [HashSig.OverPermutation.map_natural φ hpure hbind, claimsOf_natural φ hpure hbind π (hv s hs)]) _)
    fun k ↦ ?_
  refine natE_bind @φ hpure hbind (natE_someOr @φ hpure hbind (openingWith_natural φ hpure hbind π _ _) _) fun o1 ↦ ?_
  refine natE_bind @φ hpure hbind (natE_someOr @φ hpure hbind (openingWith_natural φ hpure hbind π _ _) _) fun o2 ↦ ?_
  exact natE_bind @φ hpure hbind (natE_someOr @φ hpure hbind (openingWith_natural φ hpure hbind π _ _) _) fun o3 ↦
    natE_pure @φ hpure _

/-- **The honest tail commutes with `φ`**, π1's verifier its chain program at the setup of the root. -/
theorem tailG_natural (wit : Input → Bytes → Option (Array UInt64)) (c : Circuit) (bytecode : List UInt64)
    (shape : Bytes) (root : Root) (choice : Choice)
    (hv : ∀ s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s → VerifierProg s) :
    φ (tailG π wit c bytecode shape root choice) = tailG (fun x ↦ φ (π x)) wit c bytecode shape root choice := by
  unfold tailG
  rw [HashSig.OverPermutation.map_natural φ hpure hbind]
  congr 1
  refine natE_bind @φ hpure hbind (proveG_natural φ hpure hbind π wit c bytecode shape root choice hv) fun proof ↦ ?_
  exact natE_bind @φ hpure hbind (natE_lift @φ hpure hbind (frameG_natural φ hpure hbind π root hv _)) fun v ↦
    natE_pure @φ hpure _

end Pi1.Proof.Game

end
