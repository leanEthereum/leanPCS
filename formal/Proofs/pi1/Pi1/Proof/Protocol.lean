module

public import Pi1.Proof.Knowledge
public import Pi1.Proof.HonestGameNatural
public import Pi1.Statement.Protocol
public import Pi1.Proof.Parts.Deployment

/-!
# π1 as a protocol is a deployment of π1

The protocol `protocolOf` with any prover is a deployment of π1 (**`isPi1`**) if the circuit is well formed, the
bytecode is the program's, and at each root the setup exists and fits π1's argument. The recorded graph has three claims
(`calls_length`). The verifier reading has three claims because π1's verifier is its chain program (`obsEq_prog`),
whose result is three claims (`map_runW`). Both readings commute with a monad morphism (`claimsWith_natural`).
-/

@[expose] public section

namespace Pi1.Proof

open Spec LeanVM.Parameters Spec.Pi1 Pi1.Statement Pi1.Proof.FiatShamir Security Security.Pi1
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)

theorem toList_toClaims {o : Option (List Bytes)} (h : ∀ l, o = some l → l.length = 3) :
    (o.bind toClaims).map Vector.toList = o := by
  cases o with
  | none => rfl
  | some l => simp [toClaims, h l rfl]

/-- A list as three claims. -/
def threeClaims (l : List (Claim E)) : List (Claim E) := (List.range 3).map fun g ↦ l.getD g ⟨(0, 0), [], 0⟩

/-- **The result of π1's chain program is three claims.** -/
theorem map_runW {m : Type → Type} [Monad m] [LawfulMonad m] (s : Setup) (pw : List E) :
    threeClaims <$> runW (m := m) (Knowledge.prog s pw) Knowledge.chainLayout =
      runW (Knowledge.prog s pw) Knowledge.chainLayout := by
  simp only [runW, map_bind, map_pure]
  rfl

theorem acc_map {α β : Type} (f : α → β) (x : Except Spec.Scalar.Error α × Spec.Transcript.KeccakChannel) :
    acc (obsOf (x.1.map f, x.2)) = (acc (obsOf x)).map f := by
  obtain ⟨_ | a, c⟩ := x
  · rfl
  · unfold acc obsOf
    cases c.zeros.all (· == 0) <;> by_cases h : c.cursor = c.stream.size <;> simp [h, Except.map]

variable {M : Type → Type} [Monad M] [LawfulMonad M]

/-- **The verifier reading has three claims** where π1's verifier is its chain program. -/
theorem verifier_toClaims {s : Setup}
    (hobs : ∀ pi, ObsEq (m := M) (verify s.layout (Spec.Record.publicWords pi))
      (runW (Knowledge.prog s (Spec.Record.publicWords pi)) Knowledge.chainLayout))
    (fs : LeanVM.Semantics.KeccakState → M LeanVM.Semantics.KeccakState) (iv pi stream : Bytes) :
    (·.map Vector.toList) <$> (·.bind toClaims) <$> claimsWith fs s.layout iv pi stream =
      claimsWith fs s.layout iv pi stream := by
  rw [claimsWith_eq_of_obsEq fs (hobs pi), map_bind, map_bind]
  refine bind_congr fun seed ↦ ?_
  rw [← map_runW (m := M), runC_map]
  simp only [Functor.map_map]
  refine congrArg (· <$> _) (funext fun x ↦ toList_toClaims fun l hl ↦ ?_)
  simp only [Function.comp_apply, acc_map, Option.map_map, Option.map_eq_some_iff] at hl
  obtain ⟨claims, -, rfl⟩ := hl
  simp [threeClaims]

/-- **A recorded graph's run has three claims** where the graph has three calls. -/
theorem recorded_toClaims {g : Spec.Record.Graph} (hcalls : g.calls.length = 3)
    (fs : LeanVM.Semantics.KeccakState → M LeanVM.Semantics.KeccakState) (iv pi stream : Bytes) :
    (·.map Vector.toList) <$> (·.bind toClaims) <$> g.runWith fs iv pi stream = g.runWith fs iv pi stream := by
  unfold Spec.Record.Graph.runWith
  split_ifs
  · simp only [map_pure]
    rfl
  rw [map_bind, map_bind]
  refine bind_congr fun values ↦ ?_
  split_ifs
  · rw [map_pure, map_pure, toList_toClaims]
    intro l hl
    rw [← Option.some.inj hl, List.length_map, hcalls]
  · simp only [map_pure]
    rfl

variable {c : Circuit} {bytecode : List UInt64} {shape : Bytes}

/-- **π1's recorded graph has three claims** at a setup that fits π1's argument. The recorder's run gives the claims of
the verifier on a stream as long as its reads, and the verifier as its chain program gives three. -/
theorem calls_length {root : Bytes} {s : Setup} (hnew : Setup.new c bytecode shape root = some s)
    (hfits : SetupFits s) :
    (Spec.Inner.record s.layout).calls.length = 3 := by
  let env : Record.Env :=
    ⟨pure, [], [], List.replicate (Record.runR (Record.prefixR s.layout) Record.r0).2.cursor 0⟩
  obtain ⟨claims, claims', hrun, -, -, -, hrel, -, hx⟩ :=
    Record.sim_prefix env s.layout Record.r0 Record.good_r0 (Record.Val.Le.refl _)
  rw [Record.record_run, show Record.runR (Record.prefixR s.layout) Record.r0 = (.ok claims, _) from
    Prod.ext hrun rfl, List.length_map, List.Forall₂.length_eq hrel]
  rcases hx with ⟨hlt, -⟩ | h
  · simp [env] at hlt
  have hobs : (Id.run (runC (verify s.layout (Spec.Record.publicWords [])) env.π (Record.chanOf env Record.r0))).1 =
      (Id.run (runC (runW (Knowledge.prog s (Spec.Record.publicWords [])) Knowledge.chainLayout) env.π
        (Record.chanOf env Record.r0))).1.map threeClaims := by
    have := congrArg (fun x ↦ (Id.run x).1)
      (Knowledge.obsEq_prog hnew hfits [] Id env.π (Record.chanOf env Record.r0))
    rw [← map_runW, runC_map] at this
    exact this
  rw [show (Id.run (runC (verify s.layout (Spec.Record.publicWords [])) env.π (Record.chanOf env Record.r0))).1 =
    .ok claims' from congrArg Prod.fst h] at hobs
  cases hq : (Id.run (runC (runW (Knowledge.prog s (Spec.Record.publicWords [])) Knowledge.chainLayout) env.π
    (Record.chanOf env Record.r0))).1 with
  | error e => simp [hq, Except.map] at hobs
  | ok x =>
    simp only [hq, Except.map, Except.ok.injEq] at hobs
    rw [hobs]
    simp [threeClaims]

variable {p : LeanIsaProgram} {cap : Security.Pi1.Capacity}
  {serialize : Array UInt64 → Option (Bytes × LeanVM.Protocol.Verifier.BytecodeClaim)}
  {prove : Perm → Perm → Bytes → Root → Input → Bytes → Rpm.Comp (Option Security.Pi1.Proof)}

/- Unification must not unfold the copy blocks, which are the same in the layouts at two roots. -/
attribute [local irreducible] copyLists in
/-- **The protocol is a deployment of π1** if the circuit is well formed, the bytecode is the program's, and at each
root the setup exists and fits π1's argument. -/
theorem isPi1 (hwf : WellFormed c) (hprogram : bytecode.map K.ofLane = bytecodeWords p)
    (hsetup : ∀ root : Root, ∃ s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s ∧
      SetupFits s) :
    IsPi1 (protocolOf p cap c serialize bytecode shape prove) c bytecode shape where
  wellFormed := hwf
  program := hprogram
  setup root := by
    obtain ⟨s, hnew, hfits⟩ := hsetup root
    obtain ⟨s₀, hnew₀, -⟩ := hsetup refRoot
    obtain rfl := Knowledge.setupAt_eq c bytecode shape hnew
    obtain rfl := Knowledge.setupAt_eq c bytecode shape hnew₀
    refine ⟨_, hnew, hfits, ?_, fun x h ↦ ?_, fun iv i stream ↦ ?_, fun iv i stream ↦ ?_⟩
    · simp only [protocolOf, hnew₀]
      rw [Knowledge.setupAt_layout c bytecode shape refRoot root]
      rfl
    · simp only [protocolOf, hnew₀, Vector.getElem_ofFn, Option.map_some, Option.getD_some]
      rfl
    · simp only [protocolOf, hnew]
      exact verifier_toClaims (fun pi ↦ Knowledge.obsEq_prog hnew hfits pi _) _ iv i.toList stream
    · simp only [protocolOf, hnew]
      exact recorded_toClaims (calls_length hnew hfits) _ iv i.toList stream
  iv _ := rfl

section Natural

variable {M N : Type → Type} [Monad M] [Monad N] [LawfulMonad M] [LawfulMonad N]
  (φ : ∀ {α : Type}, M α → N α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : M α) (f : α → M β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))

include hpure hbind in
/-- **Both readings commute with a monad morphism** where the setup at each root fits π1's argument. -/
theorem claimsWith_natural
    (hsetup : ∀ root : Root, ∃ s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s ∧
      SetupFits s)
    (r : Reading) (fs : LeanVM.Semantics.KeccakState → M LeanVM.Semantics.KeccakState) (root : Root) (i : Input)
    (stream : Bytes) :
    φ ((protocolOf p cap c serialize bytecode shape prove).claimsWith r fs root i stream) =
      (protocolOf p cap c serialize bytecode shape prove).claimsWith r (fun x ↦ φ (fs x)) root i stream := by
  obtain ⟨s, hnew, hfits⟩ := hsetup root
  simp only [Protocol.claimsWith, protocolOf, hnew, hbind, PcsUse.chainStateWith_natural φ hpure hbind]
  refine bind_congr fun iv ↦ ?_
  rw [HashSig.OverPermutation.map_natural φ hpure hbind]
  cases r
  · rw [Game.claimsWith_natural φ hpure hbind fs (fun pi n _ _ ↦ Knowledge.obsEq_prog hnew hfits pi n)]
  · rw [Game.runWith_natural φ hpure hbind fs]

end Natural

end Pi1.Proof

end
