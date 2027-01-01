module

public import Middle.Proof.Knowledge
public import Middle.Proof.HonestGameNatural
public import Middle.Statement.Protocol
public import Middle.Proof.Parts.Deployment

/-!
# M as a protocol is a deployment of M

The protocol `protocolOf` with any prover is a deployment of M (**`isMiddle`**) if the circuit is well formed, the
bytecode is the program's, and at each root the setup exists and fits M's argument. The recorded graph has three claims
(`calls_length`). The verifier reading has three claims because M's verifier is its chain program (`obsEq_prog`),
whose result is three claims (`map_runW`). Both readings commute with a monad morphism (`claimsWith_natural`).
-/

open LeanPCS

@[expose] public section

namespace Middle.Proof

open Spec Spec.Field Spec.Middle Middle.Statement Middle.Proof.FiatShamir Security Security.Middle
open LeanPCS.Spec.VerifierCircuit (Circuit)
open LeanPCS.Spec.LeanIsa (LeanIsaProgram bytecodeWords)

theorem toList_toClaims {o : Option (List Bytes)} (h : ∀ l, o = some l → l.length = 3) :
    (o.bind toClaims).map Vector.toList = o := by
  cases o with
  | none => rfl
  | some l => simp [toClaims, h l rfl]

/-- A list as three claims. -/
def threeClaims (l : List (Claim E)) : List (Claim E) := (List.range 3).map fun g ↦ l.getD g ⟨(0, 0), [], 0⟩

/-- **The result of M's chain program is three claims.** -/
theorem map_runW {m : Type → Type} [Monad m] [LawfulMonad m] (s : Setup) (pw : List E) :
    threeClaims <$> runW (m := m) (Knowledge.prog s pw) Knowledge.chainLayout =
      runW (Knowledge.prog s pw) Knowledge.chainLayout := by
  simp only [runW, map_bind, map_pure]
  rfl

theorem acc_map {α β : Type} (f : α → β) (x : Except Spec.Pi1.Error α × Spec.Pi1.KeccakChannel) :
    acc (obsOf (x.1.map f, x.2)) = (acc (obsOf x)).map f := by
  obtain ⟨_ | a, c⟩ := x
  · rfl
  · unfold acc obsOf
    cases c.zeros.all (· == 0) <;> by_cases h : c.cursor = c.stream.size <;> simp [h, Except.map]

variable {M : Type → Type} [Monad M] [LawfulMonad M]

/-- **The verifier reading has three claims** where M's verifier is its chain program. -/
theorem verifier_toClaims {s : Setup}
    (hobs : ∀ pi, ObsEq (m := M) (verify s.layout (Spec.Record.publicWords pi))
      (runW (Knowledge.prog s (Spec.Record.publicWords pi)) Knowledge.chainLayout))
    (fs : Spec.Keccak.KeccakState → M Spec.Keccak.KeccakState) (iv pi stream : Bytes) :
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
    (fs : Spec.Keccak.KeccakState → M Spec.Keccak.KeccakState) (iv pi stream : Bytes) :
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

/-- **M's recorded graph has three claims** at a setup that fits M's argument. The recorder's run gives the claims of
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

variable {p : LeanIsaProgram} {cap : Security.Middle.Capacity}
  {serialize : Array UInt64 → Option (Bytes × Spec.Verifier.BytecodeClaim)}
  {prove : Perm → Perm → Bytes → Root → Input → Bytes → Rpm.Comp (Option Security.Middle.Proof)}

/- Unification must not unfold the copy blocks, which are the same in the layouts at two roots. -/
attribute [local irreducible] copyLists in
/-- **The protocol is a deployment of M** if the circuit is well formed, the bytecode is the program's, and at each
root the setup exists and fits M's argument. -/
theorem isMiddle (hwf : WellFormed c) (hprogram : bytecode.map K.ofLane = bytecodeWords p)
    (hsetup : ∀ root : Root, ∃ s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s ∧
      SetupFits s) :
    IsMiddle (protocolOf p cap c serialize bytecode shape prove) c bytecode shape where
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
/-- **Both readings commute with a monad morphism** where the setup at each root fits M's argument. -/
theorem claimsWith_natural
    (hsetup : ∀ root : Root, ∃ s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s ∧
      SetupFits s)
    (r : Reading) (fs : Spec.Keccak.KeccakState → M Spec.Keccak.KeccakState) (root : Root) (i : Input)
    (stream : Bytes) :
    φ ((protocolOf p cap c serialize bytecode shape prove).claimsWith r fs root i stream) =
      (protocolOf p cap c serialize bytecode shape prove).claimsWith r (fun x ↦ φ (fs x)) root i stream := by
  obtain ⟨s, hnew, hfits⟩ := hsetup root
  simp only [Protocol.claimsWith, protocolOf, hnew, hbind, PcsUse.chainStateWith_natural φ hpure hbind]
  refine bind_congr fun iv ↦ ?_
  rw [LeanPcs.Common.OverPermutation.map_natural φ hpure hbind]
  cases r
  · rw [Game.claimsWith_natural φ hpure hbind fs (fun pi n _ _ ↦ Knowledge.obsEq_prog hnew hfits pi n)]
  · rw [Game.runWith_natural φ hpure hbind fs]

end Natural

end Middle.Proof

end
