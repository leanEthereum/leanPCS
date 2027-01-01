module

public import VerifierCircuit.Proof.FinishWhirUClassesLevelRows
public import VerifierCircuit.Proof.FinishWhirUAddressesClasses
public import VerifierCircuit.Proof.FinishWhirUAddressesFresh

/-! # Front classes of the steps of a WHIR level

Each front word is in a covered class or a source word alone in its class (`FrontClasses`). The steps of a level keep
this on top of their copy classes. A quiet step adds new source words only (`InputWalk.withQuietFront`), a grind covers
its nonce words (`grindCheckIf_frontClasses`), and the query slots and the rows read no front word (`queries_front`,
`rowsU_frontClasses`). A switched step keeps the front classes where its step does (`InputWalk.switchedFront`), so the
two branches of a level keep them (`lastBranch_frontClasses`, `nextBranch_frontClasses`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Openings Level)
attribute [local instance] growthInvariant

/-- A step that keeps the classes of the input words keeps the front classes of a transcript. -/
theorem FrontClasses.grow {s b : Builder} {tr : Transcript} (h : FrontClasses s tr) (hs : ForestReady s)
    (g : RecordingGrowth s b) (k : InputClassesKept s b) : FrontClasses b tr :=
  h.keep hs g k fun _ hj => .inl hj

/-- A step that keeps the classes of the input words and the front keeps the front classes. -/
theorem FrontClasses.same {s b : Builder} {tr u : Transcript} (h : FrontClasses s tr) (hs : ForestReady s)
    (g : RecordingGrowth s b) (k : InputClassesKept s b) (e : u.front = tr.front) : FrontClasses b u :=
  h.keep hs g k fun _ hj => .inl (e ▸ hj)

/-- Two posts of one walk hold together. -/
theorem InputWalk.and {α : Type} {s : Builder} {tr : Transcript} {f : Walk α} {P Q : α → Transcript → Builder → Prop}
    (h : InputWalk s tr f P) (k : InputWalk s tr f Q) : InputWalk s tr f (fun x u b => P x u b ∧ Q x u b) :=
  ⟨fun run => let ⟨g, kept, p⟩ := h.run run; ⟨g, kept, p, (k.run run).2.2⟩⟩

/-- A quiet walk whose front words are new source words keeps the front classes. -/
theorem InputWalk.withQuietFront {α : Type} {f : Walk α} {s : Builder} {tr : Transcript}
    {P : α → Transcript → Builder → Prop} (h : InputWalk s tr f P) (hs : ForestReady s) (keep : PortsKept f)
    (q : Pins.WalkQuietly f) (fresh : FreshFront f) (front : FrontClasses s tr) :
    InputWalk s tr f (fun x u b => P x u b ∧ FrontClasses b u) :=
  ⟨fun run => let ⟨g, k, p⟩ := h.run run; ⟨g, k, p, front.walkQuiet q keep hs run (fresh hs run).2⟩⟩

/-- A switched step keeps the front classes where its step does at each transcript with its sponge and its front. -/
theorem InputWalk.switchedFront {α : Type} [Mux α] {sel : Val} {keep : α} {step : Walk α} {s : Builder}
    {tr : Transcript} (hs : ForestReady s) (front : FrontClasses s tr) (each : ∀ a, ClassAction (Mux.mux a sel keep))
    (body : ∀ tr', tr'.sponge = tr.sponge → FrontClasses s tr' → InputWalk s tr' step (fun _ u b => FrontClasses b u)) :
    InputWalk s tr (Transcript.switched sel keep step) (fun _ u b => FrontClasses b u) := by
  constructor; intro y u t run
  by_cases h1 : sel = .constant 1
  · subst h1; rw [switched_one] at run; exact (body tr rfl front).run run
  by_cases h0 : sel = .constant 0
  · subst h0; rw [switched_zero] at run; cases run
    exact ⟨growthInvariant.refl s, fun _ _ => id, front⟩
  obtain ⟨x, v, c, sp, d, hr, hsp, ho, rfl⟩ := switched_run h1 h0 run
  obtain ⟨tr', v', r, sponge, same, sponge', same'⟩ := readIf_step hr
  obtain ⟨g₁, k₁, f⟩ := (body tr' sponge fun j hj => front j (same ▸ hj)).run r
  have hc := g₁.forest hs
  rw [sponge'] at hsp
  obtain ⟨g₂, k₂⟩ := ClassAction.quiet (Mux.sponge_ports _ _ _) (Pins.Mux.sponge_quiet _ _ _) hc hsp
  obtain ⟨g₃, k₃⟩ := each x (g₂.forest hc) ho
  exact ⟨growthInvariant.trans g₁ (growthInvariant.trans g₂ g₃), k₁.trans g₁ fun j _ h => k₃ j (k₂ j h),
    f.same hc (growthInvariant.trans g₂ g₃) (fun j _ h => k₃ j (k₂ j h)) same'⟩

/-- Each run of the walk keeps the front. -/
structure FrontSame {α : Type} (f : Walk α) : Prop where
  run {s b : Builder} {tr u : Transcript} {x : α} : (f.run tr).run s = some ((x, u), b) → u.front = tr.front

namespace FrontSame

theorem pure {α : Type} (x : α) : FrontSame (Pure.pure x : Walk α) := ⟨fun run => by cases run; rfl⟩

theorem bind {α β : Type} {f : Walk α} {g : α → Walk β} (first : FrontSame f) (next : ∀ x, FrontSame (g x)) :
    FrontSame (f >>= g) := by
  constructor; intro s b tr u y run
  change ((f.run tr).run s).bind _ = _ at run
  obtain ⟨⟨⟨x, v⟩, c⟩, one, two⟩ := Option.bind_eq_some_iff.mp run
  exact ((next x).run two).trans (first.run one)

/-- The walks that keep the front, as port actions, for the list and loop rules of `FinishPortActions`. -/
@[instance_reducible] def actions : PortActions Walk where
  keeps := FrontSame
  pure := pure
  bind := bind

theorem lift {α : Type} (f : Build α) : FrontSame (liftM f : Walk α) :=
  ⟨fun run => (Pins.Front.lift_run run).2 ▸ rfl⟩

theorem sample : FrontSame Transcript.sample := ⟨fun run => by
  simp only [Transcript.sample, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    StateT.run_monadLift, pure_bind, bind_assoc] at run
  obtain ⟨⟨⟨_, _⟩, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp run
  cases h; rfl⟩

theorem switched {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α} (h : FrontSame step) :
    FrontSame (Transcript.switched sel keep step) := by
  constructor; intro s b tr u x run
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact h.run run
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; rfl
  obtain ⟨y, v, c, sp, d, hr, -, -, rfl⟩ := switched_run one zero run
  obtain ⟨tr', v', r, -, same, -, same'⟩ := readIf_step hr
  exact same'.trans ((h.run r).trans same)

end FrontSame

/-- The query slots read no front word. -/
theorem queries_front (first : Val) (level : Level) : FrontSame (Universal.Whir.queries first level) := by
  let _ : PortActions Walk := FrontSame.actions
  change PortsKept (Universal.Whir.queries first level)
  unfold Universal.Whir.queries
  repeat first
    | with_reducible apply PortActions.bind | intro _ | with_reducible apply PortActions.pure
    | exact FrontSame.switched _ _ FrontSame.sample
    | with_reducible apply keepPorts_list | with_reducible apply keepPorts_for | exact FrontSame.lift _ | split

/-- A sample keeps the front classes. -/
theorem sample_frontClasses {s : Builder} {tr : Transcript} (hs : ForestReady s) (queue : QueueReady tr.sponge)
    (ground : ∀ c, tr.sponge.ground = some c → DataValue s c ∧ c.offset = 0) (front : FrontClasses s tr) :
    InputWalk s tr Transcript.sample (fun v u b => (DataValue b v ∧ v.offset = 0 ∧ QueueReady u.sponge ∧
      u.sponge.ground = none) ∧ FrontClasses b u) :=
  (sample_classes hs queue ground).withQuietFront hs sample_ports Pins.Transcript.sample_quiet FreshFront.sample front

/-- A switched sample keeps the front classes. -/
theorem switchedSample_frontClasses (sel : Val) {s : Builder} {tr : Transcript} (hs : ForestReady s)
    (queue : QueueReady tr.sponge) (clear : tr.sponge.ground = none) (front : FrontClasses s tr) :
    InputWalk s tr (Transcript.switched sel (Val.constant 0) Transcript.sample)
      (fun v u b => (DataValue b v ∧ v.offset = 0 ∧ QueueReady u.sponge ∧ u.sponge.ground = none) ∧
        FrontClasses b u) :=
  (switchedSample_classes sel hs queue clear).withQuietFront hs
    (switched_ports sel _ sample_ports fun a => Mux.val_ports a sel _)
    (Pins.switched_quiet sel _ Pins.Transcript.sample_quiet fun a => Pins.Mux.val_quiet a sel _)
    (FreshFront.switched sel _ FreshFront.sample fun a => Mux.val_ports a sel _) front

/-- A residual block keeps the front classes. -/
theorem block_frontClasses (sel : Val) {s : Builder} {tr : Transcript} (hs : ForestReady s)
    (queue : QueueReady tr.sponge) (clear : tr.sponge.ground = none) (front : FrontClasses s tr) :
    InputWalk s tr (Transcript.switched sel (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4))
      (fun vs u b => (QueueReady u.sponge ∧ u.sponge.ground = none ∧
        (∀ w, Backed s tr.sponge w → Backed b u.sponge w) ∧
          ∀ v ∈ vs, DataValue b v ∧ v.offset = 0 ∨ BufferedVal b u v) ∧ FrontClasses b u) :=
  have each (a : List Val) : PortsKept (Mux.mux a sel (List.replicate 4 (Val.constant 0))) :=
    Mux.list_ports (fun x y => Mux.val_ports x sel y) a _
  (block_classes sel hs queue clear).withQuietFront hs
    (switched_ports sel _ (keepPorts_list _ fun _ => scalar_ports) each)
    (Pins.switched_quiet sel _ (Pins.Transcript.nextScalars_quiet 4) fun a =>
      Pins.Mux.list_quiet (fun x y => Pins.Mux.val_quiet x sel y) a _)
    (FreshFront.switched sel _ (@keepPorts_list _ _ _ FreshFront.actions _ _ _ _ fun _ => FreshFront.scalar) each)
    front

/-- The guarded grind keeps the front classes, because it covers its nonce words. -/
theorem grindCheckIf_frontClasses (sel : Val) {n : Nat} (pos : 0 < n) {s : Builder} {tr : Transcript}
    (hs : ForestReady s) (queue : QueueReady tr.sponge) (front : FrontClasses s tr) :
    InputWalk s tr (Transcript.grindCheckIf sel n) (fun _ u b => (QueueReady u.sponge ∧
      (∀ c, u.sponge.ground = some c → DataValue b c ∧ c.offset = 0) ∧
        ∀ w, Backed s tr.sponge w → CoveredWord b w) ∧ FrontClasses b u) :=
  ⟨fun run =>
    let ⟨g, k, p⟩ := (grindCheckIf_classes sel pos hs queue).run run
    have size := (g.forest hs).allocated.size
    ⟨g, k, p, front.keep hs g k fun j hj => (grindCheckIf_covers sel n queue run j hj).imp_right fun ⟨c, lt⟩ =>
      .inl ⟨size ▸ lt, j, size ▸ lt, c, rfl⟩⟩⟩

/-- The query slots keep the front classes. -/
theorem queriesU_frontClasses (first : Val) (level : Level) {s : Builder} {tr : Transcript} (hs : ForestReady s)
    (queue : QueueReady tr.sponge) (clear : tr.sponge.ground = none) (hf : DataValue s first)
    (depth : level.counts.length ≤ 1 ∨ 2 ≤ level.height.low) (front : FrontClasses s tr) :
    InputWalk s tr (Universal.Whir.queries first level)
      (fun qs u b => (QueueReady u.sponge ∧ u.sponge.ground = none ∧ ∀ q ∈ qs, DataValue b q ∧ q.offset = 0) ∧
        FrontClasses b u) :=
  ⟨fun run =>
    let ⟨g, k, p⟩ := (queriesU_classes first level hs queue clear hf depth).run run
    ⟨g, k, p, front.same hs g k ((queries_front first level).run run)⟩⟩

/-- The rows of a level keep the front classes. -/
theorem rowsU_frontClasses {merkle : Openings} {bound : merkle.Pool → Builder → Prop} {walk : Builder → Word → Prop}
    (h : OpeningsClasses merkle bound walk) (pool : merkle.Pool) (tree : Universal.Merkle.Tree) (positions : List Val)
    (rowWords : OneHot) (fold : List Word → Build Val) {s : Builder} {tr : Transcript}
    (hs : ForestReady s) (queue : QueueReady tr.sponge) (clear : tr.sponge.ground = none) (hp : bound pool s)
    (cells : ∀ v ∈ tree.active :: tree.height.entries.drop 1, ∀ c ∈ v.cells, ∀ i ∈ c.toList, walk s i)
    (hq : ∀ q ∈ positions, DataValue s q ∧ q.offset = 0) (ports : ∀ ws, KeepsPorts (fold ws))
    (quiet : ∀ ws, Pins.Quietly (fold ws)) (front : FrontClasses s tr) :
    InputWalk s tr (Universal.Whir.rows merkle pool tree positions rowWords fold)
      (fun r u b => (QueueReady u.sponge ∧ u.sponge.ground = none ∧ bound r.2 b ∧
        ∀ v ∈ r.1, DataValue b v ∧ v.offset = 0) ∧ FrontClasses b u) := by
  refine ⟨fun {_ u _} run => ?_⟩
  obtain ⟨g, k, p⟩ := (rowsU_classes h pool tree positions rowWords fold hs queue clear hp cells hq ports
    quiet).run run
  refine ⟨g, k, p, front.same hs g k ?_⟩
  have opens (tr' : Transcript) {x u' b'} (r : ((merkle.open pool tree positions rowWords fold).run
      tr').run s = some ((x, u'), b')) : u'.front = tr'.front :=
    ((h.open tr' pool tree positions rowWords fold hs hp cells hq ports quiet).run r).2.2.2.1
  unfold Universal.Whir.rows at run
  by_cases one : tree.active = .constant 1
  · rw [one, switched_one] at run; exact opens tr run
  by_cases zero : tree.active = .constant 0
  · rw [zero, switched_zero] at run; cases run; rfl
  obtain ⟨y, v, c, sp, d, hr, -, -, rfl⟩ := switched_run one zero run
  obtain ⟨tr', v', r, -, same, -, same'⟩ := readIf_step hr
  exact same'.trans ((opens tr' r).trans same)

/-- The branch of the last level keeps the front classes. -/
theorem lastBranch_frontClasses (last : Val) (blocks : List Val) {s : Builder} {tr : Transcript} (hs : ForestReady s)
    (queue : QueueReady tr.sponge) (clear : tr.sponge.ground = none) (front : FrontClasses s tr) :
    InputWalk s tr (Transcript.switched last (List.replicate (4 * blocks.length) (Val.constant 0), Val.constant 0) (do
      let residual ← blocks.mapM fun block =>
        Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)
      Transcript.grindCheckIf last LeanVM.Parameters.Whir.queryGrindingBits
      return (residual.flatten, ← Transcript.sample)))
      (fun p u b => (QueueReady u.sponge ∧ u.sponge.ground = none ∧ (∀ v ∈ p.1, DataValue b v ∧ v.offset = 0) ∧
        DataValue b p.2 ∧ p.2.offset = 0) ∧ FrontClasses b u) := by
  have pos : 0 < LeanVM.Parameters.Whir.queryGrindingBits := by decide
  refine (lastBranch_classes last blocks hs queue clear).and (InputWalk.switchedFront hs front (fun a =>
    Mux.prod_classes (fun x y => Mux.list_classes (fun x y => Mux.val_ports x _ y)
      (fun x y => Pins.Mux.val_quiet x _ y) x y) (fun x y => Mux.val_classes x _ y) a _) fun tr' e f => ?_)
  refine (InputWalk.mapM _ _ (fun u b => QueueReady u.sponge ∧ u.sponge.ground = none ∧ FrontClasses b u)
    (fun _ _ _ => True) hs ⟨e ▸ queue, e ▸ clear, f⟩ fun block _ u b hb _ ⟨q, c, f⟩ =>
      (block_frontClasses block hb q c f).imp fun _ _ _ _ ⟨⟨q', c', _⟩, f'⟩ =>
        ⟨⟨q', c', f'⟩, trivial, fun _ _ => trivial⟩).bind fun _ u b g ⟨⟨q, _, f⟩, _⟩ => ?_
  have hb := g.forest hs
  refine (grindCheckIf_frontClasses last pos hb q f).bind fun _ u₁ b₁ g₁ ⟨⟨q₁, ground, _⟩, f₁⟩ => ?_
  exact (sample_frontClasses (g₁.forest hb) q₁ ground f₁).bind fun _ _ _ _ ⟨_, f₂⟩ => InputWalk.pure f₂

/-- The branch of a level that is not the last keeps the front classes. -/
theorem nextBranch_frontClasses (next : Val) (ood : List Val) (root : Digest) (first : Val) {s : Builder}
    {tr : Transcript} (hs : ForestReady s) (queue : QueueReady tr.sponge) (clear : tr.sponge.ground = none)
    (hf : DataValue s first) (zf : first.offset = 0) (front : FrontClasses s tr) :
    InputWalk s tr (Transcript.switched next ((root, List.replicate ood.length (Val.constant 0)),
      (Val.constant 0, first)) (do
        let root ← Transcript.nextDigest
        let ood ← ood.mapM fun sample => Transcript.switched sample (Val.constant 0) Transcript.sample
        let value ← Transcript.nextScalar
        Transcript.grindCheckIf next LeanVM.Parameters.Whir.queryGrindingBits
        return ((root, ood), (value, ← Transcript.sample))))
      (fun p u b => (QueueReady u.sponge ∧ u.sponge.ground = none ∧ DataValue b p.2.1 ∧ p.2.1.offset = 0 ∧
        DataValue b p.2.2 ∧ p.2.2.offset = 0) ∧ FrontClasses b u) := by
  have pos : 0 < LeanVM.Parameters.Whir.queryGrindingBits := by decide
  have val (sel : Val) (x y : Val) : ClassAction (Mux.mux x sel y) := Mux.val_classes x sel y
  refine (nextBranch_classes next ood root first hs queue clear hf zf).and (InputWalk.switchedFront hs front
    (fun a => Mux.prod_classes (fun x y => Mux.prod_classes (fun x y => Mux.vector_classes x _ y)
      (fun x y => Mux.list_classes (fun x y => Mux.val_ports x _ y) (fun x y => Pins.Mux.val_quiet x _ y) x y) x y)
      (fun x y => Mux.prod_classes (val _) (val _) x y) a _) fun tr' e f => ?_)
  refine (InputWalk.quiet hs digest_ports Pins.Transcript.nextDigest_quiet
    (P := fun _ u _ => QueueReady u.sponge ∧ u.sponge.ground = none) fun r =>
      ⟨(buffered_digest (e ▸ queue) r).1.queue, nextDigest_ground r⟩).withQuietFront hs digest_ports
        Pins.Transcript.nextDigest_quiet FreshFront.digest f |>.bind fun _ u b g ⟨⟨q, c⟩, f⟩ => ?_
  have hb := g.forest hs
  refine (InputWalk.mapM _ _ (fun u b => QueueReady u.sponge ∧ u.sponge.ground = none ∧ FrontClasses b u)
    (fun _ _ _ => True) hb ⟨q, c, f⟩ fun sel _ u b' hb' _ ⟨q', c', f'⟩ =>
      (switchedSample_frontClasses sel hb' q' c' f').imp fun _ _ _ _ ⟨⟨_, _, q'', c''⟩, f''⟩ =>
        ⟨⟨q'', c'', f''⟩, trivial, fun _ _ => trivial⟩).bind fun _ u₁ b₁ g₁ ⟨⟨q₁, _, f₁⟩, _⟩ => ?_
  have h₁ := g₁.forest hb
  refine ((InputWalk.quiet h₁ scalar_ports Pins.Transcript.nextScalar_quiet (P := fun _ u _ => QueueReady u.sponge)
    fun r => (buffered_scalar q₁ r).1.queue).withQuietFront h₁ scalar_ports Pins.Transcript.nextScalar_quiet
      FreshFront.scalar f₁).bind fun _ u₂ b₂ g₂ ⟨q₂, f₂⟩ => ?_
  have h₂ := g₂.forest h₁
  refine (grindCheckIf_frontClasses next pos h₂ q₂ f₂).bind fun _ u₃ b₃ g₃ ⟨⟨q₃, ground, _⟩, f₃⟩ => ?_
  exact (sample_frontClasses (g₃.forest h₂) q₃ ground f₃).bind fun _ _ _ _ ⟨_, f₄⟩ => InputWalk.pure f₄

end VerifierCircuit.Proof
