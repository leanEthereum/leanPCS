module

public import Pi2.Contract.Replay
public import Base.Evm.Ops
import PcsUse.Basic

/-!
# The replay simulates the verifier

A replay step `r : RecM α` and a verifier step `s : ChanM Id β` correspond (`Sim r s P`) when, from a replay channel
and a verifier channel that agree (`Rel`: same cursor and bytes absorbed, the verifier's state the replay's state
node's (`St`), every node required nonzero so far nonzero on the calldata), whatever the replay gives, the
verifier gives a related result with agreeing channels, unless the replay read past the stream or required a node
nonzero that is zero, and then the verifier rejects. The replay depends on no calldata; the verifier runs on the
calldata `d`, the graph's node values on it are `V`.

`Sim` composes (`Sim.bind`, `Sim.foldlM`, `Sim.mapM`) and holds of the channel's operations (`Sim.input`,
`Sim.sample`, `Sim.requireNonzero`) and of the replay's arithmetic, lifted (`Sim.lift`).
-/

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2 Base.Evm LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Field

/-- **What the simulation is about**: a graph `g` with nodes `L`, their index `ix`, and calldata `d` that holds at
least the resolved claim. -/
structure Ctx where
  g : Graph
  L : List Node
  ix : Index
  d : Bytes
  hg : Replayable g L
  hix : ix.Sound L
  hd : base ≤ d.length

/-- The replay's channel only moves forward. -/
def Mono (rs rs' : RS) : Prop := rs.cursor ≤ rs'.cursor ∧ rs.nonzero <+: rs'.nonzero

/-- A verifier step's result on a channel. -/
def runS {β : Type} (s : ChanM Id β) (c : Chan) : Option (β × Chan) := s c

/-- A replay step only moves its channel forward. -/
def RMono {α : Type} (r : RecM α) : Prop := ∀ rs a rs', r rs = some (a, rs') → Mono rs rs'

theorem Mono.refl (rs : RS) : Mono rs rs := ⟨le_refl _, List.prefix_refl _⟩

theorem Mono.trans {a b c : RS} (h₁ : Mono a b) (h₂ : Mono b c) : Mono a c :=
  ⟨le_trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩

/-- Running a bind runs the first program, then the second from its channel. -/
theorem runS_bind {β γ : Type} (s : ChanM Id β) (f : β → ChanM Id γ) (c : Chan) :
    runS (s >>= f) c = match runS s c with
      | none => none
      | some (b, c') => runS (f b) c' := by
  unfold runS
  have e : ∀ o : Option (β × Chan), s c = o → (s >>= f) c = match o with
      | none => none
      | some (b, c') => f b c' := by
    intro o h
    rcases o with _ | ⟨b, c'⟩
    · simp only [bind, StateT.bind, OptionT.bind, OptionT.mk, h]; rfl
    · simp only [bind, StateT.bind, OptionT.bind, OptionT.mk, h]
  exact e _ rfl

/-- Running `pure b` returns `b` and leaves the channel. -/
theorem runS_pure {β : Type} (b : β) (c : Chan) : runS (pure b) c = some (b, c) := rfl

/-- A bind in `RecM` runs the first step, then the second on its state. -/
theorem rec_bind {α α' : Type} (r : RecM α) (f : α → RecM α') (rs : RS) :
    (r >>= f) rs = match r rs with
      | none => none
      | some (a, rs') => f a rs' := by
  show (r rs >>= fun p ↦ f p.1 p.2) = _
  rcases r rs with _ | ⟨a, rs'⟩ <;> rfl

/-! ## Monotonicity -/

theorem RMono.pure {α : Type} (a : α) : RMono (Pure.pure a) := fun rs _ _ h ↦ by
  cases h; exact Mono.refl rs

theorem RMono.bind {α α' : Type} {r : RecM α} {f : α → RecM α'} (h₁ : RMono r) (h₂ : ∀ a, RMono (f a)) :
    RMono (r >>= f) := fun rs a' rs'' h ↦ by
  rw [rec_bind] at h
  rcases hr : r rs with _ | ⟨a, rs'⟩ <;> rw [hr] at h
  · cases h
  exact (h₁ _ _ _ hr).trans (h₂ a _ _ _ h)

theorem RMono.lift {α : Type} (p : Option α) : RMono (Pi2.Contract.lift p) := fun rs _ _ h ↦ by
  unfold Pi2.Contract.lift at h
  rcases p with _ | a <;> cases h
  exact Mono.refl rs

theorem RMono.foldlM {α γ : Type} {f : α → γ → RecM α} (l : List γ) (hf : ∀ a x, RMono (f a x)) :
    ∀ a, RMono (l.foldlM f a) := by
  induction l with
  | nil => exact fun a ↦ RMono.pure a
  | cons x l ih => exact fun a ↦ RMono.bind (hf a x) ih

theorem RMono.mapM {α γ : Type} {f : γ → RecM α} (l : List γ) (hf : ∀ x, RMono (f x)) : RMono (l.mapM f) := by
  induction l with
  | nil => exact RMono.pure _
  | cons x l ih =>
    simp only [List.mapM_cons]
    exact RMono.bind (hf x) fun _ ↦ RMono.bind ih fun _ ↦ RMono.pure _

theorem RMono.samplePairR (ix : Index) : RMono (Pi2.Contract.samplePairR ix) := fun rs a rs' h ↦ by
  unfold Pi2.Contract.samplePairR at h
  rcases hh : look ix (.hash rs.state (base + rs.absorbed) (base + rs.cursor)) with _ | h'
  · simp [hh] at h
  rcases hl : look ix (.low h') with _ | l
  · simp [hh, hl] at h
  rcases hw : look ix (.wide h' 1) with _ | w
  · simp [hh, hl, hw] at h
  simp only [hh, hl, hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨le_refl _, List.prefix_refl _⟩

namespace Ctx

variable (C : Ctx)

/-- The element node `i` stands for on the calldata. -/
abbrev V (i : Nat) : E := Base.Evm.V C.g C.d i

/-- The word of node `i` on the calldata. -/
abbrev W (i : Nat) : Nat := Base.Evm.W C.g C.d i

/-- The state of node `i` on the calldata. -/
abbrev St (i : Nat) : Bytes := Base.Evm.St C.g C.d i

/-- **Node `i` is the value node of `e`.** -/
def Is (i : Nat) (e : E) : Prop := C.V i = e ∧ isWord C.L i = true

/-- The stream: the calldata after the resolved claim. -/
def stream : Bytes := C.d.drop base

/-- The replay's channel is good: within the stream, every node it required nonzero nonzero. -/
def Good (rs : RS) : Prop := rs.cursor ≤ C.stream.length ∧ ∀ i ∈ rs.nonzero, C.V i ≠ 0

/-- **The channels agree.** -/
def Rel (rs : RS) (c : Chan) : Prop :=
  c.data = C.stream ∧ c.cursor = rs.cursor ∧ c.absorbed = rs.absorbed ∧ c.state = C.St rs.state ∧
    C.Good rs

/-- **The replay step `r` simulates the verifier step `s`**, their results related by `P`. -/
def Sim {α β : Type} (r : RecM α) (s : ChanM Id β) (P : α → β → Prop) : Prop :=
  RMono r ∧ ∀ rs c a rs', C.Rel rs c → r rs = some (a, rs') →
    (C.Good rs' → ∃ b c', runS s c = some (b, c') ∧ P a b ∧ C.Rel rs' c') ∧
    (¬ C.Good rs' → runS s c = none)

theorem Good.of_mono {rs rs' : RS} (h : Mono rs rs') (g : C.Good rs') : C.Good rs :=
  ⟨le_trans h.1 g.1, fun i hi ↦ g.2 i (h.2.subset hi)⟩

/-! ## Composition -/

theorem Sim.pure {α β : Type} {a : α} {b : β} {P : α → β → Prop} (h : P a b) :
    C.Sim (Pure.pure a) (Pure.pure b) P := by
  refine ⟨RMono.pure a, fun rs c a' rs' hR hr ↦ ?_⟩
  cases hr
  exact ⟨fun _ ↦ ⟨b, c, rfl, h, hR⟩, fun hg ↦ absurd hR.2.2.2.2 hg⟩

theorem Sim.bind {α α' β β' : Type} {r : RecM α} {s : ChanM Id β} {P : α → β → Prop}
    {f : α → RecM α'} {k : β → ChanM Id β'} {Q : α' → β' → Prop}
    (h₁ : C.Sim r s P) (hm : ∀ a, RMono (f a)) (h₂ : ∀ a b, P a b → C.Sim (f a) (k b) Q) :
    C.Sim (r >>= f) (s >>= k) Q := by
  refine ⟨RMono.bind h₁.1 hm, fun rs c a'' rs'' hR hr ↦ ?_⟩
  rw [rec_bind] at hr
  rcases hr1 : r rs with _ | ⟨a, rs'⟩ <;> rw [hr1] at hr
  · cases hr
  obtain ⟨ok1, bad1⟩ := h₁.2 rs c a rs' hR hr1
  have m2 := hm a rs' a'' rs'' hr
  rw [runS_bind]
  by_cases g1 : C.Good rs'
  · obtain ⟨b, c', hs, hP, hR'⟩ := ok1 g1
    rw [hs]
    exact (h₂ a b hP).2 rs' c' a'' rs'' hR' hr
  · rw [bad1 g1]
    exact ⟨fun g2 ↦ absurd (Good.of_mono C m2 g2) g1, fun _ ↦ rfl⟩

/-- **A step of arithmetic**: what `Holds` of a replay computation, of the verifier's value. -/
theorem Sim.lift {α β : Type} {p : Option α} {b : β} {P : α → β → Prop} (h : Holds p fun a ↦ P a b) :
    C.Sim (Pi2.Contract.lift p) (Pure.pure b) P := by
  refine ⟨RMono.lift p, fun rs c a rs' hR hr ↦ ?_⟩
  unfold Pi2.Contract.lift at hr
  rcases hp : p with _ | a' <;> rw [hp] at hr <;> cases hr
  exact ⟨fun _ ↦ ⟨b, c, rfl, h a hp, hR⟩, fun hg ↦ absurd hR.2.2.2.2 hg⟩

theorem Sim.foldlM {α β γ : Type} {f : α → γ → RecM α} {F : β → γ → ChanM Id β} {R : α → β → Prop}
    (l : List γ) (hm : ∀ a x, RMono (f a x)) (hf : ∀ x ∈ l, ∀ a b, R a b → C.Sim (f a x) (F b x) R) :
    ∀ a b, R a b → C.Sim (l.foldlM f a) (l.foldlM F b) R := by
  induction l with
  | nil => exact fun a b h ↦ Sim.pure C h
  | cons x l ih =>
    intro a b h
    simp only [List.foldlM_cons]
    exact Sim.bind C (hf x List.mem_cons_self a b h) (fun a' ↦ RMono.foldlM l hm a')
      fun a' b' h' ↦ ih (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)) a' b' h'

theorem Sim.mapM {α β γ : Type} {f : γ → RecM α} {F : γ → ChanM Id β} {R : α → β → Prop}
    (l : List γ) (hm : ∀ x, RMono (f x)) (hf : ∀ x ∈ l, C.Sim (f x) (F x) R) :
    C.Sim (l.mapM f) (l.mapM F) (List.Forall₂ R) := by
  induction l with
  | nil => exact Sim.pure C List.Forall₂.nil
  | cons x l ih =>
    simp only [List.mapM_cons]
    refine Sim.bind C (hf x List.mem_cons_self) (fun _ ↦ RMono.bind (RMono.mapM l hm)
      fun _ ↦ RMono.pure _) fun a b h ↦ ?_
    exact Sim.bind C (ih fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)) (fun _ ↦ RMono.pure _)
      fun as bs hs ↦ Sim.pure C (List.Forall₂.cons h hs)

/-! ## The channel -/

/-- `take n` returns the next `n` bytes, or fails past the end of the data. -/
theorem runS_take (n : Nat) (c : Chan) : runS (Spec.Pi2.take n) c =
    if c.cursor + n ≤ c.data.length then some (slice c.data c.cursor (c.cursor + n), { c with cursor := c.cursor + n })
    else none := by
  unfold runS Spec.Pi2.take
  by_cases h : c.cursor + n ≤ c.data.length
  · show (if c.cursor + n ≤ c.data.length then _ else _ : ChanM Id Bytes) c = _
    simp only [h, ↓reduceIte]
    rfl
  · show (if c.cursor + n ≤ c.data.length then _ else _ : ChanM Id Bytes) c = _
    simp only [h, ↓reduceIte]
    show (StateT.run (failure : ChanM Id Bytes) c).run = none
    rw [StateT.run_failure, OptionT.run_failure]
    rfl

theorem stream_length : C.stream.length = C.d.length - base := by simp [stream]

/-- **Taking `n` bytes**: the replay's position and the verifier's bytes, the stream's there. -/
theorem Sim.take (n : Nat) :
    C.Sim (takeR n) (Spec.Pi2.take n) fun p b ↦ b = (C.d.drop (base + p)).take n ∧ base + p + n ≤ C.d.length := by
  refine ⟨fun rs a rs' h ↦ ?_, fun rs c a rs' hR hr ↦ ?_⟩
  · unfold takeR at h; cases h; exact ⟨Nat.le_add_right _ _, List.prefix_refl _⟩
  · unfold takeR at hr
    cases hr
    obtain ⟨data, cursor, absorbed, state⟩ := c
    obtain ⟨hd, hc, ha, hs, hg⟩ := hR
    simp only at hd hc ha hs
    subst hd hc
    have hgood : C.Good { rs with cursor := rs.cursor + n } ↔ rs.cursor + n ≤ C.stream.length :=
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, hg.2⟩⟩
    rw [runS_take]
    refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
    · have h := hgood.mp g
      simp only [h, ↓reduceIte]
      refine ⟨_, _, rfl, ⟨?_, ?_⟩, ⟨rfl, rfl, ha, hs, g⟩⟩
      · simp only [slice, stream, List.drop_drop, Nat.add_comm, Nat.add_sub_cancel]
      · have := C.stream_length; have := C.hd; omega
    · have h : ¬ rs.cursor + n ≤ C.stream.length := fun h ↦ g (hgood.mpr h)
      simp only [h, ↓reduceIte]

/-- A calldata node read within the calldata: the number its bytes make. -/
theorem W_input {i p n : Nat} (h : C.L[i]? = some (.calldata (base + p) n)) (hn : n ≤ 32)
    (hp : base + p + n ≤ C.d.length) : C.W i = beNat ((C.d.drop (base + p)).take n) := by
  rw [Ctx.W, W_calldata C.hg C.d h, bytesAt_eq hp, wordModulus]
  apply Nat.mod_eq_of_lt
  have := beNat_lt ((C.d.drop (base + p)).take n)
  have h2 : 256 ^ ((C.d.drop (base + p)).take n).length ≤ 2 ^ 256 := by
    calc 256 ^ _ ≤ 256 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by simp; omega)
      _ = 2 ^ 256 := by norm_num
  omega

/-- **Reading `n ≤ 24` bytes**: a value node, the number they make. -/
theorem Sim.input (n : Nat) (hn : n ≤ 24) :
    C.Sim (inputR C.ix n) (Spec.Pi2.take n) fun i b ↦ b.length = n ∧ C.W i = beNat b ∧ isWord C.L i = true := by
  unfold inputR
  have hb : ∀ p, RMono (Pi2.Contract.lift (look C.ix (.calldata (base + p) n))) := fun p ↦ RMono.lift _
  have e : Spec.Pi2.take (m := Id) n = (Spec.Pi2.take n >>= fun b ↦ Pure.pure b) := by simp
  rw [e]
  refine Sim.bind C (Sim.take C n) hb fun p b ⟨hb1, hb2⟩ ↦ Sim.lift C fun i hi ↦ ?_
  have hl := look_spec C.hix hi
  refine ⟨by rw [hb1]; simp; omega, ?_, by simp [isWord, hl]; omega⟩
  rw [hb1]
  exact C.W_input hl (by omega) hb2

theorem runS_sample (c : Chan) : runS (sampleWith keccakPerm) c =
    let st := Id.run (Spec.Chain.chainStateWith keccakPerm (c.state ++ slice c.data c.absorbed c.cursor))
    some (Spec.Chain.challengeOf st, { c with absorbed := c.cursor, state := st }) := rfl

/-- A hash node's state is the chain's state of its operand's state and the calldata it reads. -/
theorem St_hash {h s fr upto : Nat} (hn : C.L[h]? = some (.hash s fr upto)) :
    C.St h = Id.run (Spec.Chain.chainStateWith keccakPerm (C.St s ++ bytesAt C.d fr (upto - fr))) := by
  rw [Ctx.St, Base.Evm.St, vals_hash C.hg C.d hn]
  rfl

/-- A hash node's state has 40 bytes. -/
theorem length_St_hash {h s fr upto : Nat} (hn : C.L[h]? = some (.hash s fr upto)) : (C.St h).length = 40 := by
  rw [Ctx.St, Base.Evm.St, vals_hash C.hg C.d hn]
  simp [Value.state]

/-- A hash node's word is its state's bytes `8 .. 40`. -/
theorem W_hash {h s fr upto : Nat} (hn : C.L[h]? = some (.hash s fr upto)) :
    C.W h = beNat ((C.St h).drop 8) := by
  rw [Ctx.W, Base.Evm.W, wordAt, Ctx.St, Base.Evm.St, vals_hash C.hg C.d hn]
  simp only [Value.toWord, Value.state]
  rw [List.drop_take]

/-- **A challenge** (`sample`): the low node of the hash of the state and the bytes read since the last one. -/
theorem Sim.sample : C.Sim (sampleR C.ix) (sampleWith keccakPerm) fun i e ↦ C.Is i e := by
  refine ⟨fun rs a rs' h ↦ ?_, fun rs c a rs' hR hr ↦ ?_⟩
  · unfold sampleR at h
    rcases hh : look C.ix (.hash rs.state (base + rs.absorbed) (base + rs.cursor)) with _ | h'
    · simp [hh] at h
    rcases hl : look C.ix (.low h') with _ | l
    · simp [hh, hl] at h
    simp only [hh, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨le_refl _, List.prefix_refl _⟩
  · unfold sampleR at hr
    rcases hh : look C.ix (.hash rs.state (base + rs.absorbed) (base + rs.cursor)) with _ | h
    · simp [hh] at hr
    rcases hl : look C.ix (.low h) with _ | l
    · simp [hh, hl] at hr
    simp only [hh, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hhn := look_spec C.hix hh
    have hln := look_spec C.hix hl
    obtain ⟨data, cursor, absorbed, state⟩ := c
    obtain ⟨hd, hc, ha, hs, hg⟩ := hR
    simp only at hd hc ha hs
    subst hd hc ha hs
    have hsl : slice C.stream rs.absorbed rs.cursor =
        bytesAt C.d (base + rs.absorbed) (base + rs.cursor - (base + rs.absorbed)) := by
      rw [show base + rs.cursor - (base + rs.absorbed) = rs.cursor - rs.absorbed by omega]
      by_cases hle : rs.absorbed ≤ rs.cursor
      · have := hg.1; have := C.stream_length; have := C.hd
        rw [bytesAt_eq (by omega), slice, stream, List.drop_drop, Nat.add_comm]
      · rw [show rs.cursor - rs.absorbed = 0 by omega]
        simp [slice, bytesAt]
        omega
    have hS := C.St_hash hhn
    rw [← hsl] at hS
    refine ⟨fun _ ↦ ⟨_, _, runS_sample _, ⟨?_, ?_⟩, ⟨rfl, rfl, rfl, hS.symm, hg⟩⟩, fun g ↦ absurd hg g⟩
    · simp only
      have hl := C.length_St_hash hhn
      rw [← hS, challengeOf_eq hl, Ctx.V, Base.Evm.V, W_low C.hg C.d hln, ← Ctx.W, C.W_hash hhn]
    · simp [isWord, hln]

theorem runS_samplePair (c : Chan) : runS (samplePairWith keccakPerm) c =
    let out := Id.run (Spec.Chain.chainRateWith keccakPerm (c.state ++ slice c.data c.absorbed c.cursor))
    some ((Spec.Chain.challengeOf (out.take Spec.Chain.stateBytes), Spec.Chain.challengeAt out 1),
      { c with absorbed := c.cursor, state := out.take Spec.Chain.stateBytes }) := rfl

/-- A hash node's rate is the chain hash's rate of its operand's state and the calldata it reads. -/
theorem rate_hash {h s fr upto : Nat} (hn : C.L[h]? = some (.hash s fr upto)) :
    ((Base.Evm.vals C.g C.d).getD h (.word 0)).rate =
      Id.run (Spec.Chain.chainRateWith keccakPerm (C.St s ++ bytesAt C.d fr (upto - fr))) := by
  rw [vals_hash C.hg C.d hn]
  rfl

/-- A hash node's state is its rate's first `40` bytes. -/
theorem St_rate {h s fr upto : Nat} (hn : C.L[h]? = some (.hash s fr upto)) :
    C.St h = ((Base.Evm.vals C.g C.d).getD h (.word 0)).rate.take Spec.Chain.stateBytes := by
  rw [Ctx.St, Base.Evm.St, vals_hash C.hg C.d hn]
  rfl

/-- **A wide node of index `1`** stands for its hash's challenge `1`. -/
theorem V_wide {w h s fr upto : Nat} (hn : C.L[h]? = some (.hash s fr upto)) (hw : C.L[w]? = some (.wide h 1)) :
    C.V w = Spec.Chain.challengeAt ((Base.Evm.vals C.g C.d).getD h (.word 0)).rate 1 := by
  have hlen : ((Base.Evm.vals C.g C.d).getD h (.word 0)).rate.length = 136 := by
    rw [vals_hash C.hg C.d hn]
    exact length_rateBytes _
  rw [Ctx.V, Base.Evm.V, W_eq C.hg C.d hw]
  show toE (beNat ((((Base.Evm.vals C.g C.d).getD h (.word 0)).rate.drop (16 + 24 * 1)).take 24)) = _
  rw [Spec.Chain.challengeAt, scalarOfBytes_eq (by rw [List.length_take, List.length_drop, hlen]; decide)]
  rfl

/-- **`α, γ`** (`sample_wide(2)`): the `low` and `wide` nodes of the hash of the state and the bytes read since the
last challenge. -/
theorem Sim.samplePair :
    C.Sim (samplePairR C.ix) (samplePairWith keccakPerm) fun i e ↦ C.Is i.1 e.1 ∧ C.Is i.2 e.2 := by
  refine ⟨RMono.samplePairR _, fun rs c a rs' hR hr ↦ ?_⟩
  unfold samplePairR at hr
  rcases hh : look C.ix (.hash rs.state (base + rs.absorbed) (base + rs.cursor)) with _ | h
  · simp [hh] at hr
  rcases hl : look C.ix (.low h) with _ | l
  · simp [hh, hl] at hr
  rcases hw : look C.ix (.wide h 1) with _ | w
  · simp [hh, hl, hw] at hr
  simp only [hh, hl, hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  have hhn := look_spec C.hix hh
  have hln := look_spec C.hix hl
  have hwn := look_spec C.hix hw
  obtain ⟨data, cursor, absorbed, state⟩ := c
  obtain ⟨hd, hc, ha, hs, hg⟩ := hR
  simp only at hd hc ha hs
  subst hd hc ha hs
  have hsl : slice C.stream rs.absorbed rs.cursor =
      bytesAt C.d (base + rs.absorbed) (base + rs.cursor - (base + rs.absorbed)) := by
    rw [show base + rs.cursor - (base + rs.absorbed) = rs.cursor - rs.absorbed by omega]
    by_cases hle : rs.absorbed ≤ rs.cursor
    · have := hg.1; have := C.stream_length; have := C.hd
      rw [bytesAt_eq (by omega), slice, stream, List.drop_drop, Nat.add_comm]
    · rw [show rs.cursor - rs.absorbed = 0 by omega]
      simp [slice, bytesAt]
      omega
  have hR := C.rate_hash hhn
  rw [← hsl] at hR
  have hS := C.St_rate hhn
  rw [hR] at hS
  refine ⟨fun _ ↦ ⟨_, _, runS_samplePair _, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨rfl, rfl, rfl, hS.symm, hg⟩⟩, fun g ↦ absurd hg g⟩
  · simp only
    have hl := C.length_St_hash hhn
    rw [← hR, ← C.St_rate hhn, challengeOf_eq hl, Ctx.V, Base.Evm.V, W_low C.hg C.d hln, ← Ctx.W, C.W_hash hhn]
  · simp [isWord, hln]
  · simp only
    rw [C.V_wide hhn hwn, hR]
  · simp [isWord, hwn]

/-- **`require_nonzero`**: the replay records the node, the verifier rejects at once if it is zero. -/
theorem Sim.requireNonzero {i : Nat} {e : E} (h : C.V i = e) :
    C.Sim (requireNonzeroR i) (Spec.Pi2.requireNonzero e) fun _ _ ↦ True := by
  refine ⟨fun rs a rs' hr ↦ ?_, fun rs c a rs' hR hr ↦ ?_⟩
  · cases hr; exact ⟨le_refl _, List.prefix_append _ _⟩
  · cases hr
    have hgood : C.Good { rs with nonzero := rs.nonzero ++ [i] } ↔ e ≠ 0 := by
      refine ⟨fun g ↦ by rw [← h]; exact g.2 i (by simp), fun he ↦ ⟨hR.2.2.2.2.1, fun j hj ↦ ?_⟩⟩
      rcases List.mem_append.mp hj with hj | hj
      · exact hR.2.2.2.2.2 j hj
      · rw [List.mem_singleton.mp hj, h]; exact he
    refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
    · have he := hgood.mp g
      refine ⟨(), c, ?_, trivial, ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, g⟩⟩
      show (if e = 0 then failure else Pure.pure () : ChanM Id Unit) c = _
      simp only [he, ↓reduceIte]
      rfl
    · have he : e = 0 := by by_contra he; exact g (hgood.mpr he)
      show (if e = 0 then failure else Pure.pure () : ChanM Id Unit) c = _
      simp only [he, ↓reduceIte]
      show (StateT.run (failure : ChanM Id Unit) c).run = none
      rw [StateT.run_failure, OptionT.run_failure]
      rfl

end Ctx

end Pi2.Contract

end
