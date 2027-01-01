module

public import LeanPcs.Zk.Step.M1Defs

/-!
# What a computation of the game appends to the log

The forms of the log that the facts on the environment over `quietBase` (`EnvInv`, `envInv_step`,
`gamePost_log`, `LeanPcs.Zk.Masked.Step.M1Env`) read.

* `AllHashed`, `AllOpened`: events that are all queries of `H`, all programmed points.
* `Awaiting`: the run of an opening awaits the rows of the matrix `0` at some positions.
* `Logs`, `HashOnly`: a computation of the game appends events within a relation, queries of `H` only; and
  `HashComp`, the computations that append queries of `H` only, a monad (`hashOnly_arrayMapM`).
* `logs_forM`: programming a list of points appends them.
-/

open LeanPCS

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs.Natural (absorb_natural squeeze_natural absorbNonce_natural
  findNonceBelow_natural arrayMapM_natural claimSeedWith_natural)

open Spec.Field Spec.LeanIsa LeanPcs.Protocol LeanPcs.Protocol.KeccakHash LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Verifier.Compile Spec.Verifier
open LeanPCS.Spec.Prover (Script stackWordFast grindTries)
open LeanPcs.Protocol (findNonceBelow)
open Spec.LeanPcs.Prover LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-- Events that are all queries of `H`. -/
def AllHashed (w : List LazyEvent) : Prop := ∀ e ∈ w, ∃ data, e = LazyEvent.hashed data

/-- Events that are all programmed points. -/
def AllOpened (w : List LazyEvent) : Prop := ∀ e ∈ w, ∃ data, e = LazyEvent.opened data

/-- **The run of an opening awaits the rows of the matrix `0` at the positions `ps`**: it has not
stopped, and the verifier's program is at a query of the tree `0` whose positions, reduced to the
tree's height, are `ps`. -/
def Awaiting (d : LazyDriver (List E)) (ps : List Nat) : Prop :=
  d.stopped = false ∧ d.awaiting = true ∧
    ∃ (ps₀ : List Nat) (k : List (List K) → VerifierProgram (List E)) (tree : Tree) (row : Nat),
      d.program = .query 0 ps₀ k ∧ d.trees[0]? = some (tree, row) ∧
        ps = ps₀.map (· % 2 ^ tree.height)

/-! ## What a computation of the game appends to the log -/

theorem allHashed_nil : AllHashed [] := fun _ h ↦ absurd h List.not_mem_nil

theorem allOpened_nil : AllOpened [] := fun _ h ↦ absurd h List.not_mem_nil

theorem AllHashed.append {a b : List LazyEvent} (ha : AllHashed a) (hb : AllHashed b) :
    AllHashed (a ++ b) := fun e he ↦ (List.mem_append.mp he).elim (ha e) (hb e)

theorem allHashed_hashedEvent (t : HFSpec.Domain) : AllHashed (hashedEvent t) := by
  rcases t with _ | _ | _ <;> simp [hashedEvent, AllHashed]

/-- **A computation of the game appends events within `R`**: from every state, its run over
`quietBase` appends to the log some events `w` with `R a w`, `a` the value it returns. -/
def Logs {α : Type} (x : OracleComp LSpec α) (R : α → List LazyEvent → Prop) : Prop :=
  ∀ s : RomSim × QState, ∀ z ∈ support ((inRom quietBase x).run s),
    ∃ w, z.2.2.2 = s.2.2 ++ w ∧ R z.1 w

/-- **A computation of the game appends queries of `H` only.** -/
abbrev HashOnly {α : Type} (x : OracleComp LSpec α) : Prop := Logs x fun _ w ↦ AllHashed w

variable {α β : Type}

theorem Logs.mono {x : OracleComp LSpec α} {R S : α → List LazyEvent → Prop} (h : Logs x R)
    (hRS : ∀ a w, R a w → S a w) : Logs x S := fun s z hz ↦
  let ⟨w, hw, hR⟩ := h s z hz
  ⟨w, hw, hRS _ _ hR⟩

/-- A returned value appends nothing. -/
theorem logs_pure (a : α) : Logs (pure a : OracleComp LSpec α) fun b w ↦ b = a ∧ w = [] := by
  intro s z hz
  rw [inRom_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨[], (List.append_nil _).symm, rfl, rfl⟩

/-- **A sequence appends** what its first computation appends, then what the second does. -/
theorem Logs.bind {x : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    {R : α → List LazyEvent → Prop} {S : α → β → List LazyEvent → Prop}
    {T : β → List LazyEvent → Prop} (hx : Logs x R) (hf : ∀ a, Logs (f a) (S a))
    (h : ∀ a w₁ b w₂, R a w₁ → S a b w₂ → T b (w₁ ++ w₂)) : Logs (x >>= f) T := by
  intro s z hz
  rw [inRom_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  obtain ⟨w₁, hw₁, hR⟩ := hx s y hy
  obtain ⟨w₂, hw₂, hS⟩ := hf _ _ z hz
  exact ⟨w₁ ++ w₂, by rw [hw₂, hw₁, List.append_assoc], h _ _ _ _ hR hS⟩

/-- A mapped computation appends what the computation appends. -/
theorem Logs.map {x : OracleComp LSpec α} {R : α → List LazyEvent → Prop} (hx : Logs x R)
    (f : α → β) : Logs (f <$> x) fun b w ↦ ∃ a, f a = b ∧ R a w := by
  rw [map_eq_bind_pure_comp]
  exact hx.bind (fun a ↦ logs_pure (f a)) fun a w₁ b w₂ h₁ h₂ ↦
    ⟨a, h₂.1.symm, by rw [h₂.2, List.append_nil]; exact h₁⟩

theorem hashOnly_pure (a : α) : HashOnly (pure a : OracleComp LSpec α) :=
  (logs_pure a).mono fun _ _ h ↦ h.2 ▸ allHashed_nil

theorem HashOnly.bind {x : OracleComp LSpec α} {f : α → OracleComp LSpec β} (hx : HashOnly x)
    (hf : ∀ a, HashOnly (f a)) : HashOnly (x >>= f) :=
  Logs.bind hx hf fun _ _ _ _ h₁ h₂ ↦ h₁.append h₂

/-- A query of `ZSpec` appends queries of `H` only. -/
theorem hashOnly_inl (t : ZSpec.Domain) :
    HashOnly (liftM (LSpec.query (.inl t)) : OracleComp LSpec (LSpec.Range (.inl t))) := by
  intro s z hz
  have hrun : (inRom quietBase (liftM (LSpec.query (.inl t)) :
      OracleComp LSpec (LSpec.Range (.inl t)))).run s =
      (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> (simulateQ loggedBase.oracle
        ((simulateQ (Common.advImpl2 Common.padding320) (toRSpec t)).run s.1)).run s.2 := by
    rw [inRom_run]
    simp only [simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]
    rfl
  rw [hrun, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hinv : ∀ (t : HFSpec.Domain) (s' : QState), (∃ w, s'.2 = s.2.2 ++ w ∧ AllHashed w) →
      ∀ y ∈ support ((loggedBase.oracle t).run s'), ∃ w, y.2.2 = s.2.2 ++ w ∧ AllHashed w := by
    rintro t s' ⟨w, hw, hall⟩ y hy
    have hrun : (loggedBase.oracle t).run s' =
        (fun r ↦ (r.1, (r.2, s'.2 ++ hashedEvent t))) <$> (HFS.romImpl t).run s'.1 := rfl
    rw [hrun, support_map] at hy
    obtain ⟨r, -, rfl⟩ := hy
    exact ⟨w ++ hashedEvent t, by rw [hw, List.append_assoc],
      hall.append (allHashed_hashedEvent t)⟩
  exact simulateQ_run_preserves_inv_of_query loggedBase.oracle
    (fun s' : QState ↦ ∃ w, s'.2 = s.2.2 ++ w ∧ AllHashed w) hinv _ s.2
    ⟨[], (List.append_nil _).symm, allHashed_nil⟩ r hr

/-! ## The computations that append queries of `H` only, a monad -/

/-- **The computations of the game that append queries of `H` only.** -/
def HashComp (α : Type) : Type := {x : OracleComp LSpec α // HashOnly x}

instance : Monad HashComp where
  pure a := ⟨pure a, hashOnly_pure a⟩
  bind x f := ⟨x.1 >>= fun a ↦ (f a).1, HashOnly.bind x.2 fun a ↦ (f a).2⟩

/-- The computation of one that appends queries of `H` only. -/
def HashComp.val (q : HashComp α) : OracleComp LSpec α := q.1

instance : LawfulMonad HashComp := LawfulMonad.mk'
  (id_map := fun x ↦ Subtype.ext (bind_pure x.1))
  (pure_bind := fun a f ↦ Subtype.ext (pure_bind a fun a ↦ (f a).1))
  (bind_assoc := fun x f g ↦ Subtype.ext (bind_assoc x.1 (fun a ↦ (f a).1) fun b ↦ (g b).1))

theorem HashComp.hashOnly {x : OracleComp LSpec α} (q : HashComp α) (h : q.val = x) :
    HashOnly x :=
  h ▸ q.2

theorem hashOnly_arrayMapM {γ δ : Type} (f : γ → OracleComp LSpec δ) (hf : ∀ a, HashOnly (f a))
    (arr : Array γ) : HashOnly (arr.mapM f) :=
  HashComp.hashOnly _ (arrayMapM_natural (m := HashComp) (n := OracleComp LSpec) HashComp.val
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun a ↦ (⟨f a, hf a⟩ : HashComp δ)) arr)

/-- Steps of a proof that a computation appends queries of `H` only: the pieces, sequences and
cases. -/
local macro "hash_steps" : tactic => `(tactic| repeat' first
  | with_reducible exact hashOnly_pure _
  | with_reducible exact hashOnly_absorb _ _ _
  | with_reducible exact hashOnly_squeeze _
  | with_reducible exact hashOnly_absorbNonce _ _
  | with_reducible exact hashOnly_findNonceBelow _ _ _
  | with_reducible exact hashOnly_buildTreeH _ _
  | with_reducible refine HashOnly.bind ?_ fun _ ↦ ?_
  | split)

/-! ## The moves -/

/-- Programming a list of points appends them. -/
theorem logs_forM {γ : Type} (f : γ → OracleComp LSpec PUnit) (data : γ → Bytes)
    (hf : ∀ a, Logs (f a) fun _ w ↦ w = [LazyEvent.opened (data a)]) :
    ∀ l : List γ, Logs (l.forM f) fun _ w ↦ w = l.map fun a ↦ LazyEvent.opened (data a)
  | [] => (logs_pure _).mono fun _ _ h ↦ h.2
  | a :: l => Logs.bind (hf a) (fun _ ↦ logs_forM f data hf l) fun _ _ _ _ h₁ h₂ ↦ by
    rw [h₁, h₂]
    rfl

end LeanPcs.Zk

end
