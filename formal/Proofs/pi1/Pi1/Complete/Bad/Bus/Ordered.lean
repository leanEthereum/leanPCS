-- New here: the tree before the bus draw, from its calls' first answers; π1-rec4's completeness from the binding.
module

public import Pi1.Complete.Bad.Bus.Recorded
public import Pi1.Complete.Bad.Chain.End

/-!
# The tree before the bus draw

**Functions agreeing on a run's calls** run it alike (`evalAt_congr`): the same value, the same calls. leanPCS's tree
at `g` is its run as forward calls at `g` (`evalAt_buildTreeM`), so a commitment's root at two functions that agree on
its tree's calls is the same (`root_congr`), and so are the tree's calls.

**The tree's calls answered before the bus edge** (`TreeFirst`): for edges `A ++ e :: E'`, `e` the bus draw's edge, a
recorded tree with the bus message's root has every call first answered in the older edges `E'` (`forwardLookup` of
`A ++ [e]` none), unless an edge confuses a digest or a capacity. Then the tree is recorded in `E'` with that root:
**`treeOrdered_of_first : TreeFirst → TreeOrdered`**.

**π1-rec4's completeness from the binding** (**`completeness_of_tree`**): from the deterministic core, `TreeFirst` and
`TreeUnique`, with the honest calls recorded (`honestRecorded`) and the binding's collisions' count
(`sparseLen_bindColl`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Bad

open OracleComp OracleSpec Common LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs.Complete Pi1.Complete.Glue
open Membership.Completeness (FComp FQuery evalAt fixedH fwdF evalAt_bind evalAt_fwdF evalAt_morphism_pure liftId
  liftId_pure liftId_bind)

/-! ## Functions agreeing on a run's calls -/

/-- **Two functions agreeing on a run's forward inputs run it alike**: the same value and tape, the same inputs. -/
theorem evalAt_congr {g g' : KeccakState → KeccakState} {α : Type} :
    ∀ (c : FComp α) (t : List ℕ), (∀ x ∈ fwdLog g c t, g' x = g x) →
      (evalAt g' c).run t = (evalAt g c).run t ∧ fwdLog g' c t = fwdLog g c t
  | .pure _, _, _ => ⟨rfl, rfl⟩
  | .query (.coin n) k, t, h => evalAt_congr (k ⟨t.headD 0 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) t.tail h
  | .query (.fwd x) k, t, h => by
    have hx : g' x = g x := h x (List.mem_cons_self ..)
    have ih := evalAt_congr (g := g) (g' := g') (k (g x)) t fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    refine ⟨?_, ?_⟩
    · show (evalAt g' (k (g' x))).run t = (evalAt g (k (g x))).run t
      rw [hx]; exact ih.1
    · show x :: fwdLog g' (k (g' x)) t = x :: fwdLog g (k (g x)) t
      rw [hx, ih.2]

/-- **The tree at `g`** is its run as forward calls at `g`. -/
theorem evalAt_buildTreeM (g : KeccakState → KeccakState) (height : ℕ) (word : LeanVM.Protocol.Compile.Word) :
    evalAt g (LeanPcs.Prover.buildTreeM fwdF height word) =
      pure (Id.run (LeanPcs.Prover.buildTreeM (M := Id) (fun x ↦ pure (g x)) height word)) := by
  rw [LeanPcs.Natural.buildTreeM_natural (fun {_} x ↦ evalAt g x) (fun a ↦ evalAt_morphism_pure g a)
    (fun x f ↦ evalAt_bind g x f)]
  have h : (fun x ↦ evalAt g (fwdF x)) = fun x ↦ pure (g x) := funext (evalAt_fwdF g)
  rw [h]
  exact (LeanPcs.Natural.buildTreeM_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind
    (fun x ↦ (pure (g x) : Id _)) height word).symm

/-- **The tree at two functions agreeing on its calls** is the same tree, with the same calls. -/
theorem buildTreeM_congr {g g' : KeccakState → KeccakState} {height : ℕ} {word : LeanVM.Protocol.Compile.Word}
    (h : ∀ x ∈ ((LeanPcs.Prover.buildTreeM (M := StateM (List KeccakState)) (logPerm g) height word).run []).2,
      g' x = g x) :
    Id.run (LeanPcs.Prover.buildTreeM (M := Id) (fun x ↦ pure (g' x)) height word) =
        Id.run (LeanPcs.Prover.buildTreeM (M := Id) (fun x ↦ pure (g x)) height word) ∧
      ((LeanPcs.Prover.buildTreeM (M := StateM (List KeccakState)) (logPerm g') height word).run []).2 =
        ((LeanPcs.Prover.buildTreeM (M := StateM (List KeccakState)) (logPerm g) height word).run []).2 := by
  rw [buildTreeM_log g height word []] at h
  have hc := evalAt_congr (g := g) (g' := g') (LeanPcs.Prover.buildTreeM fwdF height word) []
    fun x hx ↦ h x (List.mem_reverse.mpr hx)
  rw [evalAt_buildTreeM, evalAt_buildTreeM] at hc
  refine ⟨congrArg Prod.fst hc.1, ?_⟩
  rw [buildTreeM_log g height word [], buildTreeM_log g' height word [], hc.2]

/-- **The tree's calls at two functions agreeing on them** are the same. -/
theorem treeCalls_congr {g g' : KeccakState → KeccakState} {shape : LeanPcs.Shape} {w : Vector K (2 ^ shape.n)}
    (h : ∀ x ∈ treeCalls g shape w, g' x = g x) : treeCalls g' shape w = treeCalls g shape w := by
  unfold treeCalls at h ⊢
  split
  · rename_i first rest hl
    rw [hl] at h
    exact (buildTreeM_congr h).2
  · rfl

/-- **A commitment's root at two functions agreeing on its tree's calls** is the same. -/
theorem root_congr {g g' : KeccakState → KeccakState} {shape : LeanPcs.Shape} {w : Vector K (2 ^ shape.n)}
    (h : ∀ x ∈ treeCalls g shape w, g' x = g x) {c : LeanPcs.Prover.Committed shape}
    (hc : Id.run (LeanPcs.Prover.commit (M := Id) g shape w) = some c) :
    ∃ c', Id.run (LeanPcs.Prover.commit (M := Id) g' shape w) = some c' ∧ c'.commitment.root = c.commitment.root := by
  unfold treeCalls at h
  unfold LeanPcs.Prover.commit at hc ⊢
  split at hc
  · rename_i first rest hl
    simp only [hl] at h ⊢
    have ht := (buildTreeM_congr h).1
    simp only [Id.run_bind] at hc ⊢
    refine ⟨_, rfl, ?_⟩
    rw [← Option.some_injective _ hc]
    show (Id.run (LeanPcs.Prover.buildTreeM (M := Id) (fun x ↦ pure (g' x)) _ _)).root =
      (Id.run (LeanPcs.Prover.buildTreeM (M := Id) (fun x ↦ pure (g x)) _ _)).root
    rw [ht]
  · cases hc

/-! ## The tree before the bus draw -/

/-- A forward lookup in two lists: the first's answer, else the second's. -/
theorem forwardLookup_append : ∀ (L M : PermutationEdges KeccakState) (x : KeccakState),
    forwardLookup (L ++ M) x = (forwardLookup L x).orElse fun _ ↦ forwardLookup M x
  | [], _, _ => rfl
  | (a, b) :: L, M, x => by
    simp only [List.cons_append, forwardLookup]
    split_ifs
    · rfl
    · exact forwardLookup_append L M x

/-- **The tree's calls answered before the bus edge**: a recorded tree with the bus message's root has every call
first answered in the edges older than the bus edge, unless an edge confuses a digest or a capacity. -/
def TreeFirst : Prop :=
  ∀ (A E' : PermutationEdges KeccakState) (x y : KeccakState) (T : Trace) (msg : Bytes),
    msg.length = 120 → x = blockOf msg → TreeIn (A ++ (x, y) :: E') T (busRoot msg) →
      SomeBad BindColl (A ++ (x, y) :: E') ∨
        ∀ c ∈ treeCalls (gOf (A ++ (x, y) :: E')) (c1Shape T.shape) (c1Words T (qflockOf T)),
          forwardLookup (A ++ [(x, y)]) c = none

/-- **A tree first answered before the bus edge is recorded in the older edges**, with its root. -/
theorem treeIn_older {A E' : PermutationEdges KeccakState} {e : KeccakState × KeccakState} {T : Trace}
    {root : Bytes} (hin : TreeIn (A ++ e :: E') T root)
    (hfirst : ∀ c ∈ treeCalls (gOf (A ++ e :: E')) (c1Shape T.shape) (c1Words T (qflockOf T)),
      forwardLookup (A ++ [e]) c = none) :
    TreeIn E' T root := by
  obtain ⟨hcalls, c, hc, hroot⟩ := hin
  have hsplit : A ++ e :: E' = (A ++ [e]) ++ E' := by simp
  have hlook : ∀ c' ∈ treeCalls (gOf (A ++ e :: E')) (c1Shape T.shape) (c1Words T (qflockOf T)),
      forwardLookup (A ++ e :: E') c' = forwardLookup E' c' := fun c' hc' ↦ by
    rw [hsplit, forwardLookup_append, hfirst c' hc']
    rfl
  have hagree : ∀ c' ∈ treeCalls (gOf (A ++ e :: E')) (c1Shape T.shape) (c1Words T (qflockOf T)),
      gOf E' c' = gOf (A ++ e :: E') c' := fun c' hc' ↦ by
    unfold gOf
    rw [hlook c' hc']
  refine ⟨fun c' hc' ↦ ?_, ?_⟩
  · rw [treeCalls_congr hagree] at hc'
    obtain ⟨y', hy'⟩ := hcalls c' hc'
    exact ⟨y', (hlook c' hc') ▸ hy'⟩
  · obtain ⟨c', hc', hr'⟩ := root_congr hagree hc
    exact ⟨c', hc', hr' ▸ hroot⟩

/-- **The tree before the bus draw**, from its calls first answered before it. -/
theorem treeOrdered_of_first (h : TreeFirst) : TreeOrdered := by
  intro A E' x y T msg hml hx hin
  rcases h A E' x y T msg hml hx hin with hbad | hfirst
  · exact Or.inl hbad
  · exact Or.inr (treeIn_older hin hfirst)

/-! ## π1-rec4's completeness from the binding -/

/-- **π1-rec4's completeness** from the deterministic core at the degenerate challenges (`CoreAccepts`), the tree's
calls first answered before the bus draw (`TreeFirst`) and one trace a bus message (`TreeUnique`). -/
theorem completeness_of_tree (hcore : CoreAccepts (Degenerate Core.BadT)) (hf : TreeFirst) (hu : TreeUnique) :
    Security.Pi1.Completeness :=
  completeness_of_bus (Col := fun _ ↦ BindColl) hcore le_rfl (fun _ ↦ sparseLen_bindColl)
    (busBound_of honestRecorded (treeOrdered_of_first hf) hu)

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.evalAt_congr' does not depend on any axioms -/
#guard_msgs in #print axioms Pi1.Complete.Bad.evalAt_congr

/-- info: 'Pi1.Complete.Bad.treeIn_older' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.treeIn_older

/-- info: 'Pi1.Complete.Bad.treeOrdered_of_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.treeOrdered_of_first

/-- info: 'Pi1.Complete.Bad.completeness_of_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.completeness_of_tree
