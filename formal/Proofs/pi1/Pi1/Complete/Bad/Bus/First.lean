-- New here: the tree's calls first answered before the bus draw (WP-π1c fork TF).
module

public import Pi1.Complete.Bad.Bus.First.Old

/-!
# The tree's calls before the bus draw

**`treeFirst : TreeFirst`**: for edges `A ++ (x, y) :: E'`, `(x, y)` the bus draw's edge on the block of a `120`-byte
message, every call of a recorded `C1` tree whose root is the message's bytes `56 … 96` is first answered by an edge
older than the bus edge (`Old`), unless some edge is a binding collision (`BindColl`).

From the root down (**`levels_old`**): the root's digest is held by the bus edge (its input's window at `56`); a node
whose digest an edge of `(x, y) :: E'` holds has its one call (`pairCall`) old (`old_of_shake`; a node's call is never
the bus draw's block, `pairCall_ne_blockOf`), and that call's older edge holds its two children (its input's windows
at `0` and `40`, `windowAt_pair`); the tree has at least one level above its leaves (the rate exponent `1`), so every
leaf is held by an older edge, and every call of its hash is old (`old_of_shake`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Bad

open Common LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs LeanPcs.Complete Pi1.Sound.Rate

/-- **A digest held by the bus edge or an older one.** -/
def HeldE (E' : PermutationEdges KeccakState) (x y : KeccakState) (v : Digest320) : Prop :=
  ∃ d ∈ (x, y) :: E', digestBytes v ∈ digestsOf d

/-- **A digest held by an edge older than the bus edge.** -/
def HeldO (E' : PermutationEdges KeccakState) (v : Digest320) : Prop := ∃ d ∈ E', digestBytes v ∈ digestsOf d

theorem pairMsg_take (L : Array Digest320) (j : ℕ) : (pairMsg L j).take 40 = digestBytes (L.getD (2 * j) default) := by
  simp [pairMsg, length_digestBytes]

theorem pairMsg_drop (L : Array Digest320) (j : ℕ) :
    ((pairMsg L j).drop 40).take 40 = digestBytes (L.getD (2 * j + 1) default) := by
  simp [pairMsg, length_digestBytes]

/-- **The levels of a tree, from the top down**: if the top of a level is held by the bus edge or an older one, every
call of the levels above it is old and every node of the level is held so (by an older edge, below the top), unless
some edge is a binding collision. -/
theorem levels_old {A E' : PermutationEdges KeccakState} {x y : KeccakState} {msg : Spec.Bytes}
    (hml : msg.length = 120) (hx : x = blockOf msg) :
    ∀ (k : ℕ) (L : Array Digest320),
      (∀ c ∈ levelLog (gOf (A ++ (x, y) :: E')) k L, Recorded (A ++ (x, y) :: E') c) →
      HeldE E' x y (topOf (gOf (A ++ (x, y) :: E')) k L) →
      SomeBad BindColl (A ++ (x, y) :: E') ∨
        ((∀ c ∈ levelLog (gOf (A ++ (x, y) :: E')) k L, Old A x y c) ∧
          ∀ i < 2 ^ k, HeldE E' x y (L.getD i default) ∧ (k ≠ 0 → HeldO E' (L.getD i default)))
  | 0, L, _, htop => Or.inr ⟨fun c hc ↦ by simp [levelLog] at hc, fun i hi ↦ by
      rw [show i = 0 by simpa using hi]
      exact ⟨htop, fun h ↦ absurd rfl h⟩⟩
  | k + 1, L, hrec, htop => by
    set F := A ++ (x, y) :: E' with hF
    set g := gOf F with hg
    by_cases hb : SomeBad BindColl F
    · exact Or.inl hb
    right
    have hrecP : ∀ c ∈ levelLog g k (parentsOf g k L), Recorded F c := fun c hc ↦
      hrec c (parents_sub_levelLog _ k L hc)
    obtain ⟨hP, hheld⟩ := (levels_old hml hx k (parentsOf g k L) hrecP htop).resolve_left hb
    -- each parent's one call is old, and its older edge holds the two children
    have hpair : ∀ j < 2 ^ k, ∃ c, shakeCalls g (pairMsg L j) = [c] ∧ Old A x y c ∧
        (c, g c) ∈ E' ∧ windowAt c 0 = digestBytes (L.getD (2 * j) default) ∧
          windowAt c 40 = digestBytes (L.getD (2 * j + 1) default) := by
      intro j hj
      obtain ⟨c, hcs, hrate, -⟩ := pairCall g (length_pairMsg L j)
      have hrecc : ∀ c' ∈ shakeCalls g (pairMsg L j), Recorded F c' := fun c' hc' ↦
        hrec c' (pair_sub_levelLog _ k L hj hc')
      obtain ⟨d, hd, hdig⟩ := (hheld j hj).1
      rw [parentsOf_getD _ k L hj] at hdig
      have hold := (old_of_shake (pairMsg L j) hrecc hd (Or.inr fun c' hc' ↦ by
        rw [hcs, List.mem_singleton] at hc'
        rw [hc', hx]
        exact pairCall_ne_blockOf (length_pairMsg L j) hml hrate) hdig).resolve_left hb
      have hoc : Old A x y c := hold c (by rw [hcs]; exact List.mem_singleton_self _)
      have hmem := mem_of_old (hrecc c (by rw [hcs]; exact List.mem_singleton_self _)) hoc
      obtain ⟨hw0, hw40⟩ := windowAt_pair (length_pairMsg L j) hrate
      exact ⟨c, hcs, hoc, hmem, hw0.trans (pairMsg_take L j), hw40.trans (pairMsg_drop L j)⟩
    refine ⟨fun c hc ↦ ?_, fun i hi ↦ ?_⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact hP c hc
      · obtain ⟨j, hj, hcj⟩ := List.mem_flatMap.mp hc
        have hj' : j < 2 ^ k := by simpa [Array.toList_range] using hj
        obtain ⟨c', hcs, hoc, -⟩ := hpair j hj'
        rw [List.mem_reverse, hcs, List.mem_singleton] at hcj
        rw [hcj]; exact hoc
    · have hj : i / 2 < 2 ^ k := by rw [pow_succ] at hi; omega
      obtain ⟨c, -, -, hmem, hw0, hw40⟩ := hpair (i / 2) hj
      have hO : HeldO E' (L.getD i default) := by
        refine ⟨(c, g c), hmem, ?_⟩
        rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
        · rw [show i = 2 * (i / 2) by omega, ← hw0]
          simp [digestsOf]
        · rw [show i = 2 * (i / 2) + 1 by omega, ← hw40]
          simp [digestsOf]
      obtain ⟨d, hd, hdd⟩ := hO
      exact ⟨⟨d, List.mem_cons_of_mem _ hd, hdd⟩, fun _ ↦ ⟨d, hd, hdd⟩⟩

/-- The head of a `zipWith` over a `zip` with a head. -/
theorem zipWith_zip_head {α β γ δ : Type} (f : α × β → γ → δ) (a : α) (as : List α) (Q : List β) (B : List γ)
    (d : δ) (ds : List δ) (h : List.zipWith f ((a :: as).zip Q) B = d :: ds) : ∃ q b, d = f (a, q) b := by
  cases Q with
  | nil => simp at h
  | cons q Q =>
    cases B with
    | nil => simp at h
    | cons b B =>
      simp only [List.zip_cons_cons, List.zipWith_cons_cons, List.cons.injEq] at h
      exact ⟨q, b, h.1.symm⟩

/-- The first level of a ladder is at the ladder's rate exponent. -/
theorem ladder_head {n r : ℕ} {first : LeanPcs.Level} {rest : List LeanPcs.Level}
    (h : ladder n r = some (first :: rest)) : first.whir.logInvRate = r := by
  unfold ladder at h
  split_ifs at h with h1
  simp only at h
  split_ifs at h with h2
  simp only [Option.some.injEq, ladderShape] at h
  obtain ⟨q, b, hfirst⟩ := zipWith_zip_head _ _ _ _ _ _ _ h
  rw [hfirst]

/-- The bus message's root is its block's window at `56`. -/
theorem windowAt_bus {msg : Spec.Bytes} (hml : msg.length = 120) : windowAt (blockOf msg) 56 = busRoot msg := by
  unfold windowAt busRoot
  rw [rateBytes_blockOf (by rw [hml]; decide)]
  have ht := take_padBlock (data := msg) (by rw [hml]; decide)
  rw [hml] at ht
  conv_rhs => rw [← ht]
  simp [List.drop_take, List.take_take]

/-- **The tree's calls are first answered before the bus draw**, unless some edge is a binding collision. -/
theorem treeFirst : TreeFirst := by
  intro A E' x y T msg hml hx hin
  set F := A ++ (x, y) :: E' with hF
  set g := gOf F with hg
  obtain ⟨hcalls, cm, hcm, hroot⟩ := hin
  by_cases hb : SomeBad BindColl F
  · exact Or.inl hb
  right
  unfold treeCalls at hcalls ⊢
  unfold LeanPcs.Prover.commit at hcm
  split at hcm
  · rename_i first rest hl
    simp only [hl] at hcalls ⊢
    set h := LeanVM.Protocol.Verifier.levelHeight (c1Shape T.shape).n first.whir with hh
    set word := LeanVM.Prover.stackWordFast (c1Shape T.shape).n (c1Shape T.shape).logInvRate
      (c1Words T (qflockOf T)).toArray with hword
    have hlog : ((LeanPcs.Prover.buildTreeM (M := StateM (List KeccakState)) (logPerm g) h word).run []).2 =
        treeLog g h word := by
      rw [buildTreeM_logForm g h word [], List.append_nil]
    rw [hlog] at hcalls ⊢
    -- the root
    have hrootEq : cm.commitment.root = topOf g h (leavesOf g h word) := by
      simp only [Id.run_bind] at hcm
      rw [← Option.some_injective _ hcm, ← root_buildTreeM]
      rfl
    have hh1 : 1 ≤ h := by
      have hr := ladder_head hl
      have : (c1Shape T.shape).logInvRate = 1 := rfl
      rw [hh, LeanVM.Protocol.Verifier.levelHeight, hr, this]
      omega
    have htop : HeldE E' x y (topOf g h (leavesOf g h word)) := by
      refine ⟨(x, y), List.mem_cons_self .., ?_⟩
      rw [← hrootEq, hroot, ← windowAt_bus hml, ← hx]
      simp [digestsOf]
    obtain ⟨hlv, hleaves⟩ := (levels_old hml hx h (leavesOf g h word)
      (fun c hc ↦ hcalls c (levels_sub_treeLog _ h word hc)) htop).resolve_left hb
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hlv c hc
    · obtain ⟨i, hi, hci⟩ := List.mem_flatMap.mp hc
      have hi' : i < 2 ^ h := by simpa [Array.toList_range] using hi
      rw [List.mem_reverse] at hci
      obtain ⟨d, hd, hdd⟩ := (hleaves i hi').2 (by omega)
      rw [leavesOf_getD _ h word hi'] at hdd
      exact ((old_of_shake (leafMsg word i) (fun c' hc' ↦ hcalls c' (leaf_sub_treeLog _ h word hi' hc'))
        (List.mem_cons_of_mem _ hd) (Or.inl hd) hdd).resolve_left hb) c hci
  · cases hcm

/-- **The tree before the bus draw** (`TreeOrdered`), with no hypothesis. -/
theorem treeOrdered : TreeOrdered := treeOrdered_of_first treeFirst

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.levels_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.levels_old

/-- info: 'Pi1.Complete.Bad.treeFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.treeFirst

/-- info: 'Pi1.Complete.Bad.treeOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.treeOrdered
