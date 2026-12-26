-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import PcsUse.FrameRpm
public import Spec.Membership.Relation

/-!
# The membership statement's hashes bind, in the random-permutation model

The statement's message `msg = h40("membership-msg", y ‖ root)`, `y = h40("membership-y", x)`, the root of the tree
of `h40("membership-leaf", x)` and `h40("membership-node", left ‖ right)`, computed over the model's `π` (`msgWith`)
is a function of SHAKE256-320 runs of the transcript (`MsgRun`, `always_recorded_msgWith`, `always_recorded_pathWith`).
In a recorded game of at most `Q` calls, each with probability at most `collisionBound Q = Q · 2Q / 2^512 +
Q · Q / 2^320 + 2 Q² / 2^508`, about `Q² / 2^320` (a capacity collision, `PcsUse.CapBad`, or a SHAKE256-320
collision, `FreshBad shakeBad`):

* **the message binds `(y, root)`** (`msgCollision_le`): two different pairs of a 40-byte `y` and a root of one
  message;
* **the tree binds the leaf at a given position** (`treeCollision_le`): two paths of one depth and one direction bits,
  of 40-byte siblings, from different 40-byte leaves to one root (`pathRun_inj`);
* **`y` binds `x`** (`h40Collision_le membership-y`; the leaf likewise): two inputs of one `h40` output.

Composed (`consumer_binds`): off those two events, a witness's message equal to the one a consumer computes from its
`y` and its root, where the consumer's root is the tree's along the witness's directions from a 40-byte leaf `L`,
gives the consumer's root and `y`, and `L` the witness's leaf. `pathWith` and `msgWith` are generic in the
permutation, and at Keccak-f[1600] they are the relation's (`pathWith_keccakPerm`, `msgWith_keccakPerm`).

These theorems are over `π` and are not part of `EipFormal.theorems_hold`; the relation's `h40` at the fixed
Keccak-f[1600] is SHAKE256-320's collision resistance, which no theorem bounds.
-/

@[expose] public section

open Security

namespace Membership.Tree

open PcsUse LeanPcs LeanPcs.Protocol Spec.Membership
open Security.Frame (recorded)

/-! ## The statement over a permutation -/

section With

variable {m : Type → Type} [Monad m] (π : Spec.Keccak.KeccakState → m Spec.Keccak.KeccakState)

/-- The path from `node` at level `i` up the siblings `ss`, over `π` (`Witness.root`'s fold). -/
def pathWith (dirs : Nat) : Nat → List Spec.Bytes → Spec.Bytes → m Spec.Bytes
  | _, [], node => pure node
  | i, s :: ss, node => do
    let up ← Spec.Frame.h40With π nodeTag (if dirs.testBit i then s ++ node else node ++ s)
    pathWith dirs (i + 1) ss up

/-- **The witness's message over `π`** (`Witness.statementFor`'s `msg`): `y`, the leaf, the path, the message. -/
def msgWith (w : Witness) : m Spec.Bytes := do
  let y ← Spec.Frame.h40With π yTag w.x
  let leaf ← Spec.Frame.h40With π leafTag w.x
  let root ← pathWith π w.directions 0 w.siblings leaf
  Spec.Frame.h40With π msgTag (y ++ root)

end With

/-- At Keccak-f[1600] the path is `Witness.root`'s fold, from level `i`. -/
theorem pathWith_keccakPerm (dirs : Nat) :
    ∀ (i : Nat) (ss : List Spec.Bytes) (node : Spec.Bytes),
      Id.run (pathWith Spec.keccakPerm dirs i ss node) = (ss.zipIdx i).foldl
        (fun node (sibling, j) ↦ if dirs.testBit j then pair sibling node else pair node sibling) node
  | _, [], _ => rfl
  | i, s :: ss, node => by
    simp only [pathWith, List.zipIdx_cons, List.foldl_cons]
    rw [← pathWith_keccakPerm dirs (i + 1) ss]
    by_cases h : dirs.testBit i <;> simp only [h] <;> rfl

/-- **At Keccak-f[1600] the root is the relation's**: `Witness.root`. -/
theorem root_keccakPerm (w : Witness) :
    Id.run (pathWith Spec.keccakPerm w.directions 0 w.siblings (leafOf w.x)) = w.root :=
  pathWith_keccakPerm w.directions 0 w.siblings (leafOf w.x)

/-- **At Keccak-f[1600] the message is the relation's**: `Witness.statementFor`'s. -/
theorem msgWith_keccakPerm (w : Witness) (piop : Spec.Bytes) :
    Id.run (msgWith Spec.keccakPerm w) = (w.statementFor piop).msg := by
  show _ = msgOf (yOf w.x) w.root
  rw [← root_keccakPerm]
  rfl

/-! ## By runs of a transcript -/

/-- The path by runs of the transcript `T`. -/
def PathRun (T : PermutationTranscript) (dirs : Nat) : Nat → List Spec.Bytes → Spec.Bytes → Spec.Bytes → Prop
  | _, [], node, root => root = node
  | i, s :: ss, node, root => ∃ up, H40Run T nodeTag (if dirs.testBit i then s ++ node else node ++ s) up ∧
      PathRun T dirs (i + 1) ss up root

/-- **The witness's message by runs of the transcript**: `y`, the leaf, the path to `root`, the message of
`y ‖ root`. -/
def MsgRun (T : PermutationTranscript) (w : Witness) (root msg : Spec.Bytes) : Prop :=
  ∃ y leaf, H40Run T yTag w.x y ∧ H40Run T leafTag w.x leaf ∧ PathRun T w.directions 0 w.siblings leaf root ∧
    H40Run T msgTag (y ++ root) msg

theorem PathRun.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {dirs : Nat} :
    ∀ {i : Nat} {ss : List Spec.Bytes} {node root : Spec.Bytes}, PathRun T dirs i ss node root →
      PathRun T' dirs i ss node root
  | _, [], _, _, hr => hr
  | _, _ :: _, _, _, ⟨up, hu, hr⟩ => ⟨up, hu.mono h, PathRun.mono h hr⟩

theorem PathRun.length {T : PermutationTranscript} {dirs : Nat} :
    ∀ {i : Nat} {ss : List Spec.Bytes} {node root : Spec.Bytes}, node.length = 40 → PathRun T dirs i ss node root →
      root.length = 40
  | _, [], _, _, hn, hr => by rw [hr]; exact hn
  | _, _ :: _, _, _, _, ⟨_, hu, hr⟩ => PathRun.length (length_h40Run hu) hr

/-! ## Computed in a game -/

/-- **The path computed in a game is the path by runs of its transcript.** -/
theorem always_recorded_pathWith (dirs : Nat) :
    ∀ (i : Nat) (ss : List Spec.Bytes) (node : Spec.Bytes),
      Always (recorded (pathWith Rpm.queryPermutation dirs i ss node)) fun p ↦
        PathRun (commitQueries p.2) dirs i ss node p.1
  | i, [], node => by
    show Always (recorded (pure node : Rpm.Comp Spec.Bytes)) _
    rw [recorded_pure]
    rfl
  | i, s :: ss, node => by
    unfold pathWith
    refine always_recorded_bind (always_recorded_h40With _ _) fun p hp ↦ ?_
    refine (always_recorded_pathWith dirs (i + 1) ss p.1).mono fun p' hp' ↦ ⟨p.1, hp.mono fun e he ↦ ?_,
      hp'.mono fun e he ↦ ?_⟩
    · exact mem_commitQueries_append_left he
    · exact mem_commitQueries_append_right he

/-- **The message computed in a game over the model's `π` is the message by runs of its transcript.** -/
theorem always_recorded_msgWith (w : Witness) :
    Always (recorded (msgWith Rpm.queryPermutation w)) fun p ↦ ∃ root, MsgRun (commitQueries p.2) w root p.1 := by
  unfold msgWith
  refine always_recorded_bind (always_recorded_h40With _ _) fun py hy ↦ ?_
  refine always_recorded_bind (always_recorded_h40With _ _) fun pl hl ↦ ?_
  refine always_recorded_bind (always_recorded_pathWith _ _ _ _) fun pr hr ↦ ?_
  refine (always_recorded_h40With _ _).mono fun pm hm ↦ ⟨pr.1, py.1, pl.1, hy.mono fun e he ↦ ?_,
    hl.mono fun e he ↦ ?_, hr.mono fun e he ↦ ?_, hm.mono fun e he ↦ ?_⟩
  · exact mem_commitQueries_append_left he
  · exact mem_commitQueries_append_right (mem_commitQueries_append_left he)
  · exact mem_commitQueries_append_right (mem_commitQueries_append_right (mem_commitQueries_append_left he))
  · exact mem_commitQueries_append_right (mem_commitQueries_append_right (mem_commitQueries_append_right he))

/-! ## Binding -/

/-- The bound of a capacity or SHAKE256-320 collision in a recorded game of at most `Q` calls (`capBad_le`,
`shakeCollision_le`; the frame's `statementCollision_le`'s). -/
def collisionBound (Q : ℕ) : ℚ :=
  ((Q : ℚ) * ((2 * Q : ℕ) : ℚ) / 2 ^ 512 + (Q : ℚ) ^ 2 / 2 ^ 508) +
    ((Q : ℚ) * (Q : ℕ) / 2 ^ 320 + (Q : ℚ) ^ 2 / 2 ^ 508)

/-- An event implying a capacity or SHAKE256-320 collision of the transcript has probability at most
`collisionBound Q` in a recorded game of at most `Q` calls. -/
theorem collision_le {α : Type} (G : Rpm.Comp α) {Q : ℕ} (hG : G.QueryCostAtMost Rpm.permutationCallCost Q)
    (E : PermutationTranscript → Prop) (hE : ∀ T, E T → CapBad T ∨ FreshBad shakeBad T) :
    Rpm.Pr (Rpm.run (recorded G)) (fun p ↦ E (commitQueries p.2)) ≤ collisionBound Q :=
  (Pr_run_mono _ fun _ h ↦ hE _ h).trans
    ((Pr_run_or_le _ _ _).trans (add_le_add (capBad_le G hG) (shakeCollision_le G hG)))

/-- **Two inputs of one `h40` output under one tag**, by runs of the transcript. -/
def H40Collision (tag : Spec.Bytes) (T : PermutationTranscript) : Prop :=
  ∃ x x' h, x ≠ x' ∧ H40Run T tag x h ∧ H40Run T tag x' h

/-- **The message binds `(y, root)`**: two pairs of a 40-byte `y` and a root, different, of one message. -/
def MsgCollision (T : PermutationTranscript) : Prop :=
  ∃ y y' r r' msg, y.length = 40 ∧ y'.length = 40 ∧ (y, r) ≠ (y', r') ∧ H40Run T msgTag (y ++ r) msg ∧
    H40Run T msgTag (y' ++ r') msg

/-- **The tree binds the leaf at a given position**: two paths of one length and one direction bits, of 40-byte
siblings, from different 40-byte leaves to one root. -/
def TreeCollision (T : PermutationTranscript) : Prop :=
  ∃ dirs i ss ss' leaf leaf' root, ss.length = ss'.length ∧ (∀ s ∈ ss, s.length = 40) ∧
    (∀ s ∈ ss', s.length = 40) ∧ leaf.length = 40 ∧ leaf'.length = 40 ∧ leaf ≠ leaf' ∧
    PathRun T dirs i ss leaf root ∧ PathRun T dirs i ss' leaf' root

section Binding

variable {T : PermutationTranscript} (hcap : ¬ CapBad T) (hk : ¬ FreshBad shakeBad T)
include hcap hk

/-- **Two paths of one length and one direction bits to one root start at one node**, for 40-byte nodes and
siblings. -/
theorem pathRun_inj {dirs : Nat} :
    ∀ {i : Nat} {ss ss' : List Spec.Bytes} {node node' root : Spec.Bytes}, ss.length = ss'.length →
      (∀ s ∈ ss, s.length = 40) → (∀ s ∈ ss', s.length = 40) → node.length = 40 → node'.length = 40 →
      PathRun T dirs i ss node root → PathRun T dirs i ss' node' root → node = node'
  | _, [], [], _, _, _, _, _, _, _, _, h, h' => h.symm.trans h'
  | i, s :: ss, s' :: ss', node, node', root, hl, hs, hs', hn, hn', ⟨up, hu, hr⟩, ⟨up', hu', hr'⟩ => by
    have e := pathRun_inj (by simpa using hl) (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hs' x (List.mem_cons_of_mem _ hx)) (length_h40Run hu) (length_h40Run hu') hr hr'
    subst e
    have hin := h40Run_inj hcap hk hu hu'
    have h1 := hs s List.mem_cons_self
    have h2 := hs' s' List.mem_cons_self
    split at hin
    · exact (List.append_inj hin (h1.trans h2.symm)).2
    · exact (List.append_inj hin (hn.trans hn'.symm)).1

/-- **What a consumer's message binds**: off a capacity and a SHAKE256-320 collision, the witness's message (by
runs) equal to the one a consumer computes of its 40-byte `y` and its root `rootC`, `rootC` the tree's along the
witness's directions from a 40-byte leaf `L` with siblings `ss` of 40 bytes (as many as the witness's), gives the
witness's root `rootC`, its `y` the consumer's and its leaf `L`. -/
theorem consumer_binds {w : Witness} {root msg y rootC L : Spec.Bytes} {ss : List Spec.Bytes}
    (hw : MsgRun T w root msg) (hc : H40Run T msgTag (y ++ rootC) msg) (hy : y.length = 40)
    (hp : PathRun T w.directions 0 ss L rootC) (hl : w.siblings.length = ss.length)
    (hws : ∀ s ∈ w.siblings, s.length = 40) (hs : ∀ s ∈ ss, s.length = 40) (hL : L.length = 40) :
    root = rootC ∧ ∃ yw leaf, H40Run T yTag w.x yw ∧ yw = y ∧ H40Run T leafTag w.x leaf ∧ leaf = L := by
  obtain ⟨yw, leaf, hyw, hleaf, hpath, hm⟩ := hw
  obtain ⟨rfl, rfl⟩ := List.append_inj (h40Run_inj hcap hk hm hc) ((length_h40Run hyw).trans hy.symm)
  exact ⟨rfl, yw, leaf, hyw, rfl, hleaf,
    pathRun_inj hcap hk hl hws hs (length_h40Run hleaf) hL hpath hp⟩

end Binding

/-- A collision of `h40` outputs under one tag is a capacity collision or a SHAKE256-320 collision. -/
theorem h40Collision_imp {tag : Spec.Bytes} {T : PermutationTranscript} (h : H40Collision tag T) :
    CapBad T ∨ FreshBad shakeBad T := by
  by_contra hno
  push Not at hno
  obtain ⟨x, x', h, hne, hx, hx'⟩ := h
  exact hne (h40Run_inj hno.1 hno.2 hx hx')

/-- A collision of messages is a capacity collision or a SHAKE256-320 collision. -/
theorem msgCollision_imp {T : PermutationTranscript} (h : MsgCollision T) : CapBad T ∨ FreshBad shakeBad T := by
  by_contra hno
  push Not at hno
  obtain ⟨y, y', r, r', msg, hy, hy', hne, hm, hm'⟩ := h
  obtain ⟨rfl, rfl⟩ := List.append_inj (h40Run_inj hno.1 hno.2 hm hm') (hy.trans hy'.symm)
  exact hne rfl

/-- A collision of the tree is a capacity collision or a SHAKE256-320 collision. -/
theorem treeCollision_imp {T : PermutationTranscript} (h : TreeCollision T) : CapBad T ∨ FreshBad shakeBad T := by
  by_contra hno
  push Not at hno
  obtain ⟨dirs, i, ss, ss', leaf, leaf', root, hl, hs, hs', hn, hn', hne, hr, hr'⟩ := h
  exact hne (pathRun_inj hno.1 hno.2 hl hs hs' hn hn' hr hr')

variable {α : Type} (G : Rpm.Comp α) {Q : ℕ} (hG : G.QueryCostAtMost Rpm.permutationCallCost Q)
include hG

/-- **The message binds `(y, root)` over `π`**: in a recorded game of at most `Q` calls of `π`, `π⁻¹`, two different
pairs of a 40-byte `y` and a root of one message `h40("membership-msg", y ‖ root)`, by runs of its transcript (as
`always_recorded_msgWith` computes them), have probability at most `collisionBound Q`, about `Q² / 2^320`. -/
theorem msgCollision_le :
    Rpm.Pr (Rpm.run (recorded G)) (fun p ↦ MsgCollision (commitQueries p.2)) ≤ collisionBound Q :=
  collision_le G hG _ fun _ ↦ msgCollision_imp

/-- **The tree binds the leaf at a given position over `π`**: two paths of one depth and one direction bits, of
40-byte siblings, from different 40-byte leaves to one root, by runs of a recorded game's transcript (as
`always_recorded_pathWith` computes them), have probability at most `collisionBound Q`. -/
theorem treeCollision_le :
    Rpm.Pr (Rpm.run (recorded G)) (fun p ↦ TreeCollision (commitQueries p.2)) ≤ collisionBound Q :=
  collision_le G hG _ fun _ ↦ treeCollision_imp

/-- **`y` binds `x` over `π`**: two different inputs of one `h40("membership-y", ·)` output, and likewise for the
leaf's tag, by runs of a recorded game's transcript, have probability at most `collisionBound Q`. -/
theorem h40Collision_le (tag : Spec.Bytes) :
    Rpm.Pr (Rpm.run (recorded G)) (fun p ↦ H40Collision tag (commitQueries p.2)) ≤ collisionBound Q :=
  collision_le G hG _ fun _ ↦ h40Collision_imp

end Membership.Tree

end
