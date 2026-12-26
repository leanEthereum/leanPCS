-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import PcsUse.FrameRpm
public import Spec.Membership.Relation

/-!
# The membership statement binds `x`, in the random-permutation model

The statement's message `msg = h40("membership-msg", y ‖ root)`, `y = h40("membership-y", x)`, the root the tree of
`h40("membership-leaf", x)` and `h40("membership-node", left ‖ right)`, computed over the model's `π`
(`msgWith`, every `h40` a SHAKE256-320 run of the transcript, `always_recorded_msgWith`) is a function of the
transcript's runs (`MsgRun`). Two witnesses of one message by runs of one transcript have the same `x` and the same
root (`msgRun_inj`), unless the transcript has a capacity collision (`PcsUse.CapBad`) or a SHAKE256-320 collision
among its evaluations (`FreshBad shakeBad`): in a game of at most `Q` calls, probability at most
`Q · 2Q / 2^512 + Q · Q / 2^320 + 2 Q² / 2^508`, about `Q² / 2^320` (`msgCollision_le`). The tags keep the four uses
of `h40` apart only through the tag's bytes, which the run's input carries: the binding needs no more.
-/

@[expose] public section

open Security

namespace Membership.Tree

open PcsUse LeanPcs LeanPcs.Protocol Spec.Membership
open Security.Frame (recorded)

/-! ## The statement over the model's `π` -/

/-- The path from `node` at level `i` up the siblings `ss`, over the model's `π` (`Witness.root`'s fold). -/
def pathWith (dirs : Nat) : Nat → List Spec.Bytes → Spec.Bytes → Rpm.Comp Spec.Bytes
  | _, [], node => pure node
  | i, s :: ss, node => do
    let up ← Spec.Frame.h40With Rpm.queryPermutation nodeTag (if dirs.testBit i then s ++ node else node ++ s)
    pathWith dirs (i + 1) ss up

/-- **The witness's message over the model's `π`** (`Witness.statementFor`'s `msg`): `y`, the leaf, the path, the
message. -/
def msgWith (w : Witness) : Rpm.Comp Spec.Bytes := do
  let y ← Spec.Frame.h40With Rpm.queryPermutation yTag w.x
  let leaf ← Spec.Frame.h40With Rpm.queryPermutation leafTag w.x
  let root ← pathWith w.directions 0 w.siblings leaf
  Spec.Frame.h40With Rpm.queryPermutation msgTag (y ++ root)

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
      Always (recorded (pathWith dirs i ss node)) fun p ↦ PathRun (commitQueries p.2) dirs i ss node p.1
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
    Always (recorded (msgWith w)) fun p ↦ ∃ root, MsgRun (commitQueries p.2) w root p.1 := by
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

section Binding

variable {T : PermutationTranscript} (hcap : ¬ CapBad T) (hk : ¬ FreshBad shakeBad T)
include hcap hk

/-- **Two witnesses of one message by runs of one transcript have one `x` and one root.** -/
theorem msgRun_inj {w w' : Witness} {root root' msg : Spec.Bytes} (h : MsgRun T w root msg)
    (h' : MsgRun T w' root' msg) : w.x = w'.x ∧ root = root' := by
  obtain ⟨y, leaf, hy, -, -, hm⟩ := h
  obtain ⟨y', leaf', hy', -, -, hm'⟩ := h'
  have e := List.append_inj (h40Run_inj hcap hk hm hm') ((length_h40Run hy).trans (length_h40Run hy').symm)
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨h40Run_inj hcap hk hy hy', rfl⟩

end Binding

/-- **Two witnesses of different `x` with one message by runs of the transcript.** -/
def CollidingMsgs (T : PermutationTranscript) : Prop :=
  ∃ w w' root root' msg, w.x ≠ w'.x ∧ MsgRun T w root msg ∧ MsgRun T w' root' msg

/-- A collision of messages is a capacity collision or a SHAKE256-320 collision. -/
theorem collidingMsgs_imp {T : PermutationTranscript} (h : CollidingMsgs T) :
    CapBad T ∨ FreshBad shakeBad T := by
  by_contra hno
  push Not at hno
  obtain ⟨w, w', root, root', msg, hne, h, h'⟩ := h
  exact hne (msgRun_inj hno.1 hno.2 h h').1

/-- **The membership statement binds `x` in the random-permutation model**: in a recorded game of at most `Q` calls
of `π`, `π⁻¹`, two witnesses of different `x` whose messages, computed in the game over the model's `π`
(`always_recorded_msgWith`), are one have probability at most `Q · 2Q / 2^512 + Q · Q / 2^320 + 2 Q² / 2^508`: a
SHAKE256-320 collision, about `Q² / 2^320` (the frame's `statementCollision_le`'s bound). -/
theorem msgCollision_le {α : Type} (G : Rpm.Comp α) {Q : ℕ}
    (hG : G.QueryCostAtMost Rpm.permutationCallCost Q) :
    Rpm.Pr (Rpm.run (recorded G)) (fun p ↦ CollidingMsgs (commitQueries p.2)) ≤
      ((Q : ℚ) * ((2 * Q : ℕ) : ℚ) / 2 ^ 512 + (Q : ℚ) ^ 2 / 2 ^ 508) +
        ((Q : ℚ) * (Q : ℕ) / 2 ^ 320 + (Q : ℚ) ^ 2 / 2 ^ 508) :=
  (Pr_run_mono _ fun _ h ↦ collidingMsgs_imp h).trans
    ((Pr_run_or_le _ _ _).trans (add_le_add (capBad_le G hG) (shakeCollision_le G hG)))

end Membership.Tree

end
