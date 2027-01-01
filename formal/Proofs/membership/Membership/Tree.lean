-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import PcsUse.FrameRpm
public import PcsUse.Rate
public import PcsUse.TranscriptChain
public import Spec.Membership.Relation

/-!
# The membership statement's hashes bind, in the random-permutation model

The statement's message `msg = h40("membership-msg", y ‖ root)`, `x`'s hash `xh = SHAKE256(tag32("membership-x") ‖ x)`
read to 80 bytes (one permutation; the leaf its first 40 bytes, `y` its last 40), the root of the tree of the leaf and
`h40("membership-node", left ‖ right)`, computed over the model's `π` (`msgWith`), is a function of sponge runs of the
transcript (`MsgRun`: `XhRun`, `PathRun`, `H40Run`; `always_recorded_msgWith`). In a recorded game of at most `Q` calls,
each with probability at most about `Q² / 2^320`, so at about 160 bits (`−log₂ sup_T min(1, ε)/T`):

* **the message binds `(y, root)`** (`msgCollision_le`, `PcsUse.collisionBound Q = Q · 2Q / 2^512 + Q · Q / 2^320 +
  2 Q² / 2^508`: a capacity collision, `PcsUse.CapBad`, or a SHAKE256-320 collision, `FreshBad shakeBad`);
* **the tree binds the leaf at a given position** (`treeCollision_le`, `collisionBound Q`): two paths of one depth and
  one direction bits, of 40-byte siblings, from different 40-byte leaves to one root (`pathRun_inj`);
* **the leaf binds `x`** (`leafCollision_le`, `collisionBound Q`): two inputs of one leaf, the digest part of the run's
  end, a SHAKE256-320 collision;
* **`y` binds `x`** (`yCollision_le`, `yCollisionBound Q = Q · 2Q / 2^512 + Q · Q 2^768 / 2^1088 + 2 Q² / 2^508`): two
  inputs of one `y`, bytes `40 … 79` of the run end's rate, lanes `5 … 9` of a permutation's answer: a capacity
  collision, or a message's first rate answer whose bytes `40 … 79` are an earlier answer's (`yBad`, through
  `PcsUse.Rate.freshRate_le`: at most `|H| · 2^768` of the `2^1088` rate blocks, `card_yBad_le`).

Composed (`consumer_binds`): off a capacity and a SHAKE256-320 collision, a witness's message equal to the one a
consumer computes from its `y` and its root, where the consumer's root is the tree's along the witness's directions
from a 40-byte leaf `L`, gives the consumer's root and `y`, and `L` the witness's leaf. `pathWith` and `msgWith` are
generic in the permutation, and at Keccak-f[1600] they are the relation's (`pathWith_keccakPerm`, `root_keccakPerm`,
`msgWith_keccakPerm`).

These theorems are over `π` and are not part of `EipFormal.theorems_hold`; the relation's hashes at the fixed
Keccak-f[1600] are SHAKE256's collision resistance, which no theorem bounds.
-/

@[expose] public section

open Security

namespace Membership.Tree

open PcsUse LeanPcs LeanPcs.Protocol Spec.Membership LeanVM.Protocol
open Security.Frame (recorded)

/-! ## The statement over a permutation -/

section With

variable {m : Type → Type} [Monad m] (π : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState)

/-- The path from `node` at level `i` up the siblings `ss`, over `π` (`Witness.root`'s fold). -/
def pathWith (dirs : Nat) : Nat → List Spec.Bytes → Spec.Bytes → m Spec.Bytes
  | _, [], node => pure node
  | i, s :: ss, node => do
    let up ← Spec.Frame.h40With π nodeTag (if dirs.testBit i then s ++ node else node ++ s)
    pathWith dirs (i + 1) ss up

/-- **The witness's message over `π`** (`Witness.statementFor`'s `msg`): `x`'s hash (the leaf, then `y`), the path,
the message. -/
def msgWith (w : Witness) : m Spec.Bytes := do
  let xh ← xhWith π w.x
  let root ← pathWith π w.directions 0 w.siblings (xh.take 40)
  Spec.Frame.h40With π msgTag (xh.drop 40 ++ root)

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

/-- **`x`'s hash by a run of the transcript**: the sponge run of `tag32("membership-x") ‖ x`'s padding with
SHAKE256's suffix byte `0x1F`, `xh` the first 80 bytes of its end's rate block. -/
def XhRun (T : LeanVM.PermutationTranscript) (x xh : Spec.Bytes) : Prop :=
  ∃ t, RunIn (FwdIn T) pcsKit.iv (pcsKit.pad.pad (Spec.Frame.tag32 xTag ++ x ++ [shakeTag])) t ∧
    xh = (Rate.rateOf t.1).take 80

theorem XhRun.mono {T T' : LeanVM.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {x xh : Spec.Bytes} (hr : XhRun T x xh) :
    XhRun T' x xh :=
  let ⟨t, ht, he⟩ := hr
  ⟨t, ht.mono fun _ hp ↦ FwdIn.mono h hp, he⟩

/-- The first 80 bytes of a rate block: its digest part, then the first 40 of the rest. -/
theorem take_rateOf (a : Rate.RateAns) : (Rate.rateOf a).take 80 = a.1.toList ++ a.2.toList.take 40 := by
  rw [Rate.rateOf, List.take_append]
  simp

/-- The leaf of a run: the digest part of its end. -/
theorem take_xh {t : SpSt} : ((Rate.rateOf t.1).take 80).take 40 = t.1.1.toList := by
  rw [take_rateOf]
  exact List.take_left' (by simp)

/-- **`y` of a rate block**: its bytes `40 … 79`, the first 40 bytes after the digest part. -/
def yPart (a : Rate.RateAns) : Spec.Bytes := a.2.toList.take 40

/-- The tag `y` of a run: `yPart` of its end. -/
theorem drop_xh {t : SpSt} : ((Rate.rateOf t.1).take 80).drop 40 = yPart t.1 := by
  rw [take_rateOf]
  exact List.drop_left' (by simp)

theorem length_xhRun {T : LeanVM.PermutationTranscript} {x xh : Spec.Bytes} (hr : XhRun T x xh) : xh.length = 80 := by
  obtain ⟨t, -, rfl⟩ := hr
  rw [take_rateOf]
  simp

/-- The path by runs of the transcript `T`. -/
def PathRun (T : LeanVM.PermutationTranscript) (dirs : Nat) : Nat → List Spec.Bytes → Spec.Bytes → Spec.Bytes → Prop
  | _, [], node, root => root = node
  | i, s :: ss, node, root => ∃ up, H40Run T nodeTag (if dirs.testBit i then s ++ node else node ++ s) up ∧
      PathRun T dirs (i + 1) ss up root

/-- **The witness's message by runs of the transcript**: `x`'s hash, the path from its leaf to `root`, the message of
its `y` and `root`. -/
def MsgRun (T : LeanVM.PermutationTranscript) (w : Witness) (root msg : Spec.Bytes) : Prop :=
  ∃ xh, XhRun T w.x xh ∧ PathRun T w.directions 0 w.siblings (xh.take 40) root ∧
    H40Run T msgTag (xh.drop 40 ++ root) msg

theorem PathRun.mono {T T' : LeanVM.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {dirs : Nat} :
    ∀ {i : Nat} {ss : List Spec.Bytes} {node root : Spec.Bytes}, PathRun T dirs i ss node root →
      PathRun T' dirs i ss node root
  | _, [], _, _, hr => hr
  | _, _ :: _, _, _, ⟨up, hu, hr⟩ => ⟨up, hu.mono h, PathRun.mono h hr⟩

theorem PathRun.length {T : LeanVM.PermutationTranscript} {dirs : Nat} :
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

/-- **`x`'s hash computed in a game over the model's `π` is a run of its transcript**: the run of its input with the
suffix byte `0x1F`, its result the first 80 bytes of the run end's rate. -/
theorem always_recorded_xhWith (x : Spec.Bytes) :
    Always (recorded (xhWith Rpm.queryPermutation x)) fun p ↦ XhRun (commitQueries p.2) x p.1 := by
  rw [xhWith, TranscriptChain.spongeStateWith_eq_kit _ (d := 0x1F) (by decide), recorded_map, recorded_map]
  exact always_map (always_map ((always_recorded_absorbAll _ _).mono fun p hp ↦
    ⟨p.1, hp, by simp only [Rate.rateBytes_state_symm, xhBytes]⟩))

/-- **The message computed in a game over the model's `π` is the message by runs of its transcript.** -/
theorem always_recorded_msgWith (w : Witness) :
    Always (recorded (msgWith Rpm.queryPermutation w)) fun p ↦ ∃ root, MsgRun (commitQueries p.2) w root p.1 := by
  unfold msgWith
  refine always_recorded_bind (always_recorded_xhWith _) fun px hx ↦ ?_
  refine always_recorded_bind (always_recorded_pathWith _ _ _ _) fun pr hr ↦ ?_
  refine (always_recorded_h40With _ _).mono fun pm hm ↦ ⟨pr.1, px.1, hx.mono fun e he ↦ ?_,
    hr.mono fun e he ↦ ?_, hm.mono fun e he ↦ ?_⟩
  · exact mem_commitQueries_append_left he
  · exact mem_commitQueries_append_right (mem_commitQueries_append_left he)
  · exact mem_commitQueries_append_right (mem_commitQueries_append_right he)

/-! ## Binding -/

/-- **Two inputs of one leaf**, by runs of the transcript. -/
def LeafCollision (T : LeanVM.PermutationTranscript) : Prop :=
  ∃ x x' xh xh', x ≠ x' ∧ XhRun T x xh ∧ XhRun T x' xh' ∧ xh.take 40 = xh'.take 40

/-- **Two inputs of one `y`**, by runs of the transcript. -/
def YCollision (T : LeanVM.PermutationTranscript) : Prop :=
  ∃ x x' xh xh', x ≠ x' ∧ XhRun T x xh ∧ XhRun T x' xh' ∧ xh.drop 40 = xh'.drop 40

/-- **The message binds `(y, root)`**: two pairs of a 40-byte `y` and a root, different, of one message. -/
def MsgCollision (T : LeanVM.PermutationTranscript) : Prop :=
  ∃ y y' r r' msg, y.length = 40 ∧ y'.length = 40 ∧ (y, r) ≠ (y', r') ∧ H40Run T msgTag (y ++ r) msg ∧
    H40Run T msgTag (y' ++ r') msg

/-- **The tree binds the leaf at a given position**: two paths of one length and one direction bits, of 40-byte
siblings, from different 40-byte leaves to one root. -/
def TreeCollision (T : LeanVM.PermutationTranscript) : Prop :=
  ∃ dirs i ss ss' leaf leaf' root, ss.length = ss'.length ∧ (∀ s ∈ ss, s.length = 40) ∧
    (∀ s ∈ ss', s.length = 40) ∧ leaf.length = 40 ∧ leaf'.length = 40 ∧ leaf ≠ leaf' ∧
    PathRun T dirs i ss leaf root ∧ PathRun T dirs i ss' leaf' root

section Binding

variable {T : LeanVM.PermutationTranscript} (hcap : ¬ CapBad T) (hk : ¬ FreshBad shakeBad T)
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
witness's root `rootC`, and `x`'s hash the leaf `L`, then the consumer's `y`. -/
theorem consumer_binds {w : Witness} {root msg y rootC L : Spec.Bytes} {ss : List Spec.Bytes}
    (hw : MsgRun T w root msg) (hc : H40Run T msgTag (y ++ rootC) msg) (hy : y.length = 40)
    (hp : PathRun T w.directions 0 ss L rootC) (hl : w.siblings.length = ss.length)
    (hws : ∀ s ∈ w.siblings, s.length = 40) (hs : ∀ s ∈ ss, s.length = 40) (hL : L.length = 40) :
    root = rootC ∧ ∃ xh, XhRun T w.x xh ∧ xh.take 40 = L ∧ xh.drop 40 = y := by
  obtain ⟨xh, hxh, hpath, hm⟩ := hw
  have h80 := length_xhRun hxh
  obtain ⟨hyy, rfl⟩ := List.append_inj (h40Run_inj hcap hk hm hc) (by rw [List.length_drop, h80, hy])
  exact ⟨rfl, xh, hxh, pathRun_inj hcap hk hl hws hs (by simp [h80]) hL hpath hp, hyy⟩

/-- **Two runs of `x`'s hash with one leaf are runs of one `x`.** -/
theorem xhRun_leaf_inj {x x' xh xh' : Spec.Bytes} (h : XhRun T x xh) (h' : XhRun T x' xh')
    (he : xh.take 40 = xh'.take 40) : x = x' := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨t', ht', rfl⟩ := h'
  rw [take_xh, take_xh] at he
  exact List.append_cancel_left (shake_eq_of_runs hcap hk ht ht' (by rw [Vector.toList_inj.mp he]))

end Binding

/-- A collision of leaves is a capacity collision or a SHAKE256-320 collision. -/
theorem leafCollision_imp {T : LeanVM.PermutationTranscript} (h : LeafCollision T) :
    CapBad T ∨ FreshBad shakeBad T := by
  by_contra hno
  push Not at hno
  obtain ⟨x, x', xh, xh', hne, hx, hx', he⟩ := h
  exact hne (xhRun_leaf_inj hno.1 hno.2 hx hx' he)

/-- A collision of messages is a capacity collision or a SHAKE256-320 collision. -/
theorem msgCollision_imp {T : LeanVM.PermutationTranscript} (h : MsgCollision T) : CapBad T ∨ FreshBad shakeBad T := by
  by_contra hno
  push Not at hno
  obtain ⟨y, y', r, r', msg, hy, hy', hne, hm, hm'⟩ := h
  obtain ⟨rfl, rfl⟩ := List.append_inj (h40Run_inj hno.1 hno.2 hm hm') (hy.trans hy'.symm)
  exact hne rfl

/-- A collision of the tree is a capacity collision or a SHAKE256-320 collision. -/
theorem treeCollision_imp {T : LeanVM.PermutationTranscript} (h : TreeCollision T) :
    CapBad T ∨ FreshBad shakeBad T := by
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

/-- **The leaf binds `x` over `π`**: two different inputs of one leaf, by runs of a recorded game's transcript (as
`always_recorded_xhWith` computes them), have probability at most `collisionBound Q`. -/
theorem leafCollision_le :
    Rpm.Pr (Rpm.run (recorded G)) (fun p ↦ LeafCollision (commitQueries p.2)) ≤ collisionBound Q :=
  collision_le G hG _ fun _ ↦ leafCollision_imp

omit hG

/-! ## `y`: a window of the rate -/

/- The enumerations of the rate blocks must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

/-- **A collision of `y`'s bad set**: a new rate answer whose `y` (`yPart`) is that of an earlier rate answer of
another message. -/
def yBad : Rate.RateBadSet := fun H m a ↦ ∃ p ∈ H, p.1 ≠ m ∧ yPart p.2 = yPart a

/-- A message has a rate answer exactly when it has a digest answer. -/
theorem rateAnswersOf_eq_none_iff (T : LeanVM.PermutationTranscript) (m : Spec.Bytes) :
    Rate.rateAnswersOf T m = none ↔ answersOf T m = none := by
  rw [Rate.answersOf_eq_map, Option.map_eq_none_iff]

/-- **A message's rate answer is born at one step**: no answer before it, its answer from it on. -/
theorem exists_rate_birth {T : LeanVM.PermutationTranscript} {m : Spec.Bytes} {a : Rate.RateAns}
    (h : Rate.rateAnswersOf T m = some a) :
    ∃ k < T.length, Rate.rateAnswersOf (T.take k) m = none ∧ Rate.rateAnswersOf (T.take (k + 1)) m = some a := by
  obtain ⟨k, hk, h0, h1⟩ := exists_birth_nil (T := T) (m := m) (by rw [Rate.answersOf_eq_map, h]; simp)
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp fun h' ↦ h1 ((rateAnswersOf_eq_none_iff _ _).mp h')
  refine ⟨k, hk, (rateAnswersOf_eq_none_iff _ _).mpr h0, ?_⟩
  rw [he, Option.some.inj ((Rate.rateAnswersOf_take_le he).symm.trans h)]

/-- **Without a new rate answer in `yBad`, two rate answers of a transcript with one `y` are of one message.** -/
theorem yPart_inj {T : LeanVM.PermutationTranscript} (hT : ¬ Rate.FreshRateBad yBad T) {m m' : Spec.Bytes}
    {a a' : Rate.RateAns} (hm : Rate.rateAnswersOf T m = some a) (hm' : Rate.rateAnswersOf T m' = some a')
    (he : yPart a = yPart a') : m = m' := by
  by_contra hne
  obtain ⟨k, hk, h0, h1⟩ := exists_rate_birth hm
  obtain ⟨k', hk', h0', h1'⟩ := exists_rate_birth hm'
  have key : ∀ {m m' : Spec.Bytes} {a a' : Rate.RateAns} {k k' : ℕ}, m ≠ m' → yPart a = yPart a' → k < k' →
      k' < T.length → Rate.rateAnswersOf (T.take (k + 1)) m = some a → Rate.rateAnswersOf (T.take k') m' = none →
      Rate.rateAnswersOf (T.take (k' + 1)) m' = some a' → False := by
    intro m m' a a' k k' hne he hlt hk'T h1 h0' h1'
    have hkeep : Rate.rateAnswersOf (T.take k') m = some a :=
      Rate.rateAnswersOf_take_le (T := T.take k') (k := k + 1) (by rwa [List.take_take, min_eq_left (by omega)])
    exact hT ⟨k', hk'T, m', a', h1', h0', (m, a), Rate.mem_of_simRates hkeep, hne, he⟩
  rcases lt_trichotomy k k' with hlt | rfl | hgt
  · exact key hne he hlt hk' h1 h0' h1'
  · exact hne (eq_of_born_same hk ((rateAnswersOf_eq_none_iff _ _).mp h0)
      (by rw [Rate.answersOf_eq_map, h1]; simp) ((rateAnswersOf_eq_none_iff _ _).mp h0')
      (by rw [Rate.answersOf_eq_map, h1']; simp))
  · exact key (Ne.symm hne) he.symm hgt hk h1' h0 h1

/-- **Two runs of `x`'s hash with one `y` are runs of one `x`**, unless the transcript has a capacity-bad step or a
new rate answer in `yBad`. -/
theorem xhRun_y_inj {T : LeanVM.PermutationTranscript} (hcap : ¬ CapBad T) (hT : ¬ Rate.FreshRateBad yBad T)
    {x x' xh xh' : Spec.Bytes} (h : XhRun T x xh) (h' : XhRun T x' xh') (he : xh.drop 40 = xh'.drop 40) : x = x' := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨t', ht', rfl⟩ := h'
  rw [drop_xh, drop_xh] at he
  exact List.append_cancel_left (List.append_cancel_right
    (yPart_inj hT (Rate.rateAnswersOf_of_run hcap ht) (Rate.rateAnswersOf_of_run hcap ht') he))

/-- A collision of `y` is a capacity collision or a new rate answer in `yBad`. -/
theorem yCollision_imp {T : LeanVM.PermutationTranscript} (h : YCollision T) : CapBad T ∨ Rate.FreshRateBad yBad T := by
  by_contra hno
  push Not at hno
  obtain ⟨x, x', xh, xh', hne, hx, hx', he⟩ := h
  exact hne (xhRun_y_inj hno.1 hno.2 hx hx' he)

open Classical in
/-- **The rate blocks of one `y` are at most `2^768`**: read as their `y` first, then the rest. -/
theorem card_yPart_le (c : Spec.Bytes) : (Finset.univ.filter fun a : Rate.RateAns ↦ yPart a = c).card ≤ 2 ^ 768 := by
  have henc : Function.Injective fun a : Rate.RateAns ↦ a.2.toList ++ a.1.toList := fun a a' h ↦ by
    obtain ⟨h2, h1⟩ := List.append_inj h (by simp)
    exact Prod.ext (Vector.toList_inj.mp h1) (Vector.toList_inj.mp h2)
  have h := TranscriptChain.card_take_eq_le henc (n := 136) (fun a ↦ by simp) 40 c
  have e : ∀ a : Rate.RateAns, (a.2.toList ++ a.1.toList).take 40 = yPart a := fun a ↦
    List.take_append_of_le_length (by simp)
  rw [show 8 * (136 - 40) = 768 from rfl] at h
  refine (Finset.card_le_card fun a ha ↦ ?_).trans h
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, (e a).trans ha.2⟩

open Classical in
/-- **`yBad` has at most `2^768` rate blocks for each rate evaluation before.** -/
theorem card_yBad_le (H : Rate.RateEvals) (m : Spec.Bytes) :
    Fintype.card {a // yBad H m a} ≤ H.length * 2 ^ 768 := by
  calc Fintype.card {a // yBad H m a}
      = (Finset.univ.filter (yBad H m)).card := Fintype.card_subtype _
    _ ≤ (H.toFinset.biUnion fun p ↦ Finset.univ.filter fun a ↦ yPart a = yPart p.2).card :=
        Finset.card_le_card fun a ha ↦ by
          obtain ⟨p, hp, -, he⟩ := (Finset.mem_filter.mp ha).2
          exact Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩⟩
    _ ≤ ∑ p ∈ H.toFinset, (Finset.univ.filter fun a ↦ yPart a = yPart p.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ H.toFinset, 2 ^ 768 := Finset.sum_le_sum fun p _ ↦ card_yPart_le _
    _ ≤ H.length * 2 ^ 768 := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)

/-- The bound of a capacity collision or a `y` collision in a recorded game of at most `Q` calls: about
`Q² / 2^320`. -/
def yCollisionBound (Q : ℕ) : ℚ :=
  ((Q : ℚ) * ((2 * Q : ℕ) : ℚ) / 2 ^ 512 + (Q : ℚ) ^ 2 / 2 ^ 508) +
    ((Q : ℚ) * ((Q * 2 ^ 768 : ℕ) : ℚ) / 2 ^ 1088 + (Q : ℚ) ^ 2 / 2 ^ 508)

include hG in
/-- **`y` binds `x` over `π`**: two different inputs of one `y`, by runs of a recorded game's transcript (as
`always_recorded_xhWith` computes them), have probability at most `yCollisionBound Q`, about `Q² / 2^320`. -/
theorem yCollision_le :
    Rpm.Pr (Rpm.run (recorded G)) (fun p ↦ YCollision (commitQueries p.2)) ≤ yCollisionBound Q :=
  (Pr_run_mono _ fun _ h ↦ yCollision_imp h).trans ((Pr_run_or_le _ _ _).trans (add_le_add (capBad_le G hG)
    (Rate.freshRate_le G hG yBad fun L m hL ↦ (card_yBad_le L m).trans (Nat.mul_le_mul_right _ hL.le))))

end Membership.Tree

end
