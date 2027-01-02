module

public import VerifierCircuit.Proof.PoolValues
public import VerifierCircuit.Proof.PoolForwardPlan
public import VerifierCircuit.Proof.MerkleCap
import VerifierCircuit.Proof.MerkleSteps
import LeanPcs.Field

/-! # A satisfying assignment balances the pool

`Pool.close` adds the units, the free claims and the sinks of the plan and states by one shuffle that the given
records are the taken records. Under an assignment a record is a claim of the value model (`claimsAt`) and the cells of
a unit are a node of the value model (`unitNode`). With the claims of the openings (`Opened`), each assignment that
satisfies the closed pool balances a pool of the value model whose nodes are the units of the close
(`pool_kept`). The private lemmas follow the run, which is a record, a unit, the folds of the units, the free claims
and the sinks, and the equality checks after the shuffle.
-/

@[expose] public section

namespace VerifierCircuit.Proof.HashPool

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Merkle (Hint UnitCells Sizes)

/-- The claim of a hint, with its level word and its index word in `K`. -/
def hintClaim (h : Hint) : Claim K K := ⟨K.ofLane h.level, K.ofLane h.index, h.digest⟩

/-- The hint of a record `((d0, d1, d2), (d3, index, level))`, as `Hint.of` reads it. -/
def hintOf (r : E × E) : Hint :=
  ⟨#v[r.1.c0.lane, r.1.c1.lane, r.1.c2.lane, r.2.c0.lane], r.2.c1.lane, r.2.c2.lane⟩

/-- The claims of the records under the assignment `w`. -/
def claimsAt (w : Word → UInt64) (records : Array (Val × Val)) : List (Claim K K) :=
  records.toList.map fun r => hintClaim (hintOf (eval w r.1, eval w r.2))

/-- The hints of the records at the values of `s`, as `Hint.of` reads them. -/
def hintsAt (s : Builder) (records : Array (Val × Val)) : List Hint :=
  records.toList.map fun r => hintOf (eval (s.values[·]!) r.1, eval (s.values[·]!) r.2)

/-- The node of the value model of the values of a unit. -/
def nodeModel (n : Universal.Merkle.Node) : Node K K :=
  ⟨K.ofLane n.level, K.ofLane n.index, n.children[0], n.children[1]⟩

/-- The node of the cells of a unit under the assignment `w`. -/
def unitNode (w : Word → UInt64) (u : UnitCells) : Node K K :=
  ⟨K.ofLane (w u.level), K.ofLane (w u.index), u.children[0].map w, u.children[1].map w⟩

/-- The units of the pool under the assignment `w`, as the nodes of the value model, in pool order. -/
def poolNodes (pool : Universal.Merkle.Pool) (w : Word → UInt64) : List (Node K K) :=
  pool.units.toList.map (unitNode w)

/-- The records of a pool have cells in `s`. -/
def PoolBound (p : Universal.Merkle.Pool) (s : Builder) : Prop :=
  (∀ r ∈ p.gives, PackedBound r s) ∧ ∀ r ∈ p.takes, PackedBound r s

/-- The claims of the openings of a pool under the assignment `w`. The openings give the leaves of the trees `trees`
and the claims `extra`, and they take the roots of the trees and a dead claim for each index word and digest of
`dead`. -/
structure Opened (w : Word → UInt64) (p : Universal.Merkle.Pool) (trees : List Tree) (extra : List (Claim K K))
    (dead : List (K × Digest256)) : Prop where
  gives : (claimsAt w p.gives).Perm (trees.flatMap (Tree.leaves .field) ++ extra)
  takes : (claimsAt w p.takes).Perm
    (trees.map (Tree.rootClaim .field) ++ dead.map fun d => ⟨Encoding.field.dead, d.1, d.2⟩)

/-- The pool `q` after the close of `p` to `sizes`: its records have cells, the openings stay, and `sizes.units` new
units with cells follow the units of `p`. -/
structure Closed (p : Universal.Merkle.Pool) (sizes : Sizes) (q : Universal.Merkle.Pool) (t : Builder) : Prop where
  bound : PoolBound q t
  openings : q.openings = p.openings
  units : ∃ units : List UnitCells, q.units.toList = p.units.toList ++ units ∧ units.length = sizes.units ∧
    ∀ u ∈ units, Bounded u.children[0] t ∧ Bounded u.children[1] t ∧ u.index < t.values.size ∧
      u.level < t.values.size

private theorem PoolBound.grow {p : Universal.Merkle.Pool} {s t : Builder} (h : PoolBound p s)
    (size : s.values.size ≤ t.values.size) : PoolBound p t :=
  ⟨fun r hr => (h.1 r hr).grow size, fun r hr => (h.2 r hr).grow size⟩

private theorem push_bound {records : Array (Val × Val)} {r : Val × Val} {t : Builder}
    (h : ∀ x ∈ records, PackedBound x t) (hr : PackedBound r t) : ∀ x ∈ records.push r, PackedBound x t :=
  fun x hx => (Array.mem_push.mp hx).elim (h x) (· ▸ hr)

private theorem claimsAt_push (w : Word → UInt64) (records : Array (Val × Val)) (r : Val × Val) :
    claimsAt w (records.push r) = claimsAt w records ++ [hintClaim (hintOf (eval w r.1, eval w r.2))] := by
  simp [claimsAt]

/-- The cells of a unit are in `t`. -/
private def UnitBound (u : UnitCells) (t : Builder) : Prop :=
  Bounded u.children[0] t ∧ Bounded u.children[1] t ∧ u.index < t.values.size ∧ u.level < t.values.size

private theorem UnitBound.grow {u : UnitCells} {s t : Builder} (h : UnitBound u s)
    (size : s.values.size ≤ t.values.size) : UnitBound u t :=
  ⟨h.1.grow size, h.2.1.grow size, Nat.lt_of_lt_of_le h.2.2.1 size, Nat.lt_of_lt_of_le h.2.2.2 size⟩

private theorem option_checked {α : Type} {s : Builder} (hs : Allocated s) (x : Option α) :
    Checked s (liftM x) (fun a _ => x = some a) (fun _ _ => True) := by
  cases x with
  | none => exact ⟨fun he => nomatch he⟩
  | some a => exact Checked.pure hs rfl fun _ _ => trivial

private theorem hints_checked {s : Builder} (hs : Allocated s) (records : List (Val × Val)) :
    Checked s (records.mapM Universal.Merkle.Hint.of) (fun hints _ => hints.length = records.length)
      (fun _ _ => True) :=
  (Checked.mapM _ (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ _ _ => trivial) records hs
    fun _ _ q hq _ => ⟨fun he => by
      simp only [Universal.Merkle.Hint.of, Val.value, StateT.run_bind, StateT.run_get, pure_bind,
        StateT.run_pure] at he
      cases he
      exact ⟨hq, Nat.le_refl _, trivial, fun _ _ h => ⟨h, trivial⟩⟩⟩).imp (fun _ _ _ _ h => h.1)
    fun _ _ _ _ => trivial

private theorem freeWord_checked {s : Builder} (hs : Allocated s) (v : UInt64) :
    Checked s (Word.free v) (fun i t => i < t.values.size) (fun _ _ => True) :=
  Checked.ofReplay ((free_replay hs v).imp fun _ _ _ _ h => h.1) fun w _ => Emits.reads (free_emits w v)

private theorem children_checked {s : Builder} (hs : Allocated s) (children : Vector Digest256 2) :
    Checked s (children.mapM fun c => c.mapM Word.free) (fun cs t => Bounded cs[0] t ∧ Bounded cs[1] t)
      (fun _ _ => True) := by
  have h := Checked.mapM _ Bounded (fun _ _ _ => True) (fun _ _ _ h st => h.grow st) children.toList hs
    fun x _ t ht _ => frees_checked ht x
  refine ⟨fun {cs t} he => ?_⟩
  have eq : Array.toList <$> (Vector.toArray <$> children.mapM fun c => c.mapM Word.free) =
      children.toList.mapM fun c : Digest256 => c.mapM Word.free := by
    rw [Vector.toArray_mapM, Array.toList_mapM]
    rfl
  have run : (children.toList.mapM fun c : Digest256 => c.mapM Word.free).run s = some (cs.toList, t) := by
    rw [← eq]
    simp only [StateT.run_map, he]
    rfl
  obtain ⟨ht, st, ⟨-, hb⟩, hw⟩ := h.check run
  exact ⟨ht, st, ⟨hb _ (by simp), hb _ (by simp)⟩, fun w base hw' => ⟨(hw w base hw').1, trivial⟩⟩

private theorem pair_checked {s : Builder} (hs : Allocated s) {a b : Digest} (ha : Bounded a s)
    (hb : Bounded b s) :
    Checked s (Merkle.pair a b) Bounded
      (fun w d => d.map w = keccak256 (digestBytes (a.map w) ++ digestBytes (b.map w))) :=
  Checked.ofReplay ((pair_replay hs a b ha hb).imp fun _ _ _ _ h => h.1) fun w base => pair_reads w base a b

private theorem recordWord_checked {s : Builder} (hs : Allocated s) {v : Val} (hv : ValBound v s) :
    Checked s (do
        let limbs ← v.limbs
        let pad ← Word.constant 0
        guard (limbs[1] = pad ∧ limbs[2] = pad)
        pure limbs[0])
      (fun i t => i < t.values.size) (fun w i => K.ofLane (w i) = (eval w v).c0) := by
  refine Checked.seq (limbs_checked hs hv) fun l t ht st hl => ?_
  refine Checked.seq (Checked.ofReplay ((constant_replay ht 0).imp fun _ _ _ _ _ => trivial)
    fun w _ => (Emits.reads (const_emits w 0)).imp fun _ _ => trivial) fun _ u hu tu _ =>
      Checked.guard fun _ => ?_
  exact Checked.pure hu (Nat.lt_of_lt_of_le (hl _ (by simp)) tu) fun w _ _ e => by rw [← e]; rfl

/-- The claim of a record has the digest of the claim and limb 0 of its index and of its level. -/
private theorem record_checked {s : Builder} (hs : Allocated s) {c : Universal.Merkle.Claim}
    (hd : Bounded c.digest s) (hi : ValBound c.index s) (hl : ValBound c.level s) :
    Checked s c.record PackedBound (fun w r => hintClaim (hintOf (eval w r.1, eval w r.2)) =
      ⟨(eval w c.level).c0, (eval w c.index).c0, c.digest.map w⟩) := by
  simp only [Universal.Merkle.Claim.record]
  refine Checked.seq (recordWord_checked hs hi) fun i t ht st bi => ?_
  refine Checked.seq (recordWord_checked ht (valBound_grow hl st)) fun l u hu tu bl => ?_
  have hd' := hd.grow (st.trans tu)
  refine Checked.pure hu ⟨fun x hx => ?_, fun x hx => ?_⟩ fun w _ el ei => ?_
  · cases hx
    intro j hj
    simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> exact hd' _ (by simp)
  · cases hx
    intro j hj
    simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact hd' _ (by simp)
    · exact Nat.lt_of_lt_of_le bi tu
    · exact bl
  · have ev (x : Ext) : eval w (Val.fromLimbs x) = readExt w x := by simp [eval, Val.fromLimbs]
    rw [← el, ← ei, ev, ev]
    simp only [hintClaim, hintOf]
    congr 1
    ext j hj
    rw [Vector.getElem_map]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- A unit gives the claim of its node and takes the claims of the two children. -/
private theorem unit_checked {s : Builder} (hs : Allocated s) (p : Universal.Merkle.Pool) (bound : PoolBound p s)
    (node : Universal.Merkle.Node) :
    Checked s (p.unit node)
      (fun q t => PoolBound q t ∧ q.openings = p.openings ∧ q.gives.size = p.gives.size + 1 ∧
        q.takes.size = p.takes.size + 2 ∧ ∃ u, q.units = p.units.push u ∧ UnitBound u t)
      (fun w q => ∃ u, q.units = p.units.push u ∧
        claimsAt w q.gives = claimsAt w p.gives ++ [(unitNode w u).gives] ∧
        claimsAt w q.takes = claimsAt w p.takes ++ (unitNode w u).takes .field) := by
  simp only [Universal.Merkle.Pool.unit, Universal.Merkle.Pool.give, Universal.Merkle.Pool.take, bind_assoc,
    pure_bind]
  refine Checked.seq (children_checked hs node.children) fun cs t₁ h₁ s₁ hc => ?_
  refine Checked.seq (freeWord_checked h₁ node.index) fun i t₂ h₂ s₂ hi => ?_
  refine Checked.seq (freeWord_checked h₂ node.level) fun l t₃ h₃ s₃ hl => ?_
  refine Checked.seq (mul_checked h₃ (ofWord_bound h₃ (Nat.lt_of_lt_of_le hi s₃)) (constant_bound gen t₃))
    fun child t₄ h₄ s₄ hch => ?_
  refine Checked.seq (mul_checked h₄ (ofWord_bound h₄ (Nat.lt_of_lt_of_le hl s₄)) (constant_bound gen t₄))
    fun below t₅ h₅ s₅ hbe => ?_
  refine Checked.seq (pair_checked h₅ (hc.1.grow (by omega)) (hc.2.grow (by omega))) fun d t₆ h₆ s₆ hd => ?_
  refine Checked.seq (record_checked h₆ hd (ofWord_bound h₆ (Nat.lt_of_lt_of_le hi (by omega)))
    (ofWord_bound h₆ (Nat.lt_of_lt_of_le hl (by omega))))
    fun r₁ t₇ h₇ s₇ hr₁ => ?_
  refine Checked.seq (record_checked h₇ (hc.1.grow (by omega)) (valBound_grow hch (by omega))
    (valBound_grow hbe (by omega))) fun r₂ t₈ h₈ s₈ hr₂ => ?_
  refine Checked.seq (add_checked h₈ (valBound_grow hch (by omega)) (constant_bound 1 t₈))
    fun c t₉ h₉ s₉ hc₁ => ?_
  refine Checked.seq (record_checked h₉ (hc.2.grow (by omega)) hc₁ (valBound_grow hbe (by omega)))
    fun r₃ t₁₀ h₁₀ s₁₀ hr₃ => ?_
  refine Checked.pure h₁₀ ⟨⟨push_bound (fun x hx => (bound.1 x hx).grow (by omega)) (hr₁.grow (by omega)),
    push_bound (push_bound (fun x hx => (bound.2 x hx).grow (by omega)) (hr₂.grow (by omega))) hr₃⟩, rfl,
    by simp, by simp, _, rfl, hc.1.grow (by omega), hc.2.grow (by omega), Nat.lt_of_lt_of_le hi (by omega),
    Nat.lt_of_lt_of_le hl (by omega)⟩
    fun w base er₃ ec er₂ er₁ ed eb ech _ _ _ => ⟨_, rfl, ?_, ?_⟩
  · simp only [claimsAt_push, er₁, ofWord_eval w base.zero, ed]
    rfl
  · have hg : gen = ofK g := rfl
    have eb' : eval w below = ofK (K.ofLane (w l) * g) := by
      rw [eb, ofWord_eval w base.zero, eval_constant, hg, ← LeanVM.Parameters.ofK_mul]
    have ech' : eval w child = ofK (K.ofLane (w i) * g) := by
      rw [ech, ofWord_eval w base.zero, eval_constant, hg, ← LeanVM.Parameters.ofK_mul]
    have ec' : eval w c = ofK (K.ofLane (w i) * g + 1) := by
      rw [ec, ech', eval_constant, LeanVM.Parameters.ofK_add, LeanVM.Parameters.ofK_one]
    simp only [claimsAt_push, List.append_assoc, List.cons_append, List.nil_append, er₂, er₃, eb', ech', ec']
    simp [unitNode, Node.takes, Encoding.field, ofK]

/-- A fold whose step keeps an invariant of the processed prefix and the state. -/
private theorem foldlM_checked {α β : Type} (f : β → α → Build β) (B : List α → β → Builder → Prop)
    (P : (Word → UInt64) → List α → β → Prop)
    (step : ∀ pre x b q, Allocated q → B pre b q →
      Checked q (f b x) (B (pre ++ [x])) (fun w c => P w pre b → P w (pre ++ [x]) c)) :
    ∀ (xs pre : List α) (b : β) {s : Builder}, Allocated s → B pre b s →
      Checked s (xs.foldlM f b) (B (pre ++ xs)) (fun w c => P w pre b → P w (pre ++ xs) c)
  | [], pre, b, s, hs, hb => by
    simpa only [List.foldlM_nil, List.append_nil] using Checked.pure hs hb fun _ _ h => h
  | x :: xs, pre, b, s, hs, hb => by
    rw [List.foldlM_cons]
    refine (step pre x b s hs hb).bind (Q := fun c w d => P w (pre ++ [x]) c → P w (pre ++ x :: xs) d)
      (fun c t ht _ hc => ?_) fun _ _ _ _ p q h => q (p h)
    simpa only [List.append_assoc, List.singleton_append] using
      foldlM_checked f B P step xs (pre ++ [x]) c ht hc

/-- The units give the claims of their nodes and take the claims of the children. -/
private theorem units_checked {s : Builder} (hs : Allocated s) (p : Universal.Merkle.Pool) (bound : PoolBound p s)
    (nodes : List Universal.Merkle.Node) :
    Checked s (nodes.foldlM Universal.Merkle.Pool.unit p)
      (fun q t => PoolBound q t ∧ q.openings = p.openings ∧ q.gives.size = p.gives.size + nodes.length ∧
        q.takes.size = p.takes.size + 2 * nodes.length ∧
        ∃ us, q.units.toList = p.units.toList ++ us ∧ us.length = nodes.length ∧ ∀ u ∈ us, UnitBound u t)
      (fun w q => claimsAt w q.gives =
          claimsAt w p.gives ++ ((q.units.toList.drop p.units.size).map (unitNode w)).map Node.gives ∧
        claimsAt w q.takes =
          claimsAt w p.takes ++ ((q.units.toList.drop p.units.size).map (unitNode w)).flatMap (Node.takes .field)) := by
  refine (foldlM_checked _ (fun pre q t => PoolBound q t ∧ q.openings = p.openings ∧
      q.gives.size = p.gives.size + pre.length ∧ q.takes.size = p.takes.size + 2 * pre.length ∧
      ∃ us, q.units.toList = p.units.toList ++ us ∧ us.length = pre.length ∧ ∀ u ∈ us, UnitBound u t)
    (fun w _ q => claimsAt w q.gives =
          claimsAt w p.gives ++ ((q.units.toList.drop p.units.size).map (unitNode w)).map Node.gives ∧
        claimsAt w q.takes =
          claimsAt w p.takes ++ ((q.units.toList.drop p.units.size).map (unitNode w)).flatMap (Node.takes .field))
    ?_ nodes [] p hs ⟨bound, rfl, rfl, rfl, [], by simp, rfl, by simp⟩).imp
    (fun _ _ _ _ h => h) fun w q _ h => h (by rw [← Array.length_toList, List.drop_length]; simp)
  intro pre x b q hq ⟨hb, ho, hg, hk, us, hu, hl, hus⟩
  refine (unit_checked hq b hb x).imp (fun c t _ qt ⟨cb, co, cg, ck, u, cu, ub⟩ =>
    ⟨cb, co.trans ho, by rw [List.length_append, List.length_singleton]; omega,
      by rw [List.length_append, List.length_singleton]; omega, us ++ [u],
      by rw [cu, Array.toList_push, hu, List.append_assoc], by simp [hl], fun v hv => ?_⟩) ?_
  · rcases List.mem_append.mp hv with hv | hv
    · exact (hus v hv).grow qt
    · rw [List.mem_singleton.mp hv]
      exact ub
  · rintro w c _ ⟨u, cu, eg, ek⟩ ⟨pg, pk⟩
    have hle : p.units.size ≤ b.units.toList.length := by simp [hu]
    rw [cu, Array.toList_push, List.drop_append_of_le_length hle, eg, ek, pg, pk]
    simp

/-- The free claims give one record each. -/
private theorem freeClaims_checked {s : Builder} (hs : Allocated s) (p : Universal.Merkle.Pool)
    (bound : PoolBound p s) (hints : List Hint) :
    Checked s (hints.foldlM Universal.Merkle.Pool.free p)
      (fun q t => PoolBound q t ∧ q.openings = p.openings ∧ q.units = p.units ∧ q.takes = p.takes ∧
        q.gives.size = p.gives.size + hints.length)
      (fun w q => ∃ frees, claimsAt w q.gives = claimsAt w p.gives ++ frees) := by
  refine (foldlM_checked _ (fun pre q t => PoolBound q t ∧ q.openings = p.openings ∧ q.units = p.units ∧
      q.takes = p.takes ∧ q.gives.size = p.gives.size + pre.length)
    (fun w _ q => ∃ frees, claimsAt w q.gives = claimsAt w p.gives ++ frees) ?_ hints [] p hs
    ⟨bound, rfl, rfl, rfl, rfl⟩).imp (fun _ _ _ _ h => h) fun _ _ _ h => h ⟨[], by simp⟩
  intro pre hint b q hq ⟨hb, ho, hn, hk, hg⟩
  simp only [Universal.Merkle.Pool.free, Universal.Merkle.Pool.give]
  refine Checked.seq (frees_checked hq hint.digest) fun d t₁ h₁ s₁ hd => ?_
  refine Checked.seq (freeWord_checked h₁ hint.index) fun i t₂ h₂ s₂ hi => ?_
  refine Checked.seq (freeWord_checked h₂ hint.level) fun l t₃ h₃ s₃ hl => ?_
  refine Checked.seq (record_checked h₃ (hd.grow (by omega)) (ofWord_bound h₃ (Nat.lt_of_lt_of_le hi s₃))
    (ofWord_bound h₃ hl)) fun r t₄ h₄ s₄ hr => ?_
  exact Checked.pure h₄ ⟨⟨push_bound (fun x hx => (hb.1 x hx).grow (by omega)) hr,
    fun x hx => (hb.2 x hx).grow (by omega)⟩, ho, hn, hk,
    by rw [Array.size_push, hg, List.length_append, List.length_singleton, Nat.add_assoc]⟩
    fun w _ _ _ _ _ ⟨frees, ef⟩ => ⟨_, by rw [claimsAt_push, ef, List.append_assoc]⟩

/-- The sinks take one record each at the level word zero. -/
private theorem sinks_checked {s : Builder} (hs : Allocated s) (p : Universal.Merkle.Pool)
    (bound : PoolBound p s) (hints : List Hint) :
    Checked s (hints.foldlM Universal.Merkle.Pool.sink p)
      (fun q t => PoolBound q t ∧ q.openings = p.openings ∧ q.units = p.units ∧ q.gives = p.gives ∧
        q.takes.size = p.takes.size + hints.length)
      (fun w q => ∃ sinks : List (K × Digest256), claimsAt w q.takes =
        claimsAt w p.takes ++ sinks.map fun d => ⟨Encoding.field.dead, d.1, d.2⟩) := by
  refine (foldlM_checked _ (fun pre q t => PoolBound q t ∧ q.openings = p.openings ∧ q.units = p.units ∧
      q.gives = p.gives ∧ q.takes.size = p.takes.size + pre.length)
    (fun w _ q => ∃ sinks : List (K × Digest256), claimsAt w q.takes =
      claimsAt w p.takes ++ sinks.map fun d => ⟨Encoding.field.dead, d.1, d.2⟩) ?_ hints [] p hs
    ⟨bound, rfl, rfl, rfl, rfl⟩).imp (fun _ _ _ _ h => h) fun _ _ _ h => h ⟨[], by simp⟩
  intro pre hint b q hq ⟨hb, ho, hn, hg, hk⟩
  simp only [Universal.Merkle.Pool.sink, Universal.Merkle.Pool.take]
  refine Checked.seq (frees_checked hq hint.digest) fun d t₁ h₁ s₁ hd => ?_
  refine Checked.seq (freeWord_checked h₁ hint.index) fun i t₂ h₂ s₂ hi => ?_
  refine Checked.seq (record_checked h₂ (hd.grow (by omega)) (ofWord_bound h₂ hi) (constant_bound 0 t₂))
    fun r t₃ h₃ s₃ hr => ?_
  exact Checked.pure h₃ ⟨⟨fun x hx => (hb.1 x hx).grow (by omega),
    push_bound (fun x hx => (hb.2 x hx).grow (by omega)) hr⟩, ho, hn, hg,
    by rw [Array.size_push, hk, List.length_append, List.length_singleton, Nat.add_assoc]⟩
    fun w _ er _ _ ⟨sinks, es⟩ => ⟨sinks ++ [((eval w (Val.ofWord i)).c0, d.map w)], by
      simp only [claimsAt_push, er, es, eval_constant, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc]
      rfl⟩

/-- The equality checks after the shuffle make each shuffled record equal to the take at its position. -/
private theorem asserts_checked {s : Builder} (hs : Allocated s) (pairs : List ((Val × Val) × (Val × Val)))
    (bound : ∀ x ∈ pairs, PackedBound x.1 s ∧ PackedBound x.2 s) :
    Checked s (forIn pairs PUnit.unit fun x _ => match x with
        | (give, take) => do
          give.1.assertEq take.1
          give.2.assertEq take.2
          pure (ForInStep.yield PUnit.unit))
      (fun _ _ => True) (fun w _ => ∀ x ∈ pairs, valPair w x.1 = valPair w x.2) := by
  refine (Checked.loop pairs PUnit.unit _ (fun _ _ t => s.values.size ≤ t.values.size)
    (fun w pre _ => ∀ x ∈ pre, valPair w x.1 = valPair w x.2) hs (Nat.le_refl _) (fun _ _ => by simp)
    fun pre x rest _ q hxs hq sq => ?_).imp (fun _ _ _ _ _ => trivial) fun _ _ _ h => h
  obtain ⟨hx, hy⟩ := bound x (by simp [hxs])
  obtain ⟨give, take⟩ := x
  refine Checked.seq (Checked.assertEq hq (valBound_grow hx.1 sq) (valBound_grow hy.1 sq))
    fun _ u hu qu _ => ?_
  refine Checked.seq (Checked.assertEq hu (valBound_grow hx.2 (by omega)) (valBound_grow hy.2 (by omega)))
    fun _ v hv uv _ => ?_
  exact Checked.pure hv ⟨_, rfl, by omega⟩ fun w _ e₂ e₁ h => ⟨_, rfl, fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · exact h y hy
    · rw [List.mem_singleton.mp hy]
      exact Prod.ext e₁ e₂⟩

/-- Each assignment that satisfies the closed pool balances a pool of the value model with the claims of the
openings. Its nodes are the new units, its free claims the free claims of the plan and the other claims of the
openings, and its sinks the sinks of the plan and the dead claims of the openings. -/
theorem pool_kept {s : Builder} (hs : Allocated s) (p : Universal.Merkle.Pool) (sizes : Sizes)
    (bound : PoolBound p s) :
    Checked s (p.close sizes) (Closed p sizes)
      (fun w q => ∀ trees extra dead, Opened w p trees extra dead →
        ∃ m : Pool K K, m.nodes = (poolNodes q w).drop p.units.size ∧ m.trees = trees ∧
          (∀ c ∈ extra, c ∈ m.frees) ∧ m.Balanced .field) := by
  unfold Universal.Merkle.Pool.close
  refine Checked.seq (hints_checked hs p.gives.toList) fun gs t₁ h₁ s₁ hgs => ?_
  refine Checked.seq (hints_checked h₁ p.takes.toList) fun ts t₂ h₂ s₂ hts => ?_
  refine Checked.seq (option_checked h₂ _) fun ⟨units, frees, sinks⟩ t₃ h₃ s₃ hplan => ?_
  obtain ⟨hU, -, -, -, hperm⟩ := plan_spec hplan
  refine Checked.seq (units_checked h₃ p (bound.grow (by omega)) units)
    fun p₁ t₄ h₄ s₄ ⟨b₁, o₁, g₁, k₁, us, e₁, l₁, u₁⟩ => ?_
  refine Checked.seq (freeClaims_checked h₄ p₁ b₁ frees) fun p₂ t₅ h₅ s₅ ⟨b₂, o₂, n₂, k₂, g₂⟩ => ?_
  refine Checked.seq (sinks_checked h₅ p₂ b₂ sinks) fun p₃ t₆ h₆ s₆ ⟨b₃, o₃, n₃, g₃, k₃⟩ => ?_
  refine Checked.seq (hints_checked h₆ _) fun _ t₇ h₇ s₇ _ => ?_
  refine Checked.seq (hints_checked h₇ _) fun _ t₈ h₈ s₈ _ => ?_
  refine Checked.seq (option_checked h₈ _) fun dest t₉ h₉ s₉ _ => ?_
  refine Checked.seq (shuffle_checked h₉ _ dest fun r hr => (b₃.1 r (by simpa using hr)).grow (by omega))
    fun dst t₁₀ h₁₀ s₁₀ ⟨hl, hd⟩ => ?_
  refine Checked.seq (asserts_checked h₁₀ _ fun x hx => ⟨hd _ (List.of_mem_zip hx).1,
    (b₃.2 _ (by simpa using (List.of_mem_zip hx).2)).grow (by omega)⟩) fun _ t₁₁ h₁₁ s₁₁ _ => ?_
  have len : p₃.gives.toList.length = p₃.takes.toList.length := by
    have e := hperm.length_eq
    have ug : (unitGives units).length = units.length := by simp [unitGives]
    have ut : (unitTakes units).length = 2 * units.length := by rw [Nat.mul_comm]; simp [unitTakes]
    simp only [List.length_append, ug, ut, hgs, hts, Array.length_toList] at e
    simp only [Array.length_toList, g₃, g₂, g₁, k₃, k₂, k₁]
    exact e
  refine Checked.pure h₁₁ ⟨b₃.grow (by omega), o₃.trans (o₂.trans o₁), us, by rw [n₃, n₂, e₁], l₁.trans hU,
    fun u hu => (u₁ u hu).grow (by omega)⟩
    fun w _ hz hq _ _ _ ⟨sinks', hs'⟩ ⟨frees', hf'⟩ ⟨hg', hk'⟩ _ _ _ trees extra dead ⟨og, ot⟩ => ?_
  have hc : (claimsAt w p₃.gives).Perm (claimsAt w p₃.takes) := by
    rw [map_eq_of_zip (hl.trans len) hz] at hq
    have := hq.map fun r => hintClaim (hintOf r)
    simp only [List.map_map] at this
    exact this
  rw [g₃, hf', hg', hs', k₂, hk'] at hc
  refine ⟨⟨(p₁.units.toList.drop p.units.size).map (unitNode w), frees' ++ extra, sinks' ++ dead, trees⟩,
    by rw [poolNodes, n₃, n₂, List.map_drop], rfl, fun _ => List.mem_append_right _, ?_⟩
  unfold Pool.Balanced Pool.gives Pool.takes
  rw [List.perm_iff_count] at hc og ot ⊢
  intro a
  have kept := hc a
  have gives := og a
  have takes := ot a
  simp only [List.count_append, List.map_append] at kept gives takes ⊢
  omega

end VerifierCircuit.Proof.HashPool
