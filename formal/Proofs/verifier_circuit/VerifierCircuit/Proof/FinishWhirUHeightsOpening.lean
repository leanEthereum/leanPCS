module

public import VerifierCircuit.Proof.FinishWhirUHeightsSelect
public import VerifierCircuit.Proof.FinishPoolPorts
import VerifierCircuit.Proof.PoolField

/-! # The height entries of an opening of the pool reach its first give record through the gates

`HeightsReach p b` states that each cell word of each entry of the height one-hot of each opening of the pool `p`
reaches, through the gates of `b`, a word of a record that `p` gives or a covered word. One opening keeps it and adds
its own tree (`opening_heights`): the level words of the heights are distinct nonzero constants, so the selection by the
height one-hot feeds on each entry (`OneHot.select_feeds`), the product with the activity feeds on the selection, and
each entry gives a claim whose level is a product with that value, whose low limb is a word of the record of the give
(`Pool.give_reaches`). The tree must be active and its entries allocated. The selection reads no entry of a one-hot of
one entry, so `HeightsReach` covers the one-hots of two entries or more.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Merkle
open Pins.Front (build_bind)
attribute [local instance] growthInvariant

/-- A word of a record that the pool gives. -/
def GiveWord (p : Pool) (j : Word) : Prop :=
  ∃ r ∈ p.gives, ∃ x : Ext, (r.1 = Val.fromLimbs x ∨ r.2 = Val.fromLimbs x) ∧ j ∈ x.toList

/-- Each cell word of each height entry of each opening of the pool whose height one-hot has two entries or more
reaches, through the gates of `b`, a word of a record that the pool gives or a covered word. -/
def HeightsReach (p : Pool) (b : Builder) : Prop :=
  ∀ o ∈ p.openings, 2 ≤ o.tree.height.entries.length → ∀ x ∈ o.tree.height.entries, ∀ c ∈ x.cells,
    ∀ i ∈ c.toList, Reaches b (fun j => GiveWord p j ∨ CoveredWord b j) i

/-- Reaching a give record or a covered word moves to a pool that keeps the records and to a builder that extends the
recording. -/
theorem Reaches.giveGrow {p q : Pool} {s t : Builder} {i : Word}
    (r : Reaches s (fun j => GiveWord p j ∨ CoveredWord s j) i) (g : RecordingGrowth s t)
    (gives : ∀ x ∈ p.gives, x ∈ q.gives) : Reaches t (fun j => GiveWord q j ∨ CoveredWord t j) i :=
  r.move g.gates fun _ h => .here (h.imp (fun ⟨x, hx, rest⟩ => ⟨x, gives x hx, rest⟩) g.covered)

theorem HeightsReach.grow {p q : Pool} {s t : Builder} (h : HeightsReach p s) (g : RecordingGrowth s t)
    (openings : ∀ o ∈ q.openings, o ∈ p.openings) (gives : ∀ x ∈ p.gives, x ∈ q.gives) : HeightsReach q t :=
  fun o ho two x hx c hc i hi => (h o (openings o ho) two x hx c hc i hi).giveGrow g gives

theorem HeightsReach.empty (b : Builder) : HeightsReach {} b := fun _ h => by simp at h

/-- A run of `f >>= g` is a run of `f` to a builder that extends the recording, then a run of `g`. -/
theorem grow_bind {α β : Type} {f : Build α} {g : α → Build β} {s t : Builder} {y : β} (keep : KeepsPorts f)
    (run : (f >>= g).run s = some (y, t)) :
    ∃ x u, f.run s = some (x, u) ∧ RecordingGrowth s u ∧ (g x).run u = some (y, t) :=
  let ⟨x, u, h, k⟩ := build_bind run
  ⟨x, u, h, keep.eq h, k⟩

theorem option_run {α : Type} {o : Option α} {x : α} {s t : Builder}
    (run : (liftM o : Build α).run s = some (x, t)) : o = some x ∧ t = s := by
  cases o <;> simp_all [liftM, monadLift, MonadLift.monadLift]

theorem constant_cached {s t : Builder} {k : UInt64} {j : Word} (run : (Word.constant k).run s = some (j, t)) :
    t.constants[k]? = some j := by
  cases h : s.constants[k]? with
  | some i => simp [Word.constant, h] at run; obtain ⟨rfl, rfl⟩ := run; exact h
  | none => simp [Word.constant, Word.free, h] at run; obtain ⟨rfl, rfl⟩ := run; simp

private theorem ext_mem {z : Ext} {j : Word} (h : j ∈ z.toList) : j = z[0] ∨ j = z[1] ∨ j = z[2] := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem h
  have : n < 3 := by simpa using hn
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> simp

/-- A give appends the record of the claim, and each cell word of the level of the claim reaches the low limb of the
level in the record, or the cached zero that pads it. -/
theorem Pool.give_reaches {s t : Builder} {p q : Pool} {c : Claim} (run : (p.give c).run s = some (q, t)) :
    (∃ r, q = { p with gives := p.gives.push r }) ∧ ∀ y, c.level.cells = some y → ∀ i ∈ y.toList,
      Reaches t (fun j => GiveWord q j ∨ CoveredWord t j) i := by
  unfold Pool.give at run
  obtain ⟨r, u, record, done⟩ := build_bind run
  cases done
  refine ⟨⟨r, rfl⟩, fun y hy i hi => ?_⟩
  simp only [Claim.record] at record
  obtain ⟨wi, s₁, -, record⟩ := build_bind record
  obtain ⟨wl, s₂, level, done⟩ := build_bind record
  cases done
  obtain ⟨z, s₃, limbs, level⟩ := build_bind level
  obtain ⟨pad, s₄, zero, level⟩ := build_bind level
  obtain ⟨_, s₅, g, done⟩ := build_bind level
  obtain ⟨⟨e1, e2⟩, rfl⟩ := guard_run g
  cases done
  refine (Val.limbs_feeds hy limbs i hi).move ((KeepsPorts.constant 0).eq zero).gates fun j hj => .here ?_
  rcases ext_mem hj with rfl | rfl | rfl
  · exact .inl ⟨_, Array.mem_push_self, _, .inr rfl, by simp⟩
  · exact .inr (.inr ⟨0, e1 ▸ constant_cached zero⟩)
  · exact .inr (.inr ⟨0, e2 ▸ constant_cached zero⟩)

private theorem levelWord_run {n d : Nat} {k : K} (h : level n d = some k) :
    k = g ^ (2 ^ 32 * n + d) ∧ n < 2 ^ 31 ∧ d < 64 := by
  simp only [level, guard] at h
  split at h
  · cases h; exact ⟨rfl, ‹_›⟩
  · cases h

/-- The level words of the depths `hs` of tree `n` are the constants `g^(2^32 n + d)`, with the bounds of `level`. -/
theorem levels_eq {n : Nat} : ∀ {hs : List Nat} {xs : List Val},
    (hs.mapM fun d => do return Val.constant (ofK (← level n d))) = some xs →
    xs = hs.map (fun d => Val.constant (ofK (g ^ (2 ^ 32 * n + d)))) ∧ ∀ d ∈ hs, n < 2 ^ 31 ∧ d < 64
  | [], xs, h => by simp at h; subst h; simp
  | d :: hs, xs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k, hk, e⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨ys, hys, e'⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj e
    cases Option.some.inj e'
    obtain ⟨rfl, bounds⟩ := levelWord_run hk
    obtain ⟨rfl, others⟩ := levels_eq hys
    exact ⟨rfl, List.forall_mem_cons.mpr ⟨bounds, others⟩⟩

/-- The level words of distinct depths of a tree are distinct nonzero constants. -/
theorem levels_distinct {n : Nat} {hs : List Nat} (nd : hs.Nodup) (bounds : ∀ d ∈ hs, n < 2 ^ 31 ∧ d < 64) :
    (∀ v ∈ hs.map (fun d => Val.constant (ofK (g ^ (2 ^ 32 * n + d)))), v.cells = none ∧ v.offset ≠ 0) ∧
      (hs.map (fun d => Val.constant (ofK (g ^ (2 ^ 32 * n + d))))).Nodup := by
  refine ⟨fun v hv => ?_, nd.map_on fun a ha b hb e => ?_⟩
  · obtain ⟨d, -, rfl⟩ := List.mem_map.mp hv
    refine ⟨rfl, fun h => pow_ne_zero _ LeanVM.Parameters.g_ne_zero (congrArg E.c0 h)⟩
  · have e' := congrArg (fun v : Val => v.offset.c0) e
    exact (Pool.levelWord_inj (by have := (bounds a ha).1; omega) (by have := (bounds b hb).1; omega)
      (by have := (bounds a ha).2; omega) (by have := (bounds b hb).2; omega) e').2

/-- The selectors of the booleans are words. -/
theorem booleans_words {s t : Builder} {bs : List Bool} {vs : List Val}
    (run : (booleans bs).run s = some (vs, t)) :
    ∀ v ∈ vs, ∃ w, v = Val.ofWord w := by
  unfold booleans at run
  obtain ⟨bits, s₁, -, run⟩ := build_bind run
  obtain ⟨_, s₂, -, done⟩ := build_bind run
  cases done
  exact fun v hv => let ⟨w, _, e⟩ := List.mem_map.mp hv; ⟨w, e.symm⟩

/-- One plus a selector that is the constant zero or a word is not the constant zero. -/
theorem one_add_ne {s t : Builder} {sel r : Val} (h : sel = .constant 0 ∨ ∃ w, sel = .ofWord w)
    (run : ((Val.constant 1).add sel).run s = some (r, t)) : r ≠ .constant 0 := by
  rcases h with rfl | ⟨w, rfl⟩ <;> simp [Val.add, Val.constant, Val.ofWord, Val.fromLimbs] at run <;>
    obtain ⟨rfl, -⟩ := run <;> simp [Val.constant]

/-- A fold over a nonempty list whose steps keep `I` and end in `P` ends in `I` and `P`. -/
theorem foldlM_post {α β : Type} {f : α → β → Build α} (I P : α → Builder → Prop) (R : β → Prop)
    (step : ∀ a x, R x → ∀ {s t b}, I a s → (f a x).run s = some (b, t) → I b t ∧ P b t) :
    ∀ (xs : List β) {a s t b}, xs ≠ [] → (∀ x ∈ xs, R x) → I a s → (xs.foldlM f a).run s = some (b, t) →
      I b t ∧ P b t
  | [], _, _, _, _, ne, _, _, _ => absurd rfl ne
  | [x], a, s, t, b, _, hx, ha, run => by
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at run
    exact step a x (hx x List.mem_cons_self) ha run
  | x :: y :: ys, a, s, t, b, _, hx, ha, run => by
    rw [List.foldlM_cons] at run
    obtain ⟨a', u, first, rest⟩ := build_bind run
    exact foldlM_post I P R step (y :: ys) (List.cons_ne_nil _ _) (fun z hz => hx z (.tail _ hz))
      (step a x (hx x List.mem_cons_self) ha first).1 rest

/-- One opening pushes an opening of its tree to the pool and keeps the records of the pool, where the fold of a row
extends the recording. Its leaf level is the product of the activity with the selection of the level words by the
height one-hot. Each cell word of the leaf level reaches, through the gates of the end, a word of a record that the pool
after the opening gives or a covered word. -/
theorem opening_leafLevel {s t : Builder} {pool : Pool} {tree : Tree} {queries : List Val} {entries : List Entry}
    {rowWords : OneHot} {fold : List Word → Build Val} {out : List Val × Pool} (hf : ∀ ws, KeepsPorts (fold ws))
    (run : (opening pool tree queries entries rowWords fold).run s = some (out, t)) :
    ∃ (levels : List Val) (S leafLevel : Val) (s₃ s₄ : Builder),
      ((List.range' tree.height.low tree.height.entries.length).mapM fun d => do
        return Val.constant (ofK (← level tree.number d))) = some levels ∧
      (tree.height.select levels).run s = some (S, s₃) ∧ (tree.active.mul S).run s₃ = some (leafLevel, s₄) ∧
      RecordingGrowth s t ∧ RecordingGrowth s₃ s₄ ∧ RecordingGrowth s₄ t ∧ (∀ r ∈ pool.gives, r ∈ out.2.gives) ∧
      (∃ cells, out.2.openings = pool.openings.push ⟨tree, rowWords, queries, cells⟩) ∧
      ∀ c ∈ leafLevel.cells, ∀ i ∈ c.toList, Reaches t (fun j => GiveWord out.2 j ∨ CoveredWord t j) i := by
  have growth {a b c : Builder} (x : RecordingGrowth a b) (y : RecordingGrowth b c) : RecordingGrowth a c :=
    growthInvariant.trans x y
  dsimp only [opening] at run
  obtain ⟨_, s₁, g₀, r₁⟩ := build_bind run
  obtain ⟨⟨nonempty, len⟩, rfl⟩ := guard_run g₀
  obtain ⟨levels, s₂, hl, r₂⟩ := build_bind r₁
  obtain ⟨hlev, rfl⟩ := option_run hl
  obtain ⟨S, s₃, sel, G₃, r₃⟩ := grow_bind (OneHot.select_ports _ _) r₂
  obtain ⟨leafLevel, s₄, mul, G₄, r₄⟩ := grow_bind (KeepsPorts.mul _ _) r₃
  obtain ⟨repeats, sb, bools, Gb, rp⟩ := grow_bind (booleans_ports _) r₄
  obtain ⟨sched, s₅, planned, Gp, r₅⟩ := grow_bind (prepare_ports _) rp
  have G₅ := growthInvariant.trans Gb Gp
  obtain ⟨⟨pool₁, before, rows, cells⟩, s₆, folded, r₆⟩ := build_bind r₅
  clear run r₁ r₂ r₃ r₄ r₅
  dsimp only at r₆
  have post := foldlM_post
    (fun (a : Pool × (Val × Val) × List (Val × Val) × List (Word × List Word × Val)) b =>
      RecordingGrowth s₅ b ∧ (∀ r ∈ pool.gives, r ∈ a.1.gives) ∧ a.1.openings = pool.openings)
    (fun a b => ∀ c ∈ leafLevel.cells, ∀ i ∈ c.toList, Reaches b (fun j => GiveWord a.1 j ∨ CoveredWord b j) i)
    (fun x : Val × Entry => x.1 = .constant 0 ∨ ∃ w, x.1 = .ofWord w) ?step _ ?nonempty ?selectors
    ⟨growthInvariant.refl _, fun _ => id, rfl⟩ folded
  case step =>
    intro a x hx s' t' b' ⟨G, gives, openings⟩ step
    obtain ⟨index, a₁, -, G₁, step⟩ := grow_bind (KeepsPorts.free _) step
    obtain ⟨row, a₂, -, G₂, step⟩ := grow_bind (leaf_ports _ _) step
    obtain ⟨_, a₃, -, G₃, step⟩ := grow_bind (assertEqIf_ports _ _ _) step
    obtain ⟨_, a₄, -, G₄, step⟩ := grow_bind (hf _) step
    obtain ⟨value, a₅, -, G₅, step⟩ := grow_bind (mux_ports _ _ _) step
    obtain ⟨digest, a₆, -, G₆, step⟩ := grow_bind (hashPrefix_ports _ _) step
    obtain ⟨one, a₇, add, G₇, step⟩ := grow_bind (KeepsPorts.add _ _) step
    obtain ⟨lv, a₈, mul', G₈, step⟩ := grow_bind (KeepsPorts.mul _ _) step
    obtain ⟨q, a₉, give, G₉, step⟩ := grow_bind (Pool.give_ports _ _) step
    cases step
    obtain ⟨⟨r, rfl⟩, reach⟩ := Pool.give_reaches give
    have G' := growth G₁ (growth G₂ (growth G₃ (growth G₄ (growth G₅ (growth G₆ (growth G₇ (growth G₈ G₉)))))))
    refine ⟨⟨growth G G',
      fun y hy => Array.mem_push.mpr (.inl (gives y hy)), openings⟩, fun c hc i hi => ?_⟩
    exact ((Val.mul_feeds (one_add_ne hx add) mul') c hc i hi).move G₉.gates fun j ⟨d, hd, hj⟩ => reach d hd j hj
  case nonempty =>
    obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil (fun e => nonempty (List.length_eq_zero_iff.mp
      (len ▸ List.length_eq_zero_iff.mpr e)))
    exact List.cons_ne_nil _ _
  case selectors =>
    intro x hx
    rcases List.mem_cons.mp (List.of_mem_zip hx).1 with e | e
    · exact .inl e
    · exact .inr (booleans_words bools _ e)
  obtain ⟨⟨G₆, gives₆, openings₆⟩, reach₆⟩ := post
  obtain ⟨top, b₁, -, H₁, r₇⟩ := grow_bind (keepPorts_option _) r₆
  obtain ⟨_, b₂, -, H₂, r₈⟩ := grow_bind (KeepsPorts.mul _ _) r₇
  obtain ⟨pool₂, b₃, take, H₃, r₉⟩ := grow_bind (Pool.take_ports _ _) r₈
  obtain ⟨moved, b₄, -, H₄, r₁₀⟩ := grow_bind (shuffle_ports _ _) r₉
  obtain ⟨values, b₅, -, H₅, done⟩ := grow_bind (keepPorts_list (m := Build) _ fun _ =>
    KeepsPorts.bind (KeepsPorts.assertEq _ _) fun _ => KeepsPorts.pure _) r₁₀
  cases done
  unfold Pool.take at take
  obtain ⟨_, _, -, done⟩ := build_bind take
  cases done
  have H : RecordingGrowth s₆ t := growth H₁ (growth H₂ (growth H₃ (growth H₄ H₅)))
  have H' : RecordingGrowth s₄ t := growth G₅ (growth G₆ H)
  exact ⟨levels, S, leafLevel, s₃, s₄, hlev, sel, mul, growth G₃ (growth G₄ H'), G₄, H', gives₆,
    ⟨cells, openings₆ ▸ rfl⟩, fun c hc i hi => (reach₆ c hc i hi).giveGrow H fun _ => id⟩

/-- One opening of an active tree keeps the openings of the pool and `HeightsReach`, and adds an opening of the tree,
where the entries of its height one-hot are allocated and the fold of a row extends the recording. -/
theorem opening_heights {s t : Builder} {pool : Pool} {tree : Tree} {queries : List Val} {entries : List Entry}
    {rowWords : OneHot} {fold : List Word → Build Val} {out : List Val × Pool}
    (hf : ∀ ws, KeepsPorts (fold ws)) (active : tree.active ≠ .constant 0) (height : OneHotBound tree.height s)
    (h : HeightsReach pool s)
    (run : (opening pool tree queries entries rowWords fold).run s = some (out, t)) :
    (∀ o ∈ pool.openings, o ∈ out.2.openings) ∧ (∃ o ∈ out.2.openings, o.tree = tree) ∧ HeightsReach out.2 t := by
  obtain ⟨levels, S, leafLevel, s₃, s₄, hlev, sel, mul, G, G₄, G', gives, ⟨cells, openings⟩, leaf⟩ :=
    opening_leafLevel hf run
  obtain ⟨levelsEq, bounds⟩ := levels_eq hlev
  have feeds (wide : 2 ≤ tree.height.entries.length) : ∀ x ∈ tree.height.entries, Feeds s₄ x leafLevel := by
    intro x hx
    have two : 2 ≤ levels.length := by rw [levelsEq, List.length_map, List.length_range']; exact wide
    obtain ⟨constants, nd⟩ := levels_distinct List.nodup_range' bounds
    rw [← levelsEq] at constants nd
    exact (((OneHot.select_feeds sel height constants nd two x hx).grow G₄.gates).trans
      (Val.mul_feeds active mul))
  rw [openings]
  refine ⟨fun o ho => Array.mem_push.mpr (.inl ho), ⟨_, Array.mem_push_self, rfl⟩, fun o ho => ?_⟩
  rw [openings] at ho
  rcases Array.mem_push.mp ho with ho | rfl
  · exact fun two x hx c hc i hi => (h o ho two x hx c hc i hi).giveGrow G gives
  · exact fun two x hx c hc i hi => (feeds two x hx c hc i hi).move G'.gates fun j ⟨d, hd, hj⟩ => leaf d hd j hj

end VerifierCircuit.Proof
