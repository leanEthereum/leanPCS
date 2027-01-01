module

public import VerifierCircuit.Proof.PoolKept
public import VerifierCircuit.Proof.LeafClaimsRecords
import LeanPcs.Field

open LeanPCS

/-! # The close of the pool records

`Pool.close` succeeds from each allocated builder whose pool has a plan, and the closed pool has cells
(`pool_records`).

The units, the free claims and the sinks of a plan add records and cells with no copy (`units_replay`,
`freeClaims_replay`, `sinks_replay`). `Grown` holds the records that they add with their hints and the unit cells with
their nodes, at each assignment that agrees with the builder. The index and the level of each claim of the close are
values of `K`, so the guard of `Claim.record` passes while the cell zero is the constant zero
(`LeafClaims.record_replay`). `PoolForward` reads the same steps on the honest values.
-/

@[expose] public section

namespace VerifierCircuit.Proof.HashPool

open Spec.Field Spec.Keccak Spec.VerifierCircuit
open LeanPCS.Spec.VerifierCircuit.Universal.Merkle (Hint UnitCells Sizes plan)

-- `KeepsPorts` below states that a step keeps the constant zero.
attribute [local instance high] LeafClaims.zeroInvariant

private theorem _root_.VerifierCircuit.Proof.Replay.zero {α : Type} {s : Builder} {f : Build α}
    {P : α → Builder → Prop} (h : Replay s f P) (keeps : KeepsPorts f) (zero : s.constants[(0 : UInt64)]? = some 0) :
    Replay s f (fun a t => P a t ∧ t.constants[(0 : UInt64)]? = some 0) :=
  let ⟨a, t, run, ht, e, hp⟩ := h
  ⟨a, t, run, ht, e, hp, keeps.eq run zero⟩

private theorem _root_.VerifierCircuit.Proof.Replay.bindRun {α β : Type} {s : Builder} {f : Build α}
    {g : α → Build β} {x : α} {Q : β → Builder → Prop} (run : f.run s = some (x, s)) (h : Replay s (g x) Q) :
    Replay s (f >>= g) Q :=
  let ⟨y, t, r, rest⟩ := h
  ⟨y, t, by simp [StateT.run_bind, run, r], rest⟩

private theorem _root_.VerifierCircuit.Proof.Records.bindRun {α β : Type} {s : Builder} {f : Build α}
    {g : α → Build β} {x : α} {Q : β → Builder → Prop} (run : f.run s = some (x, s)) (h : Records s (g x) Q) :
    Records s (f >>= g) Q :=
  let ⟨y, t, r, rest⟩ := h
  ⟨y, t, by simp [StateT.run_bind, run, r], rest⟩

private theorem _root_.VerifierCircuit.Proof.Replay.vector {n : Nat} {α β : Type} {f : α → Build β}
    {xs : Vector α n} {s : Builder} {P : List β → Builder → Prop} (h : Replay s (xs.toList.mapM f) P) :
    Replay s (xs.mapM f) (fun ys u => P ys.toList u) := by
  obtain ⟨ys, t, he, ht, st, hp⟩ := h
  have eq : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl
  rw [← eq] at he
  simp only [StateT.run_map] at he
  cases r : (xs.mapM f).run s with
  | none => simp [r] at he
  | some z =>
    obtain ⟨zs, t'⟩ := z
    simp only [r] at he
    cases he
    exact ⟨zs, t', r, ht, st, hp⟩

private theorem _root_.VerifierCircuit.Proof.Replay.foldlM {α β : Type} (f : β → α → Build β)
    (I : List α → β → Builder → Prop)
    (step : ∀ pre x b t, Allocated t → I pre b t → Replay t (f b x) (I (pre ++ [x]))) :
    ∀ (xs pre : List α) {b : β} {s : Builder}, Allocated s → I pre b s → Replay s (xs.foldlM f b) (I (pre ++ xs))
  | [], pre, b, s, hs, h => by simpa using Replay.pure hs h
  | x :: xs, pre, b, s, hs, h => by
    rw [List.foldlM_cons]
    exact (step pre x b s hs h).bind fun c t ht _ hc => by
      simpa using Replay.foldlM f I step xs (pre ++ [x]) ht hc

private theorem digest_map (w : Word → UInt64) (d : Digest) : d.map w = #v[w d[0], w d[1], w d[2], w d[3]] :=
  Vector.ext fun j hj => by
    rw [Vector.getElem_map]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- The hint of the record of a claim holds the digest and limb 0 of the index and of the level. -/
private theorem record_hint {w : Word → UInt64} {c : Universal.Merkle.Claim} {r : Val × Val}
    (h : valPair w r = (E.ofLimbs (K.ofLane (w c.digest[0])) (K.ofLane (w c.digest[1])) (K.ofLane (w c.digest[2])),
      E.ofLimbs (K.ofLane (w c.digest[3])) (eval w c.index).c0 (eval w c.level).c0)) :
    hintOf (eval w r.1, eval w r.2) = ⟨c.digest.map w, (eval w c.index).c0.lane, (eval w c.level).c0.lane⟩ := by
  rw [show (eval w r.1, eval w r.2) = valPair w r from rfl, h, digest_map]
  rfl

private theorem mulGen_replay {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    {i : Word} (hi : i < s.values.size) :
    Replay s ((Val.ofWord i).mul (.constant gen)) (fun v t => ValBound v t ∧ LeafClaims.InK v ∧
      (∀ w, Agrees w t → (eval w v).c0 = K.ofLane (w i) * g) ∧ t.constants[(0 : UInt64)]? = some 0) :=
  (((mul_value hs _ _ (ofWord_bound hs hi) (constant_bound _ _)).zero (keepPorts_mul _ _) zero).withRunFact
    fun _ _ run => (((LeafClaims.InK.ofWord i).mul (LeafClaims.InK.constant ⟨rfl, rfl⟩)).run zero run).2).imp
    fun _ t ht _ ⟨⟨⟨hv, val⟩, z⟩, k⟩ => ⟨hv, k, fun w hw => by
      rw [val w hw, ofWord_eval w (base_reads ht hw).1, eval_constant, show gen = ofK g from rfl,
        ← LeanPcs.Field.ofK_mul]
      rfl, z⟩

private theorem addOne_run (v : Val) (s : Builder) :
    (v.add (.constant 1)).run s = some (⟨v.cells, v.offset + 1⟩, s) := by
  obtain ⟨c, k⟩ := v
  cases c <;> rfl

private theorem addOne_eval (w : Word → UInt64) (v : Val) :
    (eval w ⟨v.cells, v.offset + 1⟩).c0.lane = (eval w v).c0.lane ^^^ 1 := by
  simp only [eval, ← add_assoc]
  rfl

/-- The records `rs` have cells in `t`, and each assignment that agrees with `t` reads the hints `hs` from them. -/
def Hinted (rs : List (Val × Val)) (hs : List Hint) (t : Builder) : Prop :=
  (∀ r ∈ rs, PackedBound r t) ∧ ∀ w, Agrees w t → rs.map (fun r => hintOf (eval w r.1, eval w r.2)) = hs

/-- The unit cells `us` are in `t`, and each assignment that agrees with `t` reads the nodes `ns` from them. -/
def UnitsAt (us : List UnitCells) (ns : List Universal.Merkle.Node) (t : Builder) : Prop :=
  (∀ u ∈ us, Bounded u.children[0] t ∧ Bounded u.children[1] t ∧ u.index < t.values.size ∧
    u.level < t.values.size) ∧ ∀ w, Agrees w t → us.map (unitNode w) = ns.map nodeModel

/-- The pool `q` is `p` with given records of the hints `gives`, taken records of the hints `takes` and units of the
nodes `nodes` added at the end. -/
structure Grown (p q : Universal.Merkle.Pool) (gives takes : List Hint) (nodes : List Universal.Merkle.Node)
    (t : Builder) : Prop where
  gives : ∃ rs, q.gives.toList = p.gives.toList ++ rs ∧ Hinted rs gives t
  takes : ∃ rs, q.takes.toList = p.takes.toList ++ rs ∧ Hinted rs takes t
  units : ∃ us, q.units.toList = p.units.toList ++ us ∧ UnitsAt us nodes t
  openings : q.openings = p.openings

private theorem Hinted.keep {rs : List (Val × Val)} {hs : List Hint} {s t : Builder} (h : Hinted rs hs s)
    (k : Keeps s t) : Hinted rs hs t :=
  ⟨fun r hr => (h.1 r hr).grow k.size, fun w hw => h.2 w (k.agrees hw)⟩

private theorem Hinted.append {rs rs' : List (Val × Val)} {hs hs' : List Hint} {t : Builder} (h : Hinted rs hs t)
    (h' : Hinted rs' hs' t) : Hinted (rs ++ rs') (hs ++ hs') t :=
  ⟨fun r hr => (List.mem_append.mp hr).elim (h.1 r) (h'.1 r), fun w hw => by rw [List.map_append, h.2 w hw, h'.2 w hw]⟩

private theorem UnitsAt.keep {us : List UnitCells} {ns : List Universal.Merkle.Node} {s t : Builder}
    (h : UnitsAt us ns s) (k : Keeps s t) : UnitsAt us ns t :=
  ⟨fun u hu => let ⟨a, b, c, d⟩ := h.1 u hu; ⟨a.grow k.size, b.grow k.size, c.trans_le k.size, d.trans_le k.size⟩,
    fun w hw => h.2 w (k.agrees hw)⟩

private theorem UnitsAt.append {us us' : List UnitCells} {ns ns' : List Universal.Merkle.Node} {t : Builder}
    (h : UnitsAt us ns t) (h' : UnitsAt us' ns' t) : UnitsAt (us ++ us') (ns ++ ns') t :=
  ⟨fun u hu => (List.mem_append.mp hu).elim (h.1 u) (h'.1 u), fun w hw => by
    rw [List.map_append, List.map_append, h.2 w hw, h'.2 w hw]⟩

private theorem Grown.start (p : Universal.Merkle.Pool) (t : Builder) : Grown p p [] [] [] t :=
  ⟨⟨[], by simp, by simp [Hinted]⟩, ⟨[], by simp, by simp [Hinted]⟩, ⟨[], by simp, by simp [UnitsAt]⟩, rfl⟩

private theorem Grown.keep {p q : Universal.Merkle.Pool} {G T : List Hint} {N : List Universal.Merkle.Node}
    {s t : Builder} (h : Grown p q G T N s) (k : Keeps s t) : Grown p q G T N t :=
  let ⟨⟨gs, eg, hg⟩, ⟨ts, et, ht⟩, ⟨us, eu, hu⟩, eo⟩ := h
  ⟨⟨gs, eg, hg.keep k⟩, ⟨ts, et, ht.keep k⟩, ⟨us, eu, hu.keep k⟩, eo⟩

private theorem Grown.push {p q q' : Universal.Merkle.Pool} {G T G' T' : List Hint}
    {N N' : List Universal.Merkle.Node} {t : Builder} {gs ts : List (Val × Val)} {us : List UnitCells}
    (h : Grown p q G T N t) (eg : q'.gives.toList = q.gives.toList ++ gs)
    (et : q'.takes.toList = q.takes.toList ++ ts) (eu : q'.units.toList = q.units.toList ++ us)
    (eo : q'.openings = q.openings) (hg : Hinted gs G' t) (ht : Hinted ts T' t) (hu : UnitsAt us N' t) :
    Grown p q' (G ++ G') (T ++ T') (N ++ N') t :=
  let ⟨⟨gs₀, eg₀, hg₀⟩, ⟨ts₀, et₀, ht₀⟩, ⟨us₀, eu₀, hu₀⟩, eo₀⟩ := h
  ⟨⟨gs₀ ++ gs, by rw [eg, eg₀, List.append_assoc], hg₀.append hg⟩,
    ⟨ts₀ ++ ts, by rw [et, et₀, List.append_assoc], ht₀.append ht⟩,
    ⟨us₀ ++ us, by rw [eu, eu₀, List.append_assoc], hu₀.append hu⟩, eo.trans eo₀⟩

private theorem Grown.give {p q : Universal.Merkle.Pool} {G T : List Hint} {N : List Universal.Merkle.Node}
    {t : Builder} {g : Val × Val} {x : Hint} (h : Grown p q G T N t) (hg : Hinted [g] [x] t) :
    Grown p {q with gives := q.gives.push g} (G ++ [x]) T N t := by
  simpa using h.push (q' := {q with gives := q.gives.push g}) (gs := [g]) (ts := []) (us := []) (T' := [])
    (N' := []) (by simp) (by simp) (by simp) rfl hg ⟨by simp, fun _ _ => rfl⟩ ⟨by simp, fun _ _ => rfl⟩

private theorem Grown.take {p q : Universal.Merkle.Pool} {G T : List Hint} {N : List Universal.Merkle.Node}
    {t : Builder} {g : Val × Val} {x : Hint} (h : Grown p q G T N t) (hg : Hinted [g] [x] t) :
    Grown p {q with takes := q.takes.push g} G (T ++ [x]) N t := by
  simpa using h.push (q' := {q with takes := q.takes.push g}) (gs := []) (ts := [g]) (us := []) (G' := [])
    (N' := []) (by simp) (by simp) (by simp) rfl ⟨by simp, fun _ _ => rfl⟩ hg ⟨by simp, fun _ _ => rfl⟩

private theorem bound_append {xs ys : Array (Val × Val)} {rs : List (Val × Val)} {t : Builder}
    (e : ys.toList = xs.toList ++ rs) (hx : ∀ r ∈ xs, PackedBound r t) (hr : ∀ r ∈ rs, PackedBound r t) :
    ∀ r ∈ ys, PackedBound r t := fun r h => by
  rw [Array.mem_def, e] at h
  exact (List.mem_append.mp h).elim (fun h => hx r (Array.mem_def.mpr h)) (hr r)

/-- The records of a grown pool have cells. -/
theorem Grown.bound {p q : Universal.Merkle.Pool} {G T : List Hint} {N : List Universal.Merkle.Node} {t : Builder}
    (h : Grown p q G T N t) (bound : PoolBound p t) : PoolBound q t :=
  let ⟨⟨_, eg, hg⟩, ⟨_, et, ht⟩, _, _⟩ := h
  ⟨bound_append eg bound.1 hg.1, bound_append et bound.2 ht.1⟩

/-- A grown pool with `sizes.units` new units is closed in each larger builder. -/
theorem Grown.closed {p q : Universal.Merkle.Pool} {G T : List Hint} {N : List Universal.Merkle.Node}
    {sizes : Sizes} {t u : Builder} (h : Grown p q G T N t) (bound : PoolBound p t)
    (tu : t.values.size ≤ u.values.size) (len : N.length = sizes.units) : Closed p sizes q u := by
  obtain ⟨⟨r1, r2⟩, ⟨us, eu, hb, hv⟩⟩ := And.intro (h.bound bound) h.units
  refine ⟨⟨fun r hr => (r1 r hr).grow tu, fun r hr => (r2 r hr).grow tu⟩, h.openings,
    ⟨us, eu, ?_, fun x hx => ?_⟩⟩
  · simpa [len] using congrArg List.length (hv _ fun _ _ => rfl)
  · obtain ⟨a, b, c, d⟩ := hb x hx
    exact ⟨a.grow tu, b.grow tu, c.trans_le tu, d.trans_le tu⟩

/-- The hints of a grown pool are the hints of `p` followed by the added hints. -/
theorem Grown.hints {p q : Universal.Merkle.Pool} {G T : List Hint} {N : List Universal.Merkle.Node} {s t : Builder}
    (h : Grown p q G T N t) (bound : PoolBound p s) (k : Keeps s t) :
    hintsAt t q.gives = hintsAt s p.gives ++ G ∧ hintsAt t q.takes = hintsAt s p.takes ++ T := by
  obtain ⟨⟨gs, eg, hg⟩, ⟨ts, et, ht⟩, _, _⟩ := h
  have old (rs : Array (Val × Val)) (hr : ∀ r ∈ rs, PackedBound r s) : hintsAt t rs = hintsAt s rs :=
    List.map_congr_left fun r hr' => by
      have hr := hr r (Array.mem_def.mpr hr')
      rw [eval_agrees hr.1 (k.agrees fun _ _ => rfl), eval_agrees hr.2 (k.agrees fun _ _ => rfl)]
  constructor
  · rw [← old p.gives bound.1, ← hg.2 _ fun _ _ => rfl]
    simp [hintsAt, eg]
  · rw [← old p.takes bound.2, ← ht.2 _ fun _ _ => rfl]
    simp [hintsAt, et]

private theorem children_replay {s : Builder} (hs : Allocated s) (children : Vector Digest256 2) :
    Replay s (children.mapM (·.mapM Word.free))
      (fun cs t => Named children[0] cs[0] t ∧ Named children[1] cs[1] t) := by
  refine (Replay.vector (replay_list (p := fun a b t => Named a b t) (fun a _ h => frees_replay a h)
    (fun e h => ⟨fun i hi => (h.1 i hi).trans_le e.size, fun w hw => h.2 w (e.agrees hw)⟩) _ hs)).imp
    fun cs t _ _ h => ⟨?_, ?_⟩
  · simpa using h.get (i := 0) (by simp) (by simp)
  · simpa using h.get (i := 1) (by simp) (by simp)

/-- The hash and the three records of a unit whose cells hold the node `n`. -/
private theorem unitRecords_replay {t : Builder} (ht : Allocated t) (zero : t.constants[(0 : UInt64)]? = some 0)
    {p q : Universal.Merkle.Pool} {G T : List Hint} {N : List Universal.Merkle.Node} (h : Grown p q G T N t)
    {n : Universal.Merkle.Node} {cs : Vector Digest 2} {i l : Word} {child below : Val}
    (c₀ : Named n.children[0] cs[0] t) (c₁ : Named n.children[1] cs[1] t) (hi : i < t.values.size ∧ Names n.index i t)
    (hl : l < t.values.size ∧ Names n.level l t) (bc : ValBound child t) (kc : LeafClaims.InK child)
    (vc : ∀ w, Agrees w t → (eval w child).c0 = K.ofLane (w i) * g) (bb : ValBound below t)
    (kb : LeafClaims.InK below) (vb : ∀ w, Agrees w t → (eval w below).c0 = K.ofLane (w l) * g) :
    Replay t (do
        let d ← Merkle.hash (cs[0].toList ++ cs[1].toList)
        let x ← (⟨d, .ofWord i, .ofWord l⟩ : Universal.Merkle.Claim).record
        let x₁ ← (⟨cs[0], child, below⟩ : Universal.Merkle.Claim).record
        let c ← child.add (.constant 1)
        let x₂ ← (⟨cs[1], c, below⟩ : Universal.Merkle.Claim).record
        pure { q with gives := q.gives.push x, takes := (q.takes.push x₁).push x₂,
                      units := q.units.push ⟨cs, i, l⟩ })
      (fun q' u => Grown p q' (G ++ [n.claims.1]) (T ++ [n.claims.2.1, n.claims.2.2]) (N ++ [n]) u ∧
        u.constants[(0 : UInt64)]? = some 0) := by
  refine ((pair_replay ht cs[0] cs[1] c₀.1 c₁.1).zero (merkleHash_ports _) zero).bind fun d u₁ h₁ e₁ ⟨hd, z₁⟩ => ?_
  refine (LeafClaims.record_replay (c := ⟨d, .ofWord i, .ofWord l⟩) h₁ z₁ hd.1
    (ofWord_bound h₁ (hi.1.trans_le e₁.size)) (ofWord_bound h₁ (hl.1.trans_le e₁.size)) (.ofWord i) (.ofWord l)).bind
    fun g u₂ h₂ e₂ ⟨bg, z₂, vg⟩ => ?_
  have e₀₂ := e₁.trans e₂
  refine (LeafClaims.record_replay (c := ⟨cs[0], child, below⟩) h₂ z₂ (Bounded.lift c₀.1 e₀₂) (bc.lift e₀₂)
    (bb.lift e₀₂) kc kb).bind fun lt u₃ h₃ e₃ ⟨bl, z₃, vl⟩ => ?_
  refine Replay.bindRun (addOne_run child u₃) ?_
  have e₀₃ := e₀₂.trans e₃
  refine (LeafClaims.record_replay (c := ⟨cs[1], ⟨child.cells, child.offset + 1⟩, below⟩) h₃ z₃
    (Bounded.lift c₁.1 e₀₃) (fun x hx => bc x hx |>.lift e₀₃) (bb.lift e₀₃)
    ((kc.add (.constant ⟨rfl, rfl⟩)).run z₃ (addOne_run child u₃)).2 kb).bind fun rt u₄ h₄ e₄ ⟨br, z₄, vr⟩ => ?_
  have e₀₄ := e₀₃.trans e₄
  have index (w) (hw : Agrees w u₄) : w i = n.index ∧ w l = n.level :=
    ⟨hi.2 w (e₀₄.agrees hw), hl.2 w (e₀₄.agrees hw)⟩
  refine Replay.pure h₄ ⟨(h.keep e₀₄.keeps).push (gs := [g]) (ts := [lt, rt]) (us := [⟨cs, i, l⟩])
    (by simp) (by simp) (by simp) rfl ⟨?_, fun w hw => ?_⟩ ⟨?_, fun w hw => ?_⟩ ⟨?_, fun w hw => ?_⟩, z₄⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact bg.grow (e₃.trans e₄).size
  · have here : Agrees (hints t) t := fun _ _ => rfl
    simp only [List.map_cons, List.map_nil, record_hint (vg w ((e₃.trans e₄).agrees hw)),
      hd.2 w ((e₂.trans (e₃.trans e₄)).agrees hw), c₀.2 _ here, c₁.2 _ here, ofWord_eval w (base_reads h₄ hw).1,
      (index w hw).1, (index w hw).2]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨bl.grow e₄.size, br⟩
  · have a := e₀₄.agrees hw
    simp only [List.map_cons, List.map_nil, record_hint (vl w (e₄.agrees hw)), record_hint (vr w hw), addOne_eval,
      vc w a, vb w a, c₀.2 w a, c₁.2 w a, (index w hw).1, (index w hw).2]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact ⟨Bounded.lift c₀.1 e₀₄, Bounded.lift c₁.1 e₀₄, hi.1.trans_le e₀₄.size, hl.1.trans_le e₀₄.size⟩
  · have a := e₀₄.agrees hw
    simp only [List.map_cons, List.map_nil, unitNode, nodeModel, c₀.2 w a, c₁.2 w a, (index w hw).1,
      (index w hw).2]

/-- One unit adds the give of its node, the takes of its two children and its cells. -/
private theorem unit_replay {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    {p q : Universal.Merkle.Pool} {G T : List Hint} {N : List Universal.Merkle.Node} (h : Grown p q G T N s)
    (n : Universal.Merkle.Node) :
    Replay s (q.unit n) (fun q' t => Grown p q' (G ++ [n.claims.1]) (T ++ [n.claims.2.1, n.claims.2.2]) (N ++ [n]) t ∧
      t.constants[(0 : UInt64)]? = some 0) := by
  unfold Universal.Merkle.Pool.unit Universal.Merkle.Pool.give Universal.Merkle.Pool.take
  simp only [bind_assoc, pure_bind]
  refine ((children_replay hs n.children).zero (keepPorts_vec _ fun _ => keepPorts_vec _ fun _ => keepPorts_free _)
    zero).bind fun cs t₁ h₁ e₁ ⟨⟨c₀, c₁⟩, z₁⟩ => ?_
  refine ((free_replay h₁ n.index).zero (keepPorts_free _) z₁).bind fun i t₂ h₂ e₂ ⟨hi, z₂⟩ => ?_
  refine ((free_replay h₂ n.level).zero (keepPorts_free _) z₂).bind fun l t₃ h₃ e₃ ⟨hl, z₃⟩ => ?_
  refine (mulGen_replay h₃ z₃ (hi.1.trans_le e₃.size)).bind fun child t₄ h₄ e₄ ⟨bc, kc, vc, z₄⟩ => ?_
  refine (mulGen_replay h₄ z₄ (hl.1.trans_le e₄.size)).bind fun below t₅ h₅ e₅ ⟨bb, kb, vb, z₅⟩ => ?_
  have e₃₅ := e₄.trans e₅
  have e₂₅ := e₃.trans e₃₅
  have named {n : Nat} {xs : Vector UInt64 n} {ys : Vector Word n} (h : Named xs ys t₁) : Named xs ys t₅ :=
    ⟨fun x hx => (h.1 x hx).trans_le (e₂.trans e₂₅).size, fun w hw => h.2 w ((e₂.trans e₂₅).agrees hw)⟩
  exact unitRecords_replay h₅ z₅ (h.keep (e₁.trans (e₂.trans e₂₅)).keeps) (named c₀) (named c₁)
    ⟨hi.1.trans_le e₂₅.size, fun w hw => hi.2 w (e₂₅.agrees hw)⟩
    ⟨hl.1.trans_le e₃₅.size, fun w hw => hl.2 w (e₃₅.agrees hw)⟩ (bc.lift e₅) kc
    (fun w hw => vc w (e₅.agrees hw)) bb kb vb

/-- A free claim adds a given record with its hint. -/
private theorem freeClaim_replay {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    {p q : Universal.Merkle.Pool} {G T : List Hint} {N : List Universal.Merkle.Node} (h : Grown p q G T N s)
    (hint : Hint) :
    Replay s (q.free hint) (fun q' t => Grown p q' (G ++ [hint]) T N t ∧ t.constants[(0 : UInt64)]? = some 0) := by
  unfold Universal.Merkle.Pool.free Universal.Merkle.Pool.give
  refine ((frees_replay hint.digest hs).zero (keepPorts_vec _ fun _ => keepPorts_free _) zero).bind
    fun d t₁ h₁ e₁ ⟨hd, z₁⟩ => ?_
  refine ((free_replay h₁ hint.index).zero (keepPorts_free _) z₁).bind fun i t₂ h₂ e₂ ⟨hi, z₂⟩ => ?_
  refine ((free_replay h₂ hint.level).zero (keepPorts_free _) z₂).bind fun l t₃ h₃ e₃ ⟨hl, z₃⟩ => ?_
  refine (LeafClaims.record_replay (c := ⟨d, .ofWord i, .ofWord l⟩) h₃ z₃ (Bounded.lift hd.1 (e₂.trans e₃))
    (ofWord_bound h₃ (hi.1.trans_le e₃.size)) (ofWord_bound h₃ hl.1) (.ofWord i) (.ofWord l)).bind
    fun g t₄ h₄ e₄ ⟨bg, z₄, vg⟩ => ?_
  refine Replay.pure h₄ ⟨(h.keep (e₁.trans (e₂.trans (e₃.trans e₄))).keeps).give ⟨by simpa using bg,
    fun w hw => ?_⟩, z₄⟩
  have a₃ := e₄.agrees hw
  simp only [List.map_cons, List.map_nil, record_hint (vg w hw), hd.2 w ((e₂.trans e₃).agrees a₃),
    ofWord_eval w (base_reads h₄ hw).1, hi.2 w (e₃.agrees a₃), hl.2 w a₃]
  rfl

/-- A sink adds a taken record with its hint at the level word zero. -/
private theorem sink_replay {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    {p q : Universal.Merkle.Pool} {G T : List Hint} {N : List Universal.Merkle.Node} (h : Grown p q G T N s)
    (hint : Hint) :
    Replay s (q.sink hint)
      (fun q' t => Grown p q' G (T ++ [{hint with level := 0}]) N t ∧ t.constants[(0 : UInt64)]? = some 0) := by
  unfold Universal.Merkle.Pool.sink Universal.Merkle.Pool.take
  refine ((frees_replay hint.digest hs).zero (keepPorts_vec _ fun _ => keepPorts_free _) zero).bind
    fun d t₁ h₁ e₁ ⟨hd, z₁⟩ => ?_
  refine ((free_replay h₁ hint.index).zero (keepPorts_free _) z₁).bind fun i t₂ h₂ e₂ ⟨hi, z₂⟩ => ?_
  refine (LeafClaims.record_replay (c := ⟨d, .ofWord i, .constant 0⟩) h₂ z₂ (Bounded.lift hd.1 e₂)
    (ofWord_bound h₂ hi.1) (constant_bound _ _) (.ofWord i) (.constant ⟨rfl, rfl⟩)).bind
    fun g t₃ h₃ e₃ ⟨bg, z₃, vg⟩ => ?_
  refine Replay.pure h₃ ⟨(h.keep (e₁.trans (e₂.trans e₃)).keeps).take ⟨by simpa using bg, fun w hw => ?_⟩, z₃⟩
  have a₂ := e₃.agrees hw
  simp only [List.map_cons, List.map_nil, record_hint (vg w hw), hd.2 w (e₂.agrees a₂),
    ofWord_eval w (base_reads h₃ hw).1, hi.2 w a₂, eval_constant]
  rfl

/-- The units of a plan add their gives, their takes and their cells to the pool. -/
theorem units_replay {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    (p : Universal.Merkle.Pool) (units : List Universal.Merkle.Node) :
    Replay s (units.foldlM Universal.Merkle.Pool.unit p)
      (fun q t => Grown p q (unitGives units) (unitTakes units) units t ∧ t.constants[(0 : UInt64)]? = some 0) := by
  simpa using Replay.foldlM Universal.Merkle.Pool.unit
    (fun pre q t => Grown p q (unitGives pre) (unitTakes pre) pre t ∧ t.constants[(0 : UInt64)]? = some 0)
    (fun pre x _ _ ht ⟨g, z⟩ => (unit_replay ht z g x).imp fun _ _ _ _ h => by
      simpa [unitGives, unitTakes] using h) units [] hs ⟨Grown.start p s, zero⟩

/-- The free claims of a plan add their given records to the pool. -/
theorem freeClaims_replay {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    {p q : Universal.Merkle.Pool} {G T : List Hint} {N : List Universal.Merkle.Node} (h : Grown p q G T N s)
    (frees : List Hint) :
    Replay s (frees.foldlM Universal.Merkle.Pool.free q)
      (fun q' t => Grown p q' (G ++ frees) T N t ∧ t.constants[(0 : UInt64)]? = some 0) := by
  simpa using Replay.foldlM Universal.Merkle.Pool.free
    (fun pre q' t => Grown p q' (G ++ pre) T N t ∧ t.constants[(0 : UInt64)]? = some 0)
    (fun pre x _ _ ht ⟨g, z⟩ => (freeClaim_replay ht z g x).imp fun _ _ _ _ h => by simpa using h)
    frees [] hs ⟨by simpa using h, zero⟩

/-- The sinks of a plan add their taken records at the level word zero to the pool. -/
theorem sinks_replay {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    {p q : Universal.Merkle.Pool} {G T : List Hint} {N : List Universal.Merkle.Node} (h : Grown p q G T N s)
    (sinks : List Hint) :
    Replay s (sinks.foldlM Universal.Merkle.Pool.sink q)
      (fun q' t => Grown p q' G (T ++ sinks.map fun h => {h with level := 0}) N t ∧
        t.constants[(0 : UInt64)]? = some 0) := by
  simpa using Replay.foldlM Universal.Merkle.Pool.sink
    (fun pre q' t => Grown p q' G (T ++ pre.map fun h => {h with level := 0}) N t ∧
      t.constants[(0 : UInt64)]? = some 0)
    (fun pre x _ _ ht ⟨g, z⟩ => (sink_replay ht z g x).imp fun _ _ _ _ h => by simpa using h)
    sinks [] hs ⟨by simpa using h, zero⟩

/-- `Hint.of` reads the hints of the records at the values of the builder and keeps the builder. -/
theorem hints_run (s : Builder) (rs : Array (Val × Val)) :
    (rs.toList.mapM Universal.Merkle.Hint.of).run s = some (hintsAt s rs, s) := by
  unfold hintsAt
  induction rs.toList with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.mapM_cons, StateT.run_bind, List.map_cons]
    rw [show (Universal.Merkle.Hint.of r).run s =
      some (hintOf (eval (s.values[·]!) r.1, eval (s.values[·]!) r.2), s) from rfl]
    simp [ih]

/-- The close of a pool with a plan succeeds and gives a closed pool. -/
theorem pool_records {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    (p : Universal.Merkle.Pool) (sizes : Sizes) (bound : PoolBound p s)
    (planned : (plan sizes p.nodes.toList (hintsAt s p.gives) (hintsAt s p.takes)).isSome) :
    Records s (p.close sizes) (Closed p sizes) := by
  obtain ⟨⟨units, frees, sinks⟩, hplan⟩ := Option.isSome_iff_exists.mp planned
  obtain ⟨hu, -, -, -, perm⟩ := plan_spec hplan
  unfold Universal.Merkle.Pool.close
  refine Records.bindRun (hints_run s p.gives) (Records.bindRun (hints_run s p.takes)
    (Records.bindRun (congrArg (fun o => (liftM o : Build _).run s) hplan) ?_))
  refine (units_replay hs zero p units).records.bind fun q₁ t₁ h₁ s₁ ⟨g₁, z₁⟩ => ?_
  refine (freeClaims_replay h₁ z₁ g₁ frees).records.bind fun q₂ t₂ h₂ s₂ ⟨g₂, z₂⟩ => ?_
  refine (sinks_replay h₂ z₂ g₂ sinks).records.bind fun q₃ t₃ h₃ s₃ ⟨g₃, _⟩ => ?_
  have old : PoolBound p t₃ :=
    ⟨fun r hr => (bound.1 r hr).grow (by omega), fun r hr => (bound.2 r hr).grow (by omega)⟩
  have b₃ := g₃.bound old
  have len : (hintsAt t₃ q₃.gives).length = (hintsAt t₃ q₃.takes).length := by
    have e := g₃.hints old (Keeps.refl t₃)
    have := perm.length_eq
    rw [e.1, e.2]
    simp only [hintsAt, List.length_append, List.length_map] at this ⊢
    omega
  obtain ⟨dest, hdest⟩ := Option.isSome_iff_exists.mp (matching_isSome len)
  refine Records.bindRun (hints_run t₃ q₃.gives) (Records.bindRun (hints_run t₃ q₃.takes)
    (Records.bindRun (congrArg (fun o => (liftM o : Build _).run t₃) hdest) ?_))
  refine (shuffle_records h₃ _ dest fun r hr => b₃.1 r (Array.mem_def.mpr hr)).bind
    fun ys t₄ h₄ s₄ ⟨_, yb, yc⟩ => ?_
  refine (Records.loop (ys.zip q₃.takes.toList) PUnit.unit _ (fun _ _ _ => True) h₄ trivial
    fun pre x rest _ q hxs hq sq _ => ?_).bind fun _ t₅ h₅ s₅ _ =>
      Records.pure h₅ (g₃.closed old (by omega) (by simpa using hu))
  obtain ⟨y, k⟩ := x
  have mem : (y, k) ∈ ys.zip q₃.takes.toList := by simp [hxs]
  have hy := (yb y (List.of_mem_zip mem).1).grow sq
  have hk := (b₃.2 k (Array.mem_def.mpr (List.of_mem_zip mem).2)).grow (s₄.trans sq)
  refine (assertEq_records hq hy.1 hk.1 (.inr (.inl (yc y (List.of_mem_zip mem).1).1))).bind
    fun _ q' hq' sq' _ => ?_
  exact (assertEq_records hq' (valBound_grow hy.2 sq') (valBound_grow hk.2 sq')
    (.inr (.inl (yc y (List.of_mem_zip mem).1).2))).bind fun _ _ hq'' _ _ => Records.pure hq'' ⟨_, rfl, trivial⟩

end VerifierCircuit.Proof.HashPool
