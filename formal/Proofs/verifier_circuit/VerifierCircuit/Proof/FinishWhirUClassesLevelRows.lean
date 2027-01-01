module

public import VerifierCircuit.Proof.FinishWhirUClassesLevelBranch
public import VerifierCircuit.Proof.FinishWhirUClassesQueries

/-! # Copy classes of the Merkle openings of WHIR

`OpeningsClasses` states what the Merkle openings keep. The bound of the pool and the walk words grow with the builder.
An opening at query slots of data values with no offset gives rows of data values with no offset. Under it the rows of a
level keep the classes of the input words and a ready queue with no retained challenge (`rowsU_classes`). The dot
product with data values with no offset is a data value with no offset (`computed_dot`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Openings)
attribute [local instance] growthInvariant

/-- The Merkle openings keep the classes of the input words. `bound` is the evidence of the pool and `walk` the
evidence of the activity words and the height entries after entry 0 of the tree of an opening. Both grow with the
builder. An opening at query slots of data values with no offset keeps the sponge and the front and gives rows of data
values with no offset. -/
structure OpeningsClasses (merkle : Openings) (bound : merkle.Pool → Builder → Prop)
    (walk : Builder → Word → Prop) : Prop where
  grow {p : merkle.Pool} {s t : Builder} : bound p s → ForestReady s → RecordingGrowth s t →
    InputClassesKept s t → bound p t
  walkGrow {i : Word} {s t : Builder} : walk s i → ForestReady s → RecordingGrowth s t → InputClassesKept s t →
    walk t i
  default (b : Builder) : bound merkle.default b
  «open» {s : Builder} (tr : Transcript) (pool : merkle.Pool) (tree : Universal.Merkle.Tree) (queries : List Val)
    (rowWords : OneHot) (fold : List Word → Build Val) : ForestReady s → bound pool s →
    (∀ v ∈ tree.active :: tree.height.entries.drop 1, ∀ c ∈ v.cells, ∀ i ∈ c.toList, walk s i) →
    (∀ q ∈ queries, DataValue s q ∧ q.offset = 0) → (∀ ws, KeepsPorts (fold ws)) → (∀ ws, Pins.Quietly (fold ws)) →
    InputWalk s tr (merkle.open pool tree queries rowWords fold)
      (fun r u b => u.sponge = tr.sponge ∧ u.front = tr.front ∧ bound r.2 b ∧ ∀ v ∈ r.1, DataValue b v ∧ v.offset = 0)
  close {s : Builder} (tr : Transcript) (pool : merkle.Pool) (sizes : Universal.Merkle.Sizes) : ForestReady s →
    bound pool s → InputWalk s tr (liftM (merkle.close pool sizes)) (fun p _ b => bound p b)

/-- The dot product with data values with no offset on the right is a data value with no offset. -/
theorem computed_dot {left right : List Val} {s t : Builder} {v : Val} (hs : ForestReady s)
    (hr : ∀ a ∈ right, DataValue s a ∧ a.offset = 0) (run : (dot left right).run s = some (v, t)) :
    DataValue t v ∧ v.offset = 0 := by
  unfold dot at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨_, b⟩, guarded, run⟩ := Option.bind_eq_some_iff.mp run
  have g := (keepPorts_guard _).eq guarded
  refine computed_foldlM _ _ (g.forest hs) (growthInvariant.refl b) ⟨ComputedVal.none rfl, rfl⟩ ?_ run
  rintro ⟨x, y⟩ m a e e' u he ge ⟨ha, za⟩ r
  obtain ⟨hy, zy⟩ := hr y (List.of_mem_zip m).2
  rw [StateT.run_bind] at r
  obtain ⟨⟨p, c⟩, product, r⟩ := Option.bind_eq_some_iff.mp r
  have g₁ := (KeepsPorts.mul x y).eq product
  exact ⟨growthInvariant.trans g₁ ((KeepsPorts.add a p).eq r),
    computed_add (ha.grow he g₁) (computed_mul_right zy (hy.grow hs (growthInvariant.trans g ge)) product) r,
    (add_zero_offsets _ _ za ((mul_offset_zero _ _ (.inr zy)).run product)).run r⟩

/-- The rows of a level at query slots of data values with no offset keep the classes of the input words and a ready
queue with no retained challenge, keep the bound of the pool and give data values with no offset, at any selector of
the tree. -/
theorem rowsU_classes {merkle : Openings} {bound : merkle.Pool → Builder → Prop} {walk : Builder → Word → Prop}
    (h : OpeningsClasses merkle bound walk) (pool : merkle.Pool) (tree : Universal.Merkle.Tree) (positions : List Val)
    (rowWords : OneHot) (fold : List Word → Build Val) {s : Builder} {tr : Transcript}
    (hs : ForestReady s) (queue : QueueReady tr.sponge) (clear : tr.sponge.ground = none) (hp : bound pool s)
    (cells : ∀ v ∈ tree.active :: tree.height.entries.drop 1, ∀ c ∈ v.cells, ∀ i ∈ c.toList, walk s i)
    (hq : ∀ q ∈ positions, DataValue s q ∧ q.offset = 0) (ports : ∀ ws, KeepsPorts (fold ws))
    (quiet : ∀ ws, Pins.Quietly (fold ws)) :
    InputWalk s tr (Universal.Whir.rows merkle pool tree positions rowWords fold)
      (fun r u b => QueueReady u.sponge ∧ u.sponge.ground = none ∧ bound r.2 b ∧
        ∀ v ∈ r.1, DataValue b v ∧ v.offset = 0) := by
  unfold Universal.Whir.rows
  refine InputWalk.switched hs (fun a => Mux.prod_classes (fun x y => Mux.list_classes
      (fun x y => Mux.val_ports x _ y) (fun x y => Pins.Mux.val_quiet x _ y) x y) (fun x _ => ClassAction.pure x) a _)
    (fun tr' e => (h.open tr' pool tree positions rowWords fold hs hp cells hq ports quiet).imp
      fun _ _ _ _ ⟨sp, _, hb, hv⟩ => ⟨by rw [sp, e]; exact queue, by rw [sp, e]; exact clear, hb, hv⟩)
    (fun _ _ _ _ => id) (fun _ => ⟨queue, clear, hp, fun v m => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; exact ⟨ComputedVal.none rfl, rfl⟩⟩) ?_
  rintro one - ⟨vals, p⟩ v c sp d y t u g ⟨q, -, hb, hv⟩ hsp hy eu
  obtain ⟨qs, cs⟩ := mux_queue q clear hsp
  have hc := g.forest hs
  obtain ⟨gd, kd⟩ := ClassAction.quiet (Mux.sponge_ports _ _ _) (Pins.Mux.sponge_quiet _ _ _) hc hsp
  have hd := gd.forest hc
  obtain ⟨y₁, y₂, e, first, second, rfl⟩ := Mux.prod_run hy
  obtain ⟨ge, ke, outs⟩ := (Mux.list_data (on := vals) (keep := positions.map fun _ => Val.constant 0) hd
    fun a ma k mk b hb' gb => InputRun.quiet hb' (mux_ports _ _ _) (Pins.mux_quiet _ _ _) fun r => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mk
      exact computed_mux hb' ((hv a ma).1.grow hc (growthInvariant.trans gd gb)) (hv a ma).2
        (ComputedVal.none rfl) rfl r).run first
  cases second
  exact ⟨eu ▸ qs, eu ▸ cs, h.grow (h.grow hb hc gd fun j _ => kd j) hd ge ke, outs⟩

end VerifierCircuit.Proof
