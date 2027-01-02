module

public import VerifierCircuit.Proof.PoolRecords

/-! # The honest witness satisfies the closed pool

When the openings and the units of a pool fit its sizes (`PlanFits`), `Pool.close` succeeds on the values of the
builder, and each assignment that agrees with the values that it writes satisfies the closed pool (`pool_forward`).
Its units are the units of the plan, the units of the openings first.

The units, the free claims and the sinks replay with no copy (`PoolRecords`). The hints of the given records are a
permutation of the hints of the taken records (`plan_spec`), so `matching` gives a permutation of the positions that
sends each give to a take with its hint (`matching_spec`). The shuffle places each give at its position, and `hintOf`
is injective, so each equality of the close joins two records with one value.
-/

@[expose] public section

namespace VerifierCircuit.Proof.HashPool

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Merkle (Sizes plan)

private theorem hintOf_injective : Function.Injective hintOf := by
  rintro ⟨⟨⟨a0⟩, ⟨a1⟩, ⟨a2⟩⟩, ⟨⟨a3⟩, ⟨a4⟩, ⟨a5⟩⟩⟩ ⟨⟨⟨b0⟩, ⟨b1⟩, ⟨b2⟩⟩, ⟨⟨b3⟩, ⟨b4⟩, ⟨b5⟩⟩⟩ h
  simp only [hintOf, Universal.Merkle.Hint.mk.injEq] at h
  obtain ⟨hv, rfl, rfl⟩ := h
  have := congrArg Vector.toList hv
  simp only [Vector.toList_mk, List.cons.injEq] at this
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := this
  rfl

/-- A list is determined by its entries at a permutation of its positions. -/
private theorem eq_of_dest {α : Type} {A B : List α} {dest : List Nat} (hd : dest.Perm (List.range A.length))
    (len : B.length = A.length) (h : dest.map (A[·]?) = dest.map (B[·]?)) : A = B := by
  refine List.ext_getElem len.symm fun k hk hk' => ?_
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp (hd.mem_iff.mpr (List.mem_range.mpr hk))
  have := congrArg (·[i]?) h
  simpa [hi, e, hk, hk'] using this

private theorem _root_.VerifierCircuit.Proof.Honestly.bindRun {α β : Type} {s : Builder} {f : Build α}
    {g : α → Build β} {x : α} {C : β → Builder → Prop} {R : (Word → UInt64) → β → Prop}
    {pre : (Word → UInt64) → Prop} (run : f.run s = some (x, s)) (h : Honestly s (g x) C R pre) :
    Honestly s (f >>= g) C R pre :=
  let ⟨y, t, r, rest⟩ := h
  ⟨y, t, by simp [StateT.run_bind, run, r], rest⟩

private theorem _root_.VerifierCircuit.Proof.Honestly.afterReplay {α β : Type} {s : Builder} {f : Build α}
    {g : α → Build β} {B : α → Builder → Prop} {C : β → Builder → Prop} {pre : (Word → UInt64) → Prop}
    (h : Replay s f B) (hg : ∀ a t, Allocated t → Keeps s t → B a t → Honestly t (g a) C (fun _ _ => True) pre) :
    Honestly s (f >>= g) C (fun _ _ => True) pre :=
  (Honestly.ofReplay (P := fun _ _ => True) h fun _ _ _ _ _ _ _ => trivial).seq fun a t ht kt hb =>
    (hg a t ht kt hb).imp (fun _ _ h => h.1) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- The two equalities of a record and a record of the same value are honest. -/
private theorem asserts_honest {q : Builder} (hq : Allocated q) {y k : Val × Val} {pre : (Word → UInt64) → Prop}
    (hy : PackedBound y q) (hk : PackedBound k q) (v : ∀ w, Agrees w q → valPair w y = valPair w k) :
    Honestly q (do
        y.1.assertEq k.1
        y.2.assertEq k.2
        pure (ForInStep.yield PUnit.unit))
      (fun r _ => ∃ b, r = .yield b ∧ True) (fun _ r => ∃ b, r = .yield b ∧ True) pre := by
  refine (Honestly.assertEq hq hy.1 hk.1 ⟨_, congrArg Prod.fst (v _ fun _ _ => rfl)⟩
    fun w hw _ => congrArg Prod.fst (v w hw)).seq fun _ q' hq' kq' _ => ?_
  refine (Honestly.assertEq hq' (valBound_grow hy.2 kq'.size) (valBound_grow hk.2 kq'.size)
    ⟨_, congrArg Prod.snd (v _ (kq'.agrees fun _ _ => rfl))⟩ fun w hw _ => congrArg Prod.snd (v w (kq'.agrees hw))).seq
    fun _ q'' hq'' _ _ => ?_
  exact Honestly.pure hq'' ⟨_, rfl, trivial⟩ fun _ _ _ => ⟨_, rfl, trivial⟩

/-- The close of a pool that fits its sizes succeeds and satisfies its shuffle and its equalities at the values that
it writes. The new units hold the units of the plan. -/
theorem pool_forward {s : Builder} (hs : Allocated s) (zero : s.constants[(0 : UInt64)]? = some 0)
    (p : Universal.Merkle.Pool) (sizes : Sizes) (bound : PoolBound p s)
    (fits : PlanFits sizes p.nodes.toList (hintsAt s p.gives) (hintsAt s p.takes)) :
    Honestly s (p.close sizes)
      (fun q t => Closed p sizes q t ∧ ∃ units frees sinks,
        plan sizes p.nodes.toList (hintsAt s p.gives) (hintsAt s p.takes) = some (units, frees, sinks) ∧
          (q.units.toList.drop p.units.size).map (unitNode (t.values[·]!)) = units.map nodeModel)
      (fun _ _ => True) (fun _ => True) := by
  obtain ⟨units, frees, sinks, hplan, dead⟩ := plan_balanced fits
  obtain ⟨hu, -, -, -, perm⟩ := plan_spec hplan
  unfold Universal.Merkle.Pool.close
  refine Honestly.bindRun (hints_run s p.gives) (Honestly.bindRun (hints_run s p.takes)
    (Honestly.bindRun (congrArg (fun o => (liftM o : Build _).run s) hplan) ?_))
  refine Honestly.afterReplay (units_replay hs zero p units) fun q₁ t₁ h₁ k₁ ⟨g₁, z₁⟩ => ?_
  refine Honestly.afterReplay (freeClaims_replay h₁ z₁ g₁ frees) fun q₂ t₂ h₂ k₂ ⟨g₂, z₂⟩ => ?_
  refine Honestly.afterReplay (sinks_replay h₂ z₂ g₂ sinks) fun q₃ t₃ h₃ k₃ ⟨g₃, _⟩ => ?_
  have k := k₁.trans (k₂.trans k₃)
  have old : PoolBound p t₃ := ⟨fun r hr => (bound.1 r hr).grow k.size, fun r hr => (bound.2 r hr).grow k.size⟩
  have b₃ := g₃.bound old
  have level : sinks.map (fun h => {h with level := 0}) = sinks := by
    refine (List.map_congr_left fun h hh => ?_).trans (List.map_id sinks)
    rw [id, ← dead h hh]
  obtain ⟨eg, et⟩ := g₃.hints bound k
  rw [level] at et
  have balanced : (hintsAt t₃ q₃.gives).Perm (hintsAt t₃ q₃.takes) := by
    rw [eg, et, ← List.append_assoc, ← List.append_assoc]
    exact perm
  obtain ⟨dest, hdest, nd, hmatch⟩ := matching_spec balanced
  refine Honestly.bindRun (hints_run t₃ q₃.gives) (Honestly.bindRun (hints_run t₃ q₃.takes)
    (Honestly.bindRun (congrArg (fun o => (liftM o : Build _).run t₃) hdest) ?_))
  have len : (hintsAt t₃ q₃.takes).length = q₃.gives.toList.length := by
    simpa [hintsAt] using balanced.length_eq.symm
  have hd : dest.Perm (List.range q₃.gives.toList.length) := by
    have dlen := congrArg List.length hmatch
    simp only [List.length_map, hintsAt] at dlen
    refine (nd.subperm fun j hj => List.mem_range.mpr ?_).perm_of_length_le (by simp [dlen])
    obtain ⟨x, -, hx⟩ := List.mem_map.mp (hmatch ▸ List.mem_map_of_mem hj :
      (hintsAt t₃ q₃.takes)[j]? ∈ (hintsAt t₃ q₃.gives).map some)
    exact len ▸ (List.getElem?_eq_some_iff.mp hx.symm).1
  have rows : ∀ r ∈ q₃.gives.toList, PackedBound r t₃ := fun r hr => b₃.1 r (Array.mem_def.mpr hr)
  refine Honestly.afterReplay ((shuffle_replay h₃ _ dest rows hd).withRunFact fun _ _ run =>
    ((shuffle_checked h₃ _ dest rows).check run).2.2.1.1) fun ys t₄ h₄ k₄ ⟨⟨yb, yv⟩, ylen⟩ => ?_
  have hints (w) (hw : Agrees w t₃) (rs : Array (Val × Val)) (hr : ∀ r ∈ rs, PackedBound r t₃) :
      (rs.toList.map (valPair w)).map hintOf = hintsAt t₃ rs := by
    rw [List.map_map]
    exact List.map_congr_left fun r hr' => by
      have b := hr r (Array.mem_def.mpr hr')
      simp only [Function.comp_apply, valPair, Prod.map, eval_agrees b.1 hw, eval_agrees b.2 hw]
  have same (w) (hw : Agrees w t₄) : (ys.map (valPair w)).map hintOf = hintsAt t₃ q₃.takes := by
    refine eq_of_dest (by simpa [ylen] using hd) (by simpa [ylen, hintsAt] using len) ?_
    rw [hmatch, ← hints w (k₄.agrees hw) _ b₃.1, ← yv w hw]
    simp only [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have : j < ys.length := ylen ▸ List.mem_range.mp (hd.mem_iff.mp hj)
    simp [this]
  refine (Honestly.loop (ys.zip q₃.takes.toList) PUnit.unit _ (fun _ _ _ => True) (fun _ _ _ => True) h₄ trivial
    (fun _ _ _ => trivial) fun pre x rest _ q hxs hq kq _ => ?_).seq fun _ t₅ h₅ k₅ _ => ?_
  · obtain ⟨y, k'⟩ := x
    have hi := congrArg (·[pre.length]?) hxs
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
    obtain ⟨hy, hk⟩ := List.getElem?_zip_eq_some.mp hi
    have bk := b₃.2 k' (Array.mem_def.mpr (List.mem_of_getElem? hk))
    refine asserts_honest hq (PackedBound.grow (yb y (List.mem_of_getElem? hy)) kq.size) (bk.grow (k₄.trans kq).size)
      fun w hw => hintOf_injective ?_
    have e := congrArg (·[pre.length]?) (same w (kq.agrees hw))
    rw [← hints w ((k₄.trans kq).agrees hw) _ b₃.2] at e
    simpa only [List.getElem?_map, hy, hk, Option.map_some, Option.some.injEq] using e
  · refine Honestly.pure h₅ ⟨g₃.closed old (k₄.trans k₅).size (by simpa using hu), units, frees, sinks, hplan, ?_⟩
      fun _ _ _ => trivial
    obtain ⟨us, eu, -, hv⟩ := g₃.units
    rw [eu, List.drop_left' (by simp)]
    exact hv _ ((k₄.trans k₅).agrees fun _ _ => rfl)

end VerifierCircuit.Proof.HashPool
