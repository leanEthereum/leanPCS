module

public import VerifierCircuit.Proof.FinishUReadySizes
public import Spec.VerifierCircuit.Universal.Whir

/-! # Readiness of the WHIR query slots of a range

The query slots of a level keep the builder ready for the finisher and are bounded, for any hints, given bounded
masks, a bounded height one-hot and a bounded first sample. Two join points after an `if` carry the readiness of the
walk.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A walk that joins two branches is ready where each branch is ready up to the join point and the join point is
ready from each bounded output. -/
theorem ReadyWalk.ite_bind {α β : Type} {s : Builder} {t : Transcript} {c : Prop} [Decidable c] {a b : Walk α}
    {F : α → Walk β} {P : α → Builder → Prop} {Q : β → Builder → Prop} (ha : c → ReadyWalk s t a P)
    (hb : ¬ c → ReadyWalk s t b P)
    (hF : ∀ x u d, s.values.size ≤ d.values.size → P x d → ReadyWalk d u (F x) Q) :
    ReadyWalk s t (if c then a >>= F else b >>= F) Q := by
  split
  · exact (ha ‹_›).bind hF
  · exact (hb ‹_›).bind hF

/-- A walk with a join point after an `if` without an `else` branch is ready where the branch is ready up to the join
point and the join point is ready from each bounded value. -/
theorem ReadyWalk.ite_bind_pure {α β : Type} {s : Builder} {t : Transcript} {c : Prop} [Decidable c] {a : Walk α}
    {x : α} {F : α → Walk β} {P : α → Builder → Prop} {Q : β → Builder → Prop} (hx : P x s)
    (ha : c → ReadyWalk s t a P) (hF : ∀ y u d, s.values.size ≤ d.values.size → P y d → ReadyWalk d u (F y) Q) :
    ReadyWalk s t (if c then a >>= F else F x) Q := by
  split
  · exact (ha ‹_›).bind hF
  · exact hF x t s le_rfl hx

/-- An entry of a bounded array, looked up with a default, is bounded. -/
theorem ListBound.arrayGet {xs : Array Val} {s : Builder} (hx : ListBound xs.toList s) (i : Nat) :
    ValBound xs[i]! s := by
  by_cases h : i < xs.size
  · rw [getElem!_pos xs i h]; exact hx _ (Array.mem_toList_iff.mpr (Array.getElem_mem h))
  · rw [getElem!_neg xs i h]; exact fun _ e => nomatch e

private theorem pushBound {xs : Array Val} {v : Val} {s : Builder} (hx : ListBound xs.toList s) (hv : ValBound v s) :
    ListBound (xs.push v).toList s := fun y m => by
  rw [Array.toList_push] at m
  exact (List.mem_append.mp m).elim (hx y) (fun e => List.mem_singleton.mp e ▸ hv)

/-- The query slots of a level keep the builder ready and are bounded, for any hints. -/
theorem queriesU_ready {s : Builder} (t : Transcript) (first : Val) (level : Universal.Whir.Level)
    (hf : ValBound first s) (hh : OneHotBound level.height s) (hs : ListBound level.samples s)
    (hq : ListBound level.queries s) :
    ReadyWalk s t (Universal.Whir.queries first level) ListBound := by
  unfold Universal.Whir.queries
  let W := fun (ws : List (List Val)) (b : Builder) => ∀ w ∈ ws, ListBound w b
  apply (ReadyWalk.forList _ _ _ W (fun w m => by simp at m; obtain ⟨_, _, rfl⟩ := m; simp [ListBound]) ?_).bind
  · intro windows u b z hw
    have slot (j : Nat) (c : Builder) (zc : b.values.size ≤ c.values.size) :
        ReadyStep c (level.height.select (windows.map fun ws => ws.getD j (.constant 0))) ValBound := by
      refine OneHot.select_ready (hh.grow (z.trans zc)) fun v hv => ?_
      obtain ⟨ws, m, rfl⟩ := List.mem_map.mp hv
      rw [List.getD_eq_getElem?_getD]
      cases e : ws[j]? with
      | none => exact constant_bound _ _
      | some v => exact valBound_grow (hw ws m v (List.mem_of_getElem? e)) zc
    apply (ReadyWalk.liftBuild (slot 0 b le_rfl)).bind; intro f _ c z₁ hf'
    apply (ReadyWalk.mapList _ (P := ValBound) (fun h z => valBound_grow h z) ?_).bind
    · intro rest _ _ z₂ hr
      exact .pure fun v hv => (List.mem_cons.mp hv).elim (· ▸ valBound_grow hf' z₂) (hr v)
    · rintro ⟨active, j⟩ m d v zd
      apply (ReadyWalk.liftBuild (slot j d (z₁.trans zd))).bind; intro x _ e z₃ hx
      have ha := hq active (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_of_mem_drop m)))
      exact ReadyWalk.liftBuild (readyMux _ _ _ (valBound_grow ha (z.trans (z₁.trans (zd.trans z₃))))
        hx (valBound_grow hf' (zd.trans z₃)))
  · rintro ⟨sel, i⟩ m windows b u z hw
    have hsel := valBound_grow (hs sel (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp m))) z
    dsimp only
    refine ReadyWalk.ite_bind (P := ValBound) (fun _ => .pure (valBound_grow hf z)) (fun _ => ?_) ?_
    · exact switched_ready sel (Val.constant 0) hsel (constant_bound _ _) (fun h z => valBound_grow h z)
        (sample_ready _ _) (sample_ready _ _)
        fun a c zc ha => Mux.val_ready _ _ _ (valBound_grow hsel zc) ha (constant_bound _ _)
    intro sample v c zc hsample
    apply (ReadyWalk.liftBuild (readyLimbs _ hsample)).bind; intro ws _ d z₁ hws
    apply (ReadyWalk.mapList _ (P := ListBound) (fun h z => listBound_grow h z) fun w mw e x ze =>
      ReadyWalk.liftBuild (readyBits w 0 ((hws w (List.mem_of_mem_take mw)).trans_le ze))).bind
    intro groups _ e z₂ hg
    have hbits : ListBound groups.flatten e := fun v hv => by
      obtain ⟨l, ml, hl⟩ := List.mem_flatten.mp hv; exact hg l ml v hl
    refine ReadyWalk.ite_bind_pure (P := fun (a : Array Val) b => ListBound a.toList b)
      (by simpa [ListBound] using constant_bound _ _) (fun _ => ?_) ?_
    · apply ReadyWalk.forList _ _ _ _ (by simpa [ListBound] using constant_bound _ _)
      rintro ⟨bit, j⟩ mb prefixes x w zx hp
      have hbit := hbits bit (List.mem_of_mem_take (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mb)))
      apply (ReadyWalk.liftBuild (readyMul _ _ (valBound_grow hbit zx) (constant_bound _ _))).bind
      intro y _ _ z₃ hy
      apply (ReadyWalk.liftBuild (readyAdd _ _ (ListBound.arrayGet (listBound_grow hp z₃) j) hy)).bind
      intro y' _ _ z₄ hy'
      exact .pure (pushBound (listBound_grow hp (z₃.trans z₄)) hy')
    intro prefixes x f zf hp
    apply (ReadyWalk.mapList _ (P := ListBound) (fun h z => listBound_grow h z) ?_).bind
    · intro ws' _ _ _ h; exact .pure h
    rintro ⟨⟨⟨depth, _⟩, start, stop⟩, old⟩ mo y x' zy
    apply (ReadyWalk.mapList _ (P := ValBound) (fun h z => valBound_grow h z) ?_).bind
    · intro vs _ _ z₆ hv
      exact .pure fun v m => (List.mem_append.mp m).elim (fun m => valBound_grow (hw old (List.of_mem_zip mo).2 v m)
        (zc.trans (z₁.trans (z₂.trans (zf.trans (zy.trans z₆)))))) (hv v)
    intro k _ y' x'' zy'
    split
    · exact ReadyWalk.liftBuild (readyPack _ _ fun v m =>
        valBound_grow (hbits v (List.mem_of_mem_drop (List.mem_of_mem_take m))) (zf.trans (zy.trans zy')))
    · apply (ReadyWalk.liftBuild (readyAdd _ _ (ListBound.arrayGet (listBound_grow hp (zy.trans zy')) _)
        (ListBound.arrayGet (listBound_grow hp (zy.trans zy')) _))).bind
      intro y _ _ _ hy
      exact ReadyWalk.liftBuild (readyMul _ _ hy (constant_bound _ _))

end VerifierCircuit.Proof
