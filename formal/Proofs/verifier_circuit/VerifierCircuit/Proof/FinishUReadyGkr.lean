module

public import VerifierCircuit.Proof.FinishUReadySumcheck
public import VerifierCircuit.Proof.FinishUReadySizes
public import VerifierCircuit.Proof.BusGkrUSlots
public import LeanPCS.Spec.VerifierCircuit.Universal.Bus
public import LeanPCS.Spec.VerifierCircuit.Universal.Walk
import Batteries.Control.Lemmas

/-! # Readiness of the out-of-domain sample and the bus GKR of a range

The scalar read with padding, the switched out-of-domain samples, the slots, the children of a step, a layer and the
bus GKR at a depth that is data keep the builder ready for the finisher and bound their outputs, for any hints and
selectors.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open LeanPCS.Spec.VerifierCircuit.Universal (GkrSlots)

private theorem mapM_three {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → m β) (a b c : α) :
    #v[a, b, c].mapM f = do return #v[← f a, ← f b, ← f c] := by
  apply Vector.map_toArray_inj.mp
  simp

/-- A modification of the transcript that keeps its sponge keeps the builder. -/
theorem ReadyWalk.modify {s : Builder} {t : Transcript} (f : Transcript → Transcript) (h : (f t).sponge = t.sponge) :
    ReadyWalk s t (modify f) (fun _ _ => True) := by
  constructor; intro _ _ _ hs ht run
  cases run; exact ⟨hs, le_rfl, h ▸ ht, trivial⟩

/-- A walk that reads the transcript first is ready where its continuation is ready at that transcript. -/
theorem ReadyWalk.get {α : Type} {s : Builder} {t : Transcript} {g : Transcript → Walk α} {P : α → Builder → Prop}
    (h : ReadyWalk s t (g t) P) : ReadyWalk s t (MonadState.get >>= g) P :=
  ⟨fun hs ht run => h.run hs ht run⟩

/-- The scalar read with padding keeps the builder ready and is bounded. -/
theorem nextScalarOr_ready (s : Builder) (t : Transcript) (padding : E) :
    ReadyWalk s t (Transcript.nextScalarOr padding) ValBound := by
  unfold Transcript.nextScalarOr
  apply ReadyWalk.get
  dsimp only
  split
  · apply (nextRaw s t).bind; intro v u b z hv
    apply (observe u v hv).bind; intro _ _ _ z' _
    exact .pure (valBound_grow hv z')
  · simp only [words, mapM_three, bind_assoc, pure_bind]
    apply (ReadyWalk.liftBuild (readyFree _ s)).bind; intro w₀ u₀ b₀ z₀ h₀
    apply (ReadyWalk.modify _ rfl).bind; intro _ u₁ b₁ z₁ _
    apply (ReadyWalk.liftBuild (readyFree _ b₁)).bind; intro w₁ u₂ b₂ z₂ h₁
    apply (ReadyWalk.modify _ rfl).bind; intro _ u₃ b₃ z₃ _
    apply (ReadyWalk.liftBuild (readyFree _ b₃)).bind; intro w₂ u₄ b₄ z₄ h₂
    apply (ReadyWalk.modify _ rfl).bind; intro _ u₅ b₅ z₅ _
    have hv : ValBound (Val.fromLimbs #v[w₀, w₁, w₂]) b₅ := by
      rintro _ ⟨⟩ j hj
      simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hj
      have : b₀.values.size ≤ b₅.values.size ∧ b₂.values.size ≤ b₅.values.size ∧
          b₄.values.size ≤ b₅.values.size := by omega
      rcases hj with rfl | rfl | rfl
      · exact h₀.trans_le this.1
      · exact h₁.trans_le this.2.1
      · exact h₂.trans_le this.2.2
    apply (observe u₅ _ hv).bind; intro _ _ _ z₆ _
    exact .pure (valBound_grow hv z₆)

/-- The switched out-of-domain samples of a bounded stack one-hot keep the builder ready. The point of the weight and
the value are bounded. -/
theorem readOodU_ready (s : Builder) (t : Transcript) {stack : OneHot} (hs : OneHotBound stack s) :
    ReadyWalk s t (Universal.readOod stack)
      (fun o b => (∃ z, ListBound z b ∧ o.1 = eqEval z) ∧ ValBound o.2 b) := by
  unfold Universal.readOod
  apply (ReadyWalk.liftBuild (OneHot.mask_ready hs)).bind; intro mask u b z hm
  apply (ReadyWalk.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun sel m c u' z' =>
    switched_ready (B := ValBound) sel (Val.constant 0) (valBound_grow (hm sel m) z') (constant_bound _ _)
      (fun h z => valBound_grow h z) (sample_ready _ _) (sample_ready _ _)
      fun a d zd ha => Mux.val_ready _ _ _ (valBound_grow (hm sel m) (z'.trans zd)) ha (constant_bound _ _)).bind
  intro point u₁ b₁ z₁ hp
  apply (nextScalar_ready _ _).bind; intro v _ _ z₂ hv
  exact .pure ⟨⟨point, listBound_grow hp z₂, rfl⟩, hv⟩

/-- The slots of a bounded depth one-hot are bounded. -/
theorem GkrSlots.new_ready {o : OneHot} {s : Builder} (ho : OneHotBound o s) :
    ReadyStep s (GkrSlots.new o) (SlotsBound o) := by
  unfold GkrSlots.new
  apply (OneHot.mask_ready ho).bind; intro below b _ z hb
  apply (OneHot.select_ready (ho.grow z) fun v m => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; exact constant_bound _ _).bind
  intro even c _ z' he
  exact .pure ⟨rfl, by simp, he, fun v m => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; exact valBound_grow (hb.get _) z'⟩

/-- The children of a step keep the builder ready and bound the values and the point. -/
theorem children_ready (s : Builder) (t : Transcript) (values : List Val) {claim combiner : Val}
    (hc : ValBound claim s) (hm : ValBound combiner s) (step : Nat) :
    ReadyWalk s t (Universal.children values claim combiner step) (fun r b => ListBound r.1 b ∧ ListBound r.2 b) := by
  unfold Universal.children
  apply (ReadyWalk.mapList _ (P := ListBound) (fun h z => listBound_grow h z) fun value _ b u z =>
    (ReadyWalk.liftBuild (value_ready value b)).bind fun _ _ _ _ _ =>
      ReadyWalk.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun k _ c u' _ =>
        nextScalarOr_ready c u' _).bind
  intro children u b z hch
  apply (ReadyWalk.liftBuild (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun c m d z' =>
    product_ready c (listBound_grow (hch c m) z'))).bind
  intro products u₁ b₁ z₁ hp
  apply (ReadyWalk.liftBuild (polyEval_ready products combiner hp (valBound_grow hm (by omega)))).bind
  intro e u₂ b₂ z₂ he
  apply (ReadyWalk.liftBuild (readyAssertEq _ _ (valBound_grow hc (by omega)) he)).bind; intro _ u₃ b₃ z₃ _
  apply (samples_ready _ _ _).bind; intro y u₄ b₄ z₄ hy
  apply (ReadyWalk.liftBuild (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun c m d z' =>
    multilinearEval_ready (listBound_grow (hch c m) (by omega)) (listBound_grow hy z'))).bind
  intro vals u₅ b₅ z₅ hvals
  exact .pure ⟨hvals, fun v m => (List.mem_append.mp m).elim (fun m => valBound_grow (hy v m) z₅)
    (fun m => (List.eq_of_mem_replicate m) ▸ constant_bound _ _)⟩

/-- Both lists of a pair are bounded. -/
def TwoListBound (p : List Val × List Val) (b : Builder) : Prop := ListBound p.1 b ∧ ListBound p.2 b

theorem TwoListBound.grow {p : List Val × List Val} {b c : Builder} (h : TwoListBound p b)
    (z : b.values.size ≤ c.values.size) : TwoListBound p c := ⟨listBound_grow h.1 z, listBound_grow h.2 z⟩

private theorem muxPair_ready {sel : Val} {on keep : List Val × List Val} {s : Builder} (hs : ValBound sel s)
    (ho : TwoListBound on s) (hk : TwoListBound keep s) : ReadyStep s (Mux.mux on sel keep) TwoListBound := by
  have list {xs ys : List Val} (hx : ListBound xs s) (hy : ListBound ys s) {c : Builder}
      (z : s.values.size ≤ c.values.size) : ReadyStep c (Mux.mux xs sel ys) ListBound :=
    Mux.list_ready (fun h z => valBound_grow h z) fun a ma b mb d z' =>
      Mux.val_ready _ _ _ (valBound_grow hs (z.trans z')) (valBound_grow (hx a ma) (z.trans z'))
        (valBound_grow (hy b mb) (z.trans z'))
  exact Mux.prod_ready (fun h z => listBound_grow h z) (list ho.1 hk.1 le_rfl) fun c z => list ho.2 hk.2 z

/-- A layer after the root at bounded values and point keeps the builder ready and bounds the next values and
point. -/
theorem layer_ready (s : Builder) (t : Transcript) {even : Val} (he : ValBound even s) {values point : List Val}
    (hv : ListBound values s) (hp : ListBound point s) :
    ReadyWalk s t (Universal.layer even values point) TwoListBound := by
  unfold Universal.layer
  apply (sample_ready _ _).bind; intro combiner u b z hc
  apply (ReadyWalk.liftBuild (polyEval_ready values combiner (listBound_grow hv z) hc)).bind
  intro claim u₁ b₁ z₁ hclaim
  split
  · rename_i last hl
    apply (switchedSumcheck_ready _ claim 5 _ hclaim fun r m => ?_).bind
    · rintro ⟨x, claim'⟩ u₂ b₂ z₂ ⟨hx, hclaim'⟩
      apply (children_ready _ _ values hclaim' (valBound_grow hc (by omega)) 2).bind
      rintro ⟨vals, y⟩ u₃ b₃ z₃ ⟨hvals, hy⟩
      exact .pure ⟨hvals, fun v m => (List.mem_append.mp m).elim (hy v)
        (fun m => valBound_grow (hx v m) z₃)⟩
    rcases List.mem_append.mp m with m | m
    · obtain ⟨p, mp, rfl⟩ := List.mem_map.mp m
      exact ⟨constant_bound _ _, fun _ e => by
        cases e; exact valBound_grow (hp p (List.dropLast_subset _ mp)) (by omega)⟩
    · cases List.mem_singleton.mp m
      exact ⟨valBound_grow he (by omega), fun _ e => by
        cases e; exact valBound_grow (hp last (List.mem_of_getLast? hl)) (by omega)⟩
  · constructor; intro _ _ _ _ _ run; simp [StateT.run_failure, Option.failure_eq_none] at run

/-- The bus GKR at bounded slots keeps the builder ready and bounds the count, the point and the values. -/
theorem verifyGkrGrandProductsU_ready (s : Builder) (t : Transcript) {o : OneHot} {slots : GkrSlots}
    (hs : SlotsBound o slots s) :
    ReadyWalk s t (Universal.verifyGkrGrandProducts slots)
      (fun r b => ValBound r.1 b ∧ ListBound r.2.1 b ∧ ListBound r.2.2 b) := by
  obtain ⟨_, _, he, ha⟩ := hs
  unfold Universal.verifyGkrGrandProducts
  apply (nextScalar_ready _ _).bind; intro shared u b z hsh
  apply (nextScalar_ready _ _).bind; intro count u₁ b₁ z₁ hcount
  have hvals : ListBound [shared, shared, count] b₁ := by
    intro v m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact valBound_grow hsh z₁
    · exact valBound_grow hsh z₁
    · exact hcount
  apply (sample_ready _ _).bind; intro combiner u₂ b₂ z₂ hc
  apply (ReadyWalk.liftBuild (polyEval_ready _ combiner (listBound_grow hvals z₂) hc)).bind
  intro claim u₃ b₃ z₃ hclaim
  apply (ReadyWalk.liftBuild (readyAdd _ _ (constant_bound _ _) (valBound_grow he (by omega)))).bind
  intro odd u₄ b₄ z₄ hodd
  have zeros : ListBound [Val.constant 0, Val.constant 0] b₄ := by
    intro v m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> exact constant_bound _ _
  apply (switched_ready (B := TwoListBound) odd ([shared, shared, count], [.constant 0, .constant 0]) hodd
    ⟨listBound_grow hvals (by omega), zeros⟩ (fun h z => h.grow z)
    (children_ready _ _ _ (valBound_grow hclaim z₄) (valBound_grow hc (by omega)) 1)
    (children_ready _ _ _ (valBound_grow hclaim z₄) (valBound_grow hc (by omega)) 1)
    fun a d zd h => muxPair_ready (valBound_grow hodd zd) h ⟨listBound_grow hvals (by omega),
      listBound_grow zeros zd⟩).bind
  intro root u₅ b₅ z₅ hroot
  apply (switched_ready (B := TwoListBound) slots.even root (valBound_grow he (by omega)) hroot (fun h z => h.grow z)
    (children_ready _ _ _ (valBound_grow hclaim (by omega)) (valBound_grow hc (by omega)) 2)
    (children_ready _ _ _ (valBound_grow hclaim (by omega)) (valBound_grow hc (by omega)) 2)
    fun a d zd h => muxPair_ready (valBound_grow he (by omega)) h (hroot.grow zd)).bind
  rintro ⟨vals, point⟩ u₆ b₆ z₆ hfirst
  apply (ReadyWalk.forList _ _ _ TwoListBound hfirst ?_).bind
  · rintro ⟨vals', point'⟩ u₇ b₇ z₇ ⟨hv', hp'⟩
    exact .pure ⟨valBound_grow hcount (by omega), fun v m => hp' v (List.mem_of_mem_take m), hv'⟩
  rintro active m ⟨vs, pt⟩ c u z ⟨hvs, hpt⟩
  have hkeep : TwoListBound (vs, pt ++ [.constant 0, .constant 0]) c := ⟨hvs, fun v m' =>
    (List.mem_append.mp m').elim (hpt v) fun m'' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m''
      rcases m'' with rfl | rfl <;> exact constant_bound _ _⟩
  have hact : ValBound active c := valBound_grow (ha active m) (by omega)
  apply (switched_ready (B := TwoListBound) active _ hact hkeep (fun h z => h.grow z)
    (layer_ready _ _ (valBound_grow he (by omega)) hvs hpt) (layer_ready _ _ (valBound_grow he (by omega)) hvs hpt)
    fun a d zd h => muxPair_ready (valBound_grow hact zd) h (hkeep.grow zd)).bind
  intro r _ _ _ hr
  exact .pure hr

/-- The masked point is bounded. -/
theorem Bus.masked_ready {point mask : List Val} {s : Builder} (hp : ListBound point s) (hm : ListBound mask s) :
    ReadyStep s (Universal.Bus.masked point mask) ListBound :=
  StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun _ m _ z =>
    readyMul _ _ (valBound_grow (hp _ (List.of_mem_zip m).1) z) (valBound_grow (hm _ (List.of_mem_zip m).2) z)

end VerifierCircuit.Proof
