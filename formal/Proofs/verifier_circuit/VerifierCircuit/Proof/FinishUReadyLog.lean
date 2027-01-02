module

public import VerifierCircuit.Proof.FinishUReadySizes

/-! # Readiness of the logarithm gadgets of the stacking

The bit hints, the power of bits, the power of a kappa, the exponent bits, the logarithm of a total and the lanes keep
the builder ready for the finisher and bound their outputs, for any hints. A step over a state with an invariant
(`StateReady`) carries the readiness through the order and the placements.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (Total)

/-- A lifted option keeps the builder and returns its value. -/
theorem readyOption {α : Type} {P : α → Builder → Prop} (o : Option α) (s : Builder) (h : ∀ x, o = some x → P x s) :
    ReadyStep s (liftM o) P := by
  constructor; intro x t hs run
  cases o with
  | none => cases run
  | some y => cases run; exact ⟨hs, le_rfl, h _ rfl⟩

/-- An element of a bounded list, looked up by its index, is bounded. -/
theorem readyGet {xs : List Val} {s : Builder} (hx : ListBound xs s) (k : Nat) : ReadyStep s (liftM xs[k]?) ValBound :=
  readyOption _ s fun _ e => hx _ (List.mem_of_getElem? e)

/-- A step over a state `σ` keeps the builder ready, the invariant `J` of the state and the bound `B` of its value. -/
def StateReady {σ α : Type} (J : σ → Builder → Prop) (s : Builder) (x : σ) (f : StateT σ Build α)
    (B : α → Builder → Prop) : Prop :=
  ReadyStep s (f.run x) (fun r t => J r.2 t ∧ B r.1 t)

theorem StateReady.pure {σ α : Type} {J : σ → Builder → Prop} {s : Builder} {x : σ} {a : α}
    {B : α → Builder → Prop} (hx : J x s) (ha : B a s) : StateReady J s x (Pure.pure a) B :=
  StateStep.pure ⟨hx, ha⟩

theorem StateReady.bind {σ α β : Type} {J : σ → Builder → Prop} {s : Builder} {x : σ} {f : StateT σ Build α}
    {g : α → StateT σ Build β} {B : α → Builder → Prop} {C : β → Builder → Prop} (first : StateReady J s x f B)
    (next : ∀ a y t, s.values.size ≤ t.values.size → J y t → B a t → StateReady J t y (g a) C) :
    StateReady J s x (f >>= g) C := by
  unfold StateReady; rw [StateT.run_bind]
  exact StateStep.bind first fun r t _ z h => next r.1 r.2 t z h.1 h.2

theorem StateReady.lift {σ α : Type} {J : σ → Builder → Prop} {s : Builder} {x : σ} {f : Build α}
    {B : α → Builder → Prop} (grow : ∀ {b c}, J x b → b.values.size ≤ c.values.size → J x c) (hx : J x s)
    (h : ReadyStep s f B) : StateReady J s x (liftM f) B := by
  unfold StateReady
  change ReadyStep s (f >>= fun a => Pure.pure (a, x)) _
  exact h.bind fun _ _ _ z ha => .pure ⟨grow hx z, ha⟩

theorem StateReady.get {σ α : Type} {J : σ → Builder → Prop} {s : Builder} {x : σ} {g : σ → StateT σ Build α}
    {B : α → Builder → Prop} (h : StateReady J s x (g x) B) : StateReady J s x (MonadState.get >>= g) B := h

theorem StateReady.modify {σ : Type} {J : σ → Builder → Prop} {s : Builder} {x : σ} (f : σ → σ) (h : J (f x) s) :
    StateReady J s x (modify f) (fun _ _ => True) :=
  StateStep.pure ⟨h, trivial⟩

theorem StateReady.mapList {σ α β : Type} {J : σ → Builder → Prop} (xs : List α) {s : Builder} {x : σ}
    {f : α → StateT σ Build β} {B : β → Builder → Prop} (hx : J x s)
    (grow : ∀ {v b c}, B v b → b.values.size ≤ c.values.size → B v c)
    (each : ∀ a ∈ xs, ∀ y t, s.values.size ≤ t.values.size → J y t → StateReady J t y (f a) B) :
    StateReady J s x (xs.mapM f) (fun vs b => ∀ v ∈ vs, B v b) := by
  induction xs generalizing s x with
  | nil => exact .pure hx (by simp)
  | cons a xs ih =>
    rw [List.mapM_cons]
    apply (each a (by simp) x s le_rfl hx).bind; intro v y t z hy hv
    apply (ih hy fun b m y' u z' => each b (.tail _ m) y' u (z.trans z')).bind; intro vs y' u z' hy' hvs
    exact .pure hy' fun w m => (List.mem_cons.mp m).elim (fun e => e ▸ grow hv z') (hvs w)

theorem StateReady.forList {σ α β : Type} {J : σ → Builder → Prop} (xs : List α) (v : β) {s : Builder} {x : σ}
    {f : α → β → StateT σ Build (ForInStep β)} (P : β → Builder → Prop) (hx : J x s) (start : P v s)
    (body : ∀ a ∈ xs, ∀ w y t, s.values.size ≤ t.values.size → J y t → P w t →
      StateReady J t y (f a w) (fun next q => match next with | .yield w | .done w => P w q)) :
    StateReady J s x (forIn xs v f) P := by
  induction xs generalizing v s x with
  | nil => exact .pure hx start
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply (body a (by simp) v x s le_rfl hx start).bind; intro step y t z hy post
    cases step with
    | done => exact .pure hy post
    | yield w => exact ih w hy post fun b m w' y' u z' => body b (.tail _ m) w' y' u (z.trans z')

theorem StateReady.foldList {σ α β : Type} {J : σ → Builder → Prop} (xs : List α) (init : β) {s : Builder} {x : σ}
    {f : β → α → StateT σ Build β} (P : β → Builder → Prop) (hx : J x s) (start : P init s)
    (next : ∀ a ∈ xs, ∀ w y t, s.values.size ≤ t.values.size → J y t → P w t → StateReady J t y (f w a) P) :
    StateReady J s x (xs.foldlM f init) P := by
  induction xs generalizing init s x with
  | nil => exact .pure hx start
  | cons a xs ih =>
    rw [List.foldlM_cons]
    apply (next a (by simp) init x s le_rfl hx start).bind; intro w y t z hy hw
    exact ih w hy hw fun b m w' y' u z' => next b (.tail _ m) w' y' u (z.trans z')

/-- The bit hints keep the builder ready and are bounded. -/
theorem hints_ready (value start stop : Nat) (s : Builder) :
    ReadyStep s (Universal.hints value start stop) ListBound := by
  unfold Universal.hints
  apply (guard_ready _ s).bind; intro _ _ _ _ _
  apply (readyBooleans _ _).bind; intro bits _ _ _ hb
  exact .pure fun v m => (List.mem_append.mp m).elim
    (fun m => (List.eq_of_mem_replicate m) ▸ constant_bound _ _) (hb v)

/-- The power of bounded bits is bounded. -/
theorem powerOf_ready {bits : List Val} {s : Builder} (hb : ListBound bits s) :
    ReadyStep s (Universal.powerOf bits) ValBound := by
  unfold Universal.powerOf
  apply StateStep.foldList _ _ _ ValBound (constant_bound _ _)
  rintro ⟨bit, k⟩ m acc _ z hacc
  apply (readyMul _ _ (valBound_grow (hb bit (List.fst_mem_of_mem_zipIdx m)) z) (constant_bound _ _)).bind
  intro p _ _ z₁ hp
  apply (readyAdd _ _ (constant_bound _ _) hp).bind; intro q _ _ z₂ hq
  exact readyMul _ _ (valBound_grow hacc (z₁.trans z₂)) hq

/-- The power of a bounded kappa is bounded. -/
theorem power_ready {kappa : OneHot} {s : Builder} (hk : OneHotBound kappa s) (count : Nat) :
    ReadyStep s (Universal.power kappa count) ValBound :=
  OneHot.select_ready hk fun v hv => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; exact constant_bound _ _

/-- The exponent bits of a bounded power are bounded. -/
theorem exponentBits_ready {power : Val} {s : Builder} (hp : ValBound power s) (exponent start stop : Nat) :
    ReadyStep s (Universal.exponentBits power exponent start stop) ListBound := by
  unfold Universal.exponentBits
  apply (value_ready _ s).bind; intro _ _ _ _ _
  split
  · apply (value_ready _ _).bind; intro _ _ _ _ _
    apply (guard_ready _ _).bind; intro _ _ _ _ _
    exact .pure fun v m => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; exact constant_bound _ _
  · apply (hints_ready _ _ _ _).bind; intro bits _ _ z₁ hb
    apply (powerOf_ready hb).bind; intro q _ _ z₂ hq
    apply (readyAssertEq _ _ hq (valBound_grow hp (by omega))).bind; intro _ _ _ z₃ _
    exact .pure (listBound_grow hb (z₂.trans z₃))

/-- The logarithm of a bounded total is a bounded one-hot with bounded bits. -/
theorem logSize_ready {total : Total} {s : Builder} (hp : ValBound total.power s) (floor : Nat) :
    ReadyStep s (Universal.logSize total floor) (fun r b => OneHotBound r.1 b ∧ ListBound r.2 b) := by
  unfold Universal.logSize
  apply (readyMul _ _ hp (constant_bound _ _)).bind; intro q _ _ _ hq
  apply (exponentBits_ready hq _ _ _).bind; intro bits _ _ z₁ hb
  apply (StateStep.foldList _ _ _ (fun (p : List Val × Val) b => ListBound p.1 b ∧ ValBound p.2 b)
    ⟨fun _ h => by simp at h, constant_bound _ _⟩ ?_).bind
  · rintro ⟨below, _⟩ _ _ z₂ ⟨hbelow, _⟩
    have all : ListBound (below ++ [Val.constant 1]) _ := fun v m => (List.mem_append.mp m).elim (hbelow v)
      fun e => (List.mem_singleton.mp e) ▸ constant_bound _ _
    dsimp only
    apply (readyOption (P := fun x _ => (below ++ [Val.constant 1]).head? = some x) _ _ fun _ e => e).bind
    intro first _ _ z₃ hf
    apply (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun p m _ z => readyAdd _ _
      (valBound_grow (all _ (List.of_mem_zip m).1) (z₃.trans z))
      (valBound_grow (all _ (List.mem_of_mem_tail (List.of_mem_zip m).2)) (z₃.trans z))).bind
    intro entries _ _ z₄ he
    refine .pure ⟨fun v m => (List.mem_cons.mp m).elim (fun e => e ▸ valBound_grow (all first
      (List.mem_of_mem_head? hf)) (z₃.trans z₄)) (he v), listBound_grow hb (by omega)⟩
  · rintro k _ ⟨below, product⟩ _ z ⟨hbelow, hprod⟩
    apply (readyGet (listBound_grow hb z) k).bind; intro bit _ _ z₁ hbit
    apply (readyAdd _ _ (constant_bound _ _) hbit).bind; intro sum _ _ z₂ hs
    apply (readyMul _ _ (valBound_grow hprod (z₁.trans z₂)) hs).bind; intro p _ _ z₃ hp'
    exact .pure ⟨fun v m => (List.mem_cons.mp m).elim (· ▸ hp')
      (fun m => valBound_grow (hbelow v m) (z₁.trans (z₂.trans z₃))), hp'⟩

/-- The lanes of a bounded stack and bounded bits are a bounded one-hot. -/
theorem lanes_ready {stack : OneHot} {bits : List Val} {s : Builder} (hs : OneHotBound stack s)
    (hb : ListBound bits s) (total : Total) : ReadyStep s (Universal.lanes stack bits total) OneHotBound := by
  unfold Universal.lanes
  apply (readyOption (P := fun _ _ => True) _ s fun _ _ => trivial).bind; intro _ _ _ _ _
  apply (readyOption (P := fun _ _ => True) _ _ fun _ _ => trivial).bind; intro _ _ _ _ _
  split
  · exact OneHot.new_ready _ _ _ _
  · apply (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun j _ b z =>
      (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun k _ c z' =>
        readyGet (listBound_grow hb (by omega)) _).bind fun bit _ _ z'' hbit =>
          OneHot.select_ready (hs.grow (by omega)) hbit).bind
    intro digits _ _ _ hd
    apply (eqKernel_ready hd).bind; intro entries _ _ _ he
    apply (guard_ready _ _).bind; intro _ _ _ z _
    exact .pure fun v m => valBound_grow (he v (List.mem_of_mem_drop (List.mem_of_mem_take m))) z

end VerifierCircuit.Proof
