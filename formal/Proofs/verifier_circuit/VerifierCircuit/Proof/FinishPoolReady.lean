module

public import VerifierCircuit.Proof.LeafSelectedReplay

public import VerifierCircuit.Proof.FinishShuffleReady
public import VerifierCircuit.Proof.FinishHashWires
public import VerifierCircuit.Proof.FinishSumcheckReady
public import Spec.VerifierCircuit.Universal.Merkle
import Batteries.Control.Lemmas

/-! # Readiness of the Merkle pool

`PoolSteps` holds the steps that the pool records. Each step keeps an invariant of the builder and bounds its output,
and `FinishReady` has them. Each operation of the pool then keeps the invariant and the bounds of the pool
(`PoolBound`), an opening also bounds its folded rows, and the walks `entries` and `open` keep the builder ready.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Merkle

/-- The index word, the leaf words and the selector `repeat` of an entry of an opening are below the size of `b`. -/
def EntryBound (e : Word × List Word × Val) (b : Builder) : Prop :=
  e.1 < b.values.size ∧ (∀ w ∈ e.2.1, w < b.values.size) ∧ ValBound e.2.2 b

/-- The records of the pool and the cells of its units and of its openings are below the size of `b`. -/
structure PoolBound (p : Pool) (b : Builder) : Prop where
  gives : ∀ r ∈ p.gives, PackedBound r b
  takes : ∀ r ∈ p.takes, PackedBound r b
  units : ∀ u ∈ p.units, Bounded u.children[0] b ∧ Bounded u.children[1] b ∧ u.index < b.values.size ∧
    u.level < b.values.size
  openings : ∀ o ∈ p.openings, ∀ e ∈ o.entries, EntryBound e b

/-- The bounds of an entry hold in each larger builder. -/
theorem EntryBound.grow {e : Word × List Word × Val} {b c : Builder} (h : EntryBound e b)
    (size : b.values.size ≤ c.values.size) : EntryBound e c :=
  ⟨h.1.trans_le size, fun w m => (h.2.1 w m).trans_le size, valBound_grow h.2.2 size⟩

/-- The bounds of a pool hold in each larger builder. -/
theorem PoolBound.grow {p : Pool} {b c : Builder} (h : PoolBound p b) (size : b.values.size ≤ c.values.size) :
    PoolBound p c where
  gives r m := (h.gives r m).grow size
  takes r m := (h.takes r m).grow size
  units u m := let ⟨c₀, c₁, i, l⟩ := h.units u m; ⟨c₀.grow size, c₁.grow size, i.trans_le size, l.trans_le size⟩
  openings o m e n := (h.openings o m e n).grow size

/-- The empty pool is bounded in each builder. -/
theorem PoolBound.empty (b : Builder) : PoolBound {} b :=
  ⟨(fun _ m => nomatch m), (fun _ m => nomatch m), (fun _ m => nomatch m), fun _ m => nomatch m⟩

/-- The steps that the pool records keep `I` and bound their outputs. -/
class PoolSteps (I : Builder → Prop) : Prop extends HashInputSteps I where
  free (v : UInt64) (s : Builder) : StateStep I s (Word.free v) (fun i t => i < t.values.size)
  add {s : Builder} (a b : Val) : ValBound a s → ValBound b s → StateStep I s (a.add b) ValBound
  mul {s : Builder} (a b : Val) : ValBound a s → ValBound b s → StateStep I s (a.mul b) ValBound
  assertEq {s : Builder} (a b : Val) : ValBound a s → ValBound b s →
    StateStep I s (a.assertEq b) (fun _ _ => True)
  booleans (values : List Bool) (s : Builder) : StateStep I s (Spec.VerifierCircuit.booleans values) ListBound
  shuffle {s : Builder} (rows : List (Val × Val)) (dest : List Nat) : (∀ x ∈ rows, PackedBound x s) →
    StateStep I s (Spec.VerifierCircuit.shuffle rows dest) (fun ys b => ∀ y ∈ ys, PackedBound y b)

instance : PoolSteps FinishReady where
  toHashInputSteps := inferInstance
  free := readyFree
  add := readyAdd
  mul := readyMul
  assertEq := readyAssertEq
  booleans := readyBooleans
  shuffle := shuffle_ready

section

variable {I : Builder → Prop}

private theorem guardStep (p : Prop) [Decidable p] (s : Builder) : StateStep I s (guard p) (fun _ _ => True) := by
  by_cases h : p
  · simpa [h] using StateStep.pure (I := I) (s := s) (x := ()) (P := fun _ _ => True) trivial
  · exact ⟨fun _ run => by simp [h, Option.failure_eq_none] at run⟩

private theorem optionStep {α : Type} (x : Option α) (s : Builder) :
    StateStep I s (liftM x : Build α) (fun y _ => x = some y) :=
  ⟨fun hs run => by cases x <;> cases run; exact ⟨hs, le_rfl, rfl⟩⟩

variable [PoolSteps I]

private theorem limbsBound {a b c : Word} {s : Builder} (ha : a < s.values.size) (hb : b < s.values.size)
    (hc : c < s.values.size) : ValBound (.fromLimbs #v[a, b, c]) s := by
  rintro _ ⟨⟩ i hi
  simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> assumption

private theorem muxStep {s : Builder} (sel on off : Val) (hs : ValBound sel s) (ho : ValBound on s)
    (hf : ValBound off s) : StateStep I s (mux sel on off) ValBound := by
  unfold mux
  split
  · exact .pure ho
  split
  · exact .pure hf
  apply (PoolSteps.add _ _ ho hf).bind; intro x _ _ z₁ hx
  apply (PoolSteps.mul _ _ (valBound_grow hs z₁) hx).bind; intro y _ _ z₂ hy
  exact PoolSteps.add _ _ hy (valBound_grow hf (z₁.trans z₂))

private theorem assertEqIfStep {s : Builder} (sel a b : Val) (hs : ValBound sel s) (ha : ValBound a s)
    (hb : ValBound b s) : StateStep I s (assertEqIf sel a b) (fun _ _ => True) := by
  unfold assertEqIf
  split
  · exact PoolSteps.assertEq _ _ ha hb
  split
  · exact .pure trivial
  apply (PoolSteps.add _ _ ha hb).bind; intro d _ _ z₁ hd
  split
  · apply (valueStep d _).bind; intro _ _ _ z₂ _
    apply (guardStep _ _).bind; intro _ _ _ z₃ _
    apply (PoolSteps.mul _ _ (valBound_grow hs (z₁.trans (z₂.trans z₃))) (valBound_grow hd (z₂.trans z₃))).bind
    intro p _ _ _ hp
    exact PoolSteps.assertEq _ _ hp (constant_bound 0 _)
  · exact .pure trivial

private theorem addToStep {s : Builder} (d : List (Val × Val)) (entry value : Val) (hd : ∀ p ∈ d, PackedBound p s)
    (he : ValBound entry s) (hv : ValBound value s) :
    StateStep I s (OneHot.addTo d entry value) (fun d t => ∀ p ∈ d, PackedBound p t) := by
  induction d generalizing s with
  | nil => exact .pure fun q m => (List.mem_singleton.mp m) ▸ ⟨hv, he⟩
  | cons p rest ih =>
    rw [OneHot.addTo]
    split
    · apply (PoolSteps.add _ _ (hd p List.mem_cons_self).2 he).bind; intro x _ _ z hx
      exact .pure fun q m => (List.mem_cons.mp m).elim (· ▸ ⟨valBound_grow (hd p List.mem_cons_self).1 z, hx⟩)
        fun m => (hd q (.tail _ m)).grow z
    · apply (ih (fun q m => hd q (.tail _ m)) he hv).bind; intro r _ _ z hr
      exact .pure fun q m => (List.mem_cons.mp m).elim (· ▸ (hd p List.mem_cons_self).grow z) (hr q)

/-- The selection of a one-hot keeps `I` and bounds its output. -/
private theorem selectStep {s : Builder} (o : OneHot) (values : List Val) (ho : ListBound o.entries s)
    (hv : ListBound values s) : StateStep I s (o.select values) ValBound := by
  unfold OneHot.select
  apply (guardStep _ _).bind; intro _ t _ z _
  split
  · rename_i first _
    split
    · exact .pure (valBound_grow (hv first List.mem_cons_self) z)
    apply (StateStep.foldList _ [] _ (fun d b => ∀ p ∈ d, PackedBound p b) (by simp) ?_).bind
    · intro d u _ _ hd
      apply StateStep.foldList _ _ _ ValBound (constant_bound 0 _)
      rintro ⟨value, sum⟩ m a b zb ha
      have hp := (hd _ (List.mem_of_mem_filter m)).grow zb
      apply (PoolSteps.mul _ _ hp.2 hp.1).bind; intro y _ _ zc hy
      exact PoolSteps.add _ _ (valBound_grow ha zc) hy
    · rintro ⟨entry, value⟩ m d b zb hd
      have ⟨he, hx⟩ := List.of_mem_zip m
      exact addToStep d entry value hd (valBound_grow (ho entry he) (z.trans zb))
        (valBound_grow (hv value hx) (z.trans zb))
  · exact ⟨fun _ run => by simp [Option.failure_eq_none] at run⟩

/-- The mask of a one-hot keeps `I` and bounds its values. -/
private theorem maskStep {s : Builder} (o : OneHot) (ho : ListBound o.entries s) : StateStep I s o.mask ListBound := by
  unfold OneHot.mask
  apply (StateStep.foldList _ _ _ (fun (p : List Val × Val) b => ListBound p.1 b ∧ ValBound p.2 b)
    ⟨by simp [ListBound], constant_bound 0 _⟩ ?_).bind
  · rintro ⟨above, _⟩ t _ _ ⟨ha, _⟩
    exact .pure fun v m => (List.mem_append.mp m).elim (fun h => List.eq_of_mem_replicate h ▸ constant_bound 1 t)
      (ha v)
  · rintro x m ⟨mask, above⟩ b z ⟨hm, ha⟩
    apply (PoolSteps.add _ _ ha (valBound_grow (ho x (List.mem_of_mem_drop (List.mem_reverse.mp m))) z)).bind
    intro y c _ zc hy
    exact .pure ⟨fun v m => (List.mem_cons.mp m).elim (· ▸ hy) fun h => valBound_grow (hm v h) zc, hy⟩

/-- The record of a claim keeps `I` and bounds its cells. -/
theorem Claim.record_ready {s : Builder} (c : Claim) (hd : Bounded c.digest s) (hi : ValBound c.index s)
    (hl : ValBound c.level s) : StateStep I s c.record PackedBound := by
  have word (v : Val) (t : Builder) (hv : ValBound v t) : StateStep I t (do
      let limbs ← v.limbs
      let pad ← Word.constant 0
      guard (limbs[1] = pad ∧ limbs[2] = pad)
      pure limbs[0]) (fun w b => w < b.values.size) := by
    apply (HashInputSteps.limbs v hv).bind; intro limbs u _ z hb
    apply (HashInputSteps.constant 0 u).bind; intro _ _ _ z' _
    apply (guardStep _ _).bind; intro _ _ _ z'' _
    exact .pure ((hb _ (by simp)).trans_le (z'.trans z''))
  unfold Claim.record
  dsimp only
  apply (word _ s hi).bind; intro i t _ z hi'
  apply (word _ t (valBound_grow hl z)).bind; intro l b _ z' hl'
  have digest (k : Nat) (hk : k < 4) : c.digest[k] < b.values.size := (hd _ (by simp)).trans_le (z.trans z')
  exact .pure ⟨limbsBound (digest 0 (by decide)) (digest 1 (by decide)) (digest 2 (by decide)),
    limbsBound (digest 3 (by decide)) (hi'.trans_le z') hl'⟩

/-- A given claim keeps `I` and the bounds of the pool. -/
theorem Pool.give_ready {s : Builder} (p : Pool) (c : Claim) (hp : PoolBound p s) (hd : Bounded c.digest s)
    (hi : ValBound c.index s) (hl : ValBound c.level s) : StateStep I s (p.give c) PoolBound := by
  unfold Pool.give
  apply (Claim.record_ready c hd hi hl).bind; intro r t _ z hr
  have q := hp.grow z
  exact .pure { q with gives := fun x m => (Array.mem_push.mp m).elim (q.gives x) (· ▸ hr) }

/-- A taken claim keeps `I` and the bounds of the pool. -/
theorem Pool.take_ready {s : Builder} (p : Pool) (c : Claim) (hp : PoolBound p s) (hd : Bounded c.digest s)
    (hi : ValBound c.index s) (hl : ValBound c.level s) : StateStep I s (p.take c) PoolBound := by
  unfold Pool.take
  apply (Claim.record_ready c hd hi hl).bind; intro r t _ z hr
  have q := hp.grow z
  exact .pure { q with takes := fun x m => (Array.mem_push.mp m).elim (q.takes x) (· ▸ hr) }

/-- A hash unit keeps `I` and the bounds of the pool. -/
theorem Pool.unit_ready {s : Builder} (p : Pool) (node : Node) (hp : PoolBound p s) :
    StateStep I s (p.unit node) PoolBound := by
  unfold Pool.unit
  apply (StateStep.mapVector _ (P := fun (d : Digest) b => Bounded d b) (fun h z => h.grow z) fun c _ t _ =>
    StateStep.mapVector c (P := fun i b => i < b.values.size) (fun h z => h.trans_le z)
      fun v _ u _ => PoolSteps.free v u).bind
  intro children t₁ _ z₁ hc
  apply (PoolSteps.free _ _).bind; intro index t₂ _ z₂ hi
  apply (PoolSteps.free _ _).bind; intro level t₃ h₃ z₃ hl
  dsimp only
  have a₃ := HashInputSteps.allocated h₃
  apply (PoolSteps.mul _ _ (ofWord_bound a₃ (hi.trans_le z₃)) (constant_bound _ _)).bind
  intro child t₄ _ z₄ hch
  apply (PoolSteps.mul _ _ (valBound_grow (ofWord_bound a₃ hl) z₄) (constant_bound _ _)).bind
  intro below t₅ _ z₅ hb
  have z₁₅ := z₂.trans (z₃.trans (z₄.trans z₅))
  have c₀ : Bounded children[0] t₅ := (hc _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem ..))).grow z₁₅
  have c₁ : Bounded children[1] t₅ := (hc _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem ..))).grow z₁₅
  apply (merkle_hash_inputs (children[0].toList ++ children[1].toList)
    fun j m => (List.mem_append.mp m).elim (c₀ j) (c₁ j)).bind
  intro d t₆ h₆ z₆ hd
  have a₆ := HashInputSteps.allocated h₆
  have z₃₆ := z₄.trans (z₅.trans z₆)
  have i₆ : index < t₆.values.size := hi.trans_le (z₃.trans z₃₆)
  have l₆ : level < t₆.values.size := hl.trans_le z₃₆
  apply (Pool.give_ready _ _ (hp.grow (z₁.trans (z₁₅.trans z₆))) hd (ofWord_bound a₆ i₆) (ofWord_bound a₆ l₆)).bind
  intro q₁ t₇ _ z₇ hq₁
  have z₅₇ := z₆.trans z₇
  apply (Pool.take_ready _ _ hq₁ (c₀.grow z₅₇) (valBound_grow hch (z₅.trans z₅₇)) (valBound_grow hb z₅₇)).bind
  intro q₂ t₈ _ z₈ hq₂
  apply (PoolSteps.add _ _ (valBound_grow hch (z₅.trans (z₅₇.trans z₈))) (constant_bound _ _)).bind
  intro next t₉ _ z₉ hn
  have z₅₉ := z₅₇.trans (z₈.trans z₉)
  apply (Pool.take_ready _ _ (hq₂.grow z₉) (c₁.grow z₅₉) hn (valBound_grow hb z₅₉)).bind
  intro q₃ t₁₀ _ z₁₀ hq₃
  have z₆₁₀ := z₇.trans (z₈.trans (z₉.trans z₁₀))
  have unit : Bounded children[0] t₁₀ ∧ Bounded children[1] t₁₀ ∧ index < t₁₀.values.size ∧
      level < t₁₀.values.size :=
    ⟨c₀.grow (z₆.trans z₆₁₀), c₁.grow (z₆.trans z₆₁₀), i₆.trans_le z₆₁₀, l₆.trans_le z₆₁₀⟩
  exact .pure { hq₃ with units := fun u m => (Array.mem_push.mp m).elim (hq₃.units u) (· ▸ unit) }

/-- A free claim keeps `I` and the bounds of the pool. -/
theorem Pool.free_ready {s : Builder} (p : Pool) (hint : Hint) (hp : PoolBound p s) :
    StateStep I s (p.free hint) PoolBound := by
  unfold Pool.free
  apply (StateStep.mapVector _ (P := fun i b => i < b.values.size) (fun h z => h.trans_le z)
    fun v _ u _ => PoolSteps.free v u).bind
  intro digest t₁ _ z₁ hd
  apply (PoolSteps.free _ _).bind; intro index t₂ _ z₂ hi
  apply (PoolSteps.free _ _).bind; intro level t₃ h₃ z₃ hl
  have a₃ := HashInputSteps.allocated h₃
  have z₁₃ := z₂.trans z₃
  exact Pool.give_ready _ _ (hp.grow (z₁.trans z₁₃)) (fun j m => (hd j m).trans_le z₁₃)
    (ofWord_bound a₃ (hi.trans_le z₃)) (ofWord_bound a₃ hl)

/-- A sink keeps `I` and the bounds of the pool. -/
theorem Pool.sink_ready {s : Builder} (p : Pool) (hint : Hint) (hp : PoolBound p s) :
    StateStep I s (p.sink hint) PoolBound := by
  unfold Pool.sink
  apply (StateStep.mapVector _ (P := fun i b => i < b.values.size) (fun h z => h.trans_le z)
    fun v _ u _ => PoolSteps.free v u).bind
  intro digest t₁ _ z₁ hd
  apply (PoolSteps.free _ _).bind; intro index t₂ h₂ z₂ hi
  exact Pool.take_ready _ _ (hp.grow (z₁.trans z₂)) (fun j m => (hd j m).trans_le z₂)
    (ofWord_bound (HashInputSteps.allocated h₂) hi) (constant_bound 0 _)

/-- The close of a bounded pool keeps `I` and the bounds of the pool. -/
theorem Pool.close_ready {s : Builder} (p : Pool) (sizes : Sizes) (hp : PoolBound p s) :
    StateStep I s (p.close sizes) PoolBound := by
  have hints (rs : Array (Val × Val)) (t : Builder) :=
    StateStep.mapList (I := I) rs.toList (s := t) (f := Hint.of) (P := fun _ _ => True) (fun h _ => h)
      fun r _ u _ => by
        unfold Hint.of
        exact (valueStep _ u).bind fun _ v _ _ _ => (valueStep _ v).bind fun _ _ _ _ _ => .pure trivial
  unfold Pool.close
  apply (hints _ s).bind; intro _ t₁ _ z₁ _
  apply (hints _ t₁).bind; intro _ t₂ _ z₂ _
  apply (optionStep _ t₂).bind; rintro ⟨units, frees, sinks⟩ t₃ _ z₃ _
  dsimp only
  apply (StateStep.foldList units p Pool.unit PoolBound (hp.grow (z₁.trans (z₂.trans z₃)))
    fun n _ q _ _ hq => Pool.unit_ready q n hq).bind
  intro q₁ t₄ _ z₄ hq₁
  apply (StateStep.foldList frees q₁ Pool.free PoolBound hq₁ fun h _ q _ _ hq => Pool.free_ready q h hq).bind
  intro q₂ t₅ _ z₅ hq₂
  apply (StateStep.foldList sinks q₂ Pool.sink PoolBound hq₂ fun h _ q _ _ hq => Pool.sink_ready q h hq).bind
  intro q₃ t₆ _ z₆ hq₃
  apply (hints _ t₆).bind; intro _ t₇ _ z₇ _
  apply (hints _ t₇).bind; intro _ t₈ _ z₈ _
  apply (optionStep _ t₈).bind; intro dest t₉ _ z₉ _
  have hq := hq₃.grow (z₇.trans (z₈.trans z₉))
  apply (PoolSteps.shuffle _ dest fun r m => hq.gives r (Array.mem_toList_iff.mp m)).bind
  intro out t₁₀ _ z₁₀ ho
  apply (StateStep.forList _ _ _ (fun _ _ => True) trivial ?_).bind
  · intro _ t₁₁ _ z₁₁ _; exact .pure (hq.grow (z₁₀.trans z₁₁))
  · rintro ⟨given, take⟩ m _ b zb _
    have ⟨mo, mt⟩ := List.of_mem_zip m
    have ht := (hq.takes take (Array.mem_toList_iff.mp mt)).grow (z₁₀.trans zb)
    have hto := (ho given mo).grow zb
    apply (PoolSteps.assertEq _ _ hto.1 ht.1).bind; intro _ c _ zc _
    apply (PoolSteps.assertEq _ _ (valBound_grow hto.2 zc) (valBound_grow ht.2 zc)).bind; intro _ _ _ _ _
    exact .pure trivial

/-- The leaf of a path keeps `I` and bounds its words. -/
theorem leaf_ready {s : Builder} (path : LeanVM.Protocol.Compile.Opening) (rowWords : OneHot)
    (hr : ListBound rowWords.entries s) :
    StateStep I s (leaf path rowWords) (fun ws b => ∀ w ∈ ws, w < b.values.size) := by
  unfold leaf
  exact StateStep.mapList _ (P := fun w b => w < b.values.size) (fun h z => h.trans_le z)
    fun _ _ _ _ => PoolSteps.free _ _

open LeafSelected

private theorem blockStep {s : Builder} {o : OneHot} {m : List Val} (ho : OneHotBound o s)
    (hm : ListBound m s) (i : Nat) : StateStep I s (planBlock o m i) BlockBound := by
  unfold planBlock
  apply (PoolSteps.add _ _ (threshold_bound hm _) (threshold_bound hm _)).bind
  intro stop t _ st hstop
  apply (PoolSteps.mul _ _ hstop (constant_bound _ _)).bind
  intro top u _ tu htop
  apply (PoolSteps.add _ _ (flag_bound (ho.grow (st.trans tu)) _) htop).bind
  intro corner v _ uv hc
  exact .pure ⟨valBound_grow hstop (tu.trans uv), valBound_grow htop uv, hc⟩

private theorem prepareStep {s : Builder} {o : OneHot} (ho : OneHotBound o s) :
    StateStep I s (prepare o) (ScheduleBound o) := by
  unfold prepare
  split
  · exact .pure ‹o.low = o.high›
  simp only [buildPlan, bind_assoc, pure_bind]
  apply (maskStep o ho).bind
  intro m t _ st hm
  have blocks : StateStep I t ((List.range (o.high / 17 + 1)).mapM (planBlock o m))
      (fun bs u => ∀ b ∈ bs, BlockBound b u) :=
    StateStep.mapList _ (P := BlockBound) (fun h z => h.grow z)
      fun i _ _ z => blockStep (ho.grow (st.trans z)) (listBound_grow hm z) i
  constructor
  intro q u ht run
  rw [StateT.run_bind] at run
  obtain ⟨⟨bs,v⟩,steps,done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  obtain ⟨hv, tv, hb⟩ := blocks.run ht steps
  exact ⟨hv, tv, rfl, by simpa using mapM_run_length _ _ steps, ho.grow (st.trans tv), listBound_grow hm tv, hb⟩

private theorem laneStep {s : Builder} {m p : Val} {x : Word}
    (hm : ValBound m s) (hx : x < s.values.size) (hp : ValBound p s) :
    StateStep I s (laneGate m x p) (fun w t => w < t.values.size) := by
  unfold laneGate
  apply (HashInputSteps.limbs m hm).bind
  intro a t _ st ha
  apply (HashInputSteps.limbs p (valBound_grow hp st)).bind
  intro c u hu tu hc
  have z := Nat.zero_lt_of_lt (HashInputSteps.allocated hu).base
  have h : Bounded #v[x,0,0] u := by
    intro i hi
    simp at hi
    rcases hi with rfl | rfl
    · exact hx.trans_le (st.trans tu)
    · exact z
  apply (HashInputSteps.gate (ha.grow tu) h hc).bind
  exact fun _ _ _ _ hd => .pure (hd _ (by simp))

private theorem inputStep {s : Builder} {o : OneHot} {p : Plan} (hp : PlanBound o p s)
    {row : List Word} (hr : ∀ x ∈ row, x < s.values.size) {b : Block} (hb : BlockBound b s)
    (i : Nat) (j : Fin 17) : StateStep I s (inputAt p row b i j) (fun w t => w < t.values.size) := by
  apply StateStep.of_ready
  intro hs
  have ho : OneHotBound p.o s := hp.1.symm ▸ hp.2.2.1
  have hx := LeafSelected.word_bound (HashInputSteps.allocated hs) hr (17*i+j.val)
  simp only [inputAt]
  split
  · exact .pure hx
  split
  · refine (HashInputSteps.limbs _ ?_).bind fun _ _ _ _ ha => .pure (ha _ (by simp))
    split
    · exact hb.2.2
    · exact flag_bound ho _
  · refine laneStep ?_ hx ?_
    · split
      · exact flag_bound ho _
      · exact LeafSelected.getD_bound hp.2.2.2.1 _ (constant_bound _ _)
    · split
      · exact hb.2.2
      · exact flag_bound ho _

private theorem fixStep {s : Builder} (p : Plan) {b : Block} (hb : BlockBound b s)
    (i : Nat) {v : Vector Word 17} (hv : Bounded v s) : StateStep I s (fixEnd p b i v) Bounded := by
  unfold fixEnd
  split
  · refine (laneStep (constant_bound _ _) (hv _ (by simp)) hb.2.1).bind fun z t _ st hz => ?_
    refine StateStep.pure fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [Vector.getElem_toList, Vector.getElem_set]
    split
    · exact hz
    · exact hv.grow st _ (by simp)
  · exact .pure hv

private theorem roundStep {s : Builder} {o : OneHot} {p : Plan} (hp : PlanBound o p s)
    {row : List Word} (hr : ∀ x ∈ row, x < s.values.size) {a : Acc} (ha : AccBound a s)
    {b : Block} (hb : BlockBound b s) (i : Nat) :
    StateStep I s (round p row a (b,i)) AccBound := by
  unfold round
  apply (StateStep.mapVector _ (P := fun w t => w < t.values.size) (fun h z => h.trans_le z)
    fun j _ _ z => inputStep (hp.grow z) (fun x hx => (hr x hx).trans_le z) (hb.grow z) i j).bind
  intro v t _ st hv
  refine (fixStep p (hb.grow st) i hv).bind fun input u _ tu hin => ?_
  have su := st.trans tu
  have prev : PrevBound a.1 u := fun l e => (ha.1 l e).grow su
  refine (absorbBlock_ready hin prev).bind fun l r _ ur hl => ?_
  have sr := su.trans ur
  have stop := valBound_grow hb.1 sr
  refine (PoolSteps.mul _ _ stop (lo_bound hl)).bind fun x r₁ _ g₁ hx => ?_
  refine (PoolSteps.add _ _ (valBound_grow ha.2.1 (sr.trans g₁)) hx).bind fun low r₂ h₂ g₂ hlow => ?_
  have rr₂ := g₁.trans g₂
  have high := ofWord_bound (HashInputSteps.allocated h₂) (hl.grow rr₂ l[3] (by simp))
  refine (PoolSteps.mul _ _ (valBound_grow stop rr₂) high).bind fun y r₃ _ g₃ hy => ?_
  refine (PoolSteps.add _ _ (valBound_grow ha.2.2 (sr.trans (rr₂.trans g₃))) hy).bind fun z r₄ _ g₄ hz => ?_
  refine StateStep.pure ⟨?_, valBound_grow hlow (g₃.trans g₄), hz⟩
  rintro _ ⟨⟩
  exact hl.grow (rr₂.trans (g₃.trans g₄))

private theorem hashPrefixStep {s : Builder} {o : OneHot} {q : Option Plan} (hq : ScheduleBound o q s)
    {ws : List Word} (hw : ∀ x ∈ ws, x < s.values.size) : StateStep I s (hashPrefix q ws) Bounded := by
  cases q with
  | none => exact merkle_hash_inputs ws hw
  | some p =>
    have hp : PlanBound o p s := hq
    have initial : AccBound start s := ⟨(fun _ h => nomatch h), constant_bound _ _, constant_bound _ _⟩
    refine (StateStep.foldList p.blocks.zipIdx start (round p ws) AccBound initial ?_).bind ?_
    · rintro ⟨b,i⟩ mem a t st ha
      have planT := hp.grow st
      exact roundStep planT (fun x hx => (hw x hx).trans_le st) ha
        (planT.2.2.2.2 b (List.fst_mem_of_mem_zipIdx mem)) i
    · intro a t _ _ ha
      refine (HashInputSteps.limbs _ ha.2.1).bind fun x u _ tu hx => ?_
      refine (HashInputSteps.limbs _ (valBound_grow ha.2.2 tu)).bind fun y v _ uv hy => ?_
      refine StateStep.pure fun i hi => ?_
      simp at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact hx.grow uv _ (by simp)
      · exact hx.grow uv _ (by simp)
      · exact hx.grow uv _ (by simp)
      · exact hy _ (by simp)

/-- The bounds of the state of the loop of an opening, which holds the pool, the entry before, the rows and the
cells. -/
private def LoopBound (st : Pool × (Val × Val) × List (Val × Val) × List (Word × List Word × Val)) (b : Builder) :
    Prop :=
  PoolBound st.1 b ∧ PackedBound st.2.1 b ∧ (∀ r ∈ st.2.2.1, PackedBound r b) ∧ ∀ e ∈ st.2.2.2, EntryBound e b

private theorem constants_bound {xs : List Nat} {f : Nat → Option K} {ls : List Val} (s : Builder)
    (e : xs.mapM (fun h => do pure (Val.constant (ofK (← f h)))) = some ls) : ListBound ls s := by
  have h := List.mapM_eq_some_iff_forall₂.mp e
  clear e
  induction h with
  | nil => exact fun _ m => nomatch m
  | cons r _ ih =>
    intro v m
    rcases List.mem_cons.mp m with rfl | m
    · obtain ⟨k, -, e⟩ := Option.bind_eq_some_iff.mp r
      cases e
      exact constant_bound _ s
    · exact ih v m

/-- An opening keeps `I` and the bounds of the pool, and bounds its folded rows. The tree, the one-hot of the row
length and the query slots are bounded, and `fold` keeps `I` and bounds its value at each bounded row. -/
theorem opening_ready {s : Builder} (pool : Pool) (tree : Tree) (queries : List Val) (entries : List Entry)
    (rowWords : OneHot) (fold : List Word → Build Val) (hp : PoolBound pool s)
    (root : Bounded tree.root s) (active : ValBound tree.active s) (height : ListBound tree.height.entries s)
    (row : ListBound rowWords.entries s) (hq : ListBound queries s)
    (hf : ∀ ws t, s.values.size ≤ t.values.size → (∀ w ∈ ws, w < t.values.size) →
      StateStep I t (fold ws) ValBound) :
    StateStep I s (opening pool tree queries entries rowWords fold)
      (fun r b => ListBound r.1 b ∧ PoolBound r.2 b) := by
  unfold opening
  apply (guardStep _ _).bind; intro _ t₁ _ z₁ _
  dsimp only
  apply (optionStep _ _).bind; intro levels t₂ _ z₂ hl
  have z₁₂ := z₁.trans z₂
  apply (selectStep _ _ (listBound_grow height z₁₂) (constants_bound t₂ hl)).bind; intro sel t₃ _ z₃ hs
  apply (PoolSteps.mul _ _ (valBound_grow active (z₁₂.trans z₃)) hs).bind; intro leafLevel t₄ _ z₄ hll
  apply (PoolSteps.booleans _ _).bind; intro repeats t₅ _ z₅ hrep
  have z₁₅ := z₁₂.trans (z₃.trans (z₄.trans z₅))
  apply (prepareStep (o := rowWords) (listBound_grow row z₁₅)).bind
  intro sched tp _ zp planned
  have z₁₅ := z₁₅.trans zp
  have z₅ := z₅.trans zp
  apply (StateStep.foldList _ _ _ LoopBound ⟨hp.grow z₁₅, ⟨constant_bound 0 _, constant_bound 0 _⟩,
    by simp, by simp⟩ ?_).bind
  · rintro ⟨q, _, rows, cells⟩ t₆ _ z₆ ⟨hq₆, _, hrows, hcells⟩
    have z₁₆ := z₁₅.trans z₆
    dsimp only
    apply (optionStep _ _).bind; intro top t₇ _ z₇ _
    apply (PoolSteps.mul _ _ (valBound_grow active (z₁₆.trans z₇)) (constant_bound _ _)).bind; intro lv t₈ _ z₈ hlv
    have z₆₈ := z₇.trans z₈
    apply (Pool.take_ready _ _ (hq₆.grow z₆₈) (root.grow (z₁₆.trans z₆₈)) (constant_bound 0 _) hlv).bind
    intro q' t₉ _ z₉ hq'
    have z₆₉ := z₆₈.trans z₉
    apply (PoolSteps.shuffle _ _ fun r m => (hrows r m).grow z₆₉).bind
    intro moved t₁₀ _ z₁₀ hm
    apply (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) ?_).bind
    · intro values t₁₁ _ z₁₁ hv
      have z := z₁₀.trans z₁₁
      have bound := hq'.grow z
      have opened : ∀ o ∈ q'.openings.push ⟨tree, rowWords, queries, cells⟩, ∀ e ∈ o.entries, EntryBound e t₁₁ :=
        fun o m e n => (Array.mem_push.mp m).elim (fun old => bound.openings o old e n)
          fun h => by subst h; exact (hcells e n).grow (z₆₉.trans z)
      exact .pure ⟨hv, { bound with openings := opened }⟩
    · rintro ⟨⟨index, value⟩, query⟩ m b zb
      have ⟨mm, mq⟩ := List.of_mem_zip m
      have hx := (hm _ mm).grow zb
      apply (PoolSteps.assertEq _ _ hx.1 (valBound_grow (hq query mq) (z₁₆.trans (z₆₉.trans (z₁₀.trans zb))))).bind
      intro _ _ _ z _
      exact .pure (valBound_grow hx.2 z)
  · rintro ⟨rep, entry⟩ m ⟨q, before, rows, cells⟩ b zb ⟨hqb, hbefore, hrows, hcells⟩
    have hrep' : ValBound rep b := (List.mem_cons.mp (List.of_mem_zip m).1).elim (· ▸ constant_bound 0 b)
      fun m => valBound_grow (hrep rep m) (zp.trans zb)
    have zs := z₁₅.trans zb
    dsimp only
    apply (PoolSteps.free _ _).bind; intro index c₁ _ y₁ hi
    apply (leaf_ready _ _ (listBound_grow row (zs.trans y₁))).bind; intro ws c₂ hc₂ y₂ hws
    have b₂ := y₁.trans y₂
    apply (assertEqIfStep _ _ _ (valBound_grow hrep' b₂) (ofWord_bound (HashInputSteps.allocated hc₂) (hi.trans_le y₂))
      (valBound_grow hbefore.1 b₂)).bind
    intro _ c₃ _ y₃ _
    apply (hf ws c₃ (zs.trans (b₂.trans y₃)) fun w n => (hws w n).trans_le y₃).bind; intro folded c₄ _ y₄ hfo
    have b₄ := b₂.trans (y₃.trans y₄)
    apply (muxStep _ _ _ (valBound_grow hrep' b₄) (valBound_grow hbefore.2 b₄) hfo).bind
    intro value c₅ _ y₅ hval
    have w₅ := y₃.trans (y₄.trans y₅)
    apply (hashPrefixStep (planned.grow (zb.trans (b₄.trans y₅))) (ws := ws) fun w n => (hws w n).trans_le w₅).bind; intro d c₆ _ y₆ hd
    have b₆ := b₄.trans (y₅.trans y₆)
    apply (PoolSteps.add _ _ (constant_bound 1 _) (valBound_grow hrep' b₆)).bind
    intro selector c₇ _ y₇ hsel
    apply (PoolSteps.mul _ _ hsel (valBound_grow hll (z₅.trans (zb.trans (b₆.trans y₇))))).bind
    intro lvl c₈ h₈ y₈ hlvl
    have i₈ : index < c₈.values.size := hi.trans_le (y₂.trans (w₅.trans (y₆.trans (y₇.trans y₈))))
    apply (Pool.give_ready _ _ (hqb.grow (b₆.trans (y₇.trans y₈))) (hd.grow (y₇.trans y₈))
      (ofWord_bound (HashInputSteps.allocated h₈) i₈) hlvl).bind
    intro q' c₉ h₉ y₉ hq'
    have z := b₆.trans (y₇.trans (y₈.trans y₉))
    have v₉ := y₆.trans (y₇.trans (y₈.trans y₉))
    have i₉ : index < c₉.values.size := i₈.trans_le y₉
    have pair : PackedBound (.ofWord index, value) c₉ :=
      ⟨ofWord_bound (HashInputSteps.allocated h₉) i₉, valBound_grow hval v₉⟩
    have cell : EntryBound (index, ws, rep) c₉ :=
      ⟨i₉, fun w n => (hws w n).trans_le (w₅.trans v₉), valBound_grow hrep' z⟩
    exact .pure ⟨hq', pair, fun r n => (List.mem_append.mp n).elim (fun h => (hrows r h).grow z)
      fun h => (List.mem_singleton.mp h) ▸ pair, fun e n => (List.mem_append.mp n).elim (fun h => (hcells e h).grow z)
      fun h => (List.mem_singleton.mp h) ▸ cell⟩
end

/-- Each run of the walk keeps the builder and the sponge and returns a value with `P`. -/
def Reading {α : Type} (f : Walk α) (P : α → Prop) : Prop :=
  ∀ t s x u b, (f.run t).run s = some ((x, u), b) → b = s ∧ u.sponge = t.sponge ∧ P x

theorem Reading.pure {α : Type} {a : α} {P : α → Prop} (h : P a) : Reading (pure a) P :=
  fun _ _ _ _ _ run => by cases run; exact ⟨rfl, rfl, h⟩

theorem Reading.bind {α β : Type} {f : Walk α} {g : α → Walk β} {P : α → Prop} {Q : β → Prop}
    (first : Reading f P) (next : ∀ a, P a → Reading (g a) Q) : Reading (f >>= g) Q := by
  intro t s x u b run
  change ((f.run t).run s).bind _ = _ at run
  obtain ⟨⟨⟨a, v⟩, c⟩, ra, rb⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨rfl, sv, pa⟩ := first _ _ _ _ _ ra
  obtain ⟨rfl, su, qx⟩ := next a pa _ _ _ _ _ rb
  exact ⟨rfl, su.trans sv, qx⟩

theorem Reading.mapList {α β : Type} {f : α → Walk β} (xs : List α)
    (each : ∀ a, Reading (f a) (fun _ => True)) : Reading (xs.mapM f) (fun _ => True) := by
  induction xs with
  | nil => exact Reading.pure trivial
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact Reading.bind (each x) fun _ _ => Reading.bind ih fun _ _ => Reading.pure trivial

/-- The entries of an opening read only the transcript. The builder and the sponge stay, and the pool changes only
its nodes. -/
theorem entries_run {pool : Pool} {tree : Tree} {queries : List Val} {rowWords : Nat} {t : Transcript}
    {s b : Builder} {x : List Entry × Pool} {u : Transcript}
    (run : ((entries pool tree queries rowWords).run t).run s = some ((x, u), b)) :
    b = s ∧ u.sponge = t.sponge ∧ x.2 = { pool with nodes := x.2.nodes } := by
  have value (v : Val) : Reading (liftM v.value : Walk E) (fun _ => True) :=
    fun _ _ _ _ _ run => by cases run; exact ⟨rfl, rfl, trivial⟩
  have paths (sorted : List Nat) (height row : Nat) :
      Reading (Spec.VerifierCircuit.Universal.Merkle.readPaths sorted height row) (fun _ => True) := by
    unfold Spec.VerifierCircuit.Universal.Merkle.readPaths
    refine Reading.bind (fun _ _ _ _ _ run => by cases run; exact ⟨rfl, rfl, trivial⟩) fun r _ => ?_
    split
    · exact Reading.pure trivial
    · exact fun _ _ _ _ _ run => ⟨readPaths_builder run, (readPaths_transcript run).1.symm, trivial⟩
  have read (ps : List LeanVM.Protocol.Compile.Opening) :
      Reading (liftM (pool.read tree.number ps) : Walk Pool) (fun q => q = { pool with nodes := q.nodes }) := by
    intro t s q u b run
    cases e : pool.read tree.number ps with
    | none => rw [e] at run; cases run
    | some r =>
      rw [e] at run; cases run
      unfold Pool.read at e
      obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.mp e
      cases e
      exact ⟨rfl, rfl, rfl⟩
  have walk : Reading (entries pool tree queries rowWords) (fun x => x.2 = { pool with nodes := x.2.nodes })
      := by
    unfold entries
    refine Reading.bind (Reading.mapList queries fun q => Reading.bind (value q) fun _ _ => Reading.pure trivial)
      fun _ _ => ?_
    refine Reading.bind (paths _ _ _) fun ps _ => ?_
    exact Reading.bind (read ps) fun _ h => Reading.pure h
  exact walk _ _ _ _ _ run

/-- The entries of an opening keep the builder ready and the pool bounded. -/
theorem entries_ready {s : Builder} {t : Transcript} (pool : Pool) (tree : Tree) (queries : List Val)
    (rowWords : Nat) (hp : PoolBound pool s) :
    ReadyWalk s t (entries pool tree queries rowWords) (fun r b => PoolBound r.2 b) := by
  constructor; intro x u b hs ht run
  obtain ⟨rfl, sponge, e⟩ := entries_run run
  exact ⟨hs, le_rfl, sponge ▸ ht, e ▸ ⟨hp.gives, hp.takes, hp.units, hp.openings⟩⟩

/-- An opening of the pool keeps the builder ready and the pool bounded, and bounds its folded rows. -/
theorem open_ready {s : Builder} {t : Transcript} (pool : Pool) (tree : Tree) (queries : List Val)
    (rowWords : OneHot) (fold : List Word → Build Val) (hp : PoolBound pool s)
    (root : Bounded tree.root s) (active : ValBound tree.active s) (height : ListBound tree.height.entries s)
    (row : ListBound rowWords.entries s) (hq : ListBound queries s)
    (hf : ∀ ws b, s.values.size ≤ b.values.size → (∀ w ∈ ws, w < b.values.size) → ReadyStep b (fold ws) ValBound) :
    ReadyWalk s t («open» pool tree queries rowWords fold)
      (fun r b => ListBound r.1 b ∧ PoolBound r.2 b) := by
  unfold «open»
  apply (entries_ready pool tree queries rowWords.value hp).bind
  rintro ⟨es, q⟩ u b z hq'
  exact ReadyWalk.liftBuild (opening_ready q tree queries es rowWords fold hq' (root.grow z)
    (valBound_grow active z) (listBound_grow height z) (listBound_grow row z) (listBound_grow hq z)
    fun ws c zc hw => hf ws c (z.trans zc) hw)

end VerifierCircuit.Proof
