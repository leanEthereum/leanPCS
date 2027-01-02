module

public import VerifierCircuit.Proof.FinishWhirUReadyQueries

/-! # Readiness of the WHIR rows of a level and the bounds of a fold state

The coordinates of bounded query slots are bounded. `OpeningsReady` is the readiness of the Merkle openings with a
bound of the pool, which the pool part proves for its openings. The rows of a level, a switched opening, then keep the
builder ready and bound the rows and the pool. `FoldBoundU` bounds each value of a WHIR fold state.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (FoldState Openings)

/-- The coordinates of bounded query slots are bounded. -/
theorem coordinates_ready {s : Builder} (mu : Nat) {qs : List Val} (hq : ListBound qs s) :
    ReadyStep s (Spec.VerifierCircuit.Whir.coordinates mu qs) (fun cs b => ∀ c ∈ cs, ListBound c b) := by
  unfold Spec.VerifierCircuit.Whir.coordinates
  refine StateStep.mapList _ (fun h z => listBound_grow h z) fun q m b z => ?_
  let P := fun (p : Val × Array Val) (c : Builder) => ValBound p.1 c ∧ ListBound p.2.toList c
  apply (StateStep.forList _ _ _ P ⟨valBound_grow (hq q m) z, by simp [ListBound]⟩ ?_).bind
  · rintro ⟨_, out⟩ _ _ _ ⟨_, ho⟩; exact .pure ho
  rintro ⟨r, i⟩ _ ⟨w, out⟩ c _ ⟨hw, ho⟩
  apply (readyMul _ _ hw (constant_bound _ _)).bind; intro y _ _ z₁ hy
  have ho' : ListBound (out.push y).toList _ := fun v m => by
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at m
    exact m.elim (fun m => valBound_grow (ho v m) z₁) (· ▸ hy)
  dsimp only
  split
  · apply (readyAdd _ _ (valBound_grow hw z₁) (constant_bound _ _)).bind; intro a _ _ z₂ ha
    apply (readyMul _ _ (valBound_grow hw (z₁.trans z₂)) ha).bind; intro w' _ _ z₃ hw'
    exact .pure ⟨hw', listBound_grow ho' (z₂.trans z₃)⟩
  · exact .pure ⟨valBound_grow hw z₁, ho'⟩


/-- The readiness of the Merkle openings of WHIR with a bound `bound` of the pool: the bound grows with the builder,
the empty pool is bounded, an opening keeps the builder ready, and the closing of a bounded pool keeps it bounded. -/
structure OpeningsReady (merkle : Openings) (bound : merkle.Pool → Builder → Prop) : Prop where
  grow {p : merkle.Pool} {b c : Builder} : bound p b → b.values.size ≤ c.values.size → bound p c
  default (b : Builder) : bound merkle.default b
  /-- An opening of a bounded tree at bounded query slots with a ready fold keeps the builder ready and bounds its
  rows and its pool. -/
  «open» {s : Builder} (t : Transcript) (pool : merkle.Pool) (tree : Universal.Merkle.Tree) (queries : List Val)
    (rowWords : OneHot) (fold : List Word → Build Val) : bound pool s → Bounded tree.root s →
    OneHotBound tree.height s → ValBound tree.active s → ListBound queries s → OneHotBound rowWords s →
    (∀ (ws : List Word) (b : Builder), s.values.size ≤ b.values.size → (∀ w ∈ ws, w < b.values.size) →
      ReadyStep b (fold ws) ValBound) →
    ReadyWalk s t (merkle.open pool tree queries rowWords fold) (fun r b => ListBound r.1 b ∧ bound r.2 b)
  close {s : Builder} (pool : merkle.Pool) (sizes : Universal.Merkle.Sizes) : bound pool s →
    ReadyStep s (merkle.close pool sizes) bound

/-- The rows of a level keep the builder ready and bound the rows and the pool. -/
theorem rowsU_ready {merkle : Openings} {bound : merkle.Pool → Builder → Prop} (h : OpeningsReady merkle bound)
    {s : Builder} (t : Transcript) (pool : merkle.Pool) (tree : Universal.Merkle.Tree) (positions : List Val)
    (rowWords : OneHot) (fold : List Word → Build Val) (hp : bound pool s)
    (hr : Bounded tree.root s) (hh : OneHotBound tree.height s) (ha : ValBound tree.active s)
    (hq : ListBound positions s) (hw : OneHotBound rowWords s)
    (hf : ∀ (ws : List Word) (b : Builder), s.values.size ≤ b.values.size → (∀ w ∈ ws, w < b.values.size) →
      ReadyStep b (fold ws) ValBound) :
    ReadyWalk s t (Universal.Whir.rows merkle pool tree positions rowWords fold)
      (fun r b => ListBound r.1 b ∧ bound r.2 b) := by
  unfold Universal.Whir.rows
  have step (u : Transcript) := h.open u pool tree positions rowWords fold hp hr hh ha hq hw hf
  refine switched_ready _ _ ha ⟨fun v m => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; exact constant_bound _ _, hp⟩
    (fun hx z => ⟨listBound_grow hx.1 z, h.grow hx.2 z⟩) (step _) (step _) fun a b z ha' => ?_
  exact Mux.prod_ready (A := ListBound) (fun hx z => listBound_grow hx z)
    (Mux.list_ready (fun hx z => valBound_grow hx z) fun x mx y my c zc =>
      Mux.val_ready _ _ _ (valBound_grow (valBound_grow ha z) zc) (valBound_grow (ha'.1 x mx) zc)
        (by obtain ⟨_, _, rfl⟩ := List.mem_map.mp my; exact constant_bound _ _))
    fun c zc => .pure (h.grow ha'.2 zc)


/-- Each value of a WHIR fold state is bounded. -/
structure FoldBoundU (state : FoldState) (b : Builder) : Prop where
  claim : ValBound state.claim b
  root : Bounded state.root b
  folds : ListBound state.folds b
  glued : ∀ g ∈ state.glued, ValBound g.lam b ∧ ListBound g.ood b ∧ (∀ c ∈ g.what, ListBound c b) ∧
    ListBound g.weights b
  residual : ListBound state.residual b
  values : ListBound state.values b
  normalized : ∀ c ∈ state.normalized, ListBound c b

/-- The bounds of a fold state grow with the builder. -/
theorem FoldBoundU.grow {state : FoldState} {b c : Builder} (h : FoldBoundU state b)
    (z : b.values.size ≤ c.values.size) : FoldBoundU state c where
  claim := valBound_grow h.claim z
  root := h.root.grow z
  folds := listBound_grow h.folds z
  glued g m := let ⟨l, o, w, x⟩ := h.glued g m
    ⟨valBound_grow l z, listBound_grow o z, fun c m => listBound_grow (w c m) z, listBound_grow x z⟩
  residual := listBound_grow h.residual z
  values := listBound_grow h.values z
  normalized c m := listBound_grow (h.normalized c m) z

end VerifierCircuit.Proof
