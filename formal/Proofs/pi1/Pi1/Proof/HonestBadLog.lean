-- Adapted from the completeness proof of `formal/Proofs/pi1` at `9c933c59a` (`Pi1/Complete/Bad/Chain/Recorded.lean`,
-- `Chain/Sponge.lean`, `Y/Sponge.lean`).
module

public import Pi1.Proof.HonestBadEdges
public import PcsUse.TranscriptChain
public import LeanPcs.Sponge320

/-!
# The forward calls of a run, placed in its edges

A computation of coins and forward calls (`PcsUse.Honest.FComp`) run against the lazily sampled permutation is its
run at any function `g` that agrees with the final edges (`PcsUse.Honest.bridge`). Its forward inputs at `g`
(`fwdLog g c t`, its coins off the tape `t`) are the points that `π` is called at along that run, in order. The
`k`-th forward input `x` is an edge `(x, g x)` of the final edges with at most `L + k` older edges, `L` the number of
edges that the run starts from (**`bridge_at`**). A computation of at most `N` calls has at most `N` forward inputs
(`length_fwdLog_le`).

The chain's sponge as forward calls at `g` is a chain of calls `x_0 … x_n` (**`spongeStateWith_chain`**). `x_0` has a
sponge's first capacity, `x_(i+1)` has the capacity of `g x_i`, and the sponge's state is `g x_n`.
-/

@[expose] public section

namespace Pi1.Proof.Bad

open OracleComp OracleSpec LeanPcs Common LeanVM.Protocol.KeccakHash Security
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Parameters (keccakRC keccakRho keccakPi)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open PcsUse.Honest (FComp FQuery evalAt embed fwdF evalAt_bind evalAt_fwdF)

/-! ## Forward inputs -/

/-- **The forward inputs of a computation at `g`**, its coins off the tape `t`. These are the points that `π` is called
at along the run, in order. -/
def fwdLog (g : KeccakState → KeccakState) {α : Type} : FComp α → List ℕ → List KeccakState
  | .pure _, _ => []
  | .query (.coin n) k, t => fwdLog g (k ⟨t.headD 0 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) t.tail
  | .query (.fwd x) k, t => x :: fwdLog g (k (g x)) t

/-- **The forward inputs of a sequence** are those of the first computation, then those of the continuation at its
value and tape. -/
theorem fwdLog_bind (g : KeccakState → KeccakState) {α β : Type} :
    ∀ (c : FComp α) (f : α → FComp β) (t : List ℕ),
      fwdLog g (c >>= f) t = fwdLog g c t ++ fwdLog g (f ((evalAt g c).run t).1) ((evalAt g c).run t).2
  | .pure a, f, t => by
    show fwdLog g (f a) t = [] ++ fwdLog g (f a) t
    rw [List.nil_append]
  | .query (.coin n) k, f, t => by
    show fwdLog g (k ⟨t.headD 0 % (n + 1), _⟩ >>= f) t.tail = _
    rw [fwdLog_bind g _ f t.tail]
    rfl
  | .query (.fwd x) k, f, t => by
    show x :: fwdLog g (k (g x) >>= f) t = _
    rw [fwdLog_bind g _ f t]
    rfl

/-- A map has the forward inputs of the mapped computation. -/
theorem fwdLog_map (g : KeccakState → KeccakState) {α β : Type} (f : α → β) (c : FComp α) (t : List ℕ) :
    fwdLog g (f <$> c) t = fwdLog g c t := by
  rw [map_eq_bind_pure_comp, fwdLog_bind]
  show fwdLog g c t ++ [] = fwdLog g c t
  rw [List.append_nil]

/-- **A computation of at most `N` calls has at most `N` forward inputs.** -/
theorem length_fwdLog_le (g : KeccakState → KeccakState) {α : Type} :
    ∀ (c : FComp α) (N : ℕ) (t : List ℕ), (embed c).QueryCostAtMost Rpm.permutationCallCost N →
      (fwdLog g c t).length ≤ N
  | .pure _, _, _, _ => Nat.zero_le _
  | .query (.coin n) k, N, t, h => length_fwdLog_le g (k _) N t.tail (h.2 _)
  | .query (.fwd x) k, N, t, h => by
    have h1 : 1 ≤ N := h.1
    have h2 := length_fwdLog_le g (k (g x)) (N - 1) t (h.2 _)
    show (fwdLog g (k (g x)) t).length + 1 ≤ N
    omega

/-! ## Forward inputs placed in the edges -/

/-- A forward answer of the edges is an edge, after the newer edges. -/
theorem split_of_forwardLookup : ∀ {E : PcsUse.Edges} {x y : KeccakState}, forwardLookup E x = some y →
    ∃ A E', E = A ++ (x, y) :: E'
  | [], _, _, h => by simp [forwardLookup] at h
  | (a, b) :: E, x, y, h => by
    simp only [forwardLookup] at h
    split_ifs at h with hax
    · cases h
      subst hax
      exact ⟨[], E, rfl⟩
    · obtain ⟨A, E', rfl⟩ := split_of_forwardLookup h
      exact ⟨(a, b) :: A, E', rfl⟩

/-- **A forward call's run.** The edges answer the call, or the call adds the edge `(x, y)`. Then the continuation runs
at `y`. -/
theorem exists_fwd_step {α : Type} {x : KeccakState} {k : (FQuery.fwd x).Answer → FComp α} {E : PcsUse.Edges}
    {r : α × PcsUse.Edges}
    (hr : r ∈ support ((simulateQ lazyRandomPermutationOracles
      (Rpm.toOracleComp (embed (Rpm.Free.query (FQuery.fwd x) k)))).run E)) :
    ∃ y E', (forwardLookup E x = some y ∧ E' = E ∨ forwardLookup E x = none ∧ E' = (x, y) :: E) ∧
      r ∈ support ((simulateQ lazyRandomPermutationOracles (Rpm.toOracleComp (embed (k y)))).run E') := by
  have e : Rpm.toOracleComp (embed (Rpm.Free.query (FQuery.fwd x) k)) =
      liftM (RandomPermutationOracles.query (.inr (.forward x))) >>= fun u ↦ Rpm.toOracleComp (embed (k u)) := by
    rw [PcsUse.Honest.toOracleComp_embed_query]
    rfl
  rw [e] at hr
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    StateT.run_bind, support_bind, Set.mem_iUnion] at hr
  obtain ⟨s, hs, hr⟩ := hr
  simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk] at hs
  split at hs
  next y hl =>
    simp only [support_pure, Set.mem_singleton_iff] at hs
    subst hs
    exact ⟨y, E, Or.inl ⟨hl, rfl⟩, hr⟩
  next hl =>
    simp only [support_map, Set.mem_image] at hs
    obtain ⟨y, -, rfl⟩ := hs
    exact ⟨y, _, Or.inr ⟨hl, rfl⟩, hr⟩

/-- **The forward inputs of a run, placed in its final edges.** A run from the edges `E` of a computation of coins
and forward calls extends `E` in front. It is the computation's value at any function `g` that agrees with the final
edges, and its `k`-th forward input `x` there is an edge `(x, g x)` of the final edges with at most `|E| + k` older
edges. -/
theorem bridge_at {α : Type} (g : KeccakState → KeccakState) :
    ∀ (c : FComp α) (E : PcsUse.Edges) (r : α × PcsUse.Edges),
      r ∈ support ((simulateQ lazyRandomPermutationOracles (Rpm.toOracleComp (embed c))).run E) →
      (∀ x y, forwardLookup r.2 x = some y → g x = y) →
      (∃ A, r.2 = A ++ E) ∧ ∃ t : List ℕ, ((evalAt g c).run t).1 = r.1 ∧
        ∀ k x, (fwdLog g c t)[k]? = some x → ∃ A E', r.2 = A ++ (x, g x) :: E' ∧ E'.length ≤ E.length + k
  | .pure a, E, r, hr, _ => by
    have h0 : Rpm.toOracleComp (embed (Rpm.Free.pure a : FComp α)) = pure a := rfl
    rw [h0] at hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨⟨[], rfl⟩, [], rfl, fun k x h ↦ by simp [fwdLog] at h⟩
  | .query (.coin n) k, E, r, hr, hg => by
    obtain ⟨u, hr⟩ := PcsUse.Honest.exists_coin_of_mem_support hr
    obtain ⟨hsuf, t, ht, hpos⟩ := bridge_at g (k u) E r hr hg
    have hv : (⟨u.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = u :=
      Fin.ext (Nat.mod_eq_of_lt u.isLt)
    refine ⟨hsuf, u.val :: t, by rw [PcsUse.Honest.evalAt_coin_run]; exact ht, fun j x hx ↦ hpos j x ?_⟩
    have hx' : (fwdLog g (k ⟨u.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) t)[j]? = some x := hx
    rwa [hv] at hx'
  | .query (.fwd x) k, E, r, hr, hg => by
    obtain ⟨y, E', hstep, hr⟩ := exists_fwd_step hr
    obtain ⟨⟨A, hA⟩, t, ht, hpos⟩ := bridge_at g (k y) E' r hr hg
    have hlook : forwardLookup E' x = some y := by
      rcases hstep with ⟨h, rfl⟩ | ⟨-, rfl⟩
      · exact h
      · simp [forwardLookup]
    have hgx : g x = y := hg x y ((PcsUse.Honest.bridge g (k y) E' r hr).1 x y hlook)
    have hlen : E'.length ≤ E.length + 1 := by
      rcases hstep with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
    refine ⟨?_, t, by rw [PcsUse.Honest.evalAt_fwd_run, hgx]; exact ht, fun j z hz ↦ ?_⟩
    · rcases hstep with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨A, hA⟩
      · exact ⟨A ++ [(x, y)], by rw [hA]; simp⟩
    · have hz' : (x :: fwdLog g (k (g x)) t)[j]? = some z := hz
      rw [hgx] at hz'
      rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hz'
        subst hz'
        rw [hgx]
        rcases hstep with ⟨h, rfl⟩ | ⟨-, rfl⟩
        · obtain ⟨B, E'', rfl⟩ := split_of_forwardLookup h
          exact ⟨A ++ B, E'', by rw [hA]; simp, by simp only [List.length_append, List.length_cons]; omega⟩
        · exact ⟨A, E, hA, le_rfl⟩
      · simp only [List.getElem?_cons_succ] at hz'
        obtain ⟨B, E'', h1, h2⟩ := hpos j z hz'
        exact ⟨B, E'', h1, by omega⟩

/-! ## The chain's sponge as a chain of calls -/

/-- The kit's padding is `Common.padding320`. -/
theorem pcsKit_pad : pcsKit.pad = padding320 := rfl

attribute [local irreducible] pcsKit

/-- The kit's sponge step as forward calls. -/
def kitF (y : PcsUse.SpSt) : FComp PcsUse.SpSt := pcsKit.state <$> fwdF (pcsKit.state.symm y)

/-- The kit's sponge step at a function. -/
def kitAt (g : KeccakState → KeccakState) (y : PcsUse.SpSt) : PcsUse.SpSt := pcsKit.state (g (pcsKit.state.symm y))

/-- The sponge's last state at `g` from `s` over the blocks. -/
def spongeEnd (g : KeccakState → KeccakState) : PcsUse.SpSt → List (DigestBytes320 × KRest320) → PcsUse.SpSt
  | s, [] => s
  | s, B :: bs => spongeEnd g (kitAt g (absorb s B)) bs

/-- The sponge's inputs at `g` from `s` over the blocks. -/
def spongeInputs (g : KeccakState → KeccakState) : PcsUse.SpSt → List (DigestBytes320 × KRest320) →
    List KeccakState
  | _, [] => []
  | s, B :: bs => pcsKit.state.symm (absorb s B) :: spongeInputs g (kitAt g (absorb s B)) bs

theorem evalAt_kitF (g : KeccakState → KeccakState) (y : PcsUse.SpSt) (t : List ℕ) :
    (evalAt g (kitF y)).run t = (kitAt g y, t) := by
  unfold kitF kitAt
  rw [map_eq_bind_pure_comp, evalAt_bind, evalAt_fwdF]
  rfl

theorem fwdLog_kitF (g : KeccakState → KeccakState) (y : PcsUse.SpSt) (t : List ℕ) :
    fwdLog g (kitF y) t = [pcsKit.state.symm y] := by
  unfold kitF
  rw [fwdLog_map]
  rfl

theorem absorbAll_cons {m : Type → Type} [Monad m] (π : PcsUse.SpSt → m PcsUse.SpSt) (s : PcsUse.SpSt)
    (B : DigestBytes320 × KRest320) (bs : List (DigestBytes320 × KRest320)) :
    absorbAll π s (B :: bs) = π (absorb s B) >>= fun y ↦ absorbAll π y bs := rfl

theorem absorb_snd (s : PcsUse.SpSt) (B : DigestBytes320 × KRest320) : (absorb s B).2 = s.2 := rfl

theorem capOf_symm (u : PcsUse.SpSt) : capOf (pcsKit.state.symm u) = u.2 := by
  unfold capOf
  rw [Equiv.apply_symm_apply]

attribute [local irreducible] absorb kitAt

/-- **The sponge as forward calls at `g`** has the sponge's last state as its value and the sponge's inputs as its
forward inputs, and it keeps the tape. -/
theorem absorbAll_kitF (g : KeccakState → KeccakState) :
    ∀ (s : PcsUse.SpSt) (bs : List (DigestBytes320 × KRest320)) (t : List ℕ),
      (evalAt g (absorbAll kitF s bs)).run t = (spongeEnd g s bs, t) ∧
        fwdLog g (absorbAll kitF s bs) t = spongeInputs g s bs
  | s, [], t => ⟨rfl, rfl⟩
  | s, B :: bs, t => by
    obtain ⟨h1, h2⟩ := absorbAll_kitF g (kitAt g (absorb s B)) bs t
    refine ⟨?_, ?_⟩
    · rw [absorbAll_cons, evalAt_bind, StateT.run_bind, evalAt_kitF, spongeEnd]
      exact h1
    · rw [absorbAll_cons, fwdLog_bind, evalAt_kitF, fwdLog_kitF, spongeInputs]
      exact congrArg (_ :: ·) h2

/-- **A sponge over at least one block is a chain of calls.** -/
theorem sponge_chain (g : KeccakState → KeccakState) :
    ∀ (s : PcsUse.SpSt) (bs : List (DigestBytes320 × KRest320)), bs ≠ [] →
      ∃ (n : ℕ) (x : ℕ → KeccakState), (∀ i ≤ n, x i ∈ spongeInputs g s bs) ∧ capOf (x 0) = s.2 ∧
        (∀ i < n, capOf (x (i + 1)) = capOf (g (x i))) ∧ spongeEnd g s bs = pcsKit.state (g (x n))
  | _, [], h => absurd rfl h
  | s, [B], _ => by
    refine ⟨0, fun _ ↦ pcsKit.state.symm (absorb s B), fun i _ ↦ ?_, ?_, fun i hi ↦ absurd hi
      (Nat.not_lt_zero i), ?_⟩
    · rw [spongeInputs]
      exact List.mem_cons_self ..
    · rw [capOf_symm, absorb_snd]
    · rw [spongeEnd, spongeEnd, kitAt]
  | s, B :: B' :: bs, _ => by
    obtain ⟨n, x, hmem, h0, hstep, hend⟩ := sponge_chain g (kitAt g (absorb s B)) (B' :: bs) (List.cons_ne_nil _ _)
    let x' : ℕ → KeccakState := fun
      | 0 => pcsKit.state.symm (absorb s B)
      | i + 1 => x i
    refine ⟨n + 1, x', fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, ?_⟩
    · rw [spongeInputs]
      rcases i with _ | i
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hmem i (by omega))
    · show capOf (pcsKit.state.symm (absorb s B)) = s.2
      rw [capOf_symm, absorb_snd]
    · rcases i with _ | i
      · show capOf (x 0) = capOf (g (pcsKit.state.symm (absorb s B)))
        rw [h0, kitAt]
        rfl
      · exact hstep i (by omega)
    · rw [spongeEnd]
      exact hend

/-- **The chain's sponge at a function is the last call of a chain of calls**, each a forward input of the sponge as
forward calls. -/
theorem spongeStateWith_chain (g : KeccakState → KeccakState) (data : Spec.Bytes) (t : List ℕ) :
    ∃ (n : ℕ) (x : ℕ → KeccakState),
      (∀ i ≤ n, x i ∈ fwdLog g (Spec.Chain.spongeStateWith fwdF Spec.Chain.chainDomain data) t) ∧
      capOf (x 0) = capZero ∧ (∀ i < n, capOf (x (i + 1)) = capOf (g (x i))) ∧
      Id.run (Spec.Chain.spongeStateWith (fun z ↦ pure (g z)) Spec.Chain.chainDomain data) = g (x n) := by
  have hF : Spec.Chain.spongeStateWith fwdF Spec.Chain.chainDomain data =
      pcsKit.state.symm <$> absorbAll kitF pcsKit.iv (pcsKit.pad.pad (data ++ [Spec.Chain.chainDomain])) :=
    PcsUse.TranscriptChain.spongeStateWith_eq_kit fwdF (by decide) data
  have hI : Spec.Chain.spongeStateWith (fun z ↦ (pure (g z) : Id KeccakState)) Spec.Chain.chainDomain data =
      pcsKit.state.symm <$> absorbAll (fun y ↦ pcsKit.state <$> (pure (g (pcsKit.state.symm y)) : Id _))
        pcsKit.iv (pcsKit.pad.pad (data ++ [Spec.Chain.chainDomain])) :=
    PcsUse.TranscriptChain.spongeStateWith_eq_kit _ (by decide) data
  have hlen : (pcsKit.pad.pad (data ++ [Spec.Chain.chainDomain])).length = data.length / 136 + 1 := by
    rw [pcsKit_pad, padding320_pad_length, tagSplit_concat (by decide)]
  generalize pcsKit.pad.pad (data ++ [Spec.Chain.chainDomain]) = bs at hF hI hlen
  have hne : bs ≠ [] := by
    rintro rfl
    simp at hlen
  obtain ⟨n, x, hmem, h0, hstep, hend⟩ := sponge_chain g pcsKit.iv bs hne
  have hId : ∀ (s : PcsUse.SpSt) (cs : List (DigestBytes320 × KRest320)),
      Id.run (absorbAll (fun y ↦ pcsKit.state <$> (pure (g (pcsKit.state.symm y)) : Id _)) s cs) =
        spongeEnd g s cs := by
    intro s cs
    induction cs generalizing s with
    | nil => rfl
    | cons B cs ih =>
      rw [absorbAll_cons, spongeEnd, ← ih, kitAt]
      rfl
  obtain ⟨-, hlog⟩ := absorbAll_kitF g pcsKit.iv bs t
  refine ⟨n, x, fun i hi ↦ ?_, h0, hstep, ?_⟩
  · rw [hF, fwdLog_map, hlog]
    exact hmem i hi
  · rw [hI]
    show pcsKit.state.symm (Id.run (absorbAll _ pcsKit.iv bs)) = _
    rw [hId, hend, Equiv.symm_apply_apply]

end Pi1.Proof.Bad

end
