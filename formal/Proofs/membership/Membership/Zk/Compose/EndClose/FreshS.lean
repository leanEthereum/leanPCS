-- New here: the challenge drawn after a Merkle-lazy commitment's planted root is a fresh answer of the simulator.
module

public import Membership.Zk.Compose.EndClose.Verifier

/-!
# A challenge after a planted root

The membership chain draws `α` (after `W`'s commitment) and `s` (after `T`'s) by one call of `π` at the Keccak-256
block of the chain's state and the commitment's root halves and answer (`chalState`). For a fixed chain state, the input
determines the root (`chalState_root`), it has the zero capacity, and it is never an input of an out-of-domain point
(`chalState_ne_ood`). So once a root is planted fresh, every such input is new (`ReadyF`), and it stays new through the
out-of-domain calls of the commitment except when one of them is answered at the zero capacity.

* `ReadyF`: every input of a family is new; `readyF_next`: a new call outside the family keeps it so;
* `prEvent_not_settledG_le`: `FreshOod.prEvent_not_settled_le` keeping a family new and the edges' answers at a list
  the calls avoid;
* `RootFamily`: a family of inputs of the zero capacity that determines the root (`chalFamily`, `chalFamily_rootFamily`);
  `attempt_readyG_le`, `commit_readyG_le`: a commitment plants a root whose family is new and avoids a list of inputs
  fixed by the attempt's first state (`prEvent_not_readyG_le`, `prEvent_avoid_le`); `commit_readyF_le` for `s`;
* `commit_chal_le`: the challenge after a commitment is a uniform coordinate but rarely.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`).
set_option linter.unusedSectionVars false
-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-- **Every input of a family is new.** -/
def ReadyF (s : RomSim) (c : RomCache) (F : Common.KState320 → Prop) : Prop := ∀ x, F x → FreshAt s c x

/-- **A new call outside a family keeps it new** when its key in the cache is no member's: its edge is not theirs,
their chains are unchanged as its answer is rooted, if at all, at another capacity than the family's. -/
theorem readyF_of_key {s : RomSim} {c : RomCache} {x : Common.KState320} {cap : Common.KCap}
    {F : Common.KState320 → Prop} (hxF : ¬ F x) (hcap : ∀ x', F x' → x'.2 = cap)
    (hkey : ∀ x', F x' → x ≠ x' → simKey s x' ≠ simKey s x)
    (hready : ReadyF s c F) {s' : RomSim} {c' : RomCache} {y : Common.KState320}
    (he : s'.edges = (x, y) :: s.edges)
    (hc : s'.chains = s.chains ∨ ∃ path, s'.chains = (y, path) :: s.chains)
    (hk : ∀ t, t ≠ simKey s x → c' t = c t) (hy1 : y.2 ≠ cap) : ReadyF s' c' F := by
  intro x' hx'
  have hne : x ≠ x' := fun e ↦ hxF (e ▸ hx')
  have hch : Common.chainOf s'.chains x' = Common.chainOf s.chains x' := by
    rcases hc with hc | ⟨path, hc⟩
    · rw [hc]
    · rw [hc]
      exact chainOf_cons_of_ne (by rw [hcap x' hx']; exact hy1)
  refine ⟨by rw [he, forwardLookup_cons_of_ne hne]; exact (hready x' hx').1, ?_⟩
  rw [simKey_congr hch, hk _ (hkey x' hx' hne)]
  exact (hready x' hx').2

/-- **A new call outside a family of one capacity**, answered at another capacity, keeps the family new. -/
theorem readyF_next {s : RomSim} {c : RomCache} {x : Common.KState320} {cap : Common.KCap}
    {F : Common.KState320 → Prop} (hxF : ¬ F x) (hxcap : x.2 = cap) (hcap : ∀ x', F x' → x'.2 = cap)
    (hready : ReadyF s c F) {s' : RomSim} {c' : RomCache} {y : Common.KState320}
    (he : s'.edges = (x, y) :: s.edges)
    (hc : s'.chains = s.chains ∨ ∃ path, s'.chains = (y, path) :: s.chains)
    (hk : ∀ t, t ≠ simKey s x → c' t = c t) (hy1 : y.2 ≠ cap) : ReadyF s' c' F :=
  readyF_of_key hxF hcap (fun x' hx' hne e ↦ hne (simKey_inj (by rw [hxcap, hcap x' hx']) e.symm)) hready he hc hk
    hy1

/-- **The calls of `π` at new inputs of one capacity settle them, keep a family of that capacity new, and keep the
edges' answers at a list they avoid**, except with probability `coordError` for each. -/
theorem prEvent_not_settledG_le {ι : Type} (u : ι → KeccakState) (cap : Common.KCap)
    (F : Common.KState320 → Prop) (hFcap : ∀ x, F x → x.2 = cap) (hF : ∀ b, ¬ F (state320Equiv (u b)))
    (L : List Common.KState320) :
    ∀ (bs : List ι) (done : List Common.KState320) (s : RomSim) (c : RomCache),
      (bs.map fun b ↦ state320Equiv (u b)).Nodup →
      (∀ x ∈ bs.map fun b ↦ state320Equiv (u b), x.2 = cap) → (∀ b ∈ bs, state320Equiv (u b) ∉ L) →
      Ready s c (bs.map fun b ↦ state320Equiv (u b)) → Settled s done → ReadyF s c F →
      Pr{let w ← runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c}[
          ¬ (Settled w.1.2 (done ++ bs.map fun b ↦ state320Equiv (u b)) ∧ ReadyF w.1.2 w.2 F ∧
            ∀ p ∈ L, Common.forwardLookup w.1.2.edges p = Common.forwardLookup s.edges p)] ≤
        bs.length * coordError := by
  intro bs
  induction bs with
  | nil =>
    intro done s c _ _ _ _ hd hr
    rw [List.mapM_nil, runS_pure]
    refine (prEvent_eq_zero_of_forall_mem_support _ _ fun a ha ↦ ?_).le.trans zero_le
    simp only [support_pure, Set.mem_singleton_iff] at ha
    subst ha
    simpa using And.intro hd hr
  | cons b bs ih =>
    intro done s c hnd hcap hL hready hsettled hrF
    simp only [List.map_cons] at hnd hcap hready ⊢
    obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
    have hx : FreshAt s c (state320Equiv (u b)) := hready _ List.mem_cons_self
    obtain ⟨next, hdist, hnext⟩ := simStep_fresh hx
    rw [runS_mapM_oodCoord_cons, (hdist.bind_left _).prEvent_eq, bind_map_left]
    refine (prEvent_bind_le_prEvent_add _ _
      (fun y : Common.KState320 ↦ y.2 = cap ∨ inK (oodCoord (state320Equiv.symm y)) = true) _
      (ε := bs.length * coordError) fun y hy ↦ ?_).trans ?_
    · rw [prEvent_map]
      have hy1 : y.2 ≠ cap := fun h ↦ hy (Or.inl h)
      obtain ⟨hr, hs⟩ := ready_settled_next hx.1 (hcap _ List.mem_cons_self) hxn
        (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx'))
        (fun x' hx' ↦ hready x' (List.mem_cons_of_mem _ hx')) hsettled (hnext y).1 (hnext y).2.1
        (hnext y).2.2 hy1 (Bool.eq_false_iff.mpr fun h ↦ hy (Or.inr h))
      have hrF' := readyF_next (hF b) (hcap _ List.mem_cons_self) hFcap hrF (hnext y).1 (hnext y).2.1
        (hnext y).2.2 hy1
      have hb : ∀ p ∈ L, Common.forwardLookup (next y).1.edges p = Common.forwardLookup s.edges p :=
        fun p hp ↦ by
          rw [(hnext y).1, forwardLookup_cons_of_ne fun e ↦ hL b List.mem_cons_self (by rw [e]; exact hp)]
      have := ih (done ++ [state320Equiv (u b)]) (next y).1 (next y).2 hnd'
        (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx')) (fun b' hb' ↦ hL b' (List.mem_cons_of_mem _ hb'))
        hr hs hrF'
      refine (prEvent_mono _ _ _ fun w hw hn ↦ hw ?_).trans this
      simp only [List.append_assoc, List.singleton_append] at hn ⊢
      exact ⟨hn.1, hn.2.1, fun p hp ↦ (hn.2.2 p hp).trans (hb p hp)⟩
    · have hp : Pr{let y ← $ᵗ Common.KState320}[
          y.2 = cap ∨ inK (oodCoord (state320Equiv.symm y)) = true] ≤ coordError :=
        (prEvent_or_le _ _ _).trans (by
          rw [coordError, add_comm]
          exact add_le_add prEvent_oodCoord_inK (prEvent_cap_eq cap))
      calc _ ≤ coordError + bs.length * coordError := add_le_add hp le_rfl
        _ = ((b :: bs).length : ℝ≥0∞) * coordError := by
          rw [List.length_cons]
          push_cast
          ring

/-! ## The challenge's input -/

/-- **The bytes hashed for a challenge**: the chain's state, then a commitment's root halves and its answer, each
scalar as eight zero bytes and its 24 bytes (`Chain.sampleWith` after `absorbAll`). -/
def chalData (st : Bytes) (root : Digest320) (v : E) : Bytes :=
  st ++ [(Spec.Membership.rootHalves (LeanPcs.digestBytes root)).1,
    (Spec.Membership.rootHalves (LeanPcs.digestBytes root)).2, v].flatMap
      fun x ↦ List.replicate 8 0 ++ Spec.elementBytes x

/-- **The challenge's input**: the block of `chalData` absorbed from the zero state. -/
def chalState (st : Bytes) (root : Digest320) (v : E) : Common.KState320 :=
  state320Equiv (blockInput (chalData st root v))

/-- The challenge's hashed data is `128` bytes long. -/
theorem chalData_length {st : Bytes} (hst : st.length = 32) (root : Digest320) (v : E) :
    (chalData st root v).length = 128 := by
  simp [chalData, hst, Spec.elementBytes, PcsUse.length_elementBytes]

/-- `chalState` is the zero state absorbing the padded block of the challenge's data. -/
theorem chalState_eq {st : Bytes} (root : Digest320) (v : E) :
    chalState st root v = Common.absorb Common.KState320.zero (block320 (padBlock (chalData st root v))) := by
  rw [chalState, blockInput, state320_absorbInput, state320_zero]

/-- **The challenge's input has the zero capacity.** -/
theorem chalState_cap (st : Bytes) (root : Digest320) (v : E) :
    (chalState st root v).2 = Common.KState320.zero.2 := by
  rw [chalState_eq]
  rfl

/-- The hashed bytes of the same length are the inputs' bytes. -/
theorem data_of_absorb_eq {a b : Bytes} (ha : a.length < 136) (hb : b.length < 136)
    (h : Common.absorb Common.KState320.zero (block320 (padBlock a)) =
      Common.absorb Common.KState320.zero (block320 (padBlock b))) : a = b := by
  have h1 := block320_inj (length_padBlock _ ha) (length_padBlock _ hb) (Common.absorb_injective _ h)
  rw [← keccakPadBytes_eq_padBlock _ ha, ← keccakPadBytes_eq_padBlock _ hb] at h1
  have h2 := congrArg Common.stripPad h1
  rwa [Common.stripPad_keccakPadBytes, Common.stripPad_keccakPadBytes] at h2

/-- **A challenge's input determines the root**, the chain's state given. -/
theorem chalState_root {st : Bytes} (hst : st.length = 32) {r r' : Digest320} {v v' : E}
    (h : chalState st r v = chalState st r' v') : r = r' := by
  rw [chalState_eq, chalState_eq] at h
  have hd := data_of_absorb_eq (by rw [chalData_length hst]; omega) (by rw [chalData_length hst]; omega) h
  unfold chalData at hd
  have h1 := List.append_cancel_left hd
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1
  have hl : ∀ x : E, (List.replicate 8 (0 : UInt8) ++ Spec.elementBytes x).length = 32 := fun x ↦ by
    simp [Spec.elementBytes, PcsUse.length_elementBytes]
  obtain ⟨h2, h3⟩ := List.append_inj h1 (by rw [hl, hl])
  obtain ⟨h4, -⟩ := List.append_inj h3 (by rw [hl, hl])
  have e2 := congrArg Spec.elementOfBytes (List.append_cancel_left h2)
  have e4 := congrArg Spec.elementOfBytes (List.append_cancel_left h4)
  simp only [Spec.elementOfBytes, Spec.elementBytes, PcsUse.elementOfBytes_elementBytes] at e2 e4
  have hr : Spec.Membership.rootHalves (LeanPcs.digestBytes r) =
      Spec.Membership.rootHalves (LeanPcs.digestBytes r') := Prod.ext e2 e4
  have hb := congrArg Spec.Membership.halvesRoot hr
  rw [Base.Evm.halvesRoot_rootHalves (LeanPcs.digestBytes_length _),
    Base.Evm.halvesRoot_rootHalves (LeanPcs.digestBytes_length _)] at hb
  exact digestBytes_injective (Option.some.inj hb)

/-- **A challenge's input is no input of an out-of-domain point**: their hashed bytes differ in length. -/
theorem chalState_ne_ood {st : Bytes} (hst : st.length = 32) (root : Digest320) (v : E) (shape : Shape)
    (r : Digest320) (b : Nat) : chalState st root v ≠ oodState shape r b := by
  intro h
  rw [chalState_eq, oodState_eq] at h
  have hd := data_of_absorb_eq (by rw [chalData_length hst]; omega) (by rw [oodBytes_length]; omega) h
  have := congrArg List.length hd
  rw [chalData_length hst, oodBytes_length] at this
  omega

/-! ## A planted root -/

/-- A predicate with at most one solution has the probability of one point. -/
theorem prEvent_subsingleton_le {α : Type} (μ : ProbComp α) {δ : ℝ≥0∞} (hμ : ∀ a, Pr{let x ← μ}[x = a] ≤ δ)
    (P : α → Prop) (hP : ∀ a b, P a → P b → a = b) : Pr{let x ← μ}[P x] ≤ δ := by
  by_cases h : ∃ a, P a
  · obtain ⟨a, ha⟩ := h
    exact (prEvent_mono _ _ _ fun x hx ↦ hP x a hx ha).trans (hμ a)
  · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun x _ hx ↦ h ⟨x, hx⟩).le.trans zero_le

/-- The family of the challenge's inputs after a root. -/
def chalFamily (st : Bytes) (root : Digest320) : Common.KState320 → Prop := fun x ↦ ∃ v, x = chalState st root v

/-- **A family of inputs after a root**: of the zero capacity, an input of it determines the root, and no input of
an out-of-domain point is in it. -/
structure RootFamily (Fam : Digest320 → Common.KState320 → Prop) : Prop where
  cap : ∀ r x, Fam r x → x.2 = Common.KState320.zero.2
  root : ∀ r r' x, Fam r x → Fam r' x → r = r'
  ood : ∀ r x, Fam r x → ∀ (shape : Shape) (r' : Digest320) (b : Nat), x ≠ oodState shape r' b

/-- The challenge's inputs after a root, for a chain's state of 32 bytes, are a family of the root. -/
theorem chalFamily_rootFamily {st : Bytes} (hst : st.length = 32) : RootFamily (chalFamily st) where
  cap _ _ h := by
    obtain ⟨v, rfl⟩ := h
    exact chalState_cap _ _ _
  root _ _ _ h h' := by
    obtain ⟨v, rfl⟩ := h
    obtain ⟨v', e⟩ := h'
    exact chalState_root hst e
  ood r _ h shape r' b := by
    obtain ⟨v, rfl⟩ := h
    exact chalState_ne_ood hst r v shape r' b

/-- **The family of a fresh root is new**: for a root drawn uniformly and written in a cache of at most `M` answers,
beside a simulator of at most `N` edges, some input is an edge or is asked at a point that holds an answer with
probability at most `(N + M + 1) / 2^320`. -/
theorem prEvent_not_readyG_le {Fam : Digest320 → Common.KState320 → Prop} (hF : RootFamily Fam) (s : RomSim)
    {N M : Nat} (hs : s.edges.length ≤ N) (c2 : RomCache) (key : Bytes) (L2 : List HFS.Domain)
    (hL : KeysWithin c2 L2) (hM : L2.length ≤ M) :
    Pr{let d ← $ᵗ Common.DigestBytes320}[¬ ReadyF s (c2.cacheQuery (.inl key) d)
        (Fam (digest320Equiv.symm d))] ≤ ((N + M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
  have hE : Pr{let d ← $ᵗ Common.DigestBytes320}[∃ e ∈ s.edges.map Prod.fst, Fam (digest320Equiv.symm d) e] ≤
      (s.edges.map Prod.fst).length * (1 / 2 ^ 320) :=
    Common.Interactive.prEvent_exists_mem_list_le ($ᵗ Common.DigestBytes320) (s.edges.map Prod.fst)
      (fun e d ↦ Fam (digest320Equiv.symm d) e) (ε := 1 / 2 ^ 320) fun e _ ↦
        prEvent_subsingleton_le _ prEvent_uniform_sDigest_eq _ fun a b ha hb ↦
          digest320Equiv.symm.injective (hF.root _ _ _ ha hb)
  have hK : Pr{let d ← $ᵗ Common.DigestBytes320}[∃ k ∈ Sum.inl key :: L2,
      ∃ x, Fam (digest320Equiv.symm d) x ∧ simKey s x = k] ≤ (Sum.inl key :: L2).length * (1 / 2 ^ 320) :=
    Common.Interactive.prEvent_exists_mem_list_le ($ᵗ Common.DigestBytes320) (Sum.inl key :: L2)
      (fun k d ↦ ∃ x, Fam (digest320Equiv.symm d) x ∧ simKey s x = k) (ε := 1 / 2 ^ 320) fun k _ ↦
        prEvent_subsingleton_le _ prEvent_uniform_sDigest_eq _ fun a b ⟨x, hx, ex⟩ ⟨x', hx', ex'⟩ ↦ by
          obtain rfl : x = x' :=
            simKey_inj (by rw [hF.cap _ _ hx, hF.cap _ _ hx']) (ex.trans ex'.symm)
          exact digest320Equiv.symm.injective (hF.root _ _ _ hx hx')
  refine (prEvent_mono _ _ _ fun d hd ↦ ?_).trans ((prEvent_or_le _ _ _).trans ((add_le_add hE hK).trans ?_))
  · by_contra hc
    rw [not_or] at hc
    refine hd fun x hx ↦ ⟨?_, ?_⟩
    · exact Common.fwdLookup_eq_none_iff.mpr fun hm ↦ hc.1 ⟨x, hm, hx⟩
    · by_contra hk
      exact hc.2 ⟨_, (hL.cacheQuery (.inl key) d) _ hk, x, hx, rfl⟩
  · rw [← add_mul, one_div, div_eq_mul_inv, List.length_map, List.length_cons]
    gcongr
    push_cast
    have : (s.edges.length : ℝ≥0∞) ≤ N := by exact_mod_cast hs
    have : ((L2.length : ℕ) : ℝ≥0∞) ≤ M := by exact_mod_cast hM
    calc (s.edges.length : ℝ≥0∞) + ((L2.length : ℝ≥0∞) + 1) ≤ N + (M + 1) := by gcongr
      _ = _ := by ring

/-- **A fixed list avoids a fresh root's family and out-of-domain inputs**: each input of the list is in the family
or an input of the point with probability at most `(n + 1) / 2^320`. -/
theorem prEvent_avoid_le {Fam : Digest320 → Common.KState320 → Prop} (hF : RootFamily Fam) (shape : Shape)
    (hn : shape.n ≤ 256) (L : List Common.KState320) :
    Pr{let d ← $ᵗ Common.DigestBytes320}[∃ p ∈ L, Fam (digest320Equiv.symm d) p ∨
        ∃ b ∈ List.range shape.n, p = oodState shape (digest320Equiv.symm d) b] ≤
      L.length * (((shape.n + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) := by
  refine Common.Interactive.prEvent_exists_mem_list_le _ L _ fun p _ ↦ (prEvent_or_le _ _ _).trans ?_
  have h1 : Pr{let d ← $ᵗ Common.DigestBytes320}[Fam (digest320Equiv.symm d) p] ≤ 1 / 2 ^ 320 :=
    prEvent_subsingleton_le _ prEvent_uniform_sDigest_eq _ fun a b ha hb ↦
      digest320Equiv.symm.injective (hF.root _ _ _ ha hb)
  have h2 : Pr{let d ← $ᵗ Common.DigestBytes320}[∃ b ∈ List.range shape.n,
      p = oodState shape (digest320Equiv.symm d) b] ≤ (List.range shape.n).length * (1 / 2 ^ 320) :=
    Common.Interactive.prEvent_exists_mem_list_le _ _ (fun b d ↦ p = oodState shape (digest320Equiv.symm d) b)
      fun b hb ↦ prEvent_subsingleton_le _ prEvent_uniform_sDigest_eq _ fun a a' ha ha' ↦
        have hb' : b < 256 := (List.mem_range.mp hb).trans_le hn
        digest320Equiv.symm.injective (oodState_inj hb' hb' (ha.symm.trans ha')).1
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [List.length_range, one_div, div_eq_mul_inv]
  push_cast
  ring

/-- **The bound on one attempt keeping the challenge's inputs new**: `attemptBound`'s terms and the family's
`(2 N + 2^h + 1) / 2^320`. -/
noncomputable def attemptBoundF (n h N : Nat) : ℝ≥0∞ :=
  ((n + 2 : ℕ) : ℝ≥0∞) * coordError +
    (((h : ℕ) : ℝ≥0∞) * (((N + 2 ^ h + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) +
      (((n + 2 : ℕ) : ℝ≥0∞) * (((2 * N + 2 ^ h + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) +
        ((2 * N + 2 ^ h + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320))

/-- **The bound of one attempt keeping a family new and a list of `Kl` inputs out of it**: `attemptBoundF`'s terms
and the list's `Kl (n + 3) / 2^320`. -/
noncomputable def attemptBoundG (n h N Kl : Nat) : ℝ≥0∞ :=
  attemptBoundF n h N + (Kl : ℝ≥0∞) * (((n + 2 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320)

/-- **A fresh root's three conditions**: at a uniform digest programmed at a new key, the out-of-domain
inputs are new, the family is new, and no input of a list `L` is in the family or an out-of-domain input,
except with probability `n (N + M + 1) / 2^320 + (N + M + 1) / 2^320 + |L| (n + 1) / 2^320`. -/
theorem prEvent_not_readyAll_le {Fam : Digest320 → Common.KState320 → Prop} (hF : RootFamily Fam)
    (shape : Shape) (hn : shape.n ≤ 256) (s : RomSim) {N M Kl : Nat} (hs : s.edges.length ≤ N)
    (c2 : RomCache) (key : Bytes) (L2 : List HFS.Domain) (hL2 : KeysWithin c2 L2) (hM2 : L2.length ≤ M)
    (L : List Common.KState320) (hK : L.length ≤ Kl) :
    Pr{let d ← $ᵗ Common.DigestBytes320}[¬ (Ready s (c2.cacheQuery (.inl key) d)
        ((List.range shape.n).map fun b ↦ oodState shape (digest320Equiv.symm d) b) ∧
      ReadyF s (c2.cacheQuery (.inl key) d) (Fam (digest320Equiv.symm d)) ∧
        ¬ ∃ p ∈ L, Fam (digest320Equiv.symm d) p ∨
          ∃ b ∈ List.range shape.n, p = oodState shape (digest320Equiv.symm d) b)] ≤
      ((shape.n : ℕ) : ℝ≥0∞) * (((N + M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) +
        ((N + M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 + (Kl : ℝ≥0∞) * (((shape.n + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) := by
  refine (prEvent_mono _ _ _ fun d hd ↦ ?_).trans ((prEvent_or_le _ _ _).trans
    (add_le_add ((prEvent_or_le _ _ _).trans
      (add_le_add (prEvent_not_ready_le shape hn s hs c2 key L2 hL2 hM2)
        (prEvent_not_readyG_le hF s hs c2 key L2 hL2 hM2)))
      ((prEvent_avoid_le hF shape hn L).trans (by gcongr))))
  rcases not_and_or.mp hd with h1 | h1
  · exact Or.inl (Or.inl h1)
  rcases not_and_or.mp h1 with h1 | h1
  · exact Or.inl (Or.inr h1)
  · exact Or.inr (not_not.mp h1)

/-- **One attempt keeps a family new and a list out of it.** From states of size at most `N`, on an admitted layout,
the first attempt of the commitment makes a commitment whose root's family is not all new, or meets the list of the
state after it, with probability at most `attemptBoundG`; the list depends only on the edges' answers at it. -/
theorem attempt_readyG_le {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c)
    {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate) (pick : Pick n) (m : Vector K (2 ^ (n + 2)))
    {Fam : Digest320 → Common.KState320 → Prop} (hF : RootFamily Fam) (Lf : RomSim → List Common.KState320)
    (hLf : ∀ s s' : RomSim, (∀ p ∈ Lf s, Common.forwardLookup s'.edges p = Common.forwardLookup s.edges p) →
      Lf s' = Lf s)
    {Kl : Nat} (hK : ∀ s, (Lf s).length ≤ Kl) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m]) s c}[
        ∃ C, w.1.1 = some C ∧ ¬ (ReadyF w.1.2 w.2 (Fam C.commitment.root) ∧
          ∀ p ∈ Lf w.1.2, ¬ Fam C.commitment.root p)] ≤
      attemptBoundG n (n - 4 + logInvRate) N Kl := by
  obtain ⟨hs, L, hLN, hL⟩ := h
  obtain ⟨⟨-, h2, -, -⟩, h5⟩ := hv.zk
  dsimp only at h2
  unfold LeanPcs.maxVariables at h2
  unfold Zk.minVariables at h5
  obtain ⟨k, hk⟩ : ∃ k, n - 4 + logInvRate = k + 1 := ⟨n - 5 + logInvRate, by omega⟩
  rw [runS_lazyCommit_one hv hk, hk]
  refine (prEvent_bind_le_prEvent_add _ _
    (fun t : List (Array Digest320) × RomCache ↦ ¬ (Ready s t.2
      ((List.range (n + 2)).map fun b ↦ oodState ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1) b) ∧
        ReadyF s t.2 (Fam (rootAt (k + 1) t.1)) ∧ ¬ ∃ p ∈ Lf s, Fam (rootAt (k + 1) t.1) p ∨
          ∃ b ∈ List.range (n + 2), p = oodState ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1) b)) _
    (ε := ((n + 2 : ℕ) : ℝ≥0∞) * coordError) fun t ht ↦ ?_).trans ?_
  · obtain ⟨hready, hrF, hav⟩ := not_not.mp ht
    rw [runS_bind]
    refine (prEvent_bind_le_prEvent_add _ _
      (fun w ↦ ¬ (Settled w.1.2 ([] ++ (List.range (n + 2)).map fun b ↦
          state320Equiv (oodInput ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1) b)) ∧
        ReadyF w.1.2 w.2 (Fam (rootAt (k + 1) t.1)) ∧
          ∀ p ∈ Lf s, Common.forwardLookup w.1.2.edges p = Common.forwardLookup s.edges p)) _ (ε := 0)
      fun w hw ↦ ?_).trans ?_
    · obtain ⟨hset, hrw, hlk⟩ := not_not.mp hw
      rw [List.nil_append] at hset
      obtain ⟨ys, hrun, -⟩ := runS_settled (oodInput ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1))
        (List.range (n + 2)) w.1.2 w.2 hset
      rw [runS_bind, hrun, pure_bind]
      refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hzc ↦ ?_).le
      obtain ⟨C, hC, hnr⟩ := hzc
      split_ifs at hz with hok
      · rw [runS_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp only [Option.some.injEq] at hC
        subst hC
        refine hnr ⟨hrw, ?_⟩
        rw [hLf s w.1.2 hlk]
        exact fun p hp hFp ↦ hav ⟨p, hp, Or.inl hFp⟩
      · rw [runS_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp at hC
    · rw [add_zero]
      have := prEvent_not_settledG_le (oodInput ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1))
        Common.KState320.zero.2 (Fam (rootAt (k + 1) t.1)) (hF.cap _)
        (fun b hb ↦ hF.ood _ _ hb ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1) b rfl) (Lf s)
        (List.range (n + 2)) [] s t.2
        (List.nodup_range.map_on fun b hb b' hb' e ↦ (oodState_inj
          ((List.mem_range.mp hb).trans_le (by omega))
          ((List.mem_range.mp hb').trans_le (by omega)) e).2)
        (fun x hx ↦ by obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; exact oodState_cap _ _ _)
        (fun b hb hm ↦ hav ⟨_, hm, Or.inr ⟨b, hb, rfl⟩⟩) hready
        (fun _ h ↦ absurd h List.not_mem_nil) hrF
      rw [List.length_range] at this
      exact this
  · have hroot := plantRun_root_le (N + 2 ^ (k + 1))
      (fun root c' ↦ ¬ (Ready s c' ((List.range (n + 2)).map fun b ↦
        oodState ⟨n + 2, logInvRate⟩ root b) ∧ ReadyF s c' (Fam root) ∧ ¬ ∃ p ∈ Lf s, Fam root p ∨
          ∃ b ∈ List.range (n + 2), p = oodState ⟨n + 2, logInvRate⟩ root b))
      (((n + 2 : ℕ) : ℝ≥0∞) * (((N + (N + 2 ^ (k + 1)) + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) +
        ((N + (N + 2 ^ (k + 1)) + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 + (Kl : ℝ≥0∞) * (((n + 2 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320))
      (fun c2 key L2 hL2 hM2 _ ↦ prEvent_not_readyAll_le hF ⟨n + 2, logInvRate⟩ (by
        show n + 2 ≤ 256
        omega) s hs c2 key L2 hL2 hM2 (Lf s) (hK s))
      k c L hL (by omega)
    refine (add_le_add hroot le_rfl).trans (le_of_eq ?_)
    rw [attemptBoundG, attemptBoundF, show N + (N + 2 ^ (k + 1)) + 1 = 2 * N + 2 ^ (k + 1) + 1 by omega]
    ring

/-- An event after a draw bounded by `1` on `A` and by `ε` on `B`, null elsewhere. -/
theorem pr_bind_le_two {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (q : β → Prop) (A B : α → Prop)
    (ε : ℝ≥0∞) [DecidablePred A] [DecidablePred B]
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[q y] ≤ (if A a then 1 else 0) + (if B a then ε else 0)) :
    Pr{let y ← mx >>= f}[q y] ≤ Pr{let a ← mx}[A a] + Pr{let a ← mx}[B a] * ε := by
  rw [prEvent_bind_eq_tsum, prEvent_eq_tsum_ite mx A, prEvent_eq_tsum_ite mx B, ← ENNReal.tsum_mul_right,
    ← tsum_add]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ support mx
  · calc Pr{let z ← mx}[z = a] * Pr{let y ← f a}[q y]
        ≤ Pr{let z ← mx}[z = a] * ((if A a then 1 else 0) + (if B a then ε else 0)) := by gcongr; exact h a ha
      _ = _ := by split_ifs <;> ring
  · rw [prEvent_eq_zero_of_not_mem_support mx ha, zero_mul]
    exact zero_le

/-- **The bound of two attempts keeping a family new and a list out of it.** -/
noncomputable def commitBoundG (n h N Kl : Nat) : ℝ≥0∞ :=
  attemptBoundG n h N Kl + attemptBound n h N * (attemptBoundG n h (N + 2 ^ 32) Kl + attemptBound n h (N + 2 ^ 32))

/-- **Two attempts give a commitment whose root's family is new and avoids the list**, but for `commitBoundG`. -/
theorem commit_readyG_le {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c)
    {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate) (pick : Pick n) (m₁ m₂ : Vector K (2 ^ (n + 2)))
    {Fam : Digest320 → Common.KState320 → Prop} (hF : RootFamily Fam) (Lf : RomSim → List Common.KState320)
    (hLf : ∀ s s' : RomSim, (∀ p ∈ Lf s, Common.forwardLookup s'.edges p = Common.forwardLookup s.edges p) →
      Lf s' = Lf s)
    {Kl : Nat} (hK : ∀ s, (Lf s).length ≤ Kl) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m₁, m₂]) s c}[
        w.1.1 = none ∨ ∃ C, w.1.1 = some C ∧ ¬ (ReadyF w.1.2 w.2 (Fam C.commitment.root) ∧
          ∀ p ∈ Lf w.1.2, ¬ Fam C.commitment.root p)] ≤
      commitBoundG n (n - 4 + logInvRate) N Kl := by
  classical
  rw [lazyCommit_cons lazyOps pick hv m₁ [m₂], runS_bind]
  refine (pr_bind_le_two _ _ _
    (fun w ↦ ∃ C, w.1.1 = some C ∧ ¬ (ReadyF w.1.2 w.2 (Fam C.commitment.root) ∧
      ∀ p ∈ Lf w.1.2, ¬ Fam C.commitment.root p))
    (fun w ↦ w.1.1 = none) _ fun w hw ↦ ?_).trans (add_le_add (attempt_readyG_le h hv pick m₁ hF Lf hLf hK)
      (by gcongr; exact attempt_refused_le_exact h hv pick m₁))
  split_ifs with hA hB hB
  · exact (prEvent_le_one _).trans le_self_add
  · exact (prEvent_le_one _).trans (by rw [add_zero])
  · have hsz := sized_of_mem_support_runS _ (lazyCommit_callCost hv pick m₁) h w hw
    rw [zero_add, hB]
    refine (prEvent_or_le _ _ _).trans ?_
    rw [add_comm (attemptBoundG _ _ _ _)]
    exact add_le_add (attempt_refused_le_exact hsz hv pick m₂) (attempt_readyG_le hsz hv pick m₂ hF Lf hLf hK)
  · obtain ⟨C, hC⟩ := Option.ne_none_iff_exists'.mp hB
    rw [hC]
    simp only [runS_pure]
    refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hzq ↦ ?_).le.trans zero_le
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rcases hzq with hn | ⟨C', hC', hn⟩
    · exact Option.some_ne_none _ hn
    · simp only [Option.some.injEq] at hC'
      subst hC'
      exact hA ⟨C, hC, hn⟩

/-- **Two attempts give a commitment whose challenge's inputs are new**, from states of bounded size, except with
probability `attemptBoundF` of the first, or the first refused and then the second's `attemptBoundF` or refusal. -/
theorem commit_readyF_le {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c)
    {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate) (pick : Pick n)
    (m₁ m₂ : Vector K (2 ^ (n + 2))) {st : Bytes} (hst : st.length = 32) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m₁, m₂]) s c}[
        w.1.1 = none ∨ ∃ C, w.1.1 = some C ∧ ¬ ReadyF w.1.2 w.2 (chalFamily st C.commitment.root)] ≤
      attemptBoundF n (n - 4 + logInvRate) N + attemptBound n (n - 4 + logInvRate) N *
        (attemptBoundF n (n - 4 + logInvRate) (N + 2 ^ 32) + attemptBound n (n - 4 + logInvRate) (N + 2 ^ 32)) := by
  refine (prEvent_mono _ _ _ fun w hw ↦ ?_).trans ((commit_readyG_le h hv pick m₁ m₂ (chalFamily_rootFamily hst)
    (fun _ ↦ []) (fun _ _ _ ↦ rfl) (Kl := 0) fun _ ↦ le_rfl).trans (le_of_eq ?_))
  · rcases hw with hn | ⟨C, hC, hr⟩
    · exact Or.inl hn
    · exact Or.inr ⟨C, hC, fun hh ↦ hr hh.1⟩
  · simp [commitBoundG, attemptBoundG]

/-! ## The challenge -/

/-- **The challenge after a root is one call of `π`** at its input, read as an out-of-domain coordinate. -/
theorem sampleWith_chal {M : Type → Type} [Monad M] [LawfulMonad M] (π : KeccakState → M KeccakState)
    {st : Bytes} (hst : st.length = 32) (root : Digest320) (v : E) :
    ((⟨st, []⟩ : Spec.Membership.Chain).absorbAll [(Spec.Membership.rootHalves (LeanPcs.digestBytes root)).1,
        (Spec.Membership.rootHalves (LeanPcs.digestBytes root)).2, v]).sampleWith π =
      (fun y ↦ (oodCoord y, (⟨KeccakHash.digestBytes (stateDigest y), []⟩ : Spec.Membership.Chain))) <$>
        π (blockInput (chalData st root v)) := by
  have hin : ((⟨st, []⟩ : Spec.Membership.Chain).absorbAll
      [(Spec.Membership.rootHalves (LeanPcs.digestBytes root)).1,
        (Spec.Membership.rootHalves (LeanPcs.digestBytes root)).2, v]) =
      ⟨st, [(Spec.Membership.rootHalves (LeanPcs.digestBytes root)).1,
        (Spec.Membership.rootHalves (LeanPcs.digestBytes root)).2, v]⟩ := by
    simp [Spec.Membership.Chain.absorbAll, Spec.Membership.Chain.absorb]
  rw [hin, Spec.Membership.Chain.sampleWith]
  simp only
  rw [show st ++ [(Spec.Membership.rootHalves (LeanPcs.digestBytes root)).1,
      (Spec.Membership.rootHalves (LeanPcs.digestBytes root)).2, v].flatMap
        (fun x ↦ List.replicate 8 0 ++ Spec.elementBytes x) = chalData st root v from rfl,
    keccak256With_short π _ (by rw [chalData_length hst]; omega)]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, oodCoord]
  rfl

/-- **A challenge after a root whose inputs are new** falls in a set as a uniform state's coordinate does. -/
theorem prEvent_chal_le {st : Bytes} (hst : st.length = 32) {s : RomSim} {c : RomCache} (root : Digest320) (v : E)
    (hr : ReadyF s c (chalFamily st root)) (B : E → Prop) :
    Pr{let w ← runS (((⟨st, []⟩ : Spec.Membership.Chain).absorbAll
        [(Spec.Membership.rootHalves (LeanPcs.digestBytes root)).1,
          (Spec.Membership.rootHalves (LeanPcs.digestBytes root)).2, v]).sampleWith lazyOps.perm) s c}[B w.1.1.1] =
      Pr{let y ← $ᵗ Common.KState320}[B (oodCoord (state320Equiv.symm y))] := by
  rw [sampleWith_chal _ hst, runS_map, runS_perm]
  obtain ⟨next, hdist, -⟩ := simStep_fresh (hr _ ⟨v, rfl⟩)
  rw [show state320Equiv (blockInput (chalData st root v)) = chalState st root v from rfl] at *
  rw [prEvent_map, prEvent_map, hdist.prEvent_eq, prEvent_map]

/-- **The bound of two commitment attempts keeping the challenge's inputs new.** -/
noncomputable def commitBoundF (n h N : Nat) : ℝ≥0∞ :=
  attemptBoundF n h N + attemptBound n h N * (attemptBoundF n h (N + 2 ^ 32) + attemptBound n h (N + 2 ^ 32))

/-- **A challenge drawn after a commitment of two attempts**, from states of bounded size, falls in a set `Bad` with
probability at most `commitBoundF` plus a uniform coordinate's. -/
theorem commit_chal_le {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c)
    {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate) (pick : Pick n)
    (m₁ m₂ : Vector K (2 ^ (n + 2))) {st : Bytes} (hst : st.length = 32) (Bad : E → Prop) {δ : ℝ≥0∞}
    (hB : Pr{let y ← $ᵗ Common.KState320}[Bad (oodCoord (state320Equiv.symm y))] ≤ δ) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m₁, m₂] >>= fun made ↦
        ((⟨st, []⟩ : Spec.Membership.Chain).absorbAll
          [(Spec.Membership.rootHalves (LeanPcs.digestBytes (made.getD (LazyCommitted.none n)).commitment.root)).1,
            (Spec.Membership.rootHalves (LeanPcs.digestBytes (made.getD (LazyCommitted.none n)).commitment.root)).2,
            (made.getD (LazyCommitted.none n)).commitment.oodValue]).sampleWith lazyOps.perm) s c}[Bad w.1.1.1] ≤
      commitBoundF n (n - 4 + logInvRate) N + δ := by
  rw [runS_bind]
  refine (prEvent_bind_le_prEvent_add _ _
    (fun w ↦ w.1.1 = none ∨ ∃ C, w.1.1 = some C ∧ ¬ ReadyF w.1.2 w.2 (chalFamily st C.commitment.root)) _
    (ε := δ) fun w hw ↦ ?_).trans (add_le_add (commit_readyF_le h hv pick m₁ m₂ hst) le_rfl)
  obtain ⟨C, hC⟩ := Option.ne_none_iff_exists'.mp fun hn ↦ hw (Or.inl hn)
  have hr : ReadyF w.1.2 w.2 (chalFamily st C.commitment.root) := by
    by_contra hn
    exact hw (Or.inr ⟨C, hC, hn⟩)
  rw [hC, Option.getD_some, prEvent_chal_le hst _ _ hr]
  exact hB

/-- info: 'LeanPcs.Zk.Masked.attempt_readyG_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms attempt_readyG_le

/-- info: 'LeanPcs.Zk.Masked.commit_readyG_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms commit_readyG_le

/-- info: 'LeanPcs.Zk.Masked.commit_readyF_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms commit_readyF_le

/-- info: 'LeanPcs.Zk.Masked.prEvent_chal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prEvent_chal_le

/-- info: 'LeanPcs.Zk.Masked.commit_chal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms commit_chal_le

end LeanPcs.Zk.Masked

end
