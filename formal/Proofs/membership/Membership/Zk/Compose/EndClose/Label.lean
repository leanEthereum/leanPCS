-- New here: a Keccak-256 hash run after a family of new inputs keeps it new, and `α`'s challenge after it.
module

public import Membership.Zk.Compose.EndClose.SimOk

/-!
# A hash between a planted root and its challenge

`α`'s chain hashes the label (`Chain.initWith`) after `W`'s root is planted, then calls `π` once at the label's digest
and the root (`chalState`). The label's calls of `π` keep the family of `α`'s inputs new (`ReadyF`) but rarely, by two
cases on each call (`absorb_readyF_pre`):

* as long as the edges held after the commitment answer the absorption, its inputs are those edges' (`preIns`), fixed
  before the label is hashed, and none is in the family (planted so, `AlphaCommit.lean`); nothing changes;
* at the first input they do not answer, the simulator answers it with a uniform capacity (`call_le`), which is not
  the family's and no capacity of those edges' inputs (`RandCap`) but rarely; from there each input has such a
  capacity, is answered by an edge it made, or by a uniform capacity again (`absorb_readyF_rand`).

The challenge after it is a uniform coordinate (`alpha_chal_le`).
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

/-! ## The absorption's inputs -/

/-- The state Keccak-256 calls `π` at to absorb a block into a state (`absorbBlockWith`). -/
def absorbInput (state : KeccakState) (block : Bytes) : KeccakState :=
  Vector.ofFn fun i : Fin 25 ↦
    if i.val < 17 then Keccak.lane state i ^^^ littleEndianLane block i else Keccak.lane state i

/-- **Absorbing keeps the capacity.** -/
theorem absorbInput_cap (state : KeccakState) (block : Bytes) :
    (state320Equiv (absorbInput state block)).2 = (state320Equiv state).2 := by
  rw [absorbInput, state320_absorbInput]
  rfl

/-- **The inputs of an absorption that edges answer**: its calls of `π` while the edges answer them, and the first
they do not. -/
def preIns (edges : Common.PermutationEdges Common.KState320) : Nat → KeccakState → Bytes → List Common.KState320
  | 0, st, data => [state320Equiv (absorbInput st (padBlock data))]
  | n + 1, st, data =>
    state320Equiv (absorbInput st (data.take rate)) ::
      match Common.forwardLookup edges (state320Equiv (absorbInput st (data.take rate))) with
      | some y => preIns edges n (state320Equiv.symm y) (data.drop rate)
      | none => []

/-- The inputs of Keccak-256 of some bytes that edges answer. -/
def labelIns (edges : Common.PermutationEdges Common.KState320) (data : Bytes) : List Common.KState320 :=
  preIns edges (data.length / rate) (Vector.replicate 25 0) data

/-- `preIns` for `n + 1` blocks lists at most `n + 1` inputs. -/
theorem length_preIns_le (edges : Common.PermutationEdges Common.KState320) :
    ∀ (n : Nat) (st : KeccakState) (data : Bytes), (preIns edges n st data).length ≤ n + 1
  | 0, _, _ => le_rfl
  | n + 1, st, data => by
    simp only [preIns, List.length_cons]
    split
    · have := length_preIns_le edges n (state320Equiv.symm ‹_›) (data.drop rate)
      omega
    · simp

/-- **Edges that answer the inputs alike give the same inputs.** -/
theorem preIns_congr {E E' : Common.PermutationEdges Common.KState320} :
    ∀ (n : Nat) (st : KeccakState) (data : Bytes),
      (∀ p ∈ preIns E n st data, Common.forwardLookup E' p = Common.forwardLookup E p) →
        preIns E' n st data = preIns E n st data
  | 0, _, _, _ => rfl
  | n + 1, st, data, h => by
    have h0 := h _ List.mem_cons_self
    simp only [preIns] at h ⊢
    rw [h0]
    split
    · next y hy =>
      rw [hy] at h
      exact congrArg _ (preIns_congr n _ _ fun p hp ↦ h p (List.mem_cons_of_mem _ hp))
    · rfl

/-! ## A call outside the family -/

/-- **A capacity of no input of some edges** and not the family's. -/
def RandCap (cap : Common.KCap) (E : Common.PermutationEdges Common.KState320) (k : Common.KCap) : Prop :=
  k ≠ cap ∧ ∀ e ∈ E, e.1.2 ≠ k

/-- A capacity drawn with probability at most `2^-512` at each value is not such a capacity with probability at most
`(|E| + 1) / 2^512`. -/
theorem prEvent_not_randCap_le {α : Type} (μ : ProbComp α) (f : α → Common.KCap)
    (hμ : ∀ k, Pr{let x ← μ}[f x = k] ≤ 1 / 2 ^ 512) (cap : Common.KCap)
    (E : Common.PermutationEdges Common.KState320) :
    Pr{let x ← μ}[¬ RandCap cap E (f x)] ≤ ((E.length + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
  refine (prEvent_mono _ _ _ fun x hx ↦ ?_).trans ((prEvent_or_le _ _ _).trans (add_le_add (hμ cap)
    (Common.Interactive.prEvent_exists_mem_list_le μ E (fun e x ↦ f x = e.1.2) (ε := 1 / 2 ^ 512)
      fun e _ ↦ hμ _))) |>.trans (le_of_eq ?_)
  · by_contra hc
    rw [not_or] at hc
    exact hx ⟨hc.1, fun e he h ↦ hc.2 ⟨e, he, h.symm⟩⟩
  · rw [one_div, div_eq_mul_inv]
    push_cast
    ring

/-- The capacity of a uniform rest and capacity takes a value with probability at most `2^-512`. -/
theorem prEvent_restCap_eq (k : Common.KCap) :
    Pr{let ec ← $ᵗ (Common.KRest320 × Common.KCap)}[ec.2 = k] ≤ 1 / 2 ^ 512 := by
  refine SampleableType.prEvent_uniformSample_prod_le_of_forall_fst (fun z ↦ z.2 = k) fun x ↦ ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton, Common.card_kCap, one_div, Nat.cast_pow,
    Nat.cast_ofNat]

/-- **A call at an input outside a family that no edge answers** keeps the family new, adds its edge, and is answered
with a capacity in `RandCap`, except with probability `(|E| + 1) / 2^512`: a new input is answered uniformly, and an
input whose `H` point holds an answer has a uniform capacity. -/
theorem call_le {s : RomSim} {c : RomCache} (hok : SimOk s c) {x : Common.KState320} {cap : Common.KCap}
    {F : Common.KState320 → Prop} (hxF : ¬ F x) (hcap : ∀ x', F x' → x'.2 = cap) (hready : ReadyF s c F)
    (hx : Common.forwardLookup s.edges x = none) (E : Common.PermutationEdges Common.KState320) :
    Pr{let w ← simStep (.forward x) s c}[¬ (ReadyF w.1.2 w.2 F ∧ RandCap cap E w.1.1.2 ∧
        w.1.2.edges = (x, w.1.1) :: s.edges)] ≤ ((E.length + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
  by_cases hf : FreshAt s c x
  · obtain ⟨next, hdist, hnext⟩ := simStep_fresh hf
    rw [hdist.prEvent_eq, prEvent_map]
    refine (prEvent_mono _ _ _ fun y hy hr ↦ hy ⟨readyF_step hok hxF hcap hready (hnext y).1 (hnext y).2.1
      (hnext y).2.2 hr.1, hr, (hnext y).1⟩).trans
        (prEvent_not_randCap_le _ (fun y : Common.KState320 ↦ y.2) prEvent_cap_eq cap E)
  · have hk : c (simKey s x) ≠ none := fun h ↦ hf ⟨hx, h⟩
    rcases simKey_cases s x with he | ⟨r, β, m, hch, hm, he⟩
    · rw [he] at hk
      exact absurd hx (hok.inr x hk)
    · rw [he] at hk
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hk
      rw [simStep_of_unpad_some c hx hch hm, Common.roStep_of_some hu, pure_bind]
      simp only [bind_pure_comp, prEvent_map]
      refine (prEvent_mono _ _ _ fun ec hy hr ↦ hy ⟨readyF_step hok hxF hcap hready rfl (Or.inr ⟨_, rfl⟩)
        (fun _ _ ↦ rfl) hr.1, hr, by simp⟩).trans
          (prEvent_not_randCap_le _ (fun ec : Common.KRest320 × Common.KCap ↦ ec.2) prEvent_restCap_eq cap E)

/-! ## The absorption -/

/-- A one-block absorption is one simulator step on the padded block. -/
theorem runS_absorbWith_zero (st : KeccakState) (data : Bytes) (s : RomSim) (c : RomCache) :
    runS (absorbWith lazyOps.perm 0 st data) s c =
      (fun w ↦ ((state320Equiv.symm w.1.1, w.1.2), w.2)) <$>
        simStep (.forward (state320Equiv (absorbInput st (padBlock data)))) s c := by
  rw [absorbWith, absorbBlockWith, runS_perm]
  rfl

/-- Absorbing is a simulator step on the first block, then absorbing the rest. -/
theorem runS_absorbWith_succ (n : Nat) (st : KeccakState) (data : Bytes) (s : RomSim) (c : RomCache) :
    runS (absorbWith lazyOps.perm (n + 1) st data) s c =
      simStep (.forward (state320Equiv (absorbInput st (data.take rate)))) s c >>= fun w ↦
        runS (absorbWith lazyOps.perm n (state320Equiv.symm w.1.1) (data.drop rate)) w.1.2 w.2 := by
  rw [absorbWith, runS_bind, absorbBlockWith, runS_perm, bind_map_left]
  rfl

/-- **An absorption from a state of capacity in `RandCap`** keeps a family new, while the edges from such capacities
go to such capacities, except with probability `(|E| + 1) / 2^512` for each call. -/
theorem absorb_readyF_rand {cap : Common.KCap} {F : Common.KState320 → Prop} (hcap : ∀ x', F x' → x'.2 = cap)
    (E : Common.PermutationEdges Common.KState320) :
    ∀ (n : Nat) (st : KeccakState) (data : Bytes) (s : RomSim) (c : RomCache), SimOk s c → ReadyF s c F →
      (∀ e ∈ s.edges, RandCap cap E e.1.2 → RandCap cap E e.2.2) → RandCap cap E (state320Equiv st).2 →
      Pr{let w ← runS (absorbWith lazyOps.perm n st data) s c}[¬ ReadyF w.1.2 w.2 F] ≤
        ((n + 1 : ℕ) : ℝ≥0∞) * (((E.length + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) := by
  intro n
  induction n with
  | zero =>
    intro st data s c hok hready _ hst
    have hxF : ¬ F (state320Equiv (absorbInput st (padBlock data))) := fun h ↦
      hst.1 (by rw [← absorbInput_cap st (padBlock data)]; exact hcap _ h)
    rw [runS_absorbWith_zero, prEvent_map]
    rcases hx : Common.forwardLookup s.edges (state320Equiv (absorbInput st (padBlock data))) with _ | y
    · refine (prEvent_mono _ _ _ fun w hw hr ↦ hw hr.1).trans ((call_le hok hxF hcap hready hx E).trans ?_)
      rw [Nat.zero_add, Nat.cast_one, one_mul]
    · rw [simStep_hit c hx]
      refine (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hn ↦ ?_).le.trans zero_le
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact hn hready
  | succ n ih =>
    intro st data s c hok hready hcl hst
    have hxF : ¬ F (state320Equiv (absorbInput st (data.take rate))) := fun h ↦
      hst.1 (by rw [← absorbInput_cap st (data.take rate)]; exact hcap _ h)
    rw [runS_absorbWith_succ]
    rcases hx : Common.forwardLookup s.edges (state320Equiv (absorbInput st (data.take rate))) with _ | y
    · refine (prEvent_bind_le_prEvent_add _ _ (fun w ↦ ¬ ((ReadyF w.1.2 w.2 F ∧ RandCap cap E w.1.1.2 ∧
          w.1.2.edges = (state320Equiv (absorbInput st (data.take rate)), w.1.1) :: s.edges) ∧
          SimOk w.1.2 w.2)) _ (ε := ((n + 1 : ℕ) : ℝ≥0∞) * (((E.length + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512))
          fun w hw ↦ ?_).trans ?_
      · obtain ⟨⟨hr, hy, he⟩, hok'⟩ := not_not.mp hw
        refine ih _ _ _ _ hok' hr (fun e he' ↦ ?_) (by rw [Equiv.apply_symm_apply]; exact hy)
        rw [he] at he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact fun _ ↦ hy
        · exact hcl e he'
      · refine (add_le_add ((prEvent_le_of_support _ _ _ fun w hws hn hg ↦
          hn ⟨hg, hok.simStep _ hws⟩).trans (call_le hok hxF hcap hready hx E)) le_rfl).trans (le_of_eq ?_)
        push_cast
        ring
    · rw [simStep_hit c hx, pure_bind]
      have hy : RandCap cap E (state320Equiv (state320Equiv.symm y)).2 := by
        rw [Equiv.apply_symm_apply]
        exact hcl _ (mem_of_lookup _ _ _ hx) (by rw [absorbInput_cap]; exact hst)
      refine (ih _ _ s c hok hready hcl hy).trans ?_
      gcongr
      omega

/-- **An absorption from the state after a commitment** keeps a family new when no input the edges answer is in it,
except with probability `(|edges| + 1) / 2^512` for each call. -/
theorem absorb_readyF_pre {cap : Common.KCap} {F : Common.KState320 → Prop} (hcap : ∀ x', F x' → x'.2 = cap)
    {s : RomSim} {c : RomCache} (hok : SimOk s c) (hready : ReadyF s c F) :
    ∀ (n : Nat) (st : KeccakState) (data : Bytes), (∀ p ∈ preIns s.edges n st data, ¬ F p) →
      Pr{let w ← runS (absorbWith lazyOps.perm n st data) s c}[¬ ReadyF w.1.2 w.2 F] ≤
        ((n + 1 : ℕ) : ℝ≥0∞) * (((s.edges.length + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) := by
  intro n
  induction n with
  | zero =>
    intro st data hpre
    have hxF := hpre _ List.mem_cons_self
    rw [runS_absorbWith_zero, prEvent_map]
    rcases hx : Common.forwardLookup s.edges (state320Equiv (absorbInput st (padBlock data))) with _ | y
    · refine (prEvent_mono _ _ _ fun w hw hr ↦ hw hr.1).trans ((call_le hok hxF hcap hready hx s.edges).trans ?_)
      rw [Nat.zero_add, Nat.cast_one, one_mul]
    · rw [simStep_hit c hx]
      refine (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hn ↦ ?_).le.trans zero_le
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact hn hready
  | succ n ih =>
    intro st data hpre
    have hxF := hpre _ List.mem_cons_self
    rw [runS_absorbWith_succ]
    rcases hx : Common.forwardLookup s.edges (state320Equiv (absorbInput st (data.take rate))) with _ | y
    · refine (prEvent_bind_le_prEvent_add _ _ (fun w ↦ ¬ ((ReadyF w.1.2 w.2 F ∧ RandCap cap s.edges w.1.1.2 ∧
          w.1.2.edges = (state320Equiv (absorbInput st (data.take rate)), w.1.1) :: s.edges) ∧
          SimOk w.1.2 w.2)) _ (ε := ((n + 1 : ℕ) : ℝ≥0∞) * (((s.edges.length + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512))
          fun w hw ↦ ?_).trans ?_
      · obtain ⟨⟨hr, hy, he⟩, hok'⟩ := not_not.mp hw
        refine absorb_readyF_rand hcap s.edges n _ _ _ _ hok' hr (fun e he' ↦ ?_)
          (by rw [Equiv.apply_symm_apply]; exact hy)
        rw [he] at he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact fun _ ↦ hy
        · exact fun h ↦ absurd rfl (h.2 e he')
      · refine (add_le_add ((prEvent_le_of_support _ _ _ fun w hws hn hg ↦
          hn ⟨hg, hok.simStep _ hws⟩).trans (call_le hok hxF hcap hready hx s.edges)) le_rfl).trans (le_of_eq ?_)
        push_cast
        ring
    · rw [simStep_hit c hx, pure_bind]
      have hpre' : ∀ p ∈ preIns s.edges n (state320Equiv.symm y) (data.drop rate), ¬ F p := by
        intro p hp
        refine hpre p ?_
        simp only [preIns, hx]
        exact List.mem_cons_of_mem _ hp
      refine (ih _ _ hpre').trans ?_
      gcongr
      omega

/-! ## The challenge after a hash -/

/-- The family of `α`'s inputs after a root: the chain's state any 32 bytes. -/
def alphaFamily (root : Digest320) : Common.KState320 → Prop :=
  fun x ↦ ∃ st : Bytes, st.length = 32 ∧ ∃ v, x = chalState st root v

/-- `α`'s inputs have the zero capacity. -/
theorem alphaFamily_cap (root : Digest320) (x : Common.KState320) (h : alphaFamily root x) :
    x.2 = Common.KState320.zero.2 := by
  obtain ⟨st, -, v, rfl⟩ := h
  exact chalState_cap _ _ _

/-- **A challenge's input determines the root**, whatever the chain's states. -/
theorem alphaFamily_root {r r' : Digest320} {x : Common.KState320} (h : alphaFamily r x)
    (h' : alphaFamily r' x) : r = r' := by
  obtain ⟨st, hst, v, rfl⟩ := h
  obtain ⟨st', hst', v', e⟩ := h'
  have e0 := e
  rw [chalState_eq, chalState_eq] at e
  have hd := data_of_absorb_eq (by rw [chalData_length hst]; omega) (by rw [chalData_length hst']; omega) e
  unfold chalData at hd
  obtain ⟨rfl, -⟩ := List.append_inj hd (by rw [hst, hst'])
  exact chalState_root hst e0

/-- **`α` after the label's hash**: from states at which the family of `α`'s inputs is new and no input of the label
that the edges answer is in it, `α` falls in a set as a uniform coordinate does, but for
`(blocks) (|edges| + 1) / 2^512`. -/
theorem alpha_chal_le {s : RomSim} {c : RomCache} (hok : SimOk s c) (lbl : Bytes) (root : Digest320) (v : E)
    (hready : ReadyF s c (alphaFamily root)) (hpre : ∀ p ∈ labelIns s.edges lbl, ¬ alphaFamily root p)
    (Bad : E → Prop) {δ : ℝ≥0∞}
    (hB : Pr{let y ← $ᵗ Common.KState320}[Bad (oodCoord (state320Equiv.symm y))] ≤ δ) :
    Pr{let w ← runS (Spec.Membership.Chain.initWith lazyOps.perm lbl >>= fun ch ↦
        (ch.absorbAll [(Spec.Membership.rootHalves (LeanPcs.digestBytes root)).1,
          (Spec.Membership.rootHalves (LeanPcs.digestBytes root)).2, v]).sampleWith lazyOps.perm) s c}[
        Bad w.1.1.1] ≤
      ((lbl.length / rate + 1 : ℕ) : ℝ≥0∞) * (((s.edges.length + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) + δ := by
  simp only [Spec.Membership.Chain.initWith, keccak256With, bind_assoc, pure_bind]
  rw [runS_bind]
  refine (prEvent_bind_le_prEvent_add _ _ (fun w ↦ ¬ ReadyF w.1.2 w.2 (alphaFamily root)) _ (ε := δ)
    fun w hw ↦ ?_).trans (add_le_add (absorb_readyF_pre (alphaFamily_cap root) hok hready _ _ _ hpre) le_rfl)
  have hst : (KeccakHash.digestBytes #v[Keccak.lane w.1.1 0, Keccak.lane w.1.1 1, Keccak.lane w.1.1 2,
      Keccak.lane w.1.1 3]).length = 32 := KeccakHash.digestBytes_length _
  have hr : ReadyF w.1.2 w.2 (chalFamily (KeccakHash.digestBytes #v[Keccak.lane w.1.1 0, Keccak.lane w.1.1 1,
      Keccak.lane w.1.1 2, Keccak.lane w.1.1 3]) root) := fun x ⟨u, hx⟩ ↦ (not_not.mp hw) x ⟨_, hst, u, hx⟩
  rw [prEvent_chal_le hst root v hr Bad]
  exact hB

/-- info: 'LeanPcs.Zk.Masked.alpha_chal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms alpha_chal_le

end LeanPcs.Zk.Masked

end
