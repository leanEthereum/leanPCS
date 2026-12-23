-- New here: the challenge drawn after a Merkle-lazy commitment's planted root is a fresh answer of the simulator.
module

public import Membership.Zk.Compose.EndClose.Verifier

/-!
# A challenge after a planted root

The membership chain draws `α` (after `W`'s commitment) and `s` (after `T`'s) by one call of `π` at the Keccak-256
block of the chain's state and the commitment's root halves and answer (`chalInput`). For a fixed chain state, the input
determines the root (`chalInput_root`), it has the zero capacity, and it is never an input of an out-of-domain point
(`chalInput_ne_ood`). So once a root is planted fresh, every such input is new (`ReadyF`), and it stays new through the
out-of-domain calls of the commitment except when one of them is answered at the zero capacity.

* `ReadyF`: every input of a family is new; `readyF_next`: a new call outside the family keeps it so;
* `prEvent_not_settledF_le`: `FreshOod.prEvent_not_settled_le` keeping a family new.
-/

@[expose] public section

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

/-- **A new call outside a family of one capacity**, answered at another capacity, keeps the family new. -/
theorem readyF_next {s : RomSim} {c : RomCache} {x : Common.KState320} {cap : Common.KCap}
    {F : Common.KState320 → Prop} (hxF : ¬ F x) (hxcap : x.2 = cap) (hcap : ∀ x', F x' → x'.2 = cap)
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
  rw [simKey_congr hch, hk _ fun e ↦ hne (simKey_inj (by rw [hxcap, hcap x' hx']) e.symm)]
  exact (hready x' hx').2

/-- **The calls of `π` at new inputs of one capacity settle them and keep a family of that capacity new**, except
with probability `coordError` for each. -/
theorem prEvent_not_settledF_le {ι : Type} (u : ι → KeccakState) (cap : Common.KCap)
    (F : Common.KState320 → Prop) (hFcap : ∀ x, F x → x.2 = cap) (hF : ∀ b, ¬ F (state320Equiv (u b))) :
    ∀ (bs : List ι) (done : List Common.KState320) (s : RomSim) (c : RomCache),
      (bs.map fun b ↦ state320Equiv (u b)).Nodup →
      (∀ x ∈ bs.map fun b ↦ state320Equiv (u b), x.2 = cap) →
      Ready s c (bs.map fun b ↦ state320Equiv (u b)) → Settled s done → ReadyF s c F →
      Pr{let w ← runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c}[
          ¬ (Settled w.1.2 (done ++ bs.map fun b ↦ state320Equiv (u b)) ∧ ReadyF w.1.2 w.2 F)] ≤
        bs.length * coordError := by
  intro bs
  induction bs with
  | nil =>
    intro done s c _ _ _ hd hr
    rw [List.mapM_nil, runS_pure]
    refine (prEvent_eq_zero_of_forall_mem_support _ _ fun a ha ↦ ?_).le.trans zero_le
    simp only [support_pure, Set.mem_singleton_iff] at ha
    subst ha
    simpa using And.intro hd hr
  | cons b bs ih =>
    intro done s c hnd hcap hready hsettled hrF
    simp only [List.map_cons] at hnd hcap hready ⊢
    obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
    have hx : FreshAt s c (state320Equiv (u b)) := hready _ List.mem_cons_self
    obtain ⟨next, hdist, hnext⟩ := simStep_fresh hx
    have hrun : runS ((b :: bs).mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c =
        simStep (.forward (state320Equiv (u b))) s c >>= fun w ↦
          (fun v ↦ ((oodCoord (state320Equiv.symm w.1.1) :: v.1.1, v.1.2), v.2)) <$>
            runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) w.1.2 w.2 := by
      rw [List.mapM_cons, runS_bind, runS_map, runS_perm]
      simp only [bind_map_left, bind_pure_comp, runS_map]
    rw [hrun, (hdist.bind_left _).prEvent_eq, bind_map_left]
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
      have := ih (done ++ [state320Equiv (u b)]) (next y).1 (next y).2 hnd'
        (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx')) hr hs hrF'
      simpa only [List.append_assoc, List.singleton_append] using this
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

/-- **Calls at settled inputs keep every family new**: nothing changes. -/
theorem readyF_of_settled {ι : Type} (u : ι → KeccakState) (bs : List ι) (s : RomSim) (c : RomCache)
    (h : Settled s (bs.map fun b ↦ state320Equiv (u b))) (F : Common.KState320 → Prop) (hF : ReadyF s c F) :
    ∀ w ∈ support (runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c), ReadyF w.1.2 w.2 F := by
  obtain ⟨ys, hrun, -⟩ := runS_settled u bs s c h
  intro w hw
  rw [hrun, support_pure, Set.mem_singleton_iff] at hw
  subst hw
  exact hF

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

theorem chalData_length {st : Bytes} (hst : st.length = 32) (root : Digest320) (v : E) :
    (chalData st root v).length = 128 := by
  simp [chalData, hst, Spec.elementBytes, PcsUse.length_elementBytes]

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
  rw [Membership.Contract.halvesRoot_rootHalves (LeanPcs.digestBytes_length _),
    Membership.Contract.halvesRoot_rootHalves (LeanPcs.digestBytes_length _)] at hb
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

end LeanPcs.Zk.Masked

end
