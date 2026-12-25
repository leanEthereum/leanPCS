-- New here: the challenge drawn after a Merkle-lazy commitment's planted root is a fresh answer of the simulator.
module

public import Membership.Zk.Compose.EndClose.Shake

/-!
# A challenge after a planted root

The membership chain draws `α` (after `W`'s commitment) and `s` (after `T`'s) by SHAKE256-320 of the chain's state and
the commitment's root halves and answer (`chalData`, `136` bytes): two calls of `π`, the first at their whole block
absorbed from the zero state (`chalState`), the second at its answer and the padding block (`chalTail`). For a fixed
chain state, the first input determines the root (`chalState_root`), it has the zero capacity, and it is an input of
the same root's out-of-domain point only for a root of `2^128` (`BadRoot`, `chalState_ood`). So once a root is planted
fresh, every such input is new (`ReadyF`) and `H` holds no answer at its two blocks' message (`HReady`), and both stay
so through the out-of-domain calls of the commitment except when one of them is answered at the zero capacity.

* `ReadyF`: every input of a family is new; `readyF_next`, `readyF_step`: a new call outside the family keeps it so;
  `HReady`, `hReady_step`: the same for the two blocks' messages;
* `prEvent_not_settledG_le`: `FreshOod.prEvent_not_settled_le` keeping a family new and the edges' answers at a list
  the calls avoid;
* `RootFamily`: a family of inputs of the zero capacity that determines the root (`chalFamily`,
  `chalFamily_rootFamily`); `attempt_readyG_le`, `commit_readyG_le`: a commitment plants a root whose family is new and
  avoids a list of inputs fixed by the attempt's first state (`prEvent_not_readyG_le`, `prEvent_avoid_le`);
  `commit_readyF_le` for `s`;
* `prEvent_chal_le`, `commit_chal_le`: the challenge after a commitment is a uniform coordinate but rarely.
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs Spec.Keccak LeanPcs.Protocol.Rpm Spec.Field Spec.LeanIsa LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
  LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Verifier.Compile LeanPcs.Protocol.Verifier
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

/-- **A new call outside a family keeps it new**, whatever the call's capacity, when its answer is rooted, if at
all, at another capacity than the family's. -/
theorem readyF_step {s : RomSim} {c : RomCache} (hok : SimOk s c) {x : Common.KState320} {cap : Common.KCap}
    {F : Common.KState320 → Prop} (hxF : ¬ F x) (hcap : ∀ x', F x' → x'.2 = cap)
    (hready : ReadyF s c F) {s' : RomSim} {c' : RomCache} {y : Common.KState320}
    (he : s'.edges = (x, y) :: s.edges)
    (hc : s'.chains = s.chains ∨ ∃ path, s'.chains = (y, path) :: s.chains)
    (hk : ∀ t, t ≠ simKey s x → c' t = c t) (hy1 : y.2 ≠ cap) : ReadyF s' c' F :=
  readyF_of_key hxF hcap (fun _ _ hne e ↦ hne (simKey_injective hok e.symm)) hready he hc hk hy1

/-- **`H` holds no answer at the two blocks' message of any input of a family**, the second block `B`. -/
def HReady (s : RomSim) (c : RomCache) (F : Common.KState320 → Prop) (B : Common.KBlock320) : Prop :=
  ∀ x, F x → HFreeAt s c x B

/-- **A call keeps a new family's messages free**, when its answer is rooted, if at all, at another capacity than
the family's. -/
theorem hReady_step {s : RomSim} {c : RomCache} (hok : ChainsOk s) {x : Common.KState320} {cap : Common.KCap}
    {F : Common.KState320 → Prop} {B : Common.KBlock320} (hcap : ∀ x', F x' → x'.2 = cap)
    (hready : ReadyF s c F) (hh : HReady s c F B) {s' : RomSim} {c' : RomCache} {y : Common.KState320}
    (hc : s'.chains = s.chains ∨ ∃ path, s'.chains = (y, path) :: s.chains)
    (hk : ∀ t, t ≠ simKey s x → c' t = c t) (hy1 : y.2 ≠ cap) : HReady s' c' F B :=
  fun x' hx' ↦ hFreeAt_step hok (hready x' hx').1 (hh x' hx') hc hk (by rw [hcap x' hx']; exact hy1)

/-- **The calls of `π` at new inputs of one capacity settle them, keep a family of that capacity new with its
two blocks' messages free, and keep the edges' answers at a list they avoid**, except with probability `coordError`
for each. -/
theorem prEvent_not_settledG_le {ι : Type} (u : ι → KeccakState) (cap : Common.KCap)
    (F : Common.KState320 → Prop) (B : Common.KBlock320) (hFcap : ∀ x, F x → x.2 = cap)
    (hF : ∀ b, ¬ F (state320Equiv (u b))) (L : List Common.KState320) :
    ∀ (bs : List ι) (done : List Common.KState320) (s : RomSim) (c : RomCache),
      (bs.map fun b ↦ state320Equiv (u b)).Nodup →
      (∀ x ∈ bs.map fun b ↦ state320Equiv (u b), x.2 = cap) → (∀ b ∈ bs, state320Equiv (u b) ∉ L) →
      Ready s c (bs.map fun b ↦ state320Equiv (u b)) → Settled s done → ReadyF s c F → ChainsOk s →
      HReady s c F B →
      Pr{let w ← runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c}[
          ¬ (Settled w.1.2 (done ++ bs.map fun b ↦ state320Equiv (u b)) ∧ ReadyF w.1.2 w.2 F ∧
            HReady w.1.2 w.2 F B ∧
            ∀ p ∈ L, Common.forwardLookup w.1.2.edges p = Common.forwardLookup s.edges p)] ≤
        bs.length * coordError := by
  intro bs
  induction bs with
  | nil =>
    intro done s c _ _ _ _ hd hr _ hh
    rw [List.mapM_nil, runS_pure]
    refine (prEvent_eq_zero_of_forall_mem_support _ _ fun a ha ↦ ?_).le.trans zero_le
    simp only [support_pure, Set.mem_singleton_iff] at ha
    subst ha
    exact not_not.mpr ⟨by simpa using hd, hr, hh, fun _ _ ↦ rfl⟩
  | cons b bs ih =>
    intro done s c hnd hcap hL hready hsettled hrF hok hh
    simp only [List.map_cons] at hnd hcap hready ⊢
    obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
    have hx : FreshAt s c (state320Equiv (u b)) := hready _ List.mem_cons_self
    obtain ⟨next, hdist, hnext⟩ := simStep_fresh hx
    rw [runS_mapM_oodCoord_cons, (hdist.bind_left _).prEvent_eq, bind_map_left]
    refine (prEvent_bind_le_prEvent_add _ _
      (fun y : Common.KState320 ↦ (y.2 = cap ∨ inK (oodCoord (state320Equiv.symm y)) = true) ∨
        ¬ ChainsOk (next y).1) _ (ε := bs.length * coordError) fun y hy ↦ ?_).trans ?_
    · rw [prEvent_map]
      have hy1 : y.2 ≠ cap := fun h ↦ hy (Or.inl (Or.inl h))
      have hok' : ChainsOk (next y).1 := not_not.mp fun h ↦ hy (Or.inr h)
      obtain ⟨hr, hs⟩ := ready_settled_next hx.1 (hcap _ List.mem_cons_self) hxn
        (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx'))
        (fun x' hx' ↦ hready x' (List.mem_cons_of_mem _ hx')) hsettled (hnext y).1 (hnext y).2.1
        (hnext y).2.2 hy1 (Bool.eq_false_iff.mpr fun h ↦ hy (Or.inl (Or.inr h)))
      have hrF' := readyF_next (hF b) (hcap _ List.mem_cons_self) hFcap hrF (hnext y).1 (hnext y).2.1
        (hnext y).2.2 hy1
      have hh' := hReady_step hok hFcap hrF hh (hnext y).2.1 (hnext y).2.2 hy1
      have hb : ∀ p ∈ L, Common.forwardLookup (next y).1.edges p = Common.forwardLookup s.edges p :=
        fun p hp ↦ by
          rw [(hnext y).1, forwardLookup_cons_of_ne fun e ↦ hL b List.mem_cons_self (by rw [e]; exact hp)]
      have := ih (done ++ [state320Equiv (u b)]) (next y).1 (next y).2 hnd'
        (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx')) (fun b' hb' ↦ hL b' (List.mem_cons_of_mem _ hb'))
        hr hs hrF' hok' hh'
      refine (prEvent_mono _ _ _ fun w hw hn ↦ hw ?_).trans this
      simp only [List.append_assoc, List.singleton_append] at hn ⊢
      exact ⟨hn.1, hn.2.1, hn.2.2.1, fun p hp ↦ (hn.2.2.2 p hp).trans (hb p hp)⟩
    · have hp : Pr{let y ← $ᵗ Common.KState320}[
          y.2 = cap ∨ inK (oodCoord (state320Equiv.symm y)) = true] ≤ coordError :=
        (prEvent_or_le _ _ _).trans (by
          rw [coordError, add_comm]
          exact add_le_add prEvent_oodCoord_inK (prEvent_cap_eq cap))
      calc _ ≤ coordError + bs.length * coordError :=
            add_le_add ((prEvent_or_not_chainsOk hok hdist _).trans hp) le_rfl
        _ = ((b :: bs).length : ℝ≥0∞) * coordError := by
          rw [List.length_cons]
          push_cast
          ring

/-! ## The challenge's input -/

/-- **The bytes hashed for a challenge**: the chain's state, then a commitment's root halves and its answer, each
scalar as eight zero bytes and its 24 bytes (`Chain.sampleWith` after `absorbAll`). -/
def chalData (st : Bytes) (root : Digest320) (v : E) : Bytes :=
  st ++ [(Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes root)).1,
    (Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes root)).2, v].flatMap
      fun x ↦ List.replicate 8 0 ++ Spec.elementBytes x

/-- **The challenge's first input**: the whole block of `chalData` absorbed from the zero state. -/
def chalState (st : Bytes) (root : Digest320) (v : E) : Common.KState320 := firstInput (chalData st root v)

/-- **SHAKE256's last block after a whole block**: `0x1F`, zeros, `0x80`. -/
def chalTail : Common.KBlock320 := block320 (shakePadBlock [])

/-- The challenge's hashed data is `136` bytes long, a whole block, for a chain's state of `40` bytes. -/
theorem chalData_length {st : Bytes} (hst : st.length = 40) (root : Digest320) (v : E) :
    (chalData st root v).length = 136 := by
  simp [chalData, hst, Spec.elementBytes, LeanPcs.length_elementBytes]

/-- `chalState` is the zero state absorbing the challenge's data. -/
theorem chalState_eq {st : Bytes} (hst : st.length = 40) (root : Digest320) (v : E) :
    chalState st root v = Common.absorb Common.KState320.zero (block320 (chalData st root v)) := by
  rw [chalState, firstInput_eq,
    List.take_of_length_le (l := chalData st root v) (i := rate) (le_of_eq (chalData_length hst root v))]

/-- **The challenge's input has the zero capacity.** -/
theorem chalState_cap (st : Bytes) (root : Digest320) (v : E) :
    (chalState st root v).2 = Common.KState320.zero.2 :=
  firstInput_cap _

/-- **The challenge's input determines its data**, for chain states of `40` bytes. -/
theorem chalState_data {st st' : Bytes} (hst : st.length = 40) (hst' : st'.length = 40) {r r' : Digest320}
    {v v' : E} (h : chalState st r v = chalState st' r' v') : chalData st r v = chalData st' r' v' := by
  rw [chalState_eq hst, chalState_eq hst'] at h
  exact block320_inj (chalData_length hst r v) (chalData_length hst' r' v') (Common.absorb_injective _ h)

/-- **A challenge's input determines the root**, the chain's state given. -/
theorem chalState_root {st : Bytes} (hst : st.length = 40) {r r' : Digest320} {v v' : E}
    (h : chalState st r v = chalState st r' v') : r = r' := by
  have hd := chalState_data hst hst h
  unfold chalData at hd
  have h1 := List.append_cancel_left hd
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1
  have hl : ∀ x : E, (List.replicate 8 (0 : UInt8) ++ Spec.elementBytes x).length = 32 := fun x ↦ by
    simp [Spec.elementBytes, LeanPcs.length_elementBytes]
  obtain ⟨h2, h3⟩ := List.append_inj h1 (by rw [hl, hl])
  obtain ⟨h4, -⟩ := List.append_inj h3 (by rw [hl, hl])
  have e2 := congrArg Spec.elementOfBytes (List.append_cancel_left h2)
  have e4 := congrArg Spec.elementOfBytes (List.append_cancel_left h4)
  simp only [Spec.elementOfBytes, Spec.elementBytes, PcsUse.elementOfBytes_elementBytes] at e2 e4
  have hr : Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes r) =
      Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes r') := Prod.ext e2 e4
  have hb := congrArg Spec.Membership.halvesRoot hr
  rw [Base.Evm.halvesRoot_rootHalves (LeanPcs.digestBytes_length _),
    Base.Evm.halvesRoot_rootHalves (LeanPcs.digestBytes_length _)] at hb
  exact digestBytes_injective (Option.some.inj hb)

/-! ## A root whose last bytes are zero -/

/-- **A root whose last `24` bytes are zero**: only there may a challenge's input be an out-of-domain input. -/
def BadRoot (root : Digest320) : Prop := (Spec.LeanPcs.digestBytes root).drop 16 = List.replicate 24 0

/-- The bytes `80 … 103` of the challenge's data are the root's last `24`. -/
theorem chalData_window {st : Bytes} (hst : st.length = 40) (root : Digest320) (v : E) :
    ((chalData st root v).drop 80).take 24 = (Spec.LeanPcs.digestBytes root).drop 16 := by
  have hr : (Spec.LeanPcs.digestBytes root).length = 40 := LeanPcs.digestBytes_length _
  have hl : ∀ x : E, (Spec.elementBytes x).length = 24 := fun x ↦ by
    simp [Spec.elementBytes, LeanPcs.length_elementBytes]
  have h3 : (((Spec.LeanPcs.digestBytes root).drop 16).take 24).length = 24 := by simp [hr]
  have h2 : Spec.elementBytes (Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes root)).2 =
      (Spec.LeanPcs.digestBytes root).drop 16 := by
    show Spec.elementBytes (Spec.elementOfBytes (((Spec.LeanPcs.digestBytes root).drop 16).take 24)) = _
    rw [Base.Keccak.elementBytes_elementOfBytes h3, List.take_of_length_le (by simp [hr])]
  set z : Bytes := List.replicate 8 0
  have e : chalData st root v =
      (st ++ (z ++ Spec.elementBytes (Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes root)).1)) ++
        (z ++ (Spec.elementBytes (Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes root)).2 ++
          (z ++ Spec.elementBytes v))) := by
    simp [chalData, z, List.append_assoc]
  have hA : (st ++ (z ++ Spec.elementBytes (Spec.Membership.rootHalves
      (Spec.LeanPcs.digestBytes root)).1)).length + 8 = 80 := by
    simp [hst, hl, z]
  rw [e, ← hA, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
    List.drop_left' (by simp [z]), List.take_left' (hl _), h2]

/-- The bytes `80 … 103` of a padded block of `54` bytes are zero. -/
theorem padBlock_window {d : Bytes} (hd : d.length = 54) :
    ((padBlock d).drop 80).take 24 = List.replicate 24 0 := by
  refine List.ext_getElem? fun i ↦ ?_
  rcases Nat.lt_or_ge i 24 with hi | hi
  · have h1 : (d ++ List.replicate (rate - d.length) 0)[80 + i]? = some 0 := by
      rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
      simp only [hd, rate]
      split_ifs with h
      · rfl
      · omega
    have h2 : ¬ rate - 1 = 80 + i := by unfold rate; omega
    have h3 : ¬ d.length = 80 + i := by omega
    simp only [List.getElem?_take, hi, ↓reduceIte, List.getElem?_drop, padBlock, List.getElem?_modify, h1, h2,
      h3, Option.map_eq_map, Option.map_some, List.getElem?_replicate]
  · simp [show ¬ i < 24 by omega]

/-- **A challenge's input is an input of its root's out-of-domain point only at a `BadRoot`**: the two blocks agree
on bytes `80 … 103`, the root's last `24` and the padding's zeros. -/
theorem chalState_ood {st : Bytes} (hst : st.length = 40) {r : Digest320} {v : E} {shape : Shape}
    {r' : Digest320} {b : Nat} (h : chalState st r v = oodState shape r' b) : BadRoot r := by
  rw [chalState_eq hst, oodState_eq] at h
  have hd := block320_inj (chalData_length hst r v) (length_padBlock _ (by rw [oodBytes_length]; omega))
    (Common.absorb_injective _ h)
  unfold BadRoot
  rw [← chalData_window hst r v, hd, padBlock_window (oodBytes_length _ _ _)]

/-- A digest read back from its bytes is its bytes. -/
theorem digestBytes_symm (d : Common.DigestBytes320) :
    Spec.LeanPcs.digestBytes (digest320Equiv.symm d) = d.toList := by
  rw [show Spec.LeanPcs.digestBytes (digest320Equiv.symm d) = lanesBytes (digest320Equiv.symm d).toList from rfl,
    ← toList_digest320, Equiv.apply_symm_apply]

/-- **A uniform root is a `BadRoot` with probability at most `2^-192`.** -/
theorem prEvent_badRoot_le :
    Pr{let d ← $ᵗ Common.DigestBytes320}[BadRoot (digest320Equiv.symm d)] ≤ 1 / 2 ^ 192 := by
  refine (prEvent_mono _ _ _ fun d hd ↦ ?_).trans (prEvent_tailBytes_digest_eq (Vector.replicate 24 0)).le
  refine Vector.toList_inj.mp ?_
  rw [Vector.toList_replicate, ← hd, digestBytes_symm]
  refine List.ext_getElem (by simp) fun j h1 h2 ↦ ?_
  simp [tailBytes]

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

/-- **A family of inputs after a root**: of the zero capacity, an input of it determines the root, and it holds an
input of the root's out-of-domain point only at a `BadRoot`. -/
structure RootFamily (Fam : Digest320 → Common.KState320 → Prop) : Prop where
  cap : ∀ r x, Fam r x → x.2 = Common.KState320.zero.2
  root : ∀ r r' x, Fam r x → Fam r' x → r = r'
  ood : ∀ r x, Fam r x → ∀ (shape : Shape) (b : Nat), x = oodState shape r b → BadRoot r

/-- The challenge's inputs after a root, for a chain's state of 40 bytes, are a family of the root. -/
theorem chalFamily_rootFamily {st : Bytes} (hst : st.length = 40) : RootFamily (chalFamily st) where
  cap _ _ h := by
    obtain ⟨v, rfl⟩ := h
    exact chalState_cap _ _ _
  root _ _ _ h h' := by
    obtain ⟨v, rfl⟩ := h
    obtain ⟨v', e⟩ := h'
    exact chalState_root hst e
  ood r _ h shape b e := by
    obtain ⟨v, rfl⟩ := h
    exact chalState_ood hst e

/-- **The family of a fresh root is new**: for a root drawn uniformly and written in a cache of at most `M` answers,
beside a simulator of at most `N` edges, some input is an edge, or is asked at a point that holds an answer, or its two
blocks' message (the second `B`) holds one, with probability at most `(N + 2 M + 2) / 2^320`. -/
theorem prEvent_not_readyG_le {Fam : Digest320 → Common.KState320 → Prop} (hF : RootFamily Fam)
    (B : Common.KBlock320) (s : RomSim) {N M : Nat} (hs : s.edges.length ≤ N) (c2 : RomCache) (key : Bytes)
    (L2 : List HFS.Domain) (hL : KeysWithin c2 L2) (hM : L2.length ≤ M) :
    Pr{let d ← $ᵗ Common.DigestBytes320}[¬ (ReadyF s (c2.cacheQuery (.inl key) d) (Fam (digest320Equiv.symm d)) ∧
        HReady s (c2.cacheQuery (.inl key) d) (Fam (digest320Equiv.symm d)) B)] ≤
      ((N + 2 * M + 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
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
  have hH : Pr{let d ← $ᵗ Common.DigestBytes320}[∃ k ∈ Sum.inl key :: L2, ∃ x, Fam (digest320Equiv.symm d) x ∧
      ∃ r β m, Common.chainOf s.chains x = some (r, β) ∧
        Common.padding320.unpad (β ++ [Common.blockTo r x, B]) = some m ∧ k = .inl m] ≤
      (Sum.inl key :: L2).length * (1 / 2 ^ 320) :=
    Common.Interactive.prEvent_exists_mem_list_le ($ᵗ Common.DigestBytes320) (Sum.inl key :: L2)
      (fun k d ↦ ∃ x, Fam (digest320Equiv.symm d) x ∧ ∃ r β m, Common.chainOf s.chains x = some (r, β) ∧
        Common.padding320.unpad (β ++ [Common.blockTo r x, B]) = some m ∧ k = .inl m) (ε := 1 / 2 ^ 320)
      fun k _ ↦ prEvent_subsingleton_le _ prEvent_uniform_sDigest_eq _
        fun a b ⟨x, hx, r, β, m, hch, hm, ek⟩ ⟨x', hx', r', β', m', hch', hm', ek'⟩ ↦ by
          obtain rfl : m = m' := Sum.inl.inj (ek.symm.trans ek')
          have hcap : x.2 = x'.2 := by rw [hF.cap _ _ hx, hF.cap _ _ hx']
          rw [chainOf_eq_of_cap hcap, hch'] at hch
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hch)
          have e1 := ((Common.Padding.unpad_eq_some_iff _ _ _).mp hm).symm.trans
            ((Common.Padding.unpad_eq_some_iff _ _ _).mp hm')
          have e3 : Common.blockTo r' x = Common.blockTo r' x' := (List.cons.inj (List.append_cancel_left e1)).1
          have e4 : x.1 = x'.1 := by
            have := congrArg (Common.rxor r'.1) e3
            simpa only [Common.blockTo, Common.rxor_cancel] using this
          obtain rfl : x = x' := Prod.ext e4 hcap
          exact digest320Equiv.symm.injective (hF.root _ _ _ hx hx')
  refine (prEvent_mono _ _ _ fun d hd ↦ ?_).trans ((prEvent_or_le _ _ _).trans
    ((add_le_add hE ((prEvent_or_le _ _ _).trans (add_le_add hK hH))).trans ?_))
  · by_contra hc
    simp only [not_or] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    refine hd ⟨fun x hx ↦ ⟨?_, ?_⟩, fun x hx r β m hch hm ↦ ?_⟩
    · exact Common.fwdLookup_eq_none_iff.mpr fun hm ↦ h1 ⟨x, hm, hx⟩
    · by_contra hk
      exact h2 ⟨_, (hL.cacheQuery (.inl key) d) _ hk, x, hx, rfl⟩
    · by_contra hk
      exact h3 ⟨_, (hL.cacheQuery (.inl key) d) _ hk, x, hx, r, β, m, hch, hm, rfl⟩
  · rw [one_div, ← add_mul, ← add_mul, div_eq_mul_inv, List.length_map, List.length_cons]
    gcongr
    push_cast
    have : (s.edges.length : ℝ≥0∞) ≤ N := by exact_mod_cast hs
    have : ((L2.length : ℕ) : ℝ≥0∞) ≤ M := by exact_mod_cast hM
    calc (s.edges.length : ℝ≥0∞) + (((L2.length : ℝ≥0∞) + 1) + ((L2.length : ℝ≥0∞) + 1)) ≤
        N + ((M + 1) + (M + 1)) := by gcongr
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

/-- **The bound on one attempt keeping the challenge's inputs new**: `attemptBound`'s terms, the family's
`(3 N + 2 · 2^h + 2) / 2^320` and a `BadRoot`'s `2^-192`. -/
noncomputable def attemptBoundF (n h N : Nat) : ℝ≥0∞ :=
  ((n + 2 : ℕ) : ℝ≥0∞) * coordError +
    (((h : ℕ) : ℝ≥0∞) * (((N + 2 ^ h + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) +
      (((n + 2 : ℕ) : ℝ≥0∞) * (((2 * N + 2 ^ h + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) +
        (((3 * N + 2 * 2 ^ h + 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 + 1 / 2 ^ 192)))

/-- **The bound of one attempt keeping a family new and a list of `Kl` inputs out of it**: `attemptBoundF`'s terms
and the list's `Kl (n + 3) / 2^320`. -/
noncomputable def attemptBoundG (n h N Kl : Nat) : ℝ≥0∞ :=
  attemptBoundF n h N + (Kl : ℝ≥0∞) * (((n + 2 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320)

/-- **A fresh root's conditions**: at a uniform digest programmed at a new key, the out-of-domain inputs are new, the
family is new with its two blocks' messages free, the root is no `BadRoot`, and no input of a list `L` is in the
family or an out-of-domain input, except with probability
`n (N + M + 1) / 2^320 + (N + 2 M + 2) / 2^320 + |L| (n + 1) / 2^320 + 2^-192`. -/
theorem prEvent_not_readyAll_le {Fam : Digest320 → Common.KState320 → Prop} (hF : RootFamily Fam)
    (B : Common.KBlock320) (shape : Shape) (hn : shape.n ≤ 256) (s : RomSim) {N M Kl : Nat}
    (hs : s.edges.length ≤ N) (c2 : RomCache) (key : Bytes) (L2 : List HFS.Domain) (hL2 : KeysWithin c2 L2)
    (hM2 : L2.length ≤ M) (L : List Common.KState320) (hK : L.length ≤ Kl) :
    Pr{let d ← $ᵗ Common.DigestBytes320}[¬ (Ready s (c2.cacheQuery (.inl key) d)
        ((List.range shape.n).map fun b ↦ oodState shape (digest320Equiv.symm d) b) ∧
      ReadyF s (c2.cacheQuery (.inl key) d) (Fam (digest320Equiv.symm d)) ∧
      HReady s (c2.cacheQuery (.inl key) d) (Fam (digest320Equiv.symm d)) B ∧
      ¬ BadRoot (digest320Equiv.symm d) ∧
        ¬ ∃ p ∈ L, Fam (digest320Equiv.symm d) p ∨
          ∃ b ∈ List.range shape.n, p = oodState shape (digest320Equiv.symm d) b)] ≤
      ((shape.n : ℕ) : ℝ≥0∞) * (((N + M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) +
        ((N + 2 * M + 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 + (Kl : ℝ≥0∞) * (((shape.n + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) +
        1 / 2 ^ 192 := by
  refine (prEvent_mono _ _ _ fun d hd ↦ ?_).trans ((prEvent_or_le _ _ _).trans
    (add_le_add ((prEvent_or_le _ _ _).trans
      (add_le_add ((prEvent_or_le _ _ _).trans
        (add_le_add (prEvent_not_ready_le shape hn s hs c2 key L2 hL2 hM2)
          (prEvent_not_readyG_le hF B s hs c2 key L2 hL2 hM2)))
      ((prEvent_avoid_le hF shape hn L).trans (by gcongr)))) prEvent_badRoot_le))
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  exact hd ⟨not_not.mp h1, (not_not.mp h2).1, (not_not.mp h2).2, h4, h3⟩

/-- **One attempt keeps a family new and a list out of it.** From states of size at most `N`, on an admitted layout,
the first attempt of the commitment makes a commitment whose root's family is not all new or has a two blocks'
message answered, or meets the list of the state after it, with probability at most `attemptBoundG`; the list depends
only on the edges' answers at it. -/
theorem attempt_readyG_le {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c) (hok : ChainsOk s)
    {n logInvRate : Nat} (hv : L.Valid n logInvRate) (pick : Pick n) (m : Vector K (2 ^ (n + 2)))
    {Fam : Digest320 → Common.KState320 → Prop} (hF : RootFamily Fam) (B : Common.KBlock320)
    (Lf : RomSim → List Common.KState320)
    (hLf : ∀ s s' : RomSim, (∀ p ∈ Lf s, Common.forwardLookup s'.edges p = Common.forwardLookup s.edges p) →
      Lf s' = Lf s)
    {Kl : Nat} (hK : ∀ s, (Lf s).length ≤ Kl) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m]) s c}[
        ∃ C, w.1.1 = some C ∧ ¬ (ReadyF w.1.2 w.2 (Fam C.commitment.root) ∧
          HReady w.1.2 w.2 (Fam C.commitment.root) B ∧ ∀ p ∈ Lf w.1.2, ¬ Fam C.commitment.root p)] ≤
      attemptBoundG n (n - 4 + logInvRate) N Kl := by
  obtain ⟨hs, L, hLN, hL⟩ := h
  obtain ⟨⟨-, h2, -, -⟩, h5⟩ := hv.zk
  dsimp only at h2
  unfold Spec.LeanPcs.maxVariables at h2
  unfold Zk.minVariables at h5
  obtain ⟨k, hk⟩ : ∃ k, n - 4 + logInvRate = k + 1 := ⟨n - 5 + logInvRate, by omega⟩
  rw [runS_lazyCommit_one hv hk, hk]
  refine (prEvent_bind_le_prEvent_add _ _
    (fun t : List (Array Digest320) × RomCache ↦ ¬ (Ready s t.2
      ((List.range (n + 2)).map fun b ↦ oodState ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1) b) ∧
        ReadyF s t.2 (Fam (rootAt (k + 1) t.1)) ∧ HReady s t.2 (Fam (rootAt (k + 1) t.1)) B ∧
        ¬ BadRoot (rootAt (k + 1) t.1) ∧ ¬ ∃ p ∈ Lf s, Fam (rootAt (k + 1) t.1) p ∨
          ∃ b ∈ List.range (n + 2), p = oodState ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1) b)) _
    (ε := ((n + 2 : ℕ) : ℝ≥0∞) * coordError) fun t ht ↦ ?_).trans ?_
  · obtain ⟨hready, hrF, hhF, hnb, hav⟩ := not_not.mp ht
    rw [runS_bind]
    refine (prEvent_bind_le_prEvent_add _ _
      (fun w ↦ ¬ (Settled w.1.2 ([] ++ (List.range (n + 2)).map fun b ↦
          state320Equiv (oodInput ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1) b)) ∧
        ReadyF w.1.2 w.2 (Fam (rootAt (k + 1) t.1)) ∧ HReady w.1.2 w.2 (Fam (rootAt (k + 1) t.1)) B ∧
          ∀ p ∈ Lf s, Common.forwardLookup w.1.2.edges p = Common.forwardLookup s.edges p)) _ (ε := 0)
      fun w hw ↦ ?_).trans ?_
    · obtain ⟨hset, hrw, hhw, hlk⟩ := not_not.mp hw
      rw [List.nil_append] at hset
      obtain ⟨ys, hrun, -⟩ := runS_settled (oodInput ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1))
        (List.range (n + 2)) w.1.2 w.2 hset
      rw [runS_bind, hrun, pure_bind]
      refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hzc ↦ ?_).le
      obtain ⟨C, hC, hnr⟩ := hzc
      split_ifs at hz with hok'
      · rw [runS_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp only [Option.some.injEq] at hC
        subst hC
        refine hnr ⟨hrw, hhw, ?_⟩
        rw [hLf s w.1.2 hlk]
        exact fun p hp hFp ↦ hav ⟨p, hp, Or.inl hFp⟩
      · rw [runS_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp at hC
    · rw [add_zero]
      have := prEvent_not_settledG_le (oodInput ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1))
        Common.KState320.zero.2 (Fam (rootAt (k + 1) t.1)) B (hF.cap _)
        (fun b hb ↦ hnb (hF.ood _ _ hb ⟨n + 2, logInvRate⟩ b rfl)) (Lf s)
        (List.range (n + 2)) [] s t.2
        (List.nodup_range.map_on fun b hb b' hb' e ↦ (oodState_inj
          ((List.mem_range.mp hb).trans_le (by omega))
          ((List.mem_range.mp hb').trans_le (by omega)) e).2)
        (fun x hx ↦ by obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; exact oodState_cap _ _ _)
        (fun b hb hm ↦ hav ⟨_, hm, Or.inr ⟨b, hb, rfl⟩⟩) hready
        (fun _ h ↦ absurd h List.not_mem_nil) hrF hok hhF
      rw [List.length_range] at this
      exact this
  · have hroot := plantRun_root_le (N + 2 ^ (k + 1))
      (fun root c' ↦ ¬ (Ready s c' ((List.range (n + 2)).map fun b ↦
        oodState ⟨n + 2, logInvRate⟩ root b) ∧ ReadyF s c' (Fam root) ∧ HReady s c' (Fam root) B ∧
          ¬ BadRoot root ∧ ¬ ∃ p ∈ Lf s, Fam root p ∨
            ∃ b ∈ List.range (n + 2), p = oodState ⟨n + 2, logInvRate⟩ root b))
      (((n + 2 : ℕ) : ℝ≥0∞) * (((N + (N + 2 ^ (k + 1)) + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) +
        ((N + 2 * (N + 2 ^ (k + 1)) + 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 +
        (Kl : ℝ≥0∞) * (((n + 2 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) + 1 / 2 ^ 192)
      (fun c2 key L2 hL2 hM2 _ ↦ prEvent_not_readyAll_le hF B ⟨n + 2, logInvRate⟩ (by
        show n + 2 ≤ 256
        omega) s hs c2 key L2 hL2 hM2 (Lf s) (hK s))
      k c L hL (by omega)
    refine (add_le_add hroot le_rfl).trans (le_of_eq ?_)
    rw [attemptBoundG, attemptBoundF, show N + (N + 2 ^ (k + 1)) + 1 = 2 * N + 2 ^ (k + 1) + 1 by omega,
      show N + 2 * (N + 2 ^ (k + 1)) + 2 = 3 * N + 2 * 2 ^ (k + 1) + 2 by omega]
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
theorem commit_readyG_le {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c) (hok : SimOk s c)
    {n logInvRate : Nat} (hv : L.Valid n logInvRate) (pick : Pick n) (m₁ m₂ : Vector K (2 ^ (n + 2)))
    {Fam : Digest320 → Common.KState320 → Prop} (hF : RootFamily Fam) (B : Common.KBlock320)
    (Lf : RomSim → List Common.KState320)
    (hLf : ∀ s s' : RomSim, (∀ p ∈ Lf s, Common.forwardLookup s'.edges p = Common.forwardLookup s.edges p) →
      Lf s' = Lf s)
    {Kl : Nat} (hK : ∀ s, (Lf s).length ≤ Kl) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m₁, m₂]) s c}[
        w.1.1 = none ∨ ∃ C, w.1.1 = some C ∧ ¬ (ReadyF w.1.2 w.2 (Fam C.commitment.root) ∧
          HReady w.1.2 w.2 (Fam C.commitment.root) B ∧ ∀ p ∈ Lf w.1.2, ¬ Fam C.commitment.root p)] ≤
      commitBoundG n (n - 4 + logInvRate) N Kl := by
  classical
  rw [lazyCommit_cons lazyOps pick hv m₁ [m₂], runS_bind]
  refine (pr_bind_le_two _ _ _
    (fun w ↦ ∃ C, w.1.1 = some C ∧ ¬ (ReadyF w.1.2 w.2 (Fam C.commitment.root) ∧
      HReady w.1.2 w.2 (Fam C.commitment.root) B ∧ ∀ p ∈ Lf w.1.2, ¬ Fam C.commitment.root p))
    (fun w ↦ w.1.1 = none) _ fun w hw ↦ ?_).trans
      (add_le_add (attempt_readyG_le h hok.toChainsOk hv pick m₁ hF B Lf hLf hK)
        (by gcongr; exact attempt_refused_le_exact h hv pick m₁))
  split_ifs with hA hB hB
  · exact (prEvent_le_one _).trans le_self_add
  · exact (prEvent_le_one _).trans (by rw [add_zero])
  · have hsz := sized_of_mem_support_runS _ (lazyCommit_callCost hv pick m₁) h w hw
    have hok' := simOk_of_mem_support_runS _ hok w hw
    rw [zero_add, hB]
    refine (prEvent_or_le _ _ _).trans ?_
    rw [add_comm (attemptBoundG _ _ _ _)]
    exact add_le_add (attempt_refused_le_exact hsz hv pick m₂)
      (attempt_readyG_le hsz hok'.toChainsOk hv pick m₂ hF B Lf hLf hK)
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

/-- **The bound of two commitment attempts keeping the challenge's inputs new.** -/
noncomputable def commitBoundF (n h N : Nat) : ℝ≥0∞ :=
  attemptBoundF n h N + attemptBound n h N * (attemptBoundF n h (N + 2 ^ 32) + attemptBound n h (N + 2 ^ 32))

/-- **Two attempts give a commitment whose challenge's inputs are new with their messages free**, from states of
size at most `N`, except with probability `commitBoundF`. -/
theorem commit_readyF_le {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c) (hok : SimOk s c)
    {n logInvRate : Nat} (hv : L.Valid n logInvRate) (pick : Pick n)
    (m₁ m₂ : Vector K (2 ^ (n + 2))) {st : Bytes} (hst : st.length = 40) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m₁, m₂]) s c}[
        w.1.1 = none ∨ ∃ C, w.1.1 = some C ∧ ¬ (ReadyF w.1.2 w.2 (chalFamily st C.commitment.root) ∧
          HReady w.1.2 w.2 (chalFamily st C.commitment.root) chalTail)] ≤
      commitBoundF n (n - 4 + logInvRate) N := by
  refine (prEvent_mono _ _ _ fun w hw ↦ ?_).trans ((commit_readyG_le h hok hv pick m₁ m₂
    (chalFamily_rootFamily hst) chalTail (fun _ ↦ []) (fun _ _ _ ↦ rfl) (Kl := 0) fun _ ↦ le_rfl).trans
      (le_of_eq ?_))
  · rcases hw with hn | ⟨C, hC, hr⟩
    · exact Or.inl hn
    · exact Or.inr ⟨C, hC, fun hh ↦ hr ⟨hh.1, hh.2.1⟩⟩
  · simp [commitBoundG, commitBoundF, attemptBoundG]

/-! ## The challenge -/

/-- **The challenge after a root is SHAKE256 of its data**, read as the chain's challenge and state. -/
theorem sampleWith_chal {M : Type → Type} [Monad M] [LawfulMonad M] (π : KeccakState → M KeccakState)
    (st : Bytes) (root : Digest320) (v : E) :
    ((⟨st, []⟩ : Spec.Membership.Chain).absorbAll [(Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes root)).1,
        (Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes root)).2, v]).sampleWith π =
      (fun y ↦ (shakeCoord y, (⟨Spec.LeanPcs.digestBytes (stateDigest320 y), []⟩ : Spec.Membership.Chain))) <$>
        shakeStateWith π (chalData st root v) := by
  have hin : ((⟨st, []⟩ : Spec.Membership.Chain).absorbAll
      [(Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes root)).1,
        (Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes root)).2, v]) =
      ⟨st, [(Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes root)).1,
        (Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes root)).2, v]⟩ := by
    simp [Spec.Membership.Chain.absorbAll, Spec.Membership.Chain.absorb]
  rw [hin, Spec.Membership.Chain.sampleWith]
  simp only
  rw [show st ++ [(Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes root)).1,
      (Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes root)).2, v].flatMap
        (fun x ↦ List.replicate 8 0 ++ Spec.elementBytes x) = chalData st root v from rfl,
    chainHashWith_eq]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, shakeCoord]

/-- **A challenge after a root whose inputs are new with their messages free** falls in a set as a uniform state's
does, but for `(|edges| + 1) / 2^512`. -/
theorem prEvent_chal_le {st : Bytes} (hst : st.length = 40) {s : RomSim} {c : RomCache} (hok : SimOk s c)
    (root : Digest320) (v : E) (hr : ReadyF s c (chalFamily st root)) (hh : HReady s c (chalFamily st root) chalTail)
    (B : E → Prop) :
    Pr{let w ← runS (((⟨st, []⟩ : Spec.Membership.Chain).absorbAll
        [(Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes root)).1,
          (Spec.Membership.rootHalves (Spec.LeanPcs.digestBytes root)).2, v]).sampleWith lazyOps.perm) s c}[B w.1.1.1] ≤
      ((s.edges.length + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 +
        Pr{let y ← $ᵗ Common.KState320}[B (shakeCoord (state320Equiv.symm y))] := by
  rw [sampleWith_chal, runS_map, prEvent_map]
  have hm : HFreeAt s c (firstInput (chalData st root v))
      (block320 (shakePadBlock ((chalData st root v).drop rate))) := by
    rw [List.drop_eq_nil_of_le (as := chalData st root v) (i := rate) (le_of_eq (chalData_length hst root v))]
    exact hh _ ⟨v, rfl⟩
  exact shakeTwoCalls_le hok _ (by rw [chalData_length hst]; rfl) (hr _ ⟨v, rfl⟩) hm B

end LeanPcs.Zk.Masked

end
