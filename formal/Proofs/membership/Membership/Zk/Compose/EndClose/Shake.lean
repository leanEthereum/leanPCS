-- New here: the membership chain's hash over the indifferentiability simulator.
module

public import Membership.Zk.Compose.EndClose.SimOk
public import Base.Keccak.Sponge

/-!
# The chain's hash over the simulator

The membership chain hashes with the chain's sponge (`Spec.Chain`: SHAKE256's sponge with the domain byte `0x02`): its
new state is the first `40` bytes of the sponge's last state, its digest (`digest320Of`), and its challenge the
element of their last `24` (`shakeCoord`; the wide step's first challenge too). Over the indifferentiability
simulator:

* `prEvent_shakeCoord_eq`: a uniform answer's challenge takes a value with probability at most `2^-192`;
  `prEvent_digest320Of_eq`: its digest, `2^-320`;
* `sampleWith_chain`, `sampleTwoWith_chain`: a draw is the chain's sponge, read; `runS_spongeAbsorbWith_zero`,
  `runS_spongeAbsorbWith_succ`: the sponge's calls; `oneInput`, `firstInput`: the input of a message of one block,
  the first input of a longer one;
* **`chainOneCall_le`**: the chain's hash of one block from a new input: its challenge falls in a set as a uniform
  answer's does;
* `HFreeAt`: `H` holds no answer at the message an input's path pads with one block more; a call at another input
  keeps it while the input is new (`hFreeAt_step`);
* **`chainTwoCalls_le`**: the chain's hash of two blocks from a new first input with `HFreeAt`: its challenge falls
  in a set as a uniform answer's does, but for `(|edges| + 1) / 2^512`.
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

open Spec.LeanPcs Spec.Keccak LeanPcs.Protocol.Rpm Spec.Field Spec.LeanIsa LeanPcs.Protocol LeanPcs.Field
open OracleComp OracleSpec
open Base.Keccak (absorbInput)
open scoped ENNReal

/-! ## The digest and the challenge -/

/-- **The chain's challenge of a state** (`Chain.sampleWith`): the element of its digest's last `24` bytes. -/
def shakeCoord (state : KeccakState) : E :=
  Spec.elementOfBytes ((Spec.LeanPcs.digestBytes (digest320Of state)).drop 16)

/-- **The digest of an answer is its first `40` bytes.** -/
theorem digestBytes_digest320Of (y : Common.KState320) :
    Spec.LeanPcs.digestBytes (digest320Of (state320Equiv.symm y)) = y.1.1.toList := by
  set v := state320Equiv.symm y with hv
  have hy : ∀ j (hj : j < 40), y.1.1[j] = (wordBytes (v[j / 8]'(by omega))).getD (j % 8) 0 := by
    intro j hj
    have := state320_fst_fst v j hj
    rwa [hv, state320Equiv.apply_symm_apply] at this
  have hlist : ∀ i (hi : i < 5), [F1600.lane v 0, F1600.lane v 1, F1600.lane v 2,
      F1600.lane v 3, F1600.lane v 4][i]'(by simpa using hi) = v[i] := by
    intro i hi
    interval_cases i <;> simp [lane_eq_getElem]
  have e0 : Spec.LeanPcs.digestBytes (digest320Of v) =
      lanesBytes [F1600.lane v 0, F1600.lane v 1, F1600.lane v 2, F1600.lane v 3, F1600.lane v 4] := rfl
  have hl : (Spec.LeanPcs.digestBytes (digest320Of v)).length = 40 := Calls.digestBytes_length _
  refine List.ext_getElem (by rw [hl]; simp) fun j h1 h2 ↦ ?_
  rw [← List.getD_eq_getElem _ 0 h1, e0, getD_lanesBytes _ _ (by simp at h2 ⊢; omega),
    hlist _ (by simp at h2; omega)]
  simp only [Vector.getElem_toList]
  rw [hy j (by simp at h2; omega)]

/-- The last `24` bytes of a digest. -/
def tailBytes (d : Common.DigestBytes320) : Vector UInt8 24 := Vector.ofFn fun i : Fin 24 ↦ d[16 + i.val]

/-- The digest as its last `24` bytes and its first `16`. -/
def tailEquiv : Common.DigestBytes320 ≃ Vector UInt8 24 × Vector UInt8 16 where
  toFun d := (tailBytes d, Vector.ofFn fun i : Fin 16 ↦ d[i.val])
  invFun z := Vector.ofFn fun i : Fin 40 ↦ if h : i.val < 16 then z.2[i.val] else z.1[i.val - 16]
  left_inv d := by
    refine Vector.ext fun i hi ↦ ?_
    simp only [tailBytes, Vector.getElem_ofFn]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  right_inv z := by
    refine Prod.ext (Vector.ext fun i hi ↦ ?_) (Vector.ext fun i hi ↦ ?_)
    · simp only [tailBytes, Vector.getElem_ofFn]
      split_ifs <;> first | omega | (congr 1; omega)
    · simp only [Vector.getElem_ofFn, hi, ↓reduceDIte]

/-- **The last `24` bytes of a uniform digest take a value with probability `2^-192`.** -/
theorem prEvent_tailBytes_digest_eq (t : Vector UInt8 24) :
    Pr{let d ← $ᵗ Common.DigestBytes320}[tailBytes d = t] = 1 / 2 ^ 192 := by
  have h3 : Pr{let d ← $ᵗ Common.DigestBytes320}[tailBytes d = t] =
      Pr{let z ← $ᵗ (Vector UInt8 24 × Vector UInt8 16)}[z.1 = t] :=
    SampleableType.prEvent_uniformSample_equiv tailEquiv fun z ↦ z.1 = t
  have h4 : Pr{let z ← $ᵗ (Vector UInt8 24 × Vector UInt8 16)}[z.1 = t] =
      Pr{let a ← $ᵗ (Vector UInt8 24)}[a = t] :=
    SampleableType.prEvent_uniformSample_fst (α := Vector UInt8 24) (β := Vector UInt8 16) fun a ↦ a = t
  rw [h3, h4, SampleableType.prEvent_uniformSample_eq_singleton, Common.card_vector_uInt8,
    show (256 : ℕ) ^ 24 = 2 ^ 192 by norm_num, one_div, Nat.cast_pow, Nat.cast_ofNat]

/-- **The last `24` bytes of a uniform state's digest take a value with probability `2^-192`.** -/
theorem prEvent_tailBytes_eq (t : Vector UInt8 24) :
    Pr{let y ← $ᵗ Common.KState320}[tailBytes y.1.1 = t] = 1 / 2 ^ 192 := by
  have h1 : Pr{let y ← $ᵗ Common.KState320}[tailBytes y.1.1 = t] =
      Pr{let z ← $ᵗ (Common.DigestBytes320 × Common.KRest320)}[tailBytes z.1 = t] :=
    SampleableType.prEvent_uniformSample_fst (α := Common.DigestBytes320 × Common.KRest320)
      (β := Common.KCap) fun z ↦ tailBytes z.1 = t
  have h2 : Pr{let z ← $ᵗ (Common.DigestBytes320 × Common.KRest320)}[tailBytes z.1 = t] =
      Pr{let d ← $ᵗ Common.DigestBytes320}[tailBytes d = t] :=
    SampleableType.prEvent_uniformSample_fst (α := Common.DigestBytes320) (β := Common.KRest320)
      fun d ↦ tailBytes d = t
  rw [h1, h2]
  exact prEvent_tailBytes_digest_eq t

/-- A uniform answer's challenge is the element of its digest's last `24` bytes. -/
theorem shakeCoord_eq (y : Common.KState320) :
    shakeCoord (state320Equiv.symm y) = Spec.elementOfBytes (tailBytes y.1.1).toList := by
  unfold shakeCoord
  rw [digestBytes_digest320Of]
  refine congrArg Spec.elementOfBytes (List.ext_getElem (by simp) fun j h1 h2 ↦ ?_)
  simp [tailBytes]

/-- **A uniform answer's challenge takes a value with probability at most `2^-192`.** -/
theorem prEvent_shakeCoord_eq (z : E) :
    Pr{let y ← $ᵗ Common.KState320}[shakeCoord (state320Equiv.symm y) = z] ≤ 1 / 2 ^ 192 := by
  by_cases hz : ∃ y₀ : Common.KState320, shakeCoord (state320Equiv.symm y₀) = z
  · obtain ⟨y₀, rfl⟩ := hz
    refine (prEvent_mono _ _ _ fun y hy ↦ ?_).trans (prEvent_tailBytes_eq (tailBytes y₀.1.1)).le
    rw [shakeCoord_eq, shakeCoord_eq] at hy
    exact Vector.toList_inj.mp (elementOfBytes_inj24 Vector.length_toList Vector.length_toList hy)
  · exact (prEvent_eq_zero_of_forall_not _ _ fun y hy ↦ hz ⟨y, hy⟩).le.trans zero_le

/-- **A uniform answer's digest takes a value with probability at most `2^-320`.** -/
theorem prEvent_digest320Of_eq (st : Spec.Bytes) :
    Pr{let y ← $ᵗ Common.KState320}[Spec.LeanPcs.digestBytes (digest320Of (state320Equiv.symm y)) = st] ≤
      1 / 2 ^ 320 := by
  by_cases h : ∃ t : Common.DigestBytes320, t.toList = st
  · obtain ⟨t, rfl⟩ := h
    have h1 : Pr{let y ← $ᵗ Common.KState320}[y.1.1 = t] =
        Pr{let z ← $ᵗ (Common.DigestBytes320 × Common.KRest320)}[z.1 = t] :=
      SampleableType.prEvent_uniformSample_fst (α := Common.DigestBytes320 × Common.KRest320)
        (β := Common.KCap) fun z ↦ z.1 = t
    have h2 : Pr{let z ← $ᵗ (Common.DigestBytes320 × Common.KRest320)}[z.1 = t] =
        Pr{let d ← $ᵗ Common.DigestBytes320}[d = t] :=
      SampleableType.prEvent_uniformSample_fst (α := Common.DigestBytes320) (β := Common.KRest320)
        fun d ↦ d = t
    refine (prEvent_mono _ _ _ fun y hy ↦ ?_).trans (by rw [h1, h2]; exact prEvent_uniform_sDigest_eq t)
    rw [digestBytes_digest320Of] at hy
    exact Vector.toList_inj.mp hy
  · refine (prEvent_eq_zero_of_forall_mem_support _ _ fun y _ hy ↦ h ⟨y.1.1, ?_⟩).le.trans zero_le
    rw [← digestBytes_digest320Of]
    exact hy

/-- **A uniform answer's challenge lies in a set** with probability at most its size times `2^-192`. -/
theorem prEvent_shakeCoord_mem_le (S : Finset E) :
    Pr{let y ← $ᵗ Common.KState320}[shakeCoord (state320Equiv.symm y) ∈ S] ≤ (S.card : ℝ≥0∞) * (1 / 2 ^ 192) := by
  classical
  refine (prEvent_mono _ _ _ fun y hy ↦ (⟨shakeCoord (state320Equiv.symm y), Finset.mem_toList.mpr hy, rfl⟩ :
      ∃ g ∈ S.toList, shakeCoord (state320Equiv.symm y) = g)).trans ?_
  refine (Common.Interactive.prEvent_exists_mem_list_le _ _ (fun g y ↦ shakeCoord (state320Equiv.symm y) = g)
    fun g _ ↦ prEvent_shakeCoord_eq g).trans ?_
  rw [Finset.length_toList]

/-- **A uniform answer's challenge lies in `K`** with probability at most `2^-128`. -/
theorem prEvent_shakeCoord_inK :
    Pr{let y ← $ᵗ Common.KState320}[inK (shakeCoord (state320Equiv.symm y)) = true] ≤ 1 / 2 ^ 128 := by
  obtain ⟨S, hS, hc⟩ : ∃ S : Finset E, (∀ e, inK e = true → e ∈ S) ∧ S.card ≤ 2 ^ 64 :=
    ⟨_, fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, card_filter_inK_le⟩
  refine (prEvent_mono _ _ _ fun y hy ↦ hS _ hy).trans ((prEvent_shakeCoord_mem_le S).trans ?_)
  have hc' : (S.card : ℝ≥0∞) ≤ 2 ^ 64 := by exact_mod_cast hc
  refine (show (S.card : ℝ≥0∞) * (1 / 2 ^ 192) ≤ 2 ^ 64 * (1 / 2 ^ 192) by gcongr).trans (le_of_eq ?_)
  rw [show (2 : ℝ≥0∞) ^ 192 = 2 ^ 64 * 2 ^ 128 by rw [← pow_add], one_div, one_div,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- **The paths after a new input's uniform answer**, but on a null event. -/
theorem prEvent_or_not_chainsOk {q : Common.PermutationQuery Common.KState320} {s : RomSim} {c : RomCache}
    {next : Common.KState320 → RomSim × RomCache} (hok : ChainsOk s)
    (hdist : simStep q s c =ᵈ (fun y ↦ ((y, (next y).1), (next y).2)) <$> ($ᵗ Common.KState320))
    (P : Common.KState320 → Prop) :
    Pr{let y ← $ᵗ Common.KState320}[P y ∨ ¬ ChainsOk (next y).1] ≤ Pr{let y ← $ᵗ Common.KState320}[P y] := by
  have h0 : Pr{let y ← $ᵗ Common.KState320}[¬ ChainsOk (next y).1] = 0 := by
    have := hdist.prEvent_eq fun w ↦ ¬ ChainsOk w.1.2
    rw [prEvent_map] at this
    rw [← this]
    exact prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hn ↦ hn (hok.simStep _ hw)
  exact (prEvent_or_le _ _ _).trans (by rw [h0, add_zero])

/-! ## The sponge's calls -/

/-- **Absorbing keeps the capacity.** -/
theorem absorbInput_cap (state : KeccakState) (block : Spec.Bytes) :
    (state320Equiv (absorbInput state block)).2 = (state320Equiv state).2 := by
  rw [absorbInput, state320_absorbInput]
  rfl

/-- **The first input of a message of at least a block**: its first block absorbed from the zero state. -/
def firstInput (data : Spec.Bytes) : Common.KState320 :=
  state320Equiv (absorbInput (Vector.replicate 25 0) (data.take rate))

theorem firstInput_eq (data : Spec.Bytes) :
    firstInput data = Common.absorb Common.KState320.zero (block320 (data.take rate)) := by
  rw [firstInput, absorbInput, state320_absorbInput, state320_zero]

theorem firstInput_cap (data : Spec.Bytes) : (firstInput data).2 = Common.KState320.zero.2 := by
  rw [firstInput_eq]
  rfl

/-- **The first input determines the first block.** -/
theorem firstInput_inj {a b : Spec.Bytes} (ha : rate ≤ a.length) (hb : rate ≤ b.length)
    (h : firstInput a = firstInput b) : a.take rate = b.take rate := by
  rw [firstInput_eq, firstInput_eq] at h
  exact block320_inj (by rw [List.length_take]; exact Nat.min_eq_left ha)
    (by rw [List.length_take]; exact Nat.min_eq_left hb) (Common.absorb_injective _ h)

/-- **The chain's last block** of the remaining `0` to `135` bytes (`Spec.Chain.spongePadBlock` at the chain's domain
byte). -/
abbrev chainPad (data : Spec.Bytes) : Spec.Bytes := Spec.Chain.spongePadBlock Spec.Chain.chainDomain data

/-- A last absorption is one simulator step on the padded block. -/
theorem runS_spongeAbsorbWith_zero (st : KeccakState) (data : Spec.Bytes) (s : RomSim) (c : RomCache) :
    runS (Spec.Chain.spongeAbsorbWith lazyOps.perm Spec.Chain.chainDomain 0 st data) s c =
      (fun w ↦ ((state320Equiv.symm w.1.1, w.1.2), w.2)) <$>
        simStep (.forward (state320Equiv (absorbInput st (chainPad data)))) s c := by
  rw [Spec.Chain.spongeAbsorbWith, absorbBlockWith, runS_perm]
  rfl

/-- Absorbing is a simulator step on the first block, then absorbing the rest. -/
theorem runS_spongeAbsorbWith_succ (n : Nat) (st : KeccakState) (data : Spec.Bytes) (s : RomSim) (c : RomCache) :
    runS (Spec.Chain.spongeAbsorbWith lazyOps.perm Spec.Chain.chainDomain (n + 1) st data) s c =
      simStep (.forward (state320Equiv (absorbInput st (data.take rate)))) s c >>= fun w ↦
        runS (Spec.Chain.spongeAbsorbWith lazyOps.perm Spec.Chain.chainDomain n (state320Equiv.symm w.1.1)
          (data.drop rate)) w.1.2 w.2 := by
  rw [Spec.Chain.spongeAbsorbWith, runS_bind, absorbBlockWith, runS_perm, bind_map_left]
  rfl

/-- **The chain's state of a message is its sponge's last state, read as its digest.** -/
theorem chainStateWith_eq {M : Type → Type} [Monad M] [LawfulMonad M] (π : KeccakState → M KeccakState)
    (data : Spec.Bytes) :
    Spec.Chain.chainStateWith π data =
      (fun y ↦ Spec.LeanPcs.digestBytes (digest320Of y)) <$>
        Spec.Chain.spongeStateWith π Spec.Chain.chainDomain data := by
  rw [Spec.Chain.chainStateWith, Spec.Chain.chainRateWith, Functor.map_map]
  rfl

/-- **A challenge of the chain is its sponge on its state and pending bytes**, read as the challenge and the new
state. -/
theorem sampleWith_chain {M : Type → Type} [Monad M] [LawfulMonad M] (π : KeccakState → M KeccakState)
    (ch : Spec.Membership.Chain) :
    ch.sampleWith π = (fun y ↦ (shakeCoord y, (⟨Spec.LeanPcs.digestBytes (digest320Of y), []⟩ :
      Spec.Membership.Chain))) <$> Spec.Chain.spongeStateWith π Spec.Chain.chainDomain (ch.state ++ ch.pending) := by
  rw [Spec.Membership.Chain.sampleWith, chainStateWith_eq]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, shakeCoord]

/-- **Two challenges of one step are the chain's sponge on its state and pending bytes**: the first the state's
challenge, the second the rate's bytes `40 … 63`. -/
theorem sampleTwoWith_chain {M : Type → Type} [Monad M] [LawfulMonad M] (π : KeccakState → M KeccakState)
    (ch : Spec.Membership.Chain) :
    ch.sampleTwoWith π = (fun y ↦ ((shakeCoord y, Spec.elementOfBytes (((Spec.rateBytes y).drop 40).take 24)),
      (⟨Spec.LeanPcs.digestBytes (digest320Of y), []⟩ : Spec.Membership.Chain))) <$>
        Spec.Chain.spongeStateWith π Spec.Chain.chainDomain (ch.state ++ ch.pending) := by
  rw [Spec.Membership.Chain.sampleTwoWith, Spec.Chain.chainRateWith]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rfl

/-! ## One block -/

/-- **The input of a message of one block**: its padded block absorbed from the zero state. -/
def oneInput (data : Spec.Bytes) : Common.KState320 :=
  state320Equiv (absorbInput (Vector.replicate 25 0) (chainPad data))

theorem oneInput_eq (data : Spec.Bytes) :
    oneInput data = Common.absorb Common.KState320.zero (block320 (chainPad data)) := by
  rw [oneInput, absorbInput, state320_absorbInput, state320_zero]

theorem oneInput_cap (data : Spec.Bytes) : (oneInput data).2 = Common.KState320.zero.2 := by
  rw [oneInput_eq]
  rfl

/-- **The chain's sponge of one block is one simulator step.** -/
theorem runS_spongeStateWith_one (data : Spec.Bytes) (hlen : data.length / rate = 0) (σ : RomSim) (c : RomCache) :
    runS (Spec.Chain.spongeStateWith lazyOps.perm Spec.Chain.chainDomain data) σ c =
      (fun w ↦ ((state320Equiv.symm w.1.1, w.1.2), w.2)) <$> simStep (.forward (oneInput data)) σ c := by
  rw [Spec.Chain.spongeStateWith, hlen, runS_spongeAbsorbWith_zero]
  rfl

/-- **The chain's hash of one block from a new input**: its challenge falls in a set as a uniform answer's does. -/
theorem chainOneCall_le {σ : RomSim} {c : RomCache} (data : Spec.Bytes) (hlen : data.length / rate = 0)
    (hf : FreshAt σ c (oneInput data)) (Bad : E → Prop) :
    Pr{let w ← runS (Spec.Chain.spongeStateWith lazyOps.perm Spec.Chain.chainDomain data) σ c}[
        Bad (shakeCoord w.1.1)] ≤
      Pr{let y ← $ᵗ Common.KState320}[Bad (shakeCoord (state320Equiv.symm y))] := by
  obtain ⟨next, hdist, -⟩ := simStep_fresh hf
  rw [runS_spongeStateWith_one data hlen, prEvent_map, hdist.prEvent_eq, prEvent_map]

/-! ## A message free in `H` -/

/-- **`H` holds no answer at the message an input's path pads with the block `B` after it.** -/
def HFreeAt (s : RomSim) (c : RomCache) (x : Common.KState320) (B : Common.KBlock320) : Prop :=
  ∀ r β m, Common.chainOf s.chains x = some (r, β) →
    Common.padding320.unpad (β ++ [Common.blockTo r x, B]) = some m → c (.inl m) = none

/-- **A call at another input keeps a new input's message free**, when its answer is rooted, if at all, at another
capacity than the input's: the simulator asks `H` at such a message only for an input whose path ends with the
input's block, which would be an edge from the input. -/
theorem hFreeAt_step {s : RomSim} {c : RomCache} (hok : ChainsOk s) {x x' : Common.KState320}
    {B : Common.KBlock320} (hx : Common.forwardLookup s.edges x = none) (hfree : HFreeAt s c x B)
    {s' : RomSim} {c' : RomCache} {y : Common.KState320}
    (hc : s'.chains = s.chains ∨ ∃ path, s'.chains = (y, path) :: s.chains)
    (hk : ∀ t, t ≠ simKey s x' → c' t = c t) (hy : y.2 ≠ x.2) : HFreeAt s' c' x B := by
  intro r β m hch hm
  have hch' : Common.chainOf s.chains x = some (r, β) := by
    rcases hc with hc | ⟨path, hc⟩
    · rwa [hc] at hch
    · rwa [hc, chainOf_cons_of_ne hy] at hch
  rw [hk _ fun e ↦ ?_]
  · exact hfree r β m hch' hm
  rcases simKey_cases s x' with h1 | ⟨r', β', m', hc', hm', h1⟩ <;> rw [h1] at e
  · cases e
  · obtain rfl : m = m' := Sum.inl.inj e
    have e1 := ((Common.Padding.unpad_eq_some_iff _ _ _).mp hm).symm.trans
      ((Common.Padding.unpad_eq_some_iff _ _ _).mp hm')
    rw [show β ++ [Common.blockTo r x, B] = (β ++ [Common.blockTo r x]) ++ [B] by simp] at e1
    obtain ⟨hβ, -⟩ := List.append_inj' e1 rfl
    obtain ⟨hmem', -⟩ := chainOf_mem hc'
    obtain ⟨hmem, hrx⟩ := chainOf_mem hch'
    obtain ⟨q, hq, B', e2, hl⟩ := hok.edge _ hmem' (by rw [← hβ]; simp)
    rw [← hβ] at e2
    obtain ⟨e3, e4⟩ := List.append_inj' e2 rfl
    have hB : Common.blockTo r x = B' := by simpa using e4
    have hr : q.1 = r := hok.paths q hq (r, β) hmem e3.symm
    rw [← hB, hr, Common.absorb_blockTo hrx] at hl
    exact hl hx

/-! ## Two calls -/

/-- **A new rooted input is answered by a uniform state**, rooted at its path and the block. -/
theorem simStep_fresh_rooted {s : RomSim} {c : RomCache} {x r : Common.KState320} {β : List Common.KBlock320}
    (h : FreshAt s c x) (hch : Common.chainOf s.chains x = some (r, β)) :
    ∃ next : Common.KState320 → RomCache,
      simStep (.forward x) s c =ᵈ
        (fun y ↦ ((y, (⟨(x, y) :: s.edges, (y, β ++ [Common.blockTo r x]) :: s.chains⟩ : RomSim)), next y)) <$>
          ($ᵗ Common.KState320) ∧
      ∀ y, ∀ t, t ≠ simKey s x → next y t = c t := by
  obtain ⟨hx, hc⟩ := h
  rcases hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) with _ | m
  · have hk : simKey s x = .inr x := by simp only [simKey, hch, hm]
    rw [hk] at hc
    refine ⟨fun y ↦ c.cacheQuery (.inr x) y, ?_, fun y t ht ↦
      QueryCache.cacheQuery_of_ne (t := .inr x) c y (by rw [← hk]; exact ht)⟩
    rw [simStep_of_unpad_none c hx hch hm, Common.roStep_of_none hc]
    simp only [bind_pure_comp, Functor.map_map]
    exact EvalDistEq.rfl
  · have hk : simKey s x = .inl m := by simp only [simKey, hch, hm]
    rw [hk] at hc
    refine ⟨fun y ↦ c.cacheQuery (.inl m) y.1.1, ?_, fun y t ht ↦
      QueryCache.cacheQuery_of_ne (t := .inl m) c y.1.1 (by rw [← hk]; exact ht)⟩
    rw [simStep_of_unpad_some c hx hch hm, Common.roStep_of_none hc]
    have hbij : Function.Bijective (Function.uncurry
        fun (d : Common.DigestBytes320) (ec : Common.KRest320 × Common.KCap) ↦
          (((d, ec.1), ec.2) : Common.KState320)) :=
      ⟨fun ⟨d, e, k⟩ ⟨d', e', k'⟩ h ↦ by
        simp only [Function.uncurry_apply_pair, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        rfl, fun ⟨⟨d, e⟩, k⟩ ↦ ⟨(d, e, k), rfl⟩⟩
    have hb := (SampleableType.evalDistEq_uniformSample_pair_of_bijective hbij).map
      fun y : Common.KState320 ↦ ((y, (⟨(x, y) :: s.edges,
        (y, β ++ [Common.blockTo r x]) :: s.chains⟩ : RomSim)), c.cacheQuery (.inl m) y.1.1)
    simp only [map_bind, map_pure] at hb
    simp only [bind_assoc, pure_bind]
    exact hb

/-- An input of the zero capacity is rooted (the zero state is). -/
theorem chainOf_zero {s : RomSim} {c : RomCache} (hok : SimOk s c) {x : Common.KState320}
    (hx : x.2 = Common.KState320.zero.2) : ∃ r β, Common.chainOf s.chains x = some (r, β) := by
  have h : Common.chainOf s.chains x ≠ none := by
    intro h
    unfold Common.chainOf at h
    have := List.find?_eq_none.mp h _ hok.root
    simp only [decide_eq_true_eq] at this
    exact this hx.symm
  obtain ⟨⟨r, β⟩, hrb⟩ := Option.ne_none_iff_exists'.mp h
  exact ⟨r, β, hrb⟩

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

/-- **The second input after a new rooted first input is new**, when the first answer's capacity is in `RandCap`
and `H` holds no answer at the two blocks' message. -/
theorem fresh_second {σ : RomSim} {c : RomCache} (hok : SimOk σ c) {x1 r : Common.KState320}
    {β : List Common.KBlock320} (hx1cap : x1.2 = Common.KState320.zero.2)
    (hch : Common.chainOf σ.chains x1 = some (r, β)) {next : Common.KState320 → RomCache}
    (hnext : ∀ y, ∀ t, t ≠ simKey σ x1 → next y t = c t) {B : Common.KBlock320} (hm : HFreeAt σ c x1 B)
    {y : Common.KState320} (hy' : RandCap Common.KState320.zero.2 σ.edges y.2) :
    FreshAt ⟨(x1, y) :: σ.edges, (y, β ++ [Common.blockTo r x1]) :: σ.chains⟩ (next y) (Common.absorb y B) := by
  set x2 := Common.absorb y B
  have hx2cap : x2.2 = y.2 := rfl
  have hne : x1 ≠ x2 := fun e ↦ hy'.1 (by rw [← hx2cap, ← e, hx1cap])
  have hlook : Common.forwardLookup σ.edges x2 = none :=
    Common.fwdLookup_eq_none_iff.mpr fun hm' ↦ by
      obtain ⟨e, he, hex⟩ := List.mem_map.mp hm'
      exact hy'.2 e he (by rw [hex]; rfl)
  refine ⟨by rw [forwardLookup_cons_of_ne hne]; exact hlook, ?_⟩
  have hch2 : Common.chainOf ((y, β ++ [Common.blockTo r x1]) :: σ.chains) x2 =
      some (y, β ++ [Common.blockTo r x1]) := by
    simp [Common.chainOf, hx2cap]
  have hb : Common.blockTo y x2 = B := Common.blockTo_absorb y B
  rcases hm2 : Common.padding320.unpad ((β ++ [Common.blockTo r x1]) ++ [B]) with _ | m
  · have hk2 : simKey ⟨(x1, y) :: σ.edges, (y, β ++ [Common.blockTo r x1]) :: σ.chains⟩ x2 = .inr x2 := by
      simp only [simKey, hch2, hb, hm2]
    rw [hk2]
    rw [hnext y _ fun e ↦ ?_]
    · by_contra hc
      exact (hok.inr x2 hc) hlook
    · rcases simKey_cases σ x1 with h1 | ⟨r', β', m', -, -, h1⟩ <;> rw [h1] at e
      · exact hne (Sum.inr.inj e).symm
      · cases e
  · have hk2 : simKey ⟨(x1, y) :: σ.edges, (y, β ++ [Common.blockTo r x1]) :: σ.chains⟩ x2 = .inl m := by
      simp only [simKey, hch2, hb, hm2]
    rw [hk2]
    rw [hnext y _ fun e ↦ ?_]
    · exact hm r β m hch (by rw [← hm2, List.append_assoc]; rfl)
    · rcases hm1 : Common.padding320.unpad (β ++ [Common.blockTo r x1]) with _ | m1
      · have hk1 : simKey σ x1 = .inr x1 := by simp only [simKey, hch, hm1]
        rw [hk1] at e
        cases e
      · have hk1 : simKey σ x1 = .inl m1 := by simp only [simKey, hch, hm1]
        rw [hk1] at e
        obtain rfl : m = m1 := Sum.inl.inj e
        have e1 := ((Common.Padding.unpad_eq_some_iff _ _ _).mp hm1).symm.trans
          ((Common.Padding.unpad_eq_some_iff _ _ _).mp hm2)
        have := congrArg List.length e1
        simp at this

/-- **The chain's sponge of two blocks is two simulator steps.** -/
theorem runS_spongeStateWith_two (data : Spec.Bytes) (hlen : data.length / rate = 1) (σ : RomSim) (c : RomCache) :
    runS (Spec.Chain.spongeStateWith lazyOps.perm Spec.Chain.chainDomain data) σ c =
      simStep (.forward (firstInput data)) σ c >>= fun w ↦
        (fun w' ↦ ((state320Equiv.symm w'.1.1, w'.1.2), w'.2)) <$>
          simStep (.forward (Common.absorb w.1.1 (block320 (chainPad (data.drop rate))))) w.1.2 w.2 := by
  rw [Spec.Chain.spongeStateWith, hlen, runS_spongeAbsorbWith_succ]
  refine bind_congr fun w ↦ ?_
  rw [runS_spongeAbsorbWith_zero, absorbInput, state320_absorbInput, state320Equiv.apply_symm_apply]

/-- **The chain's hash of two blocks from a new first input**, `H` holding no answer at the two blocks' message: its
challenge falls in a set as a uniform answer's does, but for `(|edges| + 1) / 2^512` (the first answer's capacity is
the zero capacity or an edge's input's). -/
theorem chainTwoCalls_le {σ : RomSim} {c : RomCache} (hok : SimOk σ c) (data : Spec.Bytes)
    (hlen : data.length / rate = 1) (hf : FreshAt σ c (firstInput data))
    (hm : HFreeAt σ c (firstInput data) (block320 (chainPad (data.drop rate)))) (Bad : E → Prop) :
    Pr{let w ← runS (Spec.Chain.spongeStateWith lazyOps.perm Spec.Chain.chainDomain data) σ c}[
        Bad (shakeCoord w.1.1)] ≤
      ((σ.edges.length + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 +
        Pr{let y ← $ᵗ Common.KState320}[Bad (shakeCoord (state320Equiv.symm y))] := by
  have hx1cap : (firstInput data).2 = Common.KState320.zero.2 := firstInput_cap data
  obtain ⟨r, β, hch⟩ := chainOf_zero hok hx1cap
  obtain ⟨next, hdist, hnext⟩ := simStep_fresh_rooted hf hch
  rw [runS_spongeStateWith_two data hlen, (hdist.bind_left _).prEvent_eq, bind_map_left]
  refine (prEvent_bind_le_prEvent_add _ _ (fun y : Common.KState320 ↦ ¬ RandCap Common.KState320.zero.2 σ.edges y.2)
    _ (ε := Pr{let y ← $ᵗ Common.KState320}[Bad (shakeCoord (state320Equiv.symm y))]) fun y hy ↦ ?_).trans
      (add_le_add (prEvent_not_randCap_le _ (fun y : Common.KState320 ↦ y.2) prEvent_cap_eq _ _) le_rfl)
  obtain ⟨next2, hdist2, -⟩ := simStep_fresh (fresh_second hok hx1cap hch hnext hm (not_not.mp hy))
  rw [prEvent_map, hdist2.prEvent_eq, prEvent_map]

end LeanPcs.Zk.Masked

end
