-- New here: a challenge after a uniform chain state, over two blocks, is a fresh answer.
module

public import Membership.Zk.Compose.EndClose.Label

/-!
# A challenge of two blocks after a fresh state

The verifier's `t` is Keccak-256 of the chain's state (the digest of `s`'s answer) and five scalars, `192` bytes: two
calls of `π`. Its first input holds the state's 32 bytes (`firstInput_inj`), which a uniform answer makes uniform
(`prEvent_stDigest_eq`, `2^-256`); when that input is new and `H` holds no answer at the two blocks' message, the
second input is new but rarely (its capacity is the first answer's), and `t` is a uniform coordinate (`twoCalls_le`).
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

/-! ## The digest of a uniform state -/

/-- The first `32` bytes of a digest. -/
def headBytes (d : Common.DigestBytes320) : Vector UInt8 32 := Vector.ofFn fun i : Fin 32 ↦ d[i.val]

/-- The digest as its first `32` bytes and its last `8`. -/
def headEquiv : Common.DigestBytes320 ≃ Vector UInt8 32 × Vector UInt8 8 where
  toFun d := (headBytes d, Vector.ofFn fun i : Fin 8 ↦ d[32 + i.val])
  invFun z := Vector.ofFn fun i : Fin 40 ↦ if h : i.val < 32 then z.1[i.val] else z.2[i.val - 32]
  left_inv d := by
    refine Vector.ext fun i hi ↦ ?_
    simp only [headBytes, Vector.getElem_ofFn]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  right_inv z := by
    refine Prod.ext (Vector.ext fun i hi ↦ ?_) (Vector.ext fun i hi ↦ ?_)
    · simp [headBytes]
    · simp only [Vector.getElem_ofFn]
      split_ifs <;> first | omega | (congr 1; omega)

/-- **The first `32` bytes of a uniform state take a value with probability `2^-256`.** -/
theorem prEvent_headBytes_eq (t : Vector UInt8 32) :
    Pr{let y ← $ᵗ Common.KState320}[headBytes y.1.1 = t] = 1 / 2 ^ 256 := by
  have h1 : Pr{let y ← $ᵗ Common.KState320}[headBytes y.1.1 = t] =
      Pr{let z ← $ᵗ (Common.DigestBytes320 × Common.KRest320)}[headBytes z.1 = t] :=
    SampleableType.prEvent_uniformSample_fst (α := Common.DigestBytes320 × Common.KRest320)
      (β := Common.KCap) fun z ↦ headBytes z.1 = t
  have h2 : Pr{let z ← $ᵗ (Common.DigestBytes320 × Common.KRest320)}[headBytes z.1 = t] =
      Pr{let d ← $ᵗ Common.DigestBytes320}[headBytes d = t] :=
    SampleableType.prEvent_uniformSample_fst (α := Common.DigestBytes320) (β := Common.KRest320)
      fun d ↦ headBytes d = t
  have h3 : Pr{let d ← $ᵗ Common.DigestBytes320}[headBytes d = t] =
      Pr{let z ← $ᵗ (Vector UInt8 32 × Vector UInt8 8)}[z.1 = t] :=
    SampleableType.prEvent_uniformSample_equiv headEquiv fun z ↦ z.1 = t
  have h4 : Pr{let z ← $ᵗ (Vector UInt8 32 × Vector UInt8 8)}[z.1 = t] =
      Pr{let a ← $ᵗ (Vector UInt8 32)}[a = t] :=
    SampleableType.prEvent_uniformSample_fst (α := Vector UInt8 32) (β := Vector UInt8 8) fun a ↦ a = t
  rw [h1, h2, h3, h4, SampleableType.prEvent_uniformSample_eq_singleton, Common.card_vector_uInt8,
    show (256 : ℕ) ^ 32 = 2 ^ 256 by norm_num, one_div, Nat.cast_pow, Nat.cast_ofNat]

/-- **The digest of an answer is its first `32` bytes.** -/
theorem digestBytes_stateDigest (y : Common.KState320) :
    KeccakHash.digestBytes (stateDigest (state320Equiv.symm y)) = (headBytes y.1.1).toList := by
  set v := state320Equiv.symm y with hv
  have hy : ∀ j (hj : j < 40), y.1.1[j] = (wordBytes (v[j / 8]'(by omega))).getD (j % 8) 0 := by
    intro j hj
    have := state320_fst_fst v j hj
    rwa [hv, state320Equiv.apply_symm_apply] at this
  have hlist : ∀ i (hi : i < 4), [Keccak.lane v 0, Keccak.lane v 1, Keccak.lane v 2,
      Keccak.lane v 3][i]'(by simpa using hi) = v[i] := by
    intro i hi
    interval_cases i <;> simp [lane_eq_getElem]
  have e0 : KeccakHash.digestBytes (stateDigest v) =
      lanesBytes [Keccak.lane v 0, Keccak.lane v 1, Keccak.lane v 2, Keccak.lane v 3] := rfl
  have hl : (KeccakHash.digestBytes (stateDigest v)).length = 32 := KeccakHash.digestBytes_length _
  refine List.ext_getElem (by rw [hl]; simp) fun j h1 h2 ↦ ?_
  rw [← List.getD_eq_getElem _ 0 h1, e0, getD_lanesBytes _ _ (by simp at h2 ⊢; omega),
    hlist _ (by simp at h2; omega)]
  simp only [headBytes, Vector.getElem_toList, Vector.getElem_ofFn]
  rw [hy j (by simp at h2; omega)]

/-- **The digest of a uniform answer takes a value with probability at most `2^-256`.** -/
theorem prEvent_stDigest_eq (st : Bytes) :
    Pr{let y ← $ᵗ Common.KState320}[KeccakHash.digestBytes (stateDigest (state320Equiv.symm y)) = st] ≤
      1 / 2 ^ 256 := by
  by_cases h : ∃ t : Vector UInt8 32, t.toList = st
  · obtain ⟨t, rfl⟩ := h
    refine (prEvent_mono _ _ _ fun y hy ↦ ?_).trans (prEvent_headBytes_eq t).le
    rw [digestBytes_stateDigest] at hy
    exact Vector.toList_inj.mp hy
  · refine (prEvent_eq_zero_of_forall_mem_support _ _ fun y _ hy ↦ h ⟨headBytes y.1.1, ?_⟩).le.trans zero_le
    rw [← digestBytes_stateDigest]
    exact hy

/-! ## The first input -/

/-- **The first input of Keccak-256 of more than a block**: its first block absorbed from the zero state. -/
def firstInput (data : Bytes) : Common.KState320 :=
  state320Equiv (absorbInput (Vector.replicate 25 0) (data.take rate))

theorem firstInput_eq (data : Bytes) :
    firstInput data = Common.absorb Common.KState320.zero (block320 (data.take rate)) := by
  rw [firstInput, absorbInput, state320_absorbInput, state320_zero]

theorem firstInput_cap (data : Bytes) : (firstInput data).2 = Common.KState320.zero.2 := by
  rw [firstInput_eq]
  rfl

/-- **The first input determines the first block.** -/
theorem firstInput_inj {a b : Bytes} (ha : rate ≤ a.length) (hb : rate ≤ b.length)
    (h : firstInput a = firstInput b) : a.take rate = b.take rate := by
  rw [firstInput_eq, firstInput_eq] at h
  exact block320_inj (by rw [List.length_take]; exact Nat.min_eq_left ha)
    (by rw [List.length_take]; exact Nat.min_eq_left hb) (Common.absorb_injective _ h)

/-! ## A rooted call -/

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

/-! ## Two calls -/

/-- **Keccak-256 of two blocks from a new first input**, `H` holding no answer at the two blocks' message: its
digest's coordinate falls in a set as a uniform coordinate does, but for `(|edges| + 1) / 2^512` (the first answer's
capacity is the zero capacity or an edge's input's). -/
theorem twoCalls_le {σ : RomSim} {c : RomCache} (hok : SimOk σ c) (data : Bytes) (hlen : data.length / rate = 1)
    (hf : FreshAt σ c (firstInput data))
    (hm : ∀ r β m, Common.chainOf σ.chains (firstInput data) = some (r, β) →
      Common.padding320.unpad (β ++ [Common.blockTo r (firstInput data), block320 (padBlock (data.drop rate))]) =
        some m → c (.inl m) = none)
    (Bad : E → Prop) :
    Pr{let w ← runS (keccak256With lazyOps.perm data) σ c}[
        Bad (elementOfBytes ((KeccakHash.digestBytes w.1.1).drop 8))] ≤
      ((σ.edges.length + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 +
        Pr{let y ← $ᵗ Common.KState320}[Bad (oodCoord (state320Equiv.symm y))] := by
  set x1 := firstInput data with hx1
  have hx1cap : x1.2 = Common.KState320.zero.2 := firstInput_cap data
  obtain ⟨r, β, hch⟩ := chainOf_zero hok hx1cap
  obtain ⟨next, hdist, hnext⟩ := simStep_fresh_rooted hf hch
  have hrun : runS (keccak256With lazyOps.perm data) σ c =
      simStep (.forward x1) σ c >>= fun w ↦
        (fun w' ↦ ((stateDigest (state320Equiv.symm w'.1.1), w'.1.2), w'.2)) <$>
          simStep (.forward (state320Equiv (absorbInput (state320Equiv.symm w.1.1) (padBlock (data.drop rate)))))
            w.1.2 w.2 := by
    rw [keccak256With, hlen, runS_bind, runS_absorbWith_succ, bind_assoc]
    refine bind_congr fun w ↦ ?_
    rw [runS_absorbWith_zero, bind_map_left]
    simp only [runS_pure, bind_pure_comp]
    rfl
  rw [hrun, (hdist.bind_left _).prEvent_eq, bind_map_left]
  refine (prEvent_bind_le_prEvent_add _ _ (fun y : Common.KState320 ↦ ¬ RandCap Common.KState320.zero.2 σ.edges y.2)
    _ (ε := Pr{let y ← $ᵗ Common.KState320}[Bad (oodCoord (state320Equiv.symm y))]) fun y hy ↦ ?_).trans
      (add_le_add (prEvent_not_randCap_le _ (fun y : Common.KState320 ↦ y.2) prEvent_cap_eq _ _) le_rfl)
  have hy' : RandCap Common.KState320.zero.2 σ.edges y.2 := not_not.mp hy
  set B := block320 (padBlock (data.drop rate))
  have hx2 : state320Equiv (absorbInput (state320Equiv.symm y) (padBlock (data.drop rate))) = Common.absorb y B := by
    rw [absorbInput, state320_absorbInput, state320Equiv.apply_symm_apply]
  rw [hx2, prEvent_map]
  set x2 := Common.absorb y B
  have hx2cap : x2.2 = y.2 := rfl
  have hne : x1 ≠ x2 := fun e ↦ hy'.1 (by rw [← hx2cap, ← e, hx1cap])
  have hlook : Common.forwardLookup σ.edges x2 = none :=
    Common.fwdLookup_eq_none_iff.mpr fun hm' ↦ by
      obtain ⟨e, he, hex⟩ := List.mem_map.mp hm'
      exact hy'.2 e he (by rw [hex]; rfl)
  have hfresh : FreshAt ⟨(x1, y) :: σ.edges, (y, β ++ [Common.blockTo r x1]) :: σ.chains⟩ (next y) x2 := by
    refine ⟨by rw [forwardLookup_cons_of_ne hne]; exact hlook, ?_⟩
    have hch2 : Common.chainOf ((y, β ++ [Common.blockTo r x1]) :: σ.chains) x2 =
        some (y, β ++ [Common.blockTo r x1]) := by
      simp [Common.chainOf, hx2cap]
    have hb : Common.blockTo y x2 = B := Common.blockTo_absorb y B
    rcases hm2 : Common.padding320.unpad ((β ++ [Common.blockTo r x1]) ++ [B]) with _ | m
    · have hk2 : simKey ⟨(x1, y) :: σ.edges, (y, β ++ [Common.blockTo r x1]) :: σ.chains⟩ x2 = .inr x2 := by
        simp only [simKey, hch2, hb, hm2]
      rw [hk2]
      show next y (.inr x2) = none
      rw [hnext y _ fun e ↦ ?_]
      · by_contra hc
        exact (hok.inr x2 hc) hlook
      · rcases simKey_cases σ x1 with h1 | ⟨r', β', m', -, -, h1⟩ <;> rw [h1] at e
        · exact hne (Sum.inr.inj e).symm
        · cases e
    · have hk2 : simKey ⟨(x1, y) :: σ.edges, (y, β ++ [Common.blockTo r x1]) :: σ.chains⟩ x2 = .inl m := by
        simp only [simKey, hch2, hb, hm2]
      rw [hk2]
      show next y (.inl m) = none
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
  obtain ⟨next2, hdist2, -⟩ := simStep_fresh hfresh
  rw [hdist2.prEvent_eq, prEvent_map]
  exact le_rfl

/-! ## The two calls' inputs after a fresh answer -/

/-- **`H` holds no answer at the two blocks' message** of some bytes, at states. -/
def HFree (σ : RomSim) (c : RomCache) (data : Bytes) : Prop :=
  ∀ r β m, Common.chainOf σ.chains (firstInput data) = some (r, β) →
    Common.padding320.unpad (β ++ [Common.blockTo r (firstInput data), block320 (padBlock (data.drop rate))]) =
      some m → c (.inl m) = none

/-- An event on which two answers give the same first input has the probability of a uniform digest's value. -/
theorem prEvent_firstInput_le (data : Common.KState320 → Bytes)
    (hdata : ∀ y, rate ≤ (data y).length ∧
      (data y).take 32 = KeccakHash.digestBytes (stateDigest (state320Equiv.symm y)))
    (P : Common.KState320 → Prop) (hP : ∀ y y', P y → P y' → firstInput (data y) = firstInput (data y')) :
    Pr{let y ← $ᵗ Common.KState320}[P y] ≤ 1 / 2 ^ 256 := by
  by_cases h : ∃ y₀, P y₀
  · obtain ⟨y₀, hy₀⟩ := h
    refine (prEvent_mono _ _ _ fun y hy ↦ ?_).trans
      (prEvent_stDigest_eq (KeccakHash.digestBytes (stateDigest (state320Equiv.symm y₀))))
    have e := firstInput_inj (hdata y).1 (hdata y₀).1 (hP y y₀ hy hy₀)
    have e2 := congrArg (List.take 32) e
    rw [List.take_take, List.take_take, show min 32 rate = 32 from rfl, (hdata y).2, (hdata y₀).2] at e2
    exact e2
  · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun y _ hy ↦ h ⟨y, hy⟩).le.trans zero_le

/-- **The two blocks' message at the first input is a given key's** with probability at most `|keys| / 2^256`: the
first input determines the message, and takes each value with probability at most `2^-256`. -/
theorem prEvent_firstInput_msg_le (σ : RomSim) (data : Common.KState320 → Bytes)
    (hdata : ∀ y, rate ≤ (data y).length ∧
      (data y).take 32 = KeccakHash.digestBytes (stateDigest (state320Equiv.symm y)))
    (keys : List HFS.Domain) :
    Pr{let y ← $ᵗ Common.KState320}[∃ k ∈ keys, ∃ m, k = .inl m ∧ ∃ r β,
      Common.chainOf σ.chains (firstInput (data y)) = some (r, β) ∧
      Common.padding320.unpad (β ++ [Common.blockTo r (firstInput (data y)),
        block320 (padBlock ((data y).drop rate))]) = some m] ≤ keys.length * (1 / 2 ^ 256) := by
  have hpt := prEvent_firstInput_le data hdata
  have zc : ∀ y, (firstInput (data y)).2 = Common.KState320.zero.2 := fun y ↦ firstInput_cap _
  refine Common.Interactive.prEvent_exists_mem_list_le _ _ _ fun k _ ↦ hpt _ fun y y' ⟨m, hk, r, β, hch, hm⟩
      ⟨m', hk', r', β', hch', hm'⟩ ↦ ?_
  obtain rfl : m = m' := Sum.inl.inj (hk.symm.trans hk')
  rw [chainOf_eq_of_cap ((zc y).trans (zc y').symm), hch'] at hch
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hch)
  have e1 := ((Common.Padding.unpad_eq_some_iff _ _ _).mp hm).symm.trans
    ((Common.Padding.unpad_eq_some_iff _ _ _).mp hm')
  obtain ⟨-, e2⟩ := List.append_inj' e1 (by simp only [List.length_cons, List.length_nil])
  have e3 : Common.blockTo r' (firstInput (data y)) = Common.blockTo r' (firstInput (data y')) :=
    (List.cons.inj e2).1
  have e4 : (firstInput (data y)).1 = (firstInput (data y')).1 := by
    have := congrArg (Common.rxor r'.1) e3
    simpa only [Common.blockTo, Common.rxor_cancel] using this
  exact Prod.ext e4 ((zc y).trans (zc y').symm)

/-- The guesses' terms: `(1 + e + l + (l + 1)) / 2^256 ≤ (3 N + 2) / 2^256` for `e, l ≤ N`. -/
theorem tGood_terms_le {N e l : ℕ} (he : e ≤ N) (hl : l ≤ N) :
    (1 : ℝ≥0∞) / 2 ^ 256 + ((e : ℝ≥0∞) * (1 / 2 ^ 256) + ((l : ℝ≥0∞) * (1 / 2 ^ 256) +
      ((l + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256))) ≤ ((3 * N + 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  have h1 : (e : ℝ≥0∞) ≤ N := by exact_mod_cast he
  have h2 : (l : ℝ≥0∞) ≤ N := by exact_mod_cast hl
  calc (1 : ℝ≥0∞) / 2 ^ 256 + ((e : ℝ≥0∞) * (1 / 2 ^ 256) + ((l : ℝ≥0∞) * (1 / 2 ^ 256) +
        ((l + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256)))
      = (1 + (e : ℝ≥0∞) + (l : ℝ≥0∞) + ((l : ℝ≥0∞) + 1)) * (1 / 2 ^ 256) := by
        push_cast
        ring
    _ ≤ (1 + (N : ℝ≥0∞) + N + (N + 1)) * (1 / 2 ^ 256) := by gcongr
    _ = ((3 * N + 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
      rw [mul_one_div]
      congr 1
      push_cast
      ring

/-- **After a new input answered by a uniform state, the first input of bytes holding its digest is new and `H` holds
no answer at the two blocks' message**, and the answer is not of the zero capacity, except with probability
`2^-512 + (3 N + 2) / 2^256`. -/
theorem prEvent_tGood_le {σ : RomSim} {c : RomCache} (hok : SimOk σ c) {N : Nat} (hs : σ.edges.length ≤ N)
    (L : List HFS.Domain) (hL : KeysWithin c L) (hLN : L.length ≤ N) {x : Common.KState320}
    (next : Common.KState320 → RomSim × RomCache)
    (hnext : ∀ y, (next y).1.edges = (x, y) :: σ.edges ∧
      ((next y).1.chains = σ.chains ∨ ∃ path, (next y).1.chains = (y, path) :: σ.chains) ∧
      ∀ t, t ≠ simKey σ x → (next y).2 t = c t)
    (data : Common.KState320 → Bytes)
    (hdata : ∀ y, rate ≤ (data y).length ∧
      (data y).take 32 = KeccakHash.digestBytes (stateDigest (state320Equiv.symm y))) :
    Pr{let y ← $ᵗ Common.KState320}[¬ (y.2 ≠ Common.KState320.zero.2 ∧
        FreshAt (next y).1 (next y).2 (firstInput (data y)) ∧ HFree (next y).1 (next y).2 (data y))] ≤
      1 / 2 ^ 512 + ((3 * N + 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  have hpt := prEvent_firstInput_le data hdata
  have zc : ∀ y, (firstInput (data y)).2 = Common.KState320.zero.2 := fun y ↦ firstInput_cap _
  -- the events
  have hb : Pr{let y ← $ᵗ Common.KState320}[firstInput (data y) = x] ≤ 1 / 2 ^ 256 :=
    hpt _ fun _ _ h h' ↦ h.trans h'.symm
  have hc : Pr{let y ← $ᵗ Common.KState320}[∃ e ∈ σ.edges, firstInput (data y) = e.1] ≤
      σ.edges.length * (1 / 2 ^ 256) :=
    Common.Interactive.prEvent_exists_mem_list_le _ _
      (fun (e : Common.KState320 × Common.KState320) y ↦ firstInput (data y) = e.1) fun _ _ ↦
      hpt _ fun _ _ h h' ↦ h.trans h'.symm
  have hd : Pr{let y ← $ᵗ Common.KState320}[∃ k ∈ L, simKey σ (firstInput (data y)) = k] ≤
      L.length * (1 / 2 ^ 256) :=
    Common.Interactive.prEvent_exists_mem_list_le _ _ (fun k y ↦ simKey σ (firstInput (data y)) = k) fun _ _ ↦
      hpt _ fun _ _ h h' ↦ simKey_injective hok (h.trans h'.symm)
  have he := prEvent_firstInput_msg_le σ data hdata (simKey σ x :: L)
  refine (prEvent_mono _ _ _ fun y hy ↦ ?_).trans ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_cap_eq Common.KState320.zero.2)
    ((prEvent_or_le _ _ _).trans (add_le_add hb ((prEvent_or_le _ _ _).trans (add_le_add hc
      ((prEvent_or_le _ _ _).trans (add_le_add hd he)))))))) |>.trans ?_
  · by_contra hn
    simp only [not_or] at hn
    obtain ⟨h1, h2, h3, h4, h5⟩ := hn
    have hch : Common.chainOf (next y).1.chains (firstInput (data y)) =
        Common.chainOf σ.chains (firstInput (data y)) := by
      rcases (hnext y).2.1 with e | ⟨path, e⟩
      · rw [e]
      · rw [e]
        exact chainOf_cons_of_ne (by rw [zc]; exact h1)
    have hkey : simKey (next y).1 (firstInput (data y)) = simKey σ (firstInput (data y)) := simKey_congr hch
    have hkx : simKey σ (firstInput (data y)) ≠ simKey σ x := fun e ↦ h2 (simKey_injective hok e)
    refine hy ⟨h1, ⟨?_, ?_⟩, ?_⟩
    · rw [(hnext y).1, forwardLookup_cons_of_ne (Ne.symm h2)]
      exact Common.fwdLookup_eq_none_iff.mpr fun hm ↦ by
        obtain ⟨e, he, hex⟩ := List.mem_map.mp hm
        exact h3 ⟨e, he, hex.symm⟩
    · rw [hkey, (hnext y).2.2 _ hkx]
      by_contra hk
      exact h4 ⟨_, hL _ hk, rfl⟩
    · intro r β m hrb hm
      rw [hch] at hrb
      by_cases hx : (.inl m : HFS.Domain) = simKey σ x
      · exact absurd ⟨simKey σ x, List.mem_cons_self, m, hx.symm, r, β, hrb, hm⟩ h5
      · rw [(hnext y).2.2 _ hx]
        by_contra hk
        exact h5 ⟨.inl m, List.mem_cons_of_mem _ (hL _ hk), m, rfl, r, β, hrb, hm⟩
  · rw [List.length_cons]
    exact add_le_add le_rfl (tGood_terms_le hs hLN)

/-- info: 'LeanPcs.Zk.Masked.twoCalls_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twoCalls_le

/-- info: 'LeanPcs.Zk.Masked.prEvent_stDigest_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prEvent_stDigest_eq

end LeanPcs.Zk.Masked

end
