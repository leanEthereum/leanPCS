-- New here: a challenge after a uniform chain state, over two blocks, is a fresh answer.
module

public import Membership.Zk.Compose.EndClose.Label

/-!
# A challenge of two blocks after a fresh state

The verifier's `t` (with `r`, one wide step) is the chain's hash of its state (the digest of `s`'s answer) and the five
revealed values' bytes, `160` bytes: two calls of `π`. Its first input holds the state's 40 bytes (`firstInput_inj`),
which a uniform answer makes uniform (`prEvent_digest320Of_eq`, `2^-320`); when that input is new and `H` holds no
answer at the two blocks' message (`HFree`), `t` is a uniform coordinate but rarely (`chainTwoCalls_le`).
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Rpm LeanVM.Parameters LeanVM.Semantics
  LeanVM.Arithmetization LeanPcs.Protocol LeanPcs.Field LeanPcs.Protocol.Compile
  LeanVM.Protocol.Compile LeanVM.Protocol LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The two calls' inputs after a fresh answer -/

/-- **`H` holds no answer at the two blocks' message** of some bytes, at states. -/
def HFree (σ : RomSim) (c : RomCache) (data : Bytes) : Prop :=
  HFreeAt σ c (firstInput data) (block320 (chainPad (data.drop rate)))

/-- An event on which two answers give the same first input has the probability of a uniform digest's value. -/
theorem prEvent_firstInput_le (data : Common.KState320 → Bytes)
    (hdata : ∀ y, rate ≤ (data y).length ∧
      (data y).take 40 = Spec.LeanPcs.digestBytes (digest320Of (state320Equiv.symm y)))
    (P : Common.KState320 → Prop) (hP : ∀ y y', P y → P y' → firstInput (data y) = firstInput (data y')) :
    Pr{let y ← $ᵗ Common.KState320}[P y] ≤ 1 / 2 ^ 320 := by
  by_cases h : ∃ y₀, P y₀
  · obtain ⟨y₀, hy₀⟩ := h
    refine (prEvent_mono _ _ _ fun y hy ↦ ?_).trans
      (prEvent_digest320Of_eq (Spec.LeanPcs.digestBytes (digest320Of (state320Equiv.symm y₀))))
    have e := firstInput_inj (hdata y).1 (hdata y₀).1 (hP y y₀ hy hy₀)
    have e2 := congrArg (List.take 40) e
    rw [List.take_take, List.take_take, show min 40 rate = 40 from rfl, (hdata y).2, (hdata y₀).2] at e2
    exact e2
  · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun y _ hy ↦ h ⟨y, hy⟩).le.trans zero_le

/-- **The two blocks' message at the first input is a given key's** with probability at most `|keys| / 2^320`: the
first input determines the message, and takes each value with probability at most `2^-320`. -/
theorem prEvent_firstInput_msg_le (σ : RomSim) (data : Common.KState320 → Bytes)
    (hdata : ∀ y, rate ≤ (data y).length ∧
      (data y).take 40 = Spec.LeanPcs.digestBytes (digest320Of (state320Equiv.symm y)))
    (keys : List HFS.Domain) :
    Pr{let y ← $ᵗ Common.KState320}[∃ k ∈ keys, ∃ m, k = .inl m ∧ ∃ r β,
      Common.chainOf σ.chains (firstInput (data y)) = some (r, β) ∧
      Common.padding320.unpad (β ++ [Common.blockTo r (firstInput (data y)),
        block320 (chainPad ((data y).drop rate))]) = some m] ≤ keys.length * (1 / 2 ^ 320) := by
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

/-- The guesses' terms: `(1 + e + l + (l + 1)) / 2^320 ≤ (3 N + 2) / 2^320` for `e, l ≤ N`. -/
theorem tGood_terms_le {N e l : ℕ} (he : e ≤ N) (hl : l ≤ N) :
    (1 : ℝ≥0∞) / 2 ^ 320 + ((e : ℝ≥0∞) * (1 / 2 ^ 320) + ((l : ℝ≥0∞) * (1 / 2 ^ 320) +
      ((l + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 320))) ≤ ((3 * N + 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
  have h1 : (e : ℝ≥0∞) ≤ N := by exact_mod_cast he
  have h2 : (l : ℝ≥0∞) ≤ N := by exact_mod_cast hl
  calc (1 : ℝ≥0∞) / 2 ^ 320 + ((e : ℝ≥0∞) * (1 / 2 ^ 320) + ((l : ℝ≥0∞) * (1 / 2 ^ 320) +
        ((l + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 320)))
      = (1 + (e : ℝ≥0∞) + (l : ℝ≥0∞) + ((l : ℝ≥0∞) + 1)) * (1 / 2 ^ 320) := by
        push_cast
        ring
    _ ≤ (1 + (N : ℝ≥0∞) + N + (N + 1)) * (1 / 2 ^ 320) := by gcongr
    _ = ((3 * N + 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
      rw [mul_one_div]
      congr 1
      push_cast
      ring

/-- **After a new input answered by a uniform state, the first input of bytes holding its digest is new and `H` holds
no answer at the two blocks' message**, and the answer is not of the zero capacity, except with probability
`2^-512 + (3 N + 2) / 2^320`. -/
theorem prEvent_tGood_le {σ : RomSim} {c : RomCache} (hok : SimOk σ c) {N : Nat} (hs : σ.edges.length ≤ N)
    (L : List HFS.Domain) (hL : KeysWithin c L) (hLN : L.length ≤ N) {x : Common.KState320}
    (next : Common.KState320 → RomSim × RomCache)
    (hnext : ∀ y, (next y).1.edges = (x, y) :: σ.edges ∧
      ((next y).1.chains = σ.chains ∨ ∃ path, (next y).1.chains = (y, path) :: σ.chains) ∧
      ∀ t, t ≠ simKey σ x → (next y).2 t = c t)
    (data : Common.KState320 → Bytes)
    (hdata : ∀ y, rate ≤ (data y).length ∧
      (data y).take 40 = Spec.LeanPcs.digestBytes (digest320Of (state320Equiv.symm y))) :
    Pr{let y ← $ᵗ Common.KState320}[¬ (y.2 ≠ Common.KState320.zero.2 ∧
        FreshAt (next y).1 (next y).2 (firstInput (data y)) ∧ HFree (next y).1 (next y).2 (data y))] ≤
      1 / 2 ^ 512 + ((3 * N + 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
  have hpt := prEvent_firstInput_le data hdata
  have zc : ∀ y, (firstInput (data y)).2 = Common.KState320.zero.2 := fun y ↦ firstInput_cap _
  -- the events
  have hb : Pr{let y ← $ᵗ Common.KState320}[firstInput (data y) = x] ≤ 1 / 2 ^ 320 :=
    hpt _ fun _ _ h h' ↦ h.trans h'.symm
  have hc : Pr{let y ← $ᵗ Common.KState320}[∃ e ∈ σ.edges, firstInput (data y) = e.1] ≤
      σ.edges.length * (1 / 2 ^ 320) :=
    Common.Interactive.prEvent_exists_mem_list_le _ _
      (fun (e : Common.KState320 × Common.KState320) y ↦ firstInput (data y) = e.1) fun _ _ ↦
      hpt _ fun _ _ h h' ↦ h.trans h'.symm
  have hd : Pr{let y ← $ᵗ Common.KState320}[∃ k ∈ L, simKey σ (firstInput (data y)) = k] ≤
      L.length * (1 / 2 ^ 320) :=
    Common.Interactive.prEvent_exists_mem_list_le _ _ (fun k y ↦ simKey σ (firstInput (data y)) = k) fun _ _ ↦
      hpt _ fun _ _ h h' ↦ simKey_injective hok (h.trans h'.symm)
  have he := prEvent_firstInput_msg_le σ data hdata (simKey σ x :: L)
  refine (prEvent_mono _ _ _ fun y hy ↦
      ?_).trans ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_cap_eq Common.KState320.zero.2)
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

end LeanPcs.Zk.Masked

end
