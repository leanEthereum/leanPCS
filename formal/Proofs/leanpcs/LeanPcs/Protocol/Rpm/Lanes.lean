module

public import Mathlib.Data.List.GetD
public import LeanPcs.Sponge320
public import Common.Lemmas
public import Common.Lanes
public import LeanVM.Protocol.KeccakPad

@[expose] public section

/-!
# Lanes and bytes

The statement holds a Keccak state as `25` lanes of `64` bits (`LeanVM.Semantics.KeccakState`) and
the proofs of `Common` hold a state as bytes (`Common.KState`). Byte `8i + k` is byte `k` of lane
`i`, little-endian. The bijections and the relabelling of Keccak-256 and of the lazily sampled
permutation are upstream's, for example `LeanVM.RpmVcv.stateEquiv`,
`LeanVM.RpmVcv.keccak256With_rpm` and `LeanVM.RpmVcv.lazyPerm_relabel`. This module adds the
facts at any number of lanes and at any suffix byte.

* `lanesEquiv`: `n` lanes and their `8 n` bytes.
* `padBytesWith_eq_padBlockWith`, `padBytesWith_of_le`: the padding with a suffix byte.
* `absorbSuffixWith_lanePerm`: a sponge with a suffix byte over a permutation of the lanes absorbs
  as `Common`'s sponge over the permutation read on bytes.
* `absorbAll_rel`, `fwd_rel_equiv`: stateful computations related through a projection or a
  bijection of the state.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs.Protocol.Rpm

open LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol (Digest256)

/-! ## Any number of lanes -/

/-- The first `k` bytes of lanes, each little-endian. -/
def bytesOfLanes (k : ℕ) {n : ℕ} (d : Vector UInt64 n) : Vector UInt8 k :=
  Vector.ofFn fun i : Fin k ↦ (LeanVM.RpmVcv.lanesBytes d.toList).getD i 0

/-- The first `n` lanes of bytes, each little-endian. -/
def lanesOfBytes (n : ℕ) {k : ℕ} (b : Vector UInt8 k) : Vector UInt64 n :=
  Vector.ofFn fun i : Fin n ↦ littleEndianLane b.toList i

theorem toList_bytesOfLanes {k n : ℕ} (h : k = 8 * n) (d : Vector UInt64 n) :
    (bytesOfLanes k d).toList = LeanVM.RpmVcv.lanesBytes d.toList := by
  refine List.ext_getElem (by simp [h]) fun j h1 h2 ↦ ?_
  simp only [bytesOfLanes, Vector.toList_ofFn, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ h2]

theorem lanesOfBytes_bytesOfLanes {k n : ℕ} (h : k = 8 * n) (d : Vector UInt64 n) :
    lanesOfBytes n (bytesOfLanes k d) = d := by
  refine Vector.ext fun i hi ↦ ?_
  rw [lanesOfBytes, Vector.getElem_ofFn, toList_bytesOfLanes h,
    LeanVM.RpmVcv.leLane_lanesBytes _ _ (by simpa using hi)]
  simp

theorem bytesOfLanes_lanesOfBytes {k n : ℕ} (h : k = 8 * n) (b : Vector UInt8 k) :
    bytesOfLanes k (lanesOfBytes n b) = b := by
  apply Vector.toList_inj.mp
  rw [toList_bytesOfLanes h, lanesOfBytes, Vector.toList_ofFn,
    LeanVM.RpmVcv.lanesBytes_ofFn_leLane _ n (by simp [h])]

/-- **`n` lanes and their `8 n` bytes.** -/
def lanesEquiv {k n : ℕ} (h : k = 8 * n) : Vector UInt64 n ≃ Vector UInt8 k where
  toFun := bytesOfLanes k
  invFun := lanesOfBytes n
  left_inv := lanesOfBytes_bytesOfLanes h
  right_inv := bytesOfLanes_lanesOfBytes h

/-! ## The padding -/

theorem length_padBlockWith (suffix : UInt8) (data : List UInt8) (h : data.length < 136) :
    (padBlockWith suffix data).length = 136 := by
  simp only [padBlockWith, List.length_modify, List.length_append, List.length_replicate, rate]
  omega

/-- The last block: the padding of fewer than `136` bytes with a suffix byte is
`padBlockWith`. -/
theorem padBytesWith_eq_padBlockWith (suffix : UInt8) (data : List UInt8)
    (h : data.length < 136) : Common.padBytesWith suffix data = padBlockWith suffix data := by
  have hm : data.length % 136 = data.length := Nat.mod_eq_of_lt h
  unfold Common.padBytesWith
  simp only [hm]
  apply List.ext_getElem?
  intro j
  simp only [padBlockWith, rate, padLast, List.getElem?_modify]
  rcases Nat.lt_or_ge j data.length with hj | hj
  · have h1 : ¬ data.length = j := by omega
    have h2 : ¬ 136 - 1 = j := by omega
    rw [apply_ite (fun l : List UInt8 ↦ l[j]?)]
    simp [List.getElem?_append_left hj, h1, h2]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [apply_ite (fun l : List UInt8 ↦ l[data.length + k]?)]
  simp only [List.append_assoc, List.getElem?_append_right hj, Nat.add_sub_cancel_left,
    List.getElem?_replicate]
  by_cases h135 : data.length = 135
  · rcases k with _ | k <;> simp [h135]
  · rcases k with _ | k
    · simp [h, h135]
      omega
    · have e1 : (136 - 1 = data.length + (k + 1)) = (k = 134 - data.length) := propext (by omega)
      have e2 : (data.length = data.length + (k + 1)) = False := eq_false (by omega)
      simp only [h135, e1, e2, ↓reduceIte, List.singleton_append, List.getElem?_cons_succ,
        List.getElem?_append, List.length_replicate, List.getElem?_replicate]
      rcases Nat.lt_trichotomy k (134 - data.length) with hk | rfl | hk
      · simp [hk, show k + 1 < 136 - data.length by omega]
        omega
      · simp [show 134 - data.length + 1 < 136 - data.length by omega]
      · simp only [show ¬ k < 134 - data.length by omega,
          show ¬ k + 1 < 136 - data.length by omega, ↓reduceIte]
        exact List.getElem?_eq_none (by simp only [List.length_singleton]; omega)

/-- Long data: the padding of at least `136` bytes with a suffix byte is the first block, then
the padding of the rest. -/
theorem padBytesWith_of_le (suffix : UInt8) (data : List UInt8) (h : 136 ≤ data.length) :
    Common.padBytesWith suffix data =
      data.take 136 ++ Common.padBytesWith suffix (data.drop 136) := by
  have hm : (data.drop 136).length % 136 = data.length % 136 := by
    rw [List.length_drop]; omega
  unfold Common.padBytesWith
  rw [hm]
  split_ifs <;> simp only [List.append_assoc, ← List.append_assoc (data.take 136),
    List.take_append_drop]

/-! ## Keccak-256 over a permutation -/

section Sponge

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : Common.KState → m Common.KState)

/-- Absorb `data` into `state` with `π` as a sponge with the suffix byte `suffix`:
`wholeBlockCount` whole blocks of `136` bytes, then the padded last block (`padBlockWith`). The
statement's `absorbWith` is at `padFirst`. -/
def absorbSuffixWith {m : Type → Type} [Monad m] (suffix : UInt8) (π : KeccakState → m KeccakState) :
    (wholeBlockCount : ℕ) → KeccakState → List UInt8 → m KeccakState
  | 0, state, data => absorbBlockWith π state (padBlockWith suffix data)
  | wholeBlockCount + 1, state, data => do
    let state ← absorbBlockWith π state (data.take rate)
    absorbSuffixWith suffix π wholeBlockCount state (data.drop rate)

omit [LawfulMonad m] in
theorem absorbWith_eq_absorbSuffixWith (π : KeccakState → m KeccakState) :
    ∀ (n : ℕ) (s : KeccakState) (data : List UInt8),
      absorbWith π n s data = absorbSuffixWith padFirst π n s data
  | 0, _, _ => rfl
  | n + 1, s, data => by
    simp only [absorbWith, absorbSuffixWith, absorbWith_eq_absorbSuffixWith π n]

/-- **A sponge with a suffix byte over a permutation of the lanes absorbs as `Common`'s sponge**
over the permutation read on bytes, the blocks those of the bytes padded with the suffix byte. -/
theorem absorbSuffixWith_lanePerm (suffix : UInt8) :
    ∀ (n : ℕ) (s : KeccakState) (data : List UInt8), data.length / 136 = n →
      absorbSuffixWith suffix (LeanVM.RpmVcv.lanePerm π) n s data =
        LeanVM.RpmVcv.KState.ofRpm <$> Common.absorbAll π (LeanVM.KState.toRpm s)
          (Common.toBlocks (Common.padBytesWith suffix data))
  | 0, s, data, h => by
    have hl : data.length < 136 := by omega
    rw [padBytesWith_eq_padBlockWith suffix data hl,
      LeanVM.RpmVcv.toBlocks_of_le _ (by rw [length_padBlockWith _ _ hl]),
      List.take_of_length_le (by rw [length_padBlockWith _ _ hl]),
      List.drop_of_length_le (by rw [length_padBlockWith _ _ hl])]
    simp only [absorbSuffixWith, LeanVM.RpmVcv.absorbBlockWith_lanePerm, Common.absorbAll_cons, Common.toBlocks,
      Common.absorbAll_nil, bind_pure]
  | n + 1, s, data, h => by
    have hl : 136 ≤ data.length := by omega
    have hd : (data.drop 136).length / 136 = n := by rw [List.length_drop]; omega
    have h136 : (data.take 136).length = 136 := by rw [List.length_take]; omega
    rw [padBytesWith_of_le suffix data hl,
      LeanVM.RpmVcv.toBlocks_of_le _ (by rw [List.length_append, h136]; omega),
      List.take_append_of_le_length (by rw [h136]), List.take_take, Nat.min_self,
      List.drop_append_of_le_length (by rw [h136]),
      List.drop_of_length_le (by rw [h136]), List.nil_append]
    simp only [absorbSuffixWith, LeanVM.RpmVcv.absorbBlockWith_lanePerm, Common.absorbAll_cons, bind_map_left,
      map_bind, rate]
    refine bind_congr fun y ↦ ?_
    rw [absorbSuffixWith_lanePerm suffix n _ _ hd, LeanVM.RpmVcv.toRpm_ofRpm]

end Sponge

/-! ## Stateful computations related through a projection of the state -/

section StRel

variable {σ₁ σ₂ α β : Type}

theorem absorbAll_rel {Dg E C : Type} [XorOp Dg] [XorOp E] {proj : σ₁ → σ₂}
    (π₁ : Common.SpState Dg E C → StateT σ₁ ProbComp (Common.SpState Dg E C))
    (π₂ : Common.SpState Dg E C → StateT σ₂ ProbComp (Common.SpState Dg E C))
    (h : ∀ x, LeanVM.RpmVcv.StRel proj (π₁ x) (π₂ x)) :
    ∀ (st : Common.SpState Dg E C) (bs : List (Dg × E)),
      LeanVM.RpmVcv.StRel proj (Common.absorbAll π₁ st bs) (Common.absorbAll π₂ st bs)
  | st, [] => LeanVM.RpmVcv.StRel.pure proj st
  | st, B :: bs => by
    rw [Common.absorbAll_cons, Common.absorbAll_cons]
    exact LeanVM.RpmVcv.StRel.bind (h _) fun y ↦ absorbAll_rel π₁ π₂ h y bs

end StRel

/-! ## The model on lanes and on bytes -/

/-- **A forward query through a bijection of the states**: the query on `S₂` is the query on `S₁`
read through `e`, the edges read back. -/
theorem fwd_rel_equiv {S₁ S₂ : Type} [Fintype S₁] [DecidableEq S₁] [SampleableType S₁]
    [Fintype S₂] [DecidableEq S₂] [SampleableType S₂] (e : S₁ ≃ S₂) (x : S₂) :
    LeanVM.RpmVcv.StRel (LeanVM.RpmVcv.logMap e.symm) (Common.lazyRandomPermutation (.forward x))
      (e <$> Common.lazyRandomPermutation (S := S₁) (.forward (e.symm x))) := by
  intro s
  have h := (LeanVM.RpmVcv.lazyPerm_relabel e (.forward (e.symm x)) s).map (Prod.map e id)
  simp only [LeanVM.RpmVcv.mapQ, Functor.map_map] at h
  rw [Equiv.apply_symm_apply] at h
  have he : (fun a ↦ Prod.map e id (Prod.map (⇑e.symm) (LeanVM.RpmVcv.logMap ⇑e.symm) a)) =
      Prod.map id (LeanVM.RpmVcv.logMap e.symm) := by
    funext p
    obtain ⟨a, b⟩ := p
    simp only [Prod.map_apply, Equiv.apply_symm_apply, id_eq]
  rw [he] at h
  rw [StateT.run_map]
  exact h

end LeanPcs.Protocol.Rpm
