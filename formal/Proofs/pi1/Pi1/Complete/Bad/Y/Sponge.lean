-- New here: a sponge chain's first input holds the message's first block.
module

public import Pi1.Complete.Bad.Chain.Sponge
public import Pi1.Complete.Bad.Bus.Main
public import Pi1.Complete.Bad.Y.Edge

/-!
# A sponge chain's first input

Keccak-256 over at least `136` bytes is a chain of calls (`keccakStateWith_chain`); its first call's input is the first
block XORed into the zero state (**`firstIn`**, `absorbBlockWith`), the first of the forward inputs
(`fwdLog_keccak_head`), so the chain's `x_0` (**`keccakStateWith_chain_hd`**). Its rate holds the block
(`rateBytes_firstIn`), so its first challenge is the message's bytes `8 … 32` read as a scalar (**`p0Of_firstIn`**).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Bad

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs Pi1.Sound.Rate
open Membership.Completeness (FComp evalAt fwdF evalAt_bind evalAt_fwdF)

/-- **The first call's input of Keccak-256 over a message of at least a block**: its first `136` bytes XORed into
the zero state's rate. -/
def firstIn (data : Spec.Bytes) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 17 then
    Keccak.lane (Vector.replicate 25 0) i ^^^ littleEndianLane (data.take rate) i
  else Keccak.lane (Vector.replicate 25 0) i

/-- **The first forward input** of Keccak-256 over at least a block is `firstIn`. -/
theorem fwdLog_keccak_head (g : KeccakState → KeccakState) (data : Spec.Bytes) (hd : 136 ≤ data.length)
    (t : List ℕ) : (fwdLog g (Spec.keccakStateWith fwdF data) t).head? = some (firstIn data) := by
  unfold Spec.keccakStateWith
  obtain ⟨k, hk⟩ : ∃ k, data.length / rate = k + 1 :=
    ⟨data.length / rate - 1, by have : 1 ≤ data.length / rate := Nat.div_pos hd (by decide); omega⟩
  rw [hk, absorbWith, fwdLog_bind]
  unfold absorbBlockWith
  rw [fwdLog_fwdF]
  rfl

theorem lane_firstIn (data : Spec.Bytes) (i : ℕ) (hi : i < 17) :
    Keccak.lane (firstIn data) i = littleEndianLane (data.take rate) i := by
  unfold firstIn Keccak.lane
  generalize data.take rate = pb
  simp [hi, show i < 25 by omega]

/-- **The first input's rate holds the first block.** -/
theorem rateBytes_firstIn {data : Spec.Bytes} (hd : 136 ≤ data.length) :
    Spec.rateBytes (firstIn data) = data.take 136 := by
  have hlen : (data.take rate).length = 8 * 17 := by
    rw [List.length_take]
    have : rate = 136 := rfl
    omega
  have h1 : (List.range 17).map (Keccak.lane (firstIn data)) =
      List.ofFn fun i : Fin 17 ↦ littleEndianLane (data.take rate) i := by
    refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact lane_firstIn data i (by simpa using h1)
  have h2 : Spec.rateBytes (firstIn data) =
      LeanVM.RpmVcv.lanesBytes ((List.range 17).map (Keccak.lane (firstIn data))) := by
    unfold Spec.rateBytes LeanVM.RpmVcv.lanesBytes
    rw [List.flatMap_map]
  rw [h2, h1, LeanVM.RpmVcv.lanesBytes_ofFn_leLane _ _ hlen]
  rfl

/-- **The first input's first challenge**: the message's bytes `8 … 32`, read as a scalar. -/
theorem p0Of_firstIn {data : Spec.Bytes} (hd : 136 ≤ data.length) :
    p0Of (firstIn data) = scalarOfBytes ((data.drop 8).take 24) := by
  unfold p0Of challengeAt
  rw [rateBytes_firstIn hd]
  simp [List.drop_take, List.take_take]

attribute [local irreducible] pcsKit Common.absorb kitAt

/-- **A sponge over at least one block is a chain of calls**, its first call the sponge's first input
(`sponge_chain` with the head). -/
theorem sponge_chain_hd (g : KeccakState → KeccakState) :
    ∀ (s : PcsUse.SpSt) (bs : List (Common.DigestBytes320 × Common.KRest320)), bs ≠ [] →
      ∃ (n : ℕ) (x : ℕ → KeccakState), n + 1 = bs.length ∧ (∀ i ≤ n, x i ∈ spongeInputs g s bs) ∧
        capOf (x 0) = s.2 ∧ (∀ i < n, capOf (x (i + 1)) = capOf (g (x i))) ∧
        spongeEnd g s bs = pcsKit.state (g (x n)) ∧ (spongeInputs g s bs).head? = some (x 0)
  | _, [], h => absurd rfl h
  | s, [B], _ => by
    refine ⟨0, fun _ ↦ pcsKit.state.symm (Common.absorb s B), rfl, fun i _ ↦ ?_, ?_, fun i hi ↦ absurd hi
      (Nat.not_lt_zero i), ?_, ?_⟩
    · rw [spongeInputs_cons]; exact List.mem_cons_self ..
    · rw [capOf_symm, absorb_snd]
    · rw [spongeEnd_cons, spongeEnd_nil, kitAt_eq]
    · rw [spongeInputs_cons]; rfl
  | s, B :: B' :: bs, _ => by
    obtain ⟨n, x, hn, hmem, h0, hstep, hend, -⟩ := sponge_chain_hd g (kitAt g (Common.absorb s B)) (B' :: bs)
      (List.cons_ne_nil _ _)
    let x' : ℕ → KeccakState := fun
      | 0 => pcsKit.state.symm (Common.absorb s B)
      | i + 1 => x i
    refine ⟨n + 1, x', by simp [hn], fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, ?_, ?_⟩
    · rw [spongeInputs_cons]
      rcases i with _ | i
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hmem i (by omega))
    · show capOf (pcsKit.state.symm (Common.absorb s B)) = s.2
      rw [capOf_symm, absorb_snd]
    · rcases i with _ | i
      · show capOf (x 0) = capOf (g (pcsKit.state.symm (Common.absorb s B)))
        rw [h0]
        unfold capOf
        rw [kitAt_eq]
      · exact hstep i (by omega)
    · rw [spongeEnd_cons]
      exact hend
    · rw [spongeInputs_cons]; rfl

/-- **Keccak-256's state over a function is the end of its chain of calls** (`keccakStateWith_chain`), the chain's
first call `firstIn`. -/
theorem keccakStateWith_chain_hd (g : KeccakState → KeccakState) (data : Spec.Bytes) (hd : 136 ≤ data.length)
    (t : List ℕ) :
    ∃ (n : ℕ) (x : ℕ → KeccakState), 0 < n ∧ (∀ i ≤ n, x i ∈ fwdLog g (Spec.keccakStateWith fwdF data) t) ∧
      capOf (x 0) = capZero ∧ (∀ i < n, capOf (x (i + 1)) = capOf (g (x i))) ∧
      Id.run (Spec.keccakStateWith (fun z ↦ pure (g z)) data) = g (x n) ∧ x 0 = firstIn data := by
  have hhead := fwdLog_keccak_head g data hd t
  have hlen : (pcsKit.pad.pad (data ++ [keccakTag])).length = data.length / 136 + 1 := by
    rw [pcsKit_pad, Common.padding320_pad_length, Common.tagSplit_concat (by decide)]
  have hF : Spec.keccakStateWith fwdF data =
      pcsKit.state.symm <$> Common.absorbAll kitF pcsKit.iv (pcsKit.pad.pad (data ++ [keccakTag])) :=
    keccakStateWith_eq_kit fwdF data
  have hI : Spec.keccakStateWith (fun z ↦ (pure (g z) : Id KeccakState)) data =
      pcsKit.state.symm <$> Common.absorbAll (fun y ↦ pcsKit.state <$> (pure (g (pcsKit.state.symm y)) : Id _))
        pcsKit.iv (pcsKit.pad.pad (data ++ [keccakTag])) :=
    keccakStateWith_eq_kit _ data
  rw [hF] at hhead
  generalize pcsKit.pad.pad (data ++ [keccakTag]) = bs at hlen hF hI hhead
  have hne : bs ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen
  obtain ⟨n, x, hn, hmem, h0, hstep, hend, hx0⟩ := sponge_chain_hd g pcsKit.iv bs hne
  have hId : ∀ (s : PcsUse.SpSt) (cs : List (Common.DigestBytes320 × Common.KRest320)),
      Id.run (Common.absorbAll (fun y ↦ pcsKit.state <$> (pure (g (pcsKit.state.symm y)) : Id _)) s cs) =
        spongeEnd g s cs := by
    intro s cs
    induction cs generalizing s with
    | nil => rfl
    | cons B cs ih =>
      rw [absorbAll_cons, spongeEnd_cons, ← ih, kitAt_eq]
      rfl
  obtain ⟨-, hlog⟩ := absorbAll_kitF g pcsKit.iv bs t
  have h2 : 2 ≤ bs.length := by
    rw [hlen]
    have := Nat.div_pos hd (by norm_num : 0 < 136)
    omega
  rw [fwdLog_map, hlog, hx0] at hhead
  refine ⟨n, x, by omega, fun i hi ↦ ?_, ?_, hstep, ?_, Option.some.inj hhead⟩
  · rw [hF, fwdLog_map, hlog]
    exact hmem i hi
  · rw [h0, capZero_eq]
  · rw [hI]
    show pcsKit.state.symm (Id.run (Common.absorbAll _ pcsKit.iv bs)) = _
    rw [hId, hend, Equiv.symm_apply_apply]

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.keccakStateWith_chain_hd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.keccakStateWith_chain_hd

/-- info: 'Pi1.Complete.Bad.p0Of_firstIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.p0Of_firstIn
