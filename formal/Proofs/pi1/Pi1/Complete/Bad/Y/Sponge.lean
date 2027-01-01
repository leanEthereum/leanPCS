-- New here: a sponge chain's first input holds the message's first block.
module

public import Pi1.Complete.Bad.Chain.Sponge
public import Pi1.Complete.Bad.Bus.Main
public import Pi1.Complete.Bad.Y.Edge

/-!
# A sponge chain's first input

The chain's sponge over at least `136` bytes is a chain of calls (`sponge_chain_hd`); its first call's input is the
first block XORed into the zero state (**`firstIn`**, `absorbBlockWith`), the first of the forward inputs
(`fwdLog_sponge_head`), so the chain's `x_0` (**`spongeStateWith_chain_hd`**). Its rate holds the block
(`rateBytes_firstIn`), so its first challenge is the message's bytes `16 … 40` read as a scalar (**`p0Of_firstIn`**).
-/

@[expose] public section

namespace Pi1.Complete.Bad

open LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanPcs.Protocol LeanPcs.Field LeanVM.Protocol
open LeanVM.Semantics (KeccakState)
open Spec.Pi1 PcsUse.Rate
open PcsUse.Honest (FComp evalAt fwdF evalAt_bind evalAt_fwdF)

/-- **The first call's input of the chain's sponge over a message of at least a block**: its first `136` bytes XORed
into the zero state's rate. -/
def firstIn (data : Spec.Bytes) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 17 then
    LeanVM.Semantics.Keccak.lane (Vector.replicate 25 0) i ^^^ littleEndianLane (data.take rate) i
  else LeanVM.Semantics.Keccak.lane (Vector.replicate 25 0) i

/-- **The first forward input** of the chain's sponge over at least a block is `firstIn`. -/
theorem fwdLog_sponge_head (g : KeccakState → KeccakState) (data : Spec.Bytes) (hd : 136 ≤ data.length)
    (t : List ℕ) :
    (fwdLog g (Spec.Chain.spongeStateWith fwdF Spec.Chain.chainDomain data) t).head? = some (firstIn data) := by
  unfold Spec.Chain.spongeStateWith
  obtain ⟨k, hk⟩ : ∃ k, data.length / rate = k + 1 :=
    ⟨data.length / rate - 1, by have : 1 ≤ data.length / rate := Nat.div_pos hd (by decide); omega⟩
  rw [hk, Spec.Chain.spongeAbsorbWith, fwdLog_bind]
  unfold absorbBlockWith
  rw [fwdLog_fwdF]
  rfl

theorem lane_firstIn (data : Spec.Bytes) (i : ℕ) (hi : i < 17) :
    LeanVM.Semantics.Keccak.lane (firstIn data) i = littleEndianLane (data.take rate) i := by
  unfold firstIn LeanVM.Semantics.Keccak.lane
  generalize data.take rate = pb
  simp [hi, show i < 25 by omega]

/-- **The first input's rate holds the first block.** -/
theorem rateBytes_firstIn {data : Spec.Bytes} (hd : 136 ≤ data.length) :
    Spec.rateBytes (firstIn data) = data.take 136 := by
  have hlen : (data.take rate).length = 8 * 17 := by
    rw [List.length_take]
    have : rate = 136 := rfl
    omega
  have h1 : (List.range 17).map (LeanVM.Semantics.Keccak.lane (firstIn data)) =
      List.ofFn fun i : Fin 17 ↦ littleEndianLane (data.take rate) i := by
    refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact lane_firstIn data i (by simpa using h1)
  have h2 : Spec.rateBytes (firstIn data) =
      LeanVM.RpmVcv.lanesBytes ((List.range 17).map (LeanVM.Semantics.Keccak.lane (firstIn data))) := by
    unfold Spec.rateBytes LeanVM.RpmVcv.lanesBytes
    rw [List.flatMap_map]
  rw [h2, h1, LeanVM.RpmVcv.lanesBytes_ofFn_leLane _ _ hlen]
  rfl

/-- **The first input's first challenge**: the message's bytes `16 … 40`, read as a scalar. -/
theorem p0Of_firstIn {data : Spec.Bytes} (hd : 136 ≤ data.length) :
    p0Of (firstIn data) = scalarOfBytes ((data.drop 16).take 24) := by
  unfold p0Of challengeAt
  rw [rateBytes_firstIn hd]
  simp [List.drop_take, List.take_take, stateBytes]

attribute [local irreducible] pcsKit Common.absorb kitAt

/-- **A sponge over at least one block is a chain of calls**, its first call the sponge's first input. -/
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

/-- **The chain sponge's state over a function is the end of its chain of calls**, the chain's first call `firstIn`. -/
theorem spongeStateWith_chain_hd (g : KeccakState → KeccakState) (data : Spec.Bytes) (hd : 136 ≤ data.length)
    (t : List ℕ) :
    ∃ (n : ℕ) (x : ℕ → KeccakState), 0 < n ∧
      (∀ i ≤ n, x i ∈ fwdLog g (Spec.Chain.spongeStateWith fwdF Spec.Chain.chainDomain data) t) ∧
      capOf (x 0) = capZero ∧ (∀ i < n, capOf (x (i + 1)) = capOf (g (x i))) ∧
      Id.run (Spec.Chain.spongeStateWith (fun z ↦ pure (g z)) Spec.Chain.chainDomain data) = g (x n) ∧
        x 0 = firstIn data := by
  have hhead := fwdLog_sponge_head g data hd t
  have hlen : (pcsKit.pad.pad (data ++ [chainTag])).length = data.length / 136 + 1 := by
    rw [pcsKit_pad, Common.padding320_pad_length, Common.tagSplit_concat (by decide)]
  have hF : Spec.Chain.spongeStateWith fwdF Spec.Chain.chainDomain data =
      pcsKit.state.symm <$> Common.absorbAll kitF pcsKit.iv (pcsKit.pad.pad (data ++ [chainTag])) :=
    PcsUse.TranscriptChain.spongeStateWith_eq_kit fwdF (by decide) data
  have hI : Spec.Chain.spongeStateWith (fun z ↦ (pure (g z) : Id KeccakState)) Spec.Chain.chainDomain data =
      pcsKit.state.symm <$> Common.absorbAll (fun y ↦ pcsKit.state <$> (pure (g (pcsKit.state.symm y)) : Id _))
        pcsKit.iv (pcsKit.pad.pad (data ++ [chainTag])) :=
    PcsUse.TranscriptChain.spongeStateWith_eq_kit _ (by decide) data
  rw [hF] at hhead
  generalize pcsKit.pad.pad (data ++ [chainTag]) = bs at hlen hF hI hhead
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
