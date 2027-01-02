module

public import Pi1.Proof.KnowledgeBound
public import Pi1.Proof.KnowledgeObs
public import Pi1.Proof.KnowledgePoints
public import Pi1.Proof.KnowledgeRecorded
public import Pi1.Proof.RecordEq
public import Pi1.Proof.SetupFits
import PcsUse.Frame
public import Pi1.Proof.KnowledgeArith
public import Pi1.Proof.KnowledgeParts

/-!
# π1's knowledge soundness

π1's instance of the chain (`parts`) has its rounds and their layout, the chain program at each root of `F`, which the
verifier is observationally (`verify_obsEq` with `bus_same` and `combine_same`), the round-by-round argument at the
reference root (`rbr`) and the link (`link_of`). With the counts (`counts_le`), the verifier's calls
(`verifierCost_of`) and the arithmetic (`arith_le`, `chainBound_le`), **`knowledgeSoundness`** is
`Security.Pi1.KnowledgeSoundness` at the verifier reading of π1's extractor. At each fixed permutation the recorded
reading accepts only with the verifier reading's claims (`RecordRefines`), which gives
**`recordedKnowledgeSoundness`** (`recorded_of_refines`).
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open Spec LeanVM.Parameters Spec.Pi1 Pi1.Statement Finset Security Security.Pi1 Pi1.Proof.FiatShamir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Pi2.Rounds (RoundSpec)
open Spec.VerifierCircuit (Circuit)

theorem placed_aligned (stack start : ℕ) (sizes : List ℕ) (k : ℕ) :
    2 ^ (place stack start sizes).1[k]!.vars ∣ (place stack start sizes).1[k]!.offset := by
  rcases place_getElem! stack start sizes k with ⟨-, h, -⟩ | h
  · rw [h]
    exact place_aligned stack start sizes k
  · rw [h]
    exact dvd_zero _

/-- **Each column of π1's layout is aligned to its size.** -/
theorem allColumns_aligned (c : Circuit) (bytecode : List UInt64) (root : Bytes) {column : Column}
    (h : column ∈ allColumns (layoutOf c bytecode root)) : 2 ^ column.vars ∣ column.offset := by
  have hfrom {column : Column} (h : ColumnFrom c bytecode column) : 2 ^ column.vars ∣ column.offset := by
    rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, -, rfl⟩ <;> exact placed_aligned _ _ _ k
  have hT := columnsAtT_from c bytecode root (column := column)
  simp only [allColumns, layoutOf_raw, layoutOf_records, layoutOf_bytecode, layoutOf_pack, List.mem_append,
    List.mem_cons] at h
  rcases h with ((h | h) | rfl | h) | rfl | rfl | h
  · exact hfrom (hT h)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    obtain ⟨hb, -, hcut⟩ := bWords_fits (packs := packsOf c) (three_le_log_forCalls _)
    change 2 ^ ((packsOf c).log + 4) ∣ (packsOf c).bWords + l <<< ((packsOf c).log + 4)
    rw [Nat.shiftLeft_eq, hb]
    exact dvd_add (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (by simp only [Keccak.Packs.callVars] at hcut; omega)) _)
      (Dvd.intro_left _ rfl)
  · exact placed_aligned _ _ _ _
  · obtain ⟨l, hl, h⟩ := List.mem_flatten.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact hfrom (limbs_c1_columnFrom c bytecode h)
  · exact placed_aligned _ _ _ _
  · exact placed_aligned _ _ _ _
  · exact hfrom (limbs_c1_columnFrom c bytecode h)

variable {m : Protocol} {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
  {serialize : Array UInt64 → Option (Bytes × LeanVM.Protocol.Verifier.BytecodeClaim)}

/-- π1's verifier is its chain program, in every lawful monad. -/
theorem obsEq_prog {root : Bytes} {s : Setup} (hnew : Setup.new c bytecode shape root = some s)
    (hfits : SetupFits s) (pi : Bytes) (n : Type → Type) [Monad n] [LawfulMonad n] :
    ObsEq (m := n) (Spec.Pi1.verify s.layout (Spec.Record.publicWords pi))
      (runW (prog s (Spec.Record.publicWords pi)) chainLayout) := by
  refine verify_obsEq hfits
    (fun ports draws ↦ by simpa using bus_same (m₁ := Id) (m₂ := n) s.layout s.layout.fixed ports draws)
    (fun b rb a rho bytecode point ↦ combine_same b rb a rho bytecode point) (fun _ h ↦ ?_)
    (fun ports draws _ hb ↦ bus_points s.layout ports draws hfits.fits hb) (packs_log_of_new hnew) _ ?_
  · obtain ⟨-, -, -, rfl⟩ := setup_new c bytecode hnew
    rw [setupOf_layout] at h
    exact allColumns_aligned c bytecode root h
  · rw [Spec.Record.publicWords, List.length_map, List.length_range]
    rfl

theorem chainLayout_fits (L : Layout) : chainLayout.Fits (roundsOf L) := fun j hj ↦ by
  refine ⟨Nat.zero_le _, ?_⟩
  rw [← List.getD_eq_getElem _ ⟨false, 0, 0⟩, count_roundsOf L hj]
  simp only [chainLayout]
  split_ifs <;> rfl

theorem reduce_eq (h : IsPi1 m c bytecode shape) (root : Root) (iv : Bytes) (i : Input) (stream : Bytes) :
    (·.map Vector.toList) <$> m.reduce .verifier Rpm.queryPermutation iv root i stream =
      claimsWith Rpm.queryPermutation (setupAt c bytecode shape root).layout iv i.toList stream := by
  obtain ⟨s, hnew, -, -, -, hred, -⟩ := h.setup root
  obtain rfl := setupAt_eq c bytecode shape hnew
  exact hred iv i stream

/-- **π1's instance of the chain.** -/
noncomputable def parts (h : IsPi1 m c bytecode shape)
    (hcc : CircuitCorrect m.program m.capacity (VerifierCircuit.Statement.satisfied m.program c) serialize)
    (hsz : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      SizesFit s shape)
    (hF : Fits c (setupAt c bytecode shape refRoot)) :
    Parts m (fun root ↦ (setupAt c bytecode shape root).layout)
      (extractor LeanPcs.pcsExtractor c bytecode shape serialize (witnessOf c)) where
  rounds := roundsOf (setupAt c bytecode shape refRoot).layout
  layout := chainLayout
  prog root i := prog (setupAt c bytecode shape root) (Spec.Record.publicWords i.toList)
  prog_rounds _ _ := rfl
  fits := chainLayout_fits _
  obs root i := by
    obtain ⟨s, hnew, hfits, -⟩ := h.setup root
    obtain rfl := setupAt_eq c bytecode shape hnew
    exact obsEq_prog hnew hfits _ _
  shapes := shapesOf (setupAt c bytecode shape refRoot).layout
  R := rbr c _ hF
  link root i stream log done tl hlen hround _ hzero hclaims hfixed hno :=
    link_of h hcc hsz hF hF.fits root i stream log done tl hlen hround hzero hclaims hfixed hno

/-- **π1 is knowledge sound** at the verifier reading, with the extractor that decodes the cells with their witness. -/
theorem knowledgeSoundness (h : IsPi1 m c bytecode shape)
    (hcc : CircuitCorrect m.program m.capacity (VerifierCircuit.Statement.satisfied m.program c) serialize)
    (hsz : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      SizesFit s shape)
    (hcommit : LeanPcs.Zk.Masked.Calls.commitCost m.fixedShape ≤ 2 ^ 30)
    (hopen : LeanPcs.Zk.Masked.Calls.openCost LeanVM.Prover.grindTries m.fixedShape ≤ 2 ^ 32) :
    KnowledgeSoundness m .verifier (extractor LeanPcs.pcsExtractor c bytecode shape serialize (witnessOf c)) := by
  obtain ⟨s₀, hnew₀, hfits₀, hshape₀, -⟩ := h.setup refRoot
  obtain rfl := setupAt_eq c bytecode shape hnew₀
  have hF : Fits c (setupAt c bytecode shape refRoot) := Fits.of h.wellFormed hnew₀ hfits₀
  have hsz₀ := hsz refRoot _ hnew₀
  have hivLen (root : Root) : (ivInput c shape root).length + 1 ≤ 136 * 2 ^ 10 := by
    have := hsz₀.shape
    simp only [ivInput, List.length_append, LeanPcs.length_digestBytes, Spec.keccak256,
      Spec.keccak256With, Id.run_map, LeanVM.Protocol.KeccakHash.digestBytes_length]
    simp [ascii]
    omega
  have hv := verifierCost_of (reduce_eq h) (parts h hcc hsz hF) (ivInput := ivInput c shape) h.iv hivLen
  have hQv : 2 ^ 10 + 1 + roundsCost chainLayout 0 (roundsOf (setupAt c bytecode shape refRoot).layout) ≤ 2 ^ 20 := by
    have := roundsCost_roundsOf _ hsz₀.bytecode hsz₀.rounds
    omega
  have hs : Spec.LeanPcs.ValidSize m.fixedShape := hshape₀ ▸ hsz₀.valid 2 (by norm_num)
  refine knowledgeSoundness_of (reduce_eq h) hv (parts h hcc hsz hF) (listBound _ _)
    (fun j hj st p mm hp ↦ counts_le hF hj st p mm hp) hs hcommit hopen fun Q _ ↦ ?_
  rw [show (parts h hcc hsz hF).rounds = roundsOf (setupAt c bytecode shape refRoot).layout from rfl,
    show (parts h hcc hsz hF).layout = chainLayout from rfl]
  have h1 := arith_le hQv le_rfl le_rfl hs.2 Q
  have h2 := chainBound_le (L := listsOf) (B := fun j ↦ roundError (setupAt c bytecode shape refRoot) j * 2 ^ 896)
    (n := (roundsOf (setupAt c bytecode shape refRoot).layout).length)
    (by rw [length_roundsOf]; exact chainSum_roundError _ hsz₀.numerator)
    (by have := hsz₀.rounds; have := tables_length_le (setupAt c bytecode shape refRoot).layout.packs
        rw [length_roundsOf]; omega) (2 ^ 40 + Q + (2 ^ 10 + 1 +
      roundsCost chainLayout 0 (roundsOf (setupAt c bytecode shape refRoot).layout)))
  linarith

/-- **π1 is knowledge sound at the recorded reading**, where its recording refines its verifier. -/
theorem recordedKnowledgeSoundness (h : IsPi1 m c bytecode shape)
    (hcc : CircuitCorrect m.program m.capacity (VerifierCircuit.Statement.satisfied m.program c) serialize)
    (hsz : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      SizesFit s shape)
    (hcommit : LeanPcs.Zk.Masked.Calls.commitCost m.fixedShape ≤ 2 ^ 30)
    (hopen : LeanPcs.Zk.Masked.Calls.openCost LeanVM.Prover.grindTries m.fixedShape ≤ 2 ^ 32) :
    KnowledgeSoundness m .recorded (extractor LeanPcs.pcsExtractor c bytecode shape serialize (witnessOf c)) := by
  refine recorded_of_refines
    (fun σ root i stream ↦ Id.run (claimsWith (idPerm σ) (setupAt c bytecode shape root).layout
      (Id.run (Spec.Chain.chainStateWith (idPerm σ) (ivInput c shape root))) i.toList stream))
    (fun σ root i stream ↦ Id.run ((Spec.Inner.record (setupAt c bytecode shape root).layout).runWith (idPerm σ)
      (Id.run (Spec.Chain.chainStateWith (idPerm σ) (ivInput c shape root))) i.toList stream))
    (fun σ root i stream ↦ ?_) (fun σ root i stream ↦ ?_) (fun σ root i stream cl hcl ↦ ?_)
    (knowledgeSoundness h hcc hsz hcommit hopen)
  all_goals obtain ⟨s, hnew, hfits, -, -, hred, hrecd⟩ := h.setup root
  all_goals obtain rfl := setupAt_eq c bytecode shape hnew
  · rw [Protocol.claimsWith, map_bind, h.iv, atPerm_bind, atPerm_chainStateWith, pure_bind]
    simp only [hred]
    exact atPerm_claimsWith σ (obsEq_prog hnew hfits _) _ _
  · rw [Protocol.claimsWith, map_bind, h.iv, atPerm_bind, atPerm_chainStateWith, pure_bind]
    simp only [hrecd]
    exact atPerm_runWith σ _ _ _ _
  · exact Record.recordRefines (Record.fixed_length_of_new hnew) σ _ _ _ cl hcl

end Pi1.Proof.Knowledge

end
