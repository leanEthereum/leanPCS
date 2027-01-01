module

public import Security.Recursion
import PcsUse.Frame

/-!
# Lists of claims and their hashes

Concatenated claim hashes take `40` bytes each (`length_flatten_claimHash`, `claimHash_length_mem`), and declared
hashes that spell a prefix then a list's hashes split there (`split_hashes`). An `h40` collision: a statement equal to
the contract's with different `h40` inputs (`h40Inputs_statement`), or two different claim lists with one list of hashes
(`exists_pair_of_map_eq`, `h40Inputs_of_map_eq`).
-/

@[expose] public section

namespace Chain

open OracleComp Spec LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Field
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open Security.Recursion

/-! ## Lists of claims and their hashes -/

/-- The concatenated claim hashes take `40` bytes each. -/
theorem length_flatten_claimHash (L : List Bytes) : (L.map Spec.Frame.claimHash).flatten.length = 40 * L.length := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [List.map_cons, List.flatten_cons, List.length_append, ih, PcsUse.length_claimHash, List.length_cons]
    ring

/-- Every mapped claim hash has `40` bytes. -/
theorem claimHash_length_mem {L : List Bytes} : ∀ h ∈ L.map Spec.Frame.claimHash, h.length = 40 := by
  intro h hh
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hh
  exact PcsUse.length_claimHash c

/-- **Two claim lists of one list of hashes**: different, a pair at one place differs with one hash. -/
theorem exists_pair_of_map_eq : ∀ {L M : List Bytes}, L.map Spec.Frame.claimHash = M.map Spec.Frame.claimHash →
    L ≠ M → ∃ p ∈ L.zip M, p.1 ≠ p.2 ∧ Spec.Frame.claimHash p.1 = Spec.Frame.claimHash p.2
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: L, y :: M, h, hne => by
    simp only [List.map_cons, List.cons.injEq] at h
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨p, hp, h1, h2⟩ := exists_pair_of_map_eq h.2 fun he ↦ hne (by rw [he])
      exact ⟨p, by simp [hp], h1, h2⟩
    · exact ⟨(x, y), by simp, hxy, h.1⟩

/-- **The declared hashes split**: if they spell `X` then `own`'s hashes, the last `|own|` declared claims have
`own`'s hashes and those before spell `X`. -/
theorem split_hashes {D own : List Bytes} {X : Bytes}
    (h : (D.map Spec.Frame.claimHash).flatten = X ++ (own.map Spec.Frame.claimHash).flatten) :
    (D.drop (D.length - own.length)).map Spec.Frame.claimHash = own.map Spec.Frame.claimHash ∧
      ((D.take (D.length - own.length)).map Spec.Frame.claimHash).flatten = X := by
  have hl := congrArg List.length h
  rw [List.length_append, length_flatten_claimHash, length_flatten_claimHash] at hl
  have hge : own.length ≤ D.length := by omega
  rw [← List.take_append_drop (D.length - own.length) D, List.map_append, List.flatten_append] at h
  have hlen : ((D.drop (D.length - own.length)).map Spec.Frame.claimHash).flatten.length =
      (own.map Spec.Frame.claimHash).flatten.length := by
    rw [length_flatten_claimHash, length_flatten_claimHash, List.length_drop]
    congr 1
    omega
  obtain ⟨h1, h2⟩ := List.append_inj' h hlen
  exact ⟨PcsUse.flatten_inj (n := 40) (by decide) claimHash_length_mem claimHash_length_mem h2, h1⟩

/-! ## The `h40` inputs' collisions -/

/-- **A statement collision**: if the declared claims' `pcs_statement` is the one π2's contract returns but the two
`h40` inputs differ, the statement's pair in `h40Inputs` is a collision. -/
theorem h40Inputs_statement {inst : Spec.Pi2.Instance} {reduced : Spec.Pi2.Reduced} {declared innerClaims : List Bytes}
    (hst : Spec.Frame.pcsStatement declared = statementOf inst reduced)
    (hin : Spec.Frame.statementInput (declared.map Spec.Frame.claimHash) ≠
      Spec.Frame.statementInput (reduced.hashes ++ (inst.claims reduced).map Spec.Frame.claimHash)) :
    ∃ c ∈ h40Inputs inst reduced declared innerClaims, H40Collision c := by
  refine ⟨(Spec.Frame.statementTag, Spec.Frame.statementInput (declared.map Spec.Frame.claimHash),
    Spec.Frame.statementInput (reduced.hashes ++ (inst.claims reduced).map Spec.Frame.claimHash)), List.mem_cons_self,
    hin, ?_⟩
  show Spec.Frame.h40 Spec.Frame.statementTag (Spec.Frame.statementInput (declared.map Spec.Frame.claimHash)) =
    Spec.Frame.h40 Spec.Frame.statementTag
      (Spec.Frame.statementInput (reduced.hashes ++ (inst.claims reduced).map Spec.Frame.claimHash))
  rw [← Spec.Frame.pcsStatement_eq, hst]
  rfl

/-- **A claim collision**: two claim lists with one list of hashes, different, whose places are among the pairs
`h40Inputs` compares (a declared claim against the first proof's hashed claim or π2's own claim at its place), give a
collision. -/
theorem h40Inputs_of_map_eq {inst : Spec.Pi2.Instance} {reduced : Spec.Pi2.Reduced}
    {declared innerClaims L M : List Bytes}
    (hLM : L.map Spec.Frame.claimHash = M.map Spec.Frame.claimHash) (hne : L ≠ M)
    (hsub : ∀ p ∈ L.zip M, p ∈ (declared.take (declared.length - (inst.claims reduced).length)).zip
        (innerClaims.take reduced.hashes.length) ++
      (declared.drop (declared.length - (inst.claims reduced).length)).zip (inst.claims reduced)) :
    ∃ c ∈ h40Inputs inst reduced declared innerClaims, H40Collision c := by
  obtain ⟨p, hp, hpne, heq⟩ := exists_pair_of_map_eq hLM hne
  exact ⟨(Spec.Frame.claimTag, p.1, p.2), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hsub p hp, rfl⟩), hpne, heq⟩

end Chain

end
