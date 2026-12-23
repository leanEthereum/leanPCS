-- New here: the honest frame accepted at a function, off a degenerate first challenge.
module

public import Membership.Completeness.Run

/-!
# The honest frame is accepted

**`honest_accepts`**: at any function `g` for the permutation, with any coins, every proof the honest prover makes
(`proveWith`, deployed index) of a statement it has a witness for (its key naming a PIOP contract with no `piop_key`)
gives a frame that the frame check at `g` accepts (`accId`), unless the frame's first challenge is degenerate
(`GoodAlpha`), given the algebra (`SatHonest`, `ConsistentHonest`) and the evaluated `wiringCheck`:

* the frame parses back tO the statement and the prover's stream (`parse_honest`), so the PIOP contract runs the
  prover's reduction and returns its claims (`verifyWith_spec`, `chalsWith_honest`);
* the claims hold of the committed words (`Membership.Completeness.Claims`: `W`, the index, `T` read as F1's messages,
  `T`'s message consistent off `alphaBad`), so each opening is accepted (`verifyBytes_honest`);
* the statement the contract returns is the frame's.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

namespace Membership.Completeness

open LeanVM LeanVM.Parameters LeanVM.Semantics Spec Spec.Membership

attribute [local irreducible] Spec.Membership.membershipBuilder Spec.Membership.membership

/-! ## Bytes -/

theorem toWords_toList (n : ℕ) (A : Array K) : (toWords n A).toList = (List.range (2 ^ n)).map fun i ↦ A.getD i 0 := by
  apply List.ext_getElem <;> simp [toWords]

theorem keccak256_length (d : Bytes) : (keccak256 d).length = 32 := by
  simp [keccak256, Spec.keccak256With, Membership.Contract.length_digestBytes]

theorem pair_length (a b : Bytes) : (Spec.Membership.pair a b).length = 32 := keccak256_length _

theorem foldl_pair_length {α : Type} (f : Bytes → α → Bytes) (hf : ∀ n a, (f n a).length = 32) :
    ∀ (l : List α) (init : Bytes), init.length = 32 → (l.foldl f init).length = 32
  | [], _, h => h
  | a :: l, _, _ => foldl_pair_length f hf l _ (hf _ a)

theorem root_length (w : Witness) : w.root.length = 32 := by
  unfold Witness.root
  refine foldl_pair_length _ (fun n a ↦ ?_) _ _ (pair_length _ _)
  obtain ⟨sib, i⟩ := a
  dsimp only
  split <;> exact pair_length _ _

/-- **The honest PIOP input parses back** tO the statement and the prover's stream. -/
theorem parse_honest (key y root wR tR : Bytes) (wo tO x c sum nU nV : E) (hk : key.length = 32)
    (hy : y.length = 32) (hr : root.length = 32) (hw : wR.length = 40) (ht : tR.length = 40) :
    let input := (32 :: 64 :: (key ++ (y ++ root))) ++
      (wR ++ tR ++ ([wo, tO] ++ [x, c, sum, nU, nV]).flatMap elementBytes)
    input.length = inputLen ∧ input.take 2 = [32, 64] ∧
      parseInput input = (⟨y, root, key⟩, [(rootHalves wR).1, (rootHalves wR).2, wo, (rootHalves tR).1,
        (rootHalves tR).2, tO, x, c, sum, nU, nV]) := by
  intro input
  set F : Bytes := ([wo, tO] ++ [x, c, sum, nU, nV]).flatMap elementBytes with hF
  have hFl : F.length = 168 := by simp [hF, Base.Keccak.length_elementBytes]
  have hpre : (32 :: 64 :: (key ++ (y ++ root))).length = 98 := by simp [hk, hy, hr]
  refine ⟨by simp [input, hk, hy, hr, hw, ht, inputLen], rfl, ?_⟩
  have hdrop : ∀ j, input.drop (98 + j) = (wR ++ tR ++ F).drop j := fun j ↦ by
    rw [← hpre, ← List.drop_drop, List.drop_left]
  have hroot0 : (input.drop (98 + 40 * 0)).take 40 = wR := by
    rw [hdrop, Nat.mul_zero, List.drop_zero, List.append_assoc, List.take_left' hw]
  have hroot1 : (input.drop (98 + 40 * 1)).take 40 = tR := by
    rw [hdrop, Nat.mul_one, List.append_assoc, List.drop_left' hw, List.take_left' ht]
  have hsc : ∀ i (hi : i < 7), elementOfBytes ((input.drop (178 + 24 * i)).take 24) =
      ([wo, tO] ++ [x, c, sum, nU, nV])[i]'(by simpa using hi) := fun i hi ↦ by
    rw [show 178 + 24 * i = 98 + (80 + 24 * i) by omega, hdrop, show 80 + 24 * i = (wR ++ tR).length + 24 * i by
      simp [hw, ht], ← List.drop_drop, List.drop_left]
    exact Membership.Soundness.element_flatMap _ i (by simpa using hi)
  have hst : ((input.drop 34).take 32 = y) ∧ ((input.drop 66).take 32 = root) ∧ ((input.drop 2).take 32 = key) := by
    have e1 : input = ([32, 64] ++ key) ++ (y ++ (root ++ (wR ++ tR ++ F))) := by simp [input, hF]
    have e2 : input = ([32, 64] ++ key ++ y) ++ (root ++ (wR ++ tR ++ F)) := by simp [input, hF]
    have e3 : input = [32, 64] ++ (key ++ (y ++ root ++ (wR ++ tR ++ F))) := by simp [input, hF]
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, List.drop_left' (by simp [hk]), List.take_left' hy]
    · rw [e2, List.drop_left' (by simp [hk, hy]), List.take_left' hr]
    · rw [e3, List.drop_left' (by rfl), List.take_left' hk]
  unfold parseInput
  simp only [hroot0, hroot1, hst.1, hst.2.1, hst.2.2]
  have h0 := hsc 0 (by omega)
  have h1 := hsc 1 (by omega)
  have h2 := hsc 2 (by omega)
  have h3 := hsc 3 (by omega)
  have h4 := hsc 4 (by omega)
  have h5 := hsc 5 (by omega)
  have h6 := hsc 6 (by omega)
  simp only [Nat.mul_zero, Nat.add_zero] at h0
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, Function.comp,
    List.cons_append, List.nil_append]
  rw [h0, h1]
  norm_num at h2 h3 h4 h5 h6 ⊢
  rw [h2, h3, h4, h5, h6]
  simp

/-! ## The reduction of the honest stream -/

/-- **What the verifier's success says**: the statement is well-formed, the claims are `claimsAt`'s at the chain's
challenges, and the commitments are the roots the stream carries. -/
theorem verifyWith_spec (g : KeccakState → KeccakState) (icom : LeanPcs.Commitment) (st : Statement)
    (w0 w1 wo t0 t1 tO x c sum nU nV : E) {commitments : Commitments} {claims : Claims}
    (h : Id.run (verifyWith (m := Id) g icom st [w0, w1, wo, t0, t1, tO, x, c, sum, nU, nV] logRows) =
      some (commitments, claims)) :
    st.wellFormed = true ∧ w0.c2 = 0 ∧ t0.c2 = 0 ∧
      (let p1 := Id.run (((Id.run (Chain.initWith (m := Id) g (label icom st))).absorbAll [w0, w1, wo]).sampleWith
          (m := Id) g)
        let p2 := Id.run ((p1.2.absorbAll [t0, t1, tO]).sampleWith (m := Id) g)
        let p3 := Id.run ((p2.2.absorbAll [x, c, sum, nU, nV]).sampleWith (m := Id) g)
        let p4 := Id.run (p3.2.sampleWith (m := Id) g)
        claimsAt logRows st.words p1.1 p2.1 p3.1 p4.1 x c sum nU nV = some claims) ∧
      ∃ wR tR, halvesRoot (w0, w1) = some wR ∧ halvesRoot (t0, t1) = some tR ∧
        commitments = ⟨⟨LeanPcs.digestOfBytes wR, wo⟩, ⟨LeanPcs.digestOfBytes tR, tO⟩⟩ := by
  unfold verifyWith reduceWith at h
  by_cases hwf : st.wellFormed = true
  · by_cases hc : (!supported logRows || w0.c2 != 0 || t0.c2 != 0) = true
    · simp [hwf, hc] at h
    · simp only [hwf, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hw0 : w0.c2 = 0 := by by_contra hne; exact hc (by simp [hne])
      have ht0 : t0.c2 = 0 := by by_contra hne; exact hc (by simp [hne])
      simp only [Id.run_bind, Id.run_pure] at h
      split at h
      · rename_i reduced hred
        obtain ⟨cl, hcl, rfl⟩ := Option.map_eq_some_iff.mp hred
        split at h
        · rename_i wR hwR
          split at h
          · rename_i tR htR
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            exact ⟨hwf, hw0, ht0, hcl, wR, tR, hwR, htR, rfl⟩
          · simp at h
        · simp at h
      · simp at h
  · simp [hwf] at h

/-- **The PIOP contract's challenges on a parsed input.** -/
theorem chalsWith_eq (g : KeccakState → KeccakState) (icom : LeanPcs.Commitment) (input : Bytes) (st : Statement)
    (w0 w1 wo t0 t1 tO x c sum nU nV : E) (hlen : input.length = inputLen) (h2 : input.take 2 = [32, 64])
    (hp : parseInput input = (st, [w0, w1, wo, t0, t1, tO, x, c, sum, nU, nV])) (hwf : st.wellFormed = true)
    (hw0 : w0.c2 = 0) (ht0 : t0.c2 = 0) :
    Id.run (Membership.Soundness.chalsWith (m := Id) g icom input) =
      let p1 := Id.run (((Id.run (Chain.initWith (m := Id) g (label icom st))).absorbAll [w0, w1, wo]).sampleWith
          (m := Id) g)
      let p2 := Id.run ((p1.2.absorbAll [t0, t1, tO]).sampleWith (m := Id) g)
      let p3 := Id.run ((p2.2.absorbAll [x, c, sum, nU, nV]).sampleWith (m := Id) g)
      let p4 := Id.run (p3.2.sampleWith (m := Id) g)
      some (p1.1, p2.1, p3.1, p4.1) := by
  have hs : supported logRows = true := by decide
  unfold Membership.Soundness.chalsWith
  simp only [hlen, h2, hp, hwf, hw0, ht0, hs, bne_self_eq_false, Bool.not_true, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, Id.run_bind, Id.run_pure]

/-- **The PIOP contract on a parsed input** returns the verifier's claims' bytes. -/
theorem verifyFrame_eq (g : KeccakState → KeccakState) (icom : LeanPcs.Commitment) (input : Bytes) (st : Statement)
    (stream : List E) (hlen : input.length = inputLen) (h2 : input.take 2 = [32, 64])
    (hp : parseInput input = (st, stream)) {commitments : Commitments} {claims : Claims}
    (hv : Id.run (verifyWith (m := Id) g icom st stream logRows) = some (commitments, claims)) :
    Id.run (verifyFrameWith (m := Id) g icom input) = some (claims.pcsClaims icom commitments) := by
  unfold verifyFrameWith verifyFrameAt
  simp only [hlen, h2, hp, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Id.run_bind]
  rw [hv]
  rfl

end Membership.Completeness

end
