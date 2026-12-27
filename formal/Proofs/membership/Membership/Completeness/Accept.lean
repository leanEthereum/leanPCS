-- New here: the honest frame accepted at a function, off a degenerate first challenge.
module

public import Membership.Completeness.Run

/-!
# The honest frame is accepted

**`honest_accepts`**: at any function `g` for the permutation, with any coins, every proof the honest prover makes
(`proveWith`, deployed index) of a statement it has a witness for (its key naming a PIOP contract with no `piop_key`)
gives a frame that the frame check at `g` accepts (`accId`), unless the frame's first challenge is degenerate
(`GoodAlpha`), given the algebra (`SatHonest`, `ConsistentHonest`) and the evaluated `wiringCheck`:

* the frame parses back to the statement and the prover's stream (`honest_frame_parse`, by `parse_honest`: the
  transcript is the stream as sent, each root's 40 bytes then its answer's 24, then the five values), so the PIOP
  contract runs the prover's reduction and returns its claims (`verifyWith_spec`, `chalsWith_eq`);
* the claims hold of the committed words (`Membership.Completeness.Claims`: `W`, the index, `T` read as F1's messages,
  `T`'s message consistent off `alphaBad`), so each opening is accepted (`honest_openings_accepted`);
* the statement the contract returns is the frame's.
-/

@[expose] public section

namespace Membership.Completeness

open PcsUse.Honest

open LeanPcs Spec.Keccak
open Spec.Field Spec Spec.Membership LeanPcs.Field

attribute [local irreducible] Spec.Membership.membershipBuilder Spec.Membership.membership

/-! ## Bytes -/

theorem toWords_toList (n : ℕ) (A : Array K) : (toWords n A).toList = (List.range (2 ^ n)).map fun i ↦ A.getD i 0 := by
  apply List.ext_getElem <;> simp [toWords]

/-- `pair a b` is `40` bytes long. -/
theorem pair_length (a b : Bytes) : (Spec.Membership.pair a b).length = 40 := PcsUse.length_h40 _ _

theorem foldl_pair_length {α : Type} (f : Bytes → α → Bytes) (hf : ∀ n a, (f n a).length = 40) :
    ∀ (l : List α) (init : Bytes), init.length = 40 → (l.foldl f init).length = 40
  | [], _, h => h
  | a :: l, _, _ => foldl_pair_length f hf l _ (hf _ a)

/-- A witness' Merkle root is `40` bytes long. -/
theorem root_length (w : Witness) : w.root.length = 40 := by
  unfold Witness.root
  refine foldl_pair_length _ (fun n a ↦ ?_) _ _ (by rw [leafOf_eq]; exact PcsUse.length_h40 _ _)
  obtain ⟨sib, i⟩ := a
  dsimp only
  split <;> exact pair_length _ _

/-- A window of a list: the part after `P`, of `X`'s length. -/
theorem window_of {input P X R : Bytes} (h : input = P ++ X ++ R) {i n : ℕ} (hi : P.length = i) (hn : X.length = n) :
    (input.drop i).take n = X := by
  subst h hi hn
  simp

/-- **The honest PIOP input parses back** to the statement and the prover's stream. -/
theorem parse_honest (key msg wR tR : Bytes) (wo tO x c sum nU nV : E) (hk : key.length = 32)
    (hm : msg.length = 40) (hw : wR.length = 40) (ht : tR.length = 40) :
    let input := (32 :: 40 :: (key ++ msg)) ++
      (wR ++ elementBytes wo ++ tR ++ elementBytes tO ++ [x, c, sum, nU, nV].flatMap elementBytes)
    input.length = inputLen ∧ input.take 2 = [32, 40] ∧
      parseInput input = (⟨msg, key⟩, [(rootHalves wR).1, (rootHalves wR).2, wo, (rootHalves tR).1,
        (rootHalves tR).2, tO, x, c, sum, nU, nV]) := by
  intro input
  set F : Bytes := [x, c, sum, nU, nV].flatMap elementBytes with hF
  have hFl : F.length = 120 := by simp [hF, Base.Keccak.length_elementBytes]
  have he : ∀ e : E, (elementBytes e).length = 24 := Base.Keccak.length_elementBytes
  set P := 32 :: 40 :: (key ++ msg) with hP
  have hpre : P.length = 74 := by simp [hP, hk, hm]
  refine ⟨by simp [input, hk, hm, hw, ht, inputLen], rfl, ?_⟩
  have hroot0 : (input.drop 74).take 40 = wR :=
    window_of (P := P) (R := elementBytes wo ++ tR ++ elementBytes tO ++ F) (by simp [input, hP, hF]) hpre hw
  have hwo : (input.drop 114).take 24 = elementBytes wo :=
    window_of (P := P ++ wR) (R := tR ++ elementBytes tO ++ F) (by simp [input, hP, hF]) (by simp [hpre, hw]) (he _)
  have hroot1 : (input.drop 138).take 40 = tR :=
    window_of (P := P ++ wR ++ elementBytes wo) (R := elementBytes tO ++ F) (by simp [input, hP, hF])
      (by simp [hpre, hw, he]) ht
  have htO : (input.drop 178).take 24 = elementBytes tO :=
    window_of (P := P ++ wR ++ elementBytes wo ++ tR) (R := F) (by simp [input, hP, hF])
      (by simp [hpre, hw, he, ht]) (he _)
  have hPF : input = (P ++ wR ++ elementBytes wo ++ tR ++ elementBytes tO) ++ F := by simp [input, hP, hF]
  have hPFl : (P ++ wR ++ elementBytes wo ++ tR ++ elementBytes tO).length = 202 := by simp [hpre, hw, he, ht]
  have hsc : ∀ i (hi : i < 5), elementOfBytes ((input.drop (202 + 24 * i)).take 24) =
      [x, c, sum, nU, nV][i]'(by simpa using hi) := fun i hi ↦ by
    rw [hPF, ← hPFl, ← List.drop_drop, List.drop_left]
    exact Membership.Soundness.element_flatMap _ i (by simpa using hi)
  have hst : ((input.drop 34).take 40 = msg) ∧ ((input.drop 2).take 32 = key) := by
    have e1 : input = ([32, 40] ++ key) ++ (msg ++ (wR ++ elementBytes wo ++ tR ++ elementBytes tO ++ F)) := by
      simp [input, hF]
    have e3 : input = [32, 40] ++ (key ++ (msg ++ (wR ++ elementBytes wo ++ tR ++ elementBytes tO ++ F))) := by
      simp [input, hF]
    refine ⟨?_, ?_⟩
    · rw [e1, List.drop_left' (by simp [hk]), List.take_left' hm]
    · rw [e3, List.drop_left' (by rfl), List.take_left' hk]
  unfold parseInput
  simp only [hroot0, hroot1, hwo, htO, hst.1, hst.2, Base.Keccak.elementOfBytes_elementBytes]
  have h0 := hsc 0 (by omega)
  have h1 := hsc 1 (by omega)
  have h2 := hsc 2 (by omega)
  have h3 := hsc 3 (by omega)
  have h4 := hsc 4 (by omega)
  simp only [Nat.mul_zero, Nat.add_zero] at h0
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append]
  norm_num at h1 h2 h3 h4 ⊢
  rw [h0, h1, h2, h3, h4]
  simp

/-! ## The reduction of the honest stream -/

/-- **What the verifier's success says**: the statement is well-formed, the roots read back from their halves, the
claims are `claimsAt`'s at the chain's challenges, and the commitments are the roots the stream carries. -/
theorem verifyWith_spec (g : KeccakState → KeccakState) (icom : Spec.LeanPcs.Commitment) (st : Statement)
    (w0 w1 wo t0 t1 tO x c sum nU nV : E) {commitments : Commitments} {claims : Claims}
    (h : Id.run (verifyWith (m := Id) g icom st [w0, w1, wo, t0, t1, tO, x, c, sum, nU, nV] logRows) =
      some (commitments, claims)) :
    st.wellFormed = true ∧ ∃ wR tR, halvesRoot (w0, w1) = some wR ∧ halvesRoot (t0, t1) = some tR ∧
      (let p1 := Id.run (((Id.run (Chain.initWith (m := Id) g (label icom st))).absorb
          (wR ++ elementBytes wo)).sampleWith (m := Id) g)
        let p2 := Id.run ((p1.2.absorb (tR ++ elementBytes tO)).sampleWith (m := Id) g)
        let p3 := Id.run ((p2.2.absorb ([x, c, sum, nU, nV].flatMap elementBytes)).sampleTwoWith (m := Id) g)
        claimsAt logRows st.words p1.1 p2.1 p3.1.1 p3.1.2 x c sum nU nV = some claims) ∧
      commitments = ⟨⟨Spec.LeanPcs.digestOfBytes wR, wo⟩, ⟨Spec.LeanPcs.digestOfBytes tR, tO⟩⟩ := by
  have hs : supported logRows = true := by decide
  unfold verifyWith verifyBy reduceWith reduceBy at h
  by_cases hwf : st.wellFormed = true
  · refine ⟨hwf, ?_⟩
    cases hw : halvesRoot (w0, w1) with
    | none => simp [hwf, hs, hw] at h
    | some wR =>
      cases ht : halvesRoot (t0, t1) with
      | none => simp [hwf, hs, hw, ht] at h
      | some tR =>
        simp only [hwf, hs, hw, ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_bind, Id.run_pure] at h
        split at h
        · rename_i reduced hred
          obtain ⟨cl, hcl, rfl⟩ := Option.map_eq_some_iff.mp hred
          simp only [hw, ht] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨wR, tR, rfl, rfl, hcl, rfl⟩
        · simp at h
  · simp [hwf] at h

/-- **The PIOP contract's challenges on a parsed input.** -/
theorem chalsWith_eq (g : KeccakState → KeccakState) (icom : Spec.LeanPcs.Commitment) (input : Bytes) (st : Statement)
    (w0 w1 wo t0 t1 tO x c sum nU nV : E) (hlen : input.length = inputLen) (h2 : input.take 2 = [32, 40])
    (hp : parseInput input = (st, [w0, w1, wo, t0, t1, tO, x, c, sum, nU, nV])) (hwf : st.wellFormed = true)
    {wR tR : Bytes} (hw : halvesRoot (w0, w1) = some wR) (ht : halvesRoot (t0, t1) = some tR) :
    Id.run (Membership.Soundness.chalsWith (m := Id) g icom input) =
      let p1 := Id.run (((Id.run (Chain.initWith (m := Id) g (label icom st))).absorb
          (wR ++ elementBytes wo)).sampleWith (m := Id) g)
      let p2 := Id.run ((p1.2.absorb (tR ++ elementBytes tO)).sampleWith (m := Id) g)
      let p3 := Id.run ((p2.2.absorb ([x, c, sum, nU, nV].flatMap elementBytes)).sampleTwoWith (m := Id) g)
      some (p1.1, p2.1, p3.1.1, p3.1.2) := by
  have hs : supported logRows = true := by decide
  unfold Membership.Soundness.chalsWith
  simp only [hlen, h2, hp, hwf, hs, hw, ht, bne_self_eq_false, Bool.not_true, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, Id.run_bind, Id.run_pure]

/-- **The PIOP contract on a parsed input** returns the verifier's claims' bytes. -/
theorem verifyFrame_eq (g : KeccakState → KeccakState) (icom : Spec.LeanPcs.Commitment) (input : Bytes) (st : Statement)
    (stream : List E) (hlen : input.length = inputLen) (h2 : input.take 2 = [32, 40])
    (hp : parseInput input = (st, stream)) {commitments : Commitments} {claims : Claims}
    (hv : Id.run (verifyWith (m := Id) g icom st stream logRows) = some (commitments, claims)) :
    Id.run (verifyFrameWith (m := Id) g icom input) = some (claims.pcsClaims icom commitments) := by
  unfold verifyFrameWith verifyFrameAt verifyFrameBy
  simp only [hlen, h2, hp, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Id.run_bind]
  rw [hv]
  rfl

/-! ## The core -/

/-- The deployed index has `vars - 1 = 23`. -/
theorem vars_sub_one : (deployedIndex ()).vars - 1 = 23 := by rw [deployedIndex_vars]

/-- The deployed index's circuit has `logRows` equal to `logRows`. -/
theorem logRows_circuit : (deployedIndex ()).circuit.logRows = logRows := Claims.membership_logRows

/-- The honest `T` data is `tData`'s. -/
theorem tdOf_eq (g : KeccakState → KeccakState) (st : Statement) (cs : Array K) (padding : List K) (ic wc) :
    tdOf g (deployedIndex ()) st cs padding ic wc =
      tData st (cols cs padding.toArray).1 (cols cs padding.toArray).2 (alphaOf g (deployedIndex ()) st ic wc) := by
  simp only [tdOf, tData, vars_sub_one, sigmaTop]

/-- The committed witness table's words are `wWords` of the columns and of the masks. -/
theorem toWords_wTableOf (cs : Array K) (padding : List K) (ml mh : Array (Array K)) :
    (toWords ((deployedIndex ()).vars + 2) (wTableOf (deployedIndex ()) cs padding ml mh)).toList =
      (wWords (cols cs padding.toArray).1 (cols cs padding.toArray).2 (fun x ↦ ml.getD x #[])
        (fun x ↦ mh.getD x #[])).toList := by
  rw [wWords_eq, toWords_toList, toWords_toList]
  simp only [wTableOf, colsOf, deployedIndex_vars]

/-- The committed index table's words are `Claims.iw`. -/
theorem toWords_table :
    (toWords (deployedIndex ()).vars (deployedIndex ()).table).toList = Membership.Claims.iw.toList := by
  show _ = (toWords indexShape.n (deployedIndex ()).table).toList
  rw [toWords_toList, toWords_toList, deployedIndex_vars]
  rfl

/-- The committed `T` table's words are `tWords` of its data and masks. -/
theorem toWords_tTable (data : TData) (tm : Array (Array K)) :
    (toWords ((deployedIndex ()).vars + 4)
        (tTable (deployedIndex ()).vars data (tMaskOf (deployedIndex ()) tm))).toList =
      (tWords data (tMaskOf (deployedIndex ()) tm)).toList := by
  rw [tWords_eq, toWords_toList, toWords_toList]
  simp only [deployedIndex_vars]

/-- The commitment read back from the halves of a commitment's root, with its out-of-domain answer, is it. -/
theorem commitment_of_halves (c : Spec.LeanPcs.Commitment) {r : Bytes}
    (h : halvesRoot (rootHalves (Spec.LeanPcs.digestBytes c.root)) = some r) :
    (⟨Spec.LeanPcs.digestOfBytes r, c.oodValue⟩ : Spec.LeanPcs.Commitment) = c := by
  obtain rfl := Option.some.inj (h.symm.trans (Base.Evm.halvesRoot_rootHalves (LeanPcs.digestBytes_length _)))
  rw [LeanPcs.digestOfBytes_digestBytes]

/-- **The frame check accepts** a frame whose PIOP input parses, whose PIOP contract returns claims whose statement
is the frame's, and whose three openings, one a claim of the right length, are accepted. -/
theorem accId_of_accepted (g : KeccakState → KeccakState) (icom : Spec.LeanPcs.Commitment) {F input : Bytes}
    (claims : Claims) (commitments : Commitments) (ow oi ot : Bytes) (hpi : Frame.piopInput F = some input)
    (hstmt : Frame.statement F = some (Id.run (Frame.pcsStatementWith (m := Id) g (claims.pcsClaims icom commitments))))
    (hfr : Id.run (verifyFrameWith (m := Id) g icom input) = some (claims.pcsClaims icom commitments))
    (hl : claims.witness.point.length = 26 ∧ claims.wiring.point.length = 24 ∧ claims.copy.point.length = 28)
    (hvW : Id.run (Spec.LeanPcs.verifyBytesWith (M := Id) g Frame.logInvRate
      (claims.witness.bytes commitments.witness) ow) = true)
    (hvI : Id.run (Spec.LeanPcs.verifyBytesWith (M := Id) g Frame.logInvRate (claims.wiring.bytes icom) oi) = true)
    (hvT : Id.run (Spec.LeanPcs.verifyBytesWith (M := Id) g Frame.logInvRate
      (claims.copy.bytes commitments.table) ot) = true) :
    accId g icom ⟨F, [(claims.witness.bytes commitments.witness, ow), (claims.wiring.bytes icom, oi),
      (claims.copy.bytes commitments.table, ot)]⟩ = true := by
  obtain ⟨hlW, hlI, hlT⟩ := hl
  have hwfW : Frame.wellFormed (claims.witness.bytes commitments.witness) = true :=
    wellFormed_claimBytes (by rw [hlW]; decide) _ _
  have hwfI : Frame.wellFormed (claims.wiring.bytes icom) = true :=
    wellFormed_claimBytes (by rw [hlI]; decide) _ _
  have hwfT : Frame.wellFormed (claims.copy.bytes commitments.table) = true :=
    wellFormed_claimBytes (by rw [hlT]; decide) _ _
  unfold accId
  simp only [hpi, hstmt, hfr]
  simp only [Frame.blockProvesWith, Claims.pcsClaims, List.mapM_cons, List.mapM_nil, Id.run_bind,
    Id.run_pure, hvW, hvI, hvT]
  simp [hwfW, hwfI, hwfT, Frame.maxPcsClaimsPerStatement]

/-- The shapes of the three commitments (`W`'s, the index's, `T`'s) are admitted. -/
theorem valid_shapes :
    Spec.LeanPcs.Shape.Valid ⟨(deployedIndex ()).vars + 2, Frame.logInvRate⟩ ∧
      Spec.LeanPcs.Shape.Valid ⟨(deployedIndex ()).vars, Frame.logInvRate⟩ ∧
      Spec.LeanPcs.Shape.Valid ⟨(deployedIndex ()).vars + 4, Frame.logInvRate⟩ := by
  rw [deployedIndex_vars]
  decide

/-- **The honest claims hold**: where the honest messages are consistent at `α`, the claims the
verifier makes at `s` from the revealed values hold of `W`'s, the index's and `T`'s tables. -/
theorem honest_claims_hold {st : Statement} {u v : Array K} (hus : u.size = 2 ^ 23) (hvs : v.size = 2 ^ 23)
    (ml mh : Array (Array K)) (data : TData) (tm : Array (Array K)) {α s t r : E} {cl : Claims}
    (hcons : Membership.F1.Consistent y3 (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma)
      (Membership.F0.stmtOf st) (msg₁ u v) (msg₂ data) α)
    (hcl : claimsAt logRows st.words α s t r ((Membership.F1.mapE (msg₁ u v).u).eval s)
      ((Membership.F1.mapE (msg₁ u v).v).eval (s + 1))
      ((Membership.F1.mapE (msg₁ u v).u).eval (s + 1) + (Membership.F1.mapE (msg₁ u v).v).eval s)
      ((Membership.F1.mapE (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma).sigmaU).eval s)
      ((Membership.F1.mapE (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma).sigmaV).eval s) =
        some cl) :
    Membership.Claims.Holds (wWords u v (fun x ↦ ml.getD x #[]) (fun x ↦ mh.getD x #[])) cl.witness ∧
      Membership.Claims.Holds Membership.Claims.iw cl.wiring ∧
      Membership.Claims.Holds (tWords data (tMaskOf (deployedIndex ()) tm)) cl.copy := by
  set W := wWords u v (fun x ↦ ml.getD x #[]) (fun x ↦ mh.getD x #[])
  set T := tWords data (tMaskOf (deployedIndex ()) tm)
  have hRW : (Membership.Claims.readW Membership.F0.wiring W).1 = msg₁ u v := readW_wWords u v hus hvs _ _
  have hRT : (Membership.Claims.readT Membership.F0.wiring T).1 = msg₂ data := readT_tWords _ _
  have hat : Membership.F1.ConsistentAt y3 (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma)
      (Membership.F0.stmtOf st) (Membership.Claims.readW Membership.F0.wiring W).1
      (Membership.Claims.readT Membership.F0.wiring T).1 α s := by
    rw [hRW, hRT]
    unfold Membership.F1.ConsistentAt
    rw [hcons, Polynomial.eval_zero]
  exact holds_of_consistentAt W T hcl (by rw [hRW]) (by rw [hRW]) (by rw [hRW]) rfl rfl hat

/-- **The honest table is consistent at a good `α`**: the data the prover computes at `α` is the one
the consistency of the honest messages gives. -/
theorem honest_consistent (hS : SatHonest) (hC : ConsistentHonest) (hW : wiringCheck = true) {st : Statement}
    {w : Witness} (hrel : Relation st w) (padding : List K) {α : E} (hα : α ∉ alphaBad) {data : TData}
    (hdata : tData st (cols (cells (deployedIndex ()).circuit w) padding.toArray).1
      (cols (cells (deployedIndex ()).circuit w) padding.toArray).2 α = some data) :
    Membership.F1.Consistent y3 (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma)
      (Membership.F0.stmtOf st) (msg₁ (cols (cells (deployedIndex ()).circuit w) padding.toArray).1
        (cols (cells (deployedIndex ()).circuit w) padding.toArray).2) (msg₂ data) α := by
  obtain ⟨data', hdata', hcons⟩ := hC hW st _ _ (cols_fst_size _ _) (cols_snd_size _ _)
    (sat_msg₁ hS hrel padding.toArray) α hα
  obtain rfl : data' = data := Option.some.inj (hdata'.symm.trans hdata)
  exact hcons

/-- **The honest frame parses back**: from the statement's lengths and the input's bytes, the frame's
PIOP input and statement, the input's length and prefix, and its parse (the statement, the roots'
halves, the out-of-domain answers and the revealed values). -/
theorem honest_parse {st : Statement} (hm : st.msg.length = 40)
    (hk : st.piop.length = 32) (hkz : (st.piop.take 32).any (· != 0) = true) {S tr : Bytes} (hS : S.length = 40)
    {wR tR : Bytes} (hwR : wR.length = 40) (htR : tR.length = 40) (wo tO x c sum nU nV : E)
    (hinput : st.resolvedClaim.bytes ++ tr = (32 :: 40 :: (st.piop ++ st.msg)) ++
      (wR ++ elementBytes wo ++ tR ++ elementBytes tO ++ [x, c, sum, nU, nV].flatMap elementBytes)) :
    Frame.piopInput (Frame.proofFrame st.resolvedClaim S tr) = some (st.resolvedClaim.bytes ++ tr) ∧
      Frame.statement (Frame.proofFrame st.resolvedClaim S tr) = some S ∧
      (st.resolvedClaim.bytes ++ tr).length = inputLen ∧ (st.resolvedClaim.bytes ++ tr).take 2 = [32, 40] ∧
      parseInput (st.resolvedClaim.bytes ++ tr) =
        (st, [(rootHalves wR).1, (rootHalves wR).2, wo, (rootHalves tR).1, (rootHalves tR).2, tO,
          x, c, sum, nU, nV]) := by
  obtain ⟨hpi, hstmt⟩ := frame_parse (rc := st.resolvedClaim) (S := S) (tr := tr) hk
    (by simp [Statement.resolvedClaim, hm]) hkz hS
  obtain ⟨hlen, h2, hparse⟩ := parse_honest st.piop st.msg wR tR wo tO x c sum nU nV hk hm hwR htR
  rw [← hinput] at hlen h2 hparse
  exact ⟨hpi, hstmt, hlen, h2, hparse⟩

/-- **The honest proof's frame parses back**: at any index, the frame of a proof the honest run makes, for a statement
with a witness and an empty key, has its PIOP input and statement, and the input parses back to the statement and the
stream of the roots' halves, the out-of-domain answers and the revealed values. -/
theorem honest_frame_parse (g : KeccakState → KeccakState) {st : Statement} {w : Witness} (hrel : Relation st w)
    (hkey : Security.Frame.EmptyKey st.piop) {index : Index} {cs : Array K} {padding : List K}
    {ic : Spec.LeanPcs.Prover.Committed ⟨index.vars, Frame.logInvRate⟩}
    {wc : Spec.LeanPcs.Prover.Committed ⟨index.vars + 2, Frame.logInvRate⟩}
    {tc : Spec.LeanPcs.Prover.Committed ⟨index.vars + 4, Frame.logInvRate⟩} (commitments : Commitments) (claims :
      Claims)
    (ow oi ot : Bytes) {x c sum nU nV : E} (hrev : revOf g index st cs padding ic wc tc = [x, c, sum, nU, nV]) :
    let proof := proofOf g index st cs padding ic wc tc commitments claims ow oi ot
    let S := Id.run (Frame.pcsStatementWith (m := Id) g (proof.openings.map Prod.fst))
    let wR := Spec.LeanPcs.digestBytes wc.commitment.root
    let tR := Spec.LeanPcs.digestBytes tc.commitment.root
    Frame.piopInput (Frame.proofFrame st.resolvedClaim S proof.transcript) =
        some (st.resolvedClaim.bytes ++ proof.transcript) ∧
      Frame.statement (Frame.proofFrame st.resolvedClaim S proof.transcript) = some S ∧
      (st.resolvedClaim.bytes ++ proof.transcript).length = inputLen ∧
      (st.resolvedClaim.bytes ++ proof.transcript).take 2 = [32, 40] ∧
      parseInput (st.resolvedClaim.bytes ++ proof.transcript) =
        (st, [(rootHalves wR).1, (rootHalves wR).2, wc.commitment.oodValue, (rootHalves tR).1, (rootHalves tR).2,
          tc.commitment.oodValue, x, c, sum, nU, nV]) := by
  intro proof S wR tR
  have hm : st.msg.length = 40 := by rw [hrel.2.2.2.2]; exact PcsUse.length_h40 _ _
  obtain ⟨hk, hkz⟩ := emptyKey_facts hkey
  have hinput : st.resolvedClaim.bytes ++ proof.transcript = (32 :: 40 :: (st.piop ++ st.msg)) ++
      (wR ++ elementBytes wc.commitment.oodValue ++ tR ++ elementBytes tc.commitment.oodValue ++
        [x, c, sum, nU, nV].flatMap elementBytes) := by
    rw [← hrev]
    simp [Frame.ResolvedClaim.bytes, Statement.resolvedClaim, hk, hm, proof, wR, tR]
  exact honest_parse hm hk hkz (pcsStatement_length g _) (LeanPcs.digestBytes_length _)
    (LeanPcs.digestBytes_length _) _ _ _ _ _ _ _ hinput

/-- **The honest openings are accepted**: at commitments made at `g` of words of which the claims hold, at points of
the shapes' lengths, the openings made at `g` are accepted against the claims (the verifier's commitments being the
prover's). -/
theorem honest_openings_accepted (g : KeccakState → KeccakState) {nW nI nT : ℕ}
    (hvW : Spec.LeanPcs.Shape.Valid ⟨nW, Frame.logInvRate⟩) (hvI : Spec.LeanPcs.Shape.Valid ⟨nI, Frame.logInvRate⟩)
    (hvT : Spec.LeanPcs.Shape.Valid ⟨nT, Frame.logInvRate⟩) {wW : Vector K (2 ^ nW)} {wI : Vector K (2 ^ nI)}
    {wT : Vector K (2 ^ nT)} {wc : Spec.LeanPcs.Prover.Committed ⟨nW, Frame.logInvRate⟩}
    {ic : Spec.LeanPcs.Prover.Committed ⟨nI, Frame.logInvRate⟩}
    {tc : Spec.LeanPcs.Prover.Committed ⟨nT, Frame.logInvRate⟩}
    (hwc : Id.run (Spec.LeanPcs.Prover.commit (M := Id) g ⟨nW, Frame.logInvRate⟩ wW) = some wc)
    (hic : Id.run (Spec.LeanPcs.Prover.commit (M := Id) g ⟨nI, Frame.logInvRate⟩ wI) = some ic)
    (htc : Id.run (Spec.LeanPcs.Prover.commit (M := Id) g ⟨nT, Frame.logInvRate⟩ wT) = some tc)
    {commitments : Commitments} (hcw : commitments.witness = wc.commitment) (hct : commitments.table = tc.commitment)
    {claims : Claims} (hl : claims.witness.point.length = nW ∧ claims.wiring.point.length = nI ∧
      claims.copy.point.length = nT)
    (hH : Membership.Claims.Holds wW claims.witness ∧ Membership.Claims.Holds wI claims.wiring ∧
      Membership.Claims.Holds wT claims.copy) {ow oi ot : Bytes}
    (how : Id.run (Spec.LeanPcs.Prover.prove (M := Id) g wc (toPoint nW claims.witness.point)) = some ow)
    (hoi : Id.run (Spec.LeanPcs.Prover.prove (M := Id) g ic (toPoint nI claims.wiring.point)) = some oi)
    (hot : Id.run (Spec.LeanPcs.Prover.prove (M := Id) g tc (toPoint nT claims.copy.point)) = some ot) :
    Id.run (Spec.LeanPcs.verifyBytesWith (M := Id) g Frame.logInvRate (claims.witness.bytes commitments.witness) ow) =
        true ∧
      Id.run (Spec.LeanPcs.verifyBytesWith (M := Id) g Frame.logInvRate (claims.wiring.bytes ic.commitment) oi) = true ∧
      Id.run (Spec.LeanPcs.verifyBytesWith (M := Id) g Frame.logInvRate (claims.copy.bytes commitments.table) ot) =
        true := by
  rw [hcw, hct]
  exact ⟨verifyBytes_honest g hvW hwc _ hl.1 _ hH.1 how, verifyBytes_honest g hvI hic _ hl.2.1 _ hH.2.1 hoi,
    verifyBytes_honest g hvT htc _ hl.2.2 _ hH.2.2 hot⟩

/-- **The honest frame is accepted at `g` off a degenerate `α`** (the walk's leaf at the deployed index). -/
theorem core (hS : SatHonest) (hC : ConsistentHonest) (hW : wiringCheck = true) (g : KeccakState → KeccakState)
    {st : Statement} {w : Witness} (hrel : Relation st w) (hkey : Security.Frame.EmptyKey st.piop)
    (ic : Spec.LeanPcs.Prover.Committed ⟨(deployedIndex ()).vars, Frame.logInvRate⟩)
    (hic : Id.run ((deployedIndex ()).commitWith (m := Id) g) = some ic) (padding : List K) (ml mh : Array (Array K))
    (wc : Spec.LeanPcs.Prover.Committed ⟨(deployedIndex ()).vars + 2, Frame.logInvRate⟩)
    (hwc : Id.run (Spec.LeanPcs.Prover.commit (M := Id) g ⟨(deployedIndex ()).vars + 2, Frame.logInvRate⟩
      (toWords ((deployedIndex ()).vars + 2)
        (wTableOf (deployedIndex ()) (cells (deployedIndex ()).circuit w) padding ml mh))) =
        some wc)
    (data : TData) (hdata : tdOf g (deployedIndex ()) st (cells (deployedIndex ()).circuit w) padding ic wc = some data)
    (tm : Array (Array K)) (tc : Spec.LeanPcs.Prover.Committed ⟨(deployedIndex ()).vars + 4, Frame.logInvRate⟩)
    (htc : Id.run (Spec.LeanPcs.Prover.commit (M := Id) g ⟨(deployedIndex ()).vars + 4, Frame.logInvRate⟩
      (toWords ((deployedIndex ()).vars + 4)
        (tTable (deployedIndex ()).vars data (tMaskOf (deployedIndex ()) tm)))) = some tc)
    (commitments : Commitments) (claims : Claims)
    (hv : Id.run (verifyWith (m := Id) g ic.commitment st
      (streamOf g (deployedIndex ()) st (cells (deployedIndex ()).circuit w) padding ic wc tc)
        (deployedIndex ()).circuit.logRows) =
        some (commitments, claims))
    (ow : Bytes) (how : Id.run (Spec.LeanPcs.Prover.prove (M := Id) g wc
      (toPoint ((deployedIndex ()).vars + 2) claims.witness.point)) = some ow)
    (oi : Bytes)
    (hoi : Id.run (Spec.LeanPcs.Prover.prove (M := Id) g ic (toPoint (deployedIndex ()).vars claims.wiring.point)) =
      some oi)
    (ot : Bytes) (hot : Id.run (Spec.LeanPcs.Prover.prove (M := Id) g tc
      (toPoint ((deployedIndex ()).vars + 4) claims.copy.point)) = some ot) :
    let proof :=
      proofOf g (deployedIndex ()) st (cells (deployedIndex ()).circuit w) padding ic wc tc commitments claims ow oi ot
    GoodAlpha g ic.commitment (frameOf g st proof) → accId g ic.commitment (frameOf g st proof) = true := by
  intro proof hgood
  set cs := cells (deployedIndex ()).circuit w
  set u := (cols cs padding.toArray).1
  set v := (cols cs padding.toArray).2
  set s := sOf g (deployedIndex ()) st ic wc tc
  set I := Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma
  have hrev : revOf g (deployedIndex ()) st cs padding ic wc tc = [(Membership.F1.mapE (msg₁ u v).u).eval s,
      (Membership.F1.mapE (msg₁ u v).v).eval (s + 1),
      (Membership.F1.mapE (msg₁ u v).u).eval (s + 1) + (Membership.F1.mapE (msg₁ u v).v).eval s,
      (Membership.F1.mapE I.sigmaU).eval s, (Membership.F1.mapE I.sigmaV).eval s] := by
    show revealedAt (deployedIndex ()) (coefficients ((deployedIndex ()).vars - 1) 0 u)
      (coefficients ((deployedIndex ()).vars - 1) 0 v) s = _
    rw [vars_sub_one, revealedAt_eq]
  -- the frame parses back
  obtain ⟨hpi, hstmt, hlen, h2, hparse⟩ := honest_frame_parse g hrel hkey commitments claims ow oi ot hrev
  -- the verifier's success, and its first challenge not degenerate
  have hv' := hv
  simp only [streamOf, hrev, logRows_circuit, List.cons_append, List.nil_append] at hv'
  obtain ⟨hwf, wR', tR', hwR', htR', hcl, hcomm⟩ := verifyWith_spec g ic.commitment st _ _ _ _ _ _ _ _ _ _ _ hv'
  have ewR : wR' = Spec.LeanPcs.digestBytes wc.commitment.root :=
    Option.some.inj (hwR'.symm.trans (Base.Evm.halvesRoot_rootHalves (LeanPcs.digestBytes_length _)))
  have etR : tR' = Spec.LeanPcs.digestBytes tc.commitment.root :=
    Option.some.inj (htR'.symm.trans (Base.Evm.halvesRoot_rootHalves (LeanPcs.digestBytes_length _)))
  subst ewR etR
  have hα : alphaOf g (deployedIndex ()) st ic wc ∉ alphaBad :=
    hgood _ _ hpi (chalsWith_eq g ic.commitment _ st _ _ _ _ _ _ _ _ _ _ _ hlen h2 hparse hwf hwR' htR')
  -- the claims hold
  rw [tdOf_eq] at hdata
  obtain ⟨hHW, hHI, hHT⟩ := honest_claims_hold (cols_fst_size _ _) (cols_snd_size _ _) ml mh data tm
    (honest_consistent hS hC hW hrel padding hα hdata) hcl
  -- the openings are accepted
  have hV : (deployedIndex ()).vars = 24 := deployedIndex_vars
  obtain ⟨hlW, hlI, hlT⟩ := Membership.Claims.claimsAt_lengths hcl
  obtain ⟨hvalW, hvalI, hvalT⟩ := valid_shapes
  obtain ⟨hvW, hvI, hvT⟩ := honest_openings_accepted g hvalW hvalI hvalT hwc
    (wI := toWords (deployedIndex ()).vars (deployedIndex ()).table) hic htc (commitments := commitments)
    (claims := claims)
    (by rw [hcomm]; exact commitment_of_halves _ hwR') (by rw [hcomm]; exact commitment_of_halves _ htR')
    ⟨by rw [hlW, hV], by rw [hlI, hV], by rw [hlT, hV]⟩
    ⟨by unfold Membership.Claims.Holds; rw [toWords_wTableOf]; exact hHW,
      by unfold Membership.Claims.Holds; rw [toWords_table]; exact hHI,
      by unfold Membership.Claims.Holds; rw [toWords_tTable]; exact hHT⟩ how hoi hot
  -- the frame check
  exact accId_of_accepted g ic.commitment claims commitments ow oi ot hpi hstmt
    (verifyFrame_eq g ic.commitment _ st _ hlen h2 hparse hv') (Membership.Claims.claimsAt_lengths hcl) hvW hvI hvT

/-! ## The honest run -/

/-- **The honest frame is accepted at any function, off a degenerate `α`**: at a function `g` for the permutation and
any coins (`draw`, in any lawful monad), every proof the deployed honest prover makes of a statement it has a witness
for (its key naming a PIOP contract with no `piop_key`) gives a frame (`frameOf`) that the frame check at `g` accepts
(`accId`) at the index commitment `g` gives, unless the frame's first challenge is degenerate (`GoodAlpha`). -/
theorem honest_accepts (hS : SatHonest) (hC : ConsistentHonest) (hW : wiringCheck = true)
    (g : KeccakState → KeccakState) {st : Statement} {w : Witness} (hrel : Relation st w)
    (hkey : Security.Frame.EmptyKey st.piop) {ic : Spec.LeanPcs.Prover.Committed ⟨(deployedIndex ()).vars,
      Frame.logInvRate⟩}
    (hic : Id.run ((deployedIndex ()).commitWith (m := Id) g) = some ic) {m : Type → Type} [Monad m] [LawfulMonad m]
    (draw : UInt64 → ℕ → m (List K)) :
    Sats (fun o ↦ ∀ proof, o = some proof → GoodAlpha g ic.commitment (frameOf g st proof) →
        accId g ic.commitment (frameOf g st proof) = true)
      (proveWith (fun x ↦ pure (g x)) draw st w) :=
  walk g (deployedIndex ()) st (cells (deployedIndex ()).circuit w) draw _
    fun ic' hic' padding ml mh wc hwc data hdata tm tc htc commitments claims hv ow how oi hoi ot hot ↦ by
      obtain rfl : ic' = ic := Option.some.inj (hic'.symm.trans hic)
      exact core hS hC hW g hrel hkey ic' hic' padding ml mh wc hwc data hdata tm tc htc commitments claims hv ow how
        oi hoi ot hot

end Membership.Completeness

end
