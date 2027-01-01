module

public import Pi1.Proof.HonestGameResidual
public import Pi1.Proof.KnowledgeClaims

/-!
# The honest tail at a function accepts

At a function `g`, off the poles, the honest tail accepts or refuses an opening (**`tailAccepts`**). The setup and a
witness exist, the stream is made and the verifier reads on it one claim on each commitment (`CoreFacts`). `F` is
committed at `g` to the root (`commit_commitment_congr`). Each claim's point has its stack's variables, since the
verifier is its chain program (`point_length`). So the claims' bytes are the openings' first bytes
(`claimBytes_claimOn`) and well formed, each opening that is made is accepted (`verifyBytes_honest`), and the recorded
graph accepts with the same claims (`RecordComplete`).
-/

@[expose] public section

namespace Pi1.Proof.Game

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Pi1.Statement Pi1.Proof.Honest
open Pi1.Proof.FiatShamir Security
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Security.Pi1
open Spec.Transcript (KeccakChannel ChannelM)
open Spec.Scalar (Error)
open Spec.VerifierCircuit (Circuit)
open PcsUse.Honest (someOr mergeE run_someOr_bind)

/-! ## The parts at a function -/

/-- Commitments to the same words at the same shape have the same commitment. -/
theorem commit_commitment_congr (g : KeccakState → KeccakState) {sh sh' : Spec.LeanPcs.Shape} (h : sh = sh')
    (w : Vector K (2 ^ sh.n)) (w' : Vector K (2 ^ sh'.n)) (hw : ∀ x (hx : x < 2 ^ sh.n), w[x] = w'[x]'(h ▸ hx)) :
    (Id.run (Spec.LeanPcs.Prover.commit (M := Id) g sh w)).map (·.commitment) =
      (Id.run (Spec.LeanPcs.Prover.commit (M := Id) g sh' w')).map (·.commitment) := by
  subst h
  obtain rfl : w = w' := Vector.ext fun x hx ↦ hw x hx
  rfl

/-- **The stream's commitments are commitments at `g`.** -/
theorem streamWith_commits (g : KeccakState → KeccakState) (s : Setup) (c : Circuit) (w : Array UInt64)
    (iv publicInput stream : Bytes) (first : Spec.LeanPcs.Prover.Committed (stackShape s.layout c1))
    (second : Spec.LeanPcs.Prover.Committed (stackShape s.layout c2))
    (h : Id.run (streamWith (permOf g) (permOf g) s c w iv publicInput) = some (stream, first, second)) :
    (∃ W, Spec.LeanPcs.Prover.commit (M := Id) g (stackShape s.layout c1) W = some first) ∧
      ∃ W, Spec.LeanPcs.Prover.commit (M := Id) g (stackShape s.layout c2) W = some second := by
  unfold streamWith frontWith at h
  simp only [Id.run_bind] at h
  rcases h1 : Id.run (Spec.LeanPcs.Prover.commit (permOf g) (stackShape s.layout c1)
    (stackVector _ (c1Words s c w))) with _ | first'
  · rw [h1] at h
    cases h
  rw [h1] at h
  simp only [Id.run_bind, Id.run_pure] at h
  rcases h2 : Id.run (Spec.LeanPcs.Prover.commit (permOf g) (stackShape s.layout c2) _) with _ | second'
  · rw [h2] at h
    cases h
  rw [h2] at h
  simp only [Id.run_bind, Id.run_pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

/-! ## The claims and the openings -/

/-- **A claim's bytes are its opening's first bytes**, at a point of the stack's variables. -/
theorem claimBytes_claimOn {sh : Spec.LeanPcs.Shape} (_hr : sh.logInvRate = LeanPcs.logInvRate)
    (com : Spec.LeanPcs.Prover.Committed sh) (pt : List E) (hn : pt.length = sh.n) :
    claimBytes (claimOn com pt) =
      Spec.LeanPcs.claimBytes sh com.commitment (com.claimAt (Vector.ofFn fun i ↦ pt.getD i 0)) := by
  obtain ⟨n⟩ := sh
  dsimp only at hn
  subst hn
  have hp : (Vector.ofFn fun i : Fin pt.length ↦ pt.getD i 0) = ⟨pt.toArray, rfl⟩ :=
    Vector.ext fun i hi ↦ by simp
  unfold claimBytes claimOn
  rw [Knowledge.rootBytes_rootHalves, LeanPcs.digestOfBytes_digestBytes, hp]
  rfl

/-- An opening at a function is leanPCS's proof at the point, with the claim's bytes. -/
theorem openingWith_id (g : KeccakState → KeccakState) {sh : Spec.LeanPcs.Shape}
    (com : Spec.LeanPcs.Prover.Committed sh) (pt : List E) :
    Id.run (openingWith (permOf g) com pt) =
      (Id.run (Spec.LeanPcs.Prover.prove (permOf g) com (Vector.ofFn fun i ↦ pt.getD i 0))).map fun pf ↦
        (Spec.LeanPcs.claimBytes sh com.commitment (com.claimAt (Vector.ofFn fun i ↦ pt.getD i 0)), pf) := by
  unfold openingWith
  simp only [Id.run_bind]
  rcases Id.run (Spec.LeanPcs.Prover.prove (permOf g) com (Vector.ofFn fun i ↦ pt.getD i 0)) with _ | pf <;> rfl

/-- **An honest opening at a function is accepted** there. -/
theorem verifyBytes_honest (g : KeccakState → KeccakState) {sh : Spec.LeanPcs.Shape} (hv : sh.Valid)
    (_hr : sh.logInvRate = LeanPcs.logInvRate) {W : Vector K (2 ^ sh.n)} {com : Spec.LeanPcs.Prover.Committed sh}
    (hc : Spec.LeanPcs.Prover.commit (M := Id) g sh W = some com) (p : Vector E sh.n) {pf : Bytes}
    (hp : Id.run (Spec.LeanPcs.Prover.prove (permOf g) com p) = some pf) :
    Id.run (Spec.LeanPcs.verifyBytesWith (permOf g)
      (Spec.LeanPcs.claimBytes sh com.commitment (com.claimAt p)) pf) = true := by
  rw [PcsUse.verifyBytesWith_claimBytes _ hv]
  obtain ⟨folds, hf⟩ := LeanPcs.Complete.verifyFoldsWith_prove g hv W hc p hp
  have hf' : Spec.LeanPcs.verifyFoldsWith (permOf g) sh com.commitment (com.claimAt p) pf = pure (some folds) := hf
  simp only [Spec.LeanPcs.verifyWith, hf', Id.run_bind, Id.run_pure, Option.isSome_some]

/-! ## The points' lengths -/

/-- **A run of a chain program in `Id` returns the program's result** of a transcript and a tail. -/
theorem runW_out {α : Type} (P : ChainProg α) (L : ChainLayout) (F : KeccakState → Id KeccakState)
    (c : KeccakChannel) {x : α} (h : (Id.run (runC (runW P L) F c)).1 = .ok x) : ∃ done tl, x = P.out done tl := by
  unfold runW at h
  rw [runC_bind] at h
  simp only [Id.run_bind] at h
  generalize Id.run (runC (runRoundsW P L P.rounds []) F c) = r1 at h
  obtain ⟨_ | done, c1⟩ := r1
  · cases h
  dsimp only at h
  rw [runC_bind] at h
  simp only [Id.run_bind] at h
  generalize Id.run (runC (Spec.Scalar.nextScalars (S := E) (M := ChannelM Id) P.tail) F c1) = r2 at h
  obtain ⟨_ | tl, c2⟩ := r2
  · cases h
  dsimp only at h
  rw [runC_bind, runC_requireZeros] at h
  simp only [Id.run_bind, Id.run_pure, runC_pure] at h
  exact ⟨done, tl, (Except.ok.inj h).symm⟩

theorem le_foldl_max : ∀ (l : List ℕ) (b : ℕ), b ≤ l.foldl max b
  | [], _ => le_rfl
  | a :: l, b => (le_max_left b a).trans (le_foldl_max l _)

theorem getD_le_foldl_max : ∀ (l : List ℕ) (b k : ℕ), l.getD k 0 ≤ l.foldl max b
  | [], _, _ => by simp
  | a :: l, b, 0 => (le_max_right b a).trans (le_foldl_max l _)
  | a :: l, b, k + 1 => getD_le_foldl_max l _ k

/-- A stack has at most the joint sumcheck's variables. -/
theorem stack_le (L : Layout) (g : ℕ) : L.stacks.getD g 0 ≤ L.rows + L.slots := by
  have := getD_le_foldl_max L.stacks 0 g
  unfold Layout.slots
  omega

/-- **The claims' points have their stacks' variables**, π1's verifier its chain program. -/
theorem point_length {s : Setup} (hv : VerifierProg s) (F : KeccakState → Id KeccakState)
    (iv publicInput stream : Bytes) {claims : List (Claim E)}
    (h : Id.run (claimsOf F s.layout iv publicInput stream) = some claims) :
    ∀ g < 3, ∀ cl, claims[g]? = some cl → cl.point.length = s.layout.stacks.getD g 0 := by
  rw [claimsOf_eq_of_obsEq F (hv _ Id)] at h
  simp only [Id.run_bind, Id.run_map] at h
  generalize hx : Id.run (runC (runW (Knowledge.prog s (Spec.Record.publicWords publicInput))
    Knowledge.chainLayout) F (KeccakChannel.start _ stream)) = x at h
  obtain ⟨_ | claims', c'⟩ := x
  · cases h
  have e : claims' = claims := by
    cases hz : c'.zeros.all (· == 0) <;> simp only [acc, obsOf, hz] at h
    · cases h
    split_ifs at h
    exact Option.some.inj h
  subst e
  obtain ⟨done, tl, rfl⟩ := runW_out _ _ F _ (by rw [hx])
  intro g hg cl hcl
  simp only [Knowledge.prog, Knowledge.claimsOf, List.getElem?_map, List.getElem?_range hg, Option.map_some,
    Option.some.injEq] at hcl
  subst hcl
  have hle := stack_le s.layout g
  simp only [List.length_take, Tail.point, List.length_append, List.length_map, List.length_range,
    Knowledge.modelOf, tailOf, Layout.rows] at hle ⊢
  rw [List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, Nat.default_eq_zero]
  omega

/-! ## The verdict -/

/-- **Three honest openings at a function pass `checked`'s checks** on their own claims' bytes. -/
theorem checkClaims_honest (g : KeccakState → KeccakState) {sh1 sh2 sh3 : Spec.LeanPcs.Shape} (hv1 : sh1.Valid)
    (hv2 : sh2.Valid) (hv3 : sh3.Valid) (hr1 : sh1.logInvRate = LeanPcs.logInvRate)
    (hr2 : sh2.logInvRate = LeanPcs.logInvRate) (hr3 : sh3.logInvRate = LeanPcs.logInvRate)
    {W1 : Vector K (2 ^ sh1.n)} {W2 : Vector K (2 ^ sh2.n)} {W3 : Vector K (2 ^ sh3.n)}
    {com1 : Spec.LeanPcs.Prover.Committed sh1} {com2 : Spec.LeanPcs.Prover.Committed sh2}
    {com3 : Spec.LeanPcs.Prover.Committed sh3}
    (hc1 : Spec.LeanPcs.Prover.commit (M := Id) g sh1 W1 = some com1)
    (hc2 : Spec.LeanPcs.Prover.commit (M := Id) g sh2 W2 = some com2)
    (hc3 : Spec.LeanPcs.Prover.commit (M := Id) g sh3 W3 = some com3)
    (p1 : Vector E sh1.n) (p2 : Vector E sh2.n) (p3 : Vector E sh3.n) {pf1 pf2 pf3 : Bytes}
    (hp1 : Id.run (Spec.LeanPcs.Prover.prove (permOf g) com1 p1) = some pf1)
    (hp2 : Id.run (Spec.LeanPcs.Prover.prove (permOf g) com2 p2) = some pf2)
    (hp3 : Id.run (Spec.LeanPcs.Prover.prove (permOf g) com3 p3) = some pf3) (stream : Bytes) (input : Input) :
    let b1 := Spec.LeanPcs.claimBytes sh1 com1.commitment (com1.claimAt p1)
    let b2 := Spec.LeanPcs.claimBytes sh2 com2.commitment (com2.claimAt p2)
    let b3 := Spec.LeanPcs.claimBytes sh3 com3.commitment (com3.claimAt p3)
    Id.run (checkClaimsG (permOf g) ⟨⟨stream, #v[(b1, pf1), (b2, pf2), (b3, pf3)]⟩, input⟩ (some [b1, b2, b3])) =
      true := by
  intro b1 b2 b3
  have hw : [b1, b2, b3].all Spec.Frame.wellFormed = true := by
    simp only [List.all_cons, List.all_nil, b1, b2, b3, PcsUse.Honest.wellFormed_claimBytes hv1,
      PcsUse.Honest.wellFormed_claimBytes hv2, PcsUse.Honest.wellFormed_claimBytes hv3, Bool.and_true]
  have e : (#v[(b1, pf1), (b2, pf2), (b3, pf3)] : Vector (Bytes × Bytes) 3).toList =
      [(b1, pf1), (b2, pf2), (b3, pf3)] := rfl
  simp only [checkClaimsG, e, List.map_cons, List.map_nil, bne_self_eq_false, hw, Bool.not_true, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, List.mapM_cons, List.mapM_nil, Id.run_bind, Id.run_pure]
  simp only [b1, b2, b3, verifyBytes_honest g hv1 hr1 hc1 p1 hp1, verifyBytes_honest g hv2 hr2 hc2 p2 hp2,
    verifyBytes_honest g hv3 hr3 hc3 p3 hp3]
  rfl

/-! ## The honest tail accepts -/

variable {m : Protocol} {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
  {wit : Input → Bytes → Option (Array UInt64)}

/-- **The honest tail at a function accepts or refuses an opening**, off the poles. -/
theorem tailAccepts (hm : IsPi1 m c bytecode shape) (hw : Honest.WitnessReplays m c wit)
    (hsizes : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      SizesFit s shape)
    (hrec : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      RecordComplete s.layout)
    (hcore : Honest.CoreFacts m.program c bytecode shape)
    (hv : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      VerifierProg s) :
    TailAccepts m c bytecode shape wit := by
  intro g root choice hin hpole hcs
  obtain ⟨s, hs, -, hshape, hwords, -, -⟩ := hm.setup root
  have hsz := hsizes _ s hs
  obtain ⟨w, hwit, hsat⟩ := hw choice.1 choice.2 hin
  set iv := Id.run (Spec.Chain.chainStateWith (permOf g) (ivInput c shape root)) with hiv
  have halpha : alphaAt g s c w iv choice.1.toList ∉ poles s.layout := fun h ↦ hpole ⟨s, w, hs, hwit, h⟩
  obtain ⟨stream, first, second, hstream, r, hr⟩ := hcore g root s iv choice.1 w hs hsat halpha
  obtain ⟨fixed, hfixed⟩ := commit_some_id (hsz.valid f (by decide)) g (stackVector _ (s.fixed.getD · 0))
  have hfw : fixed.words = stackVector _ (s.fixed.getD · 0) := PcsUse.Honest.commit_words_id g hfixed
  have hfr : fixed.commitment = root := by
    have e := commit_commitment_congr g hshape m.fixedWords (stackVector _ (s.fixed.getD · 0))
      fun x hx ↦ by simp [stackVector, hwords x hx]
    rw [hcs, hfixed] at e
    exact (Option.some.inj e).symm
  have hclaims := hr fixed hfw hfr
  obtain ⟨⟨W1, hc1⟩, ⟨W2, hc2⟩⟩ := streamWith_commits g s c w iv _ stream first second hstream
  have hpl := point_length (hv root s hs) (permOf g) iv choice.1.toList stream hclaims
  have hl1 := hpl 0 (by decide) _ rfl
  have hl2 := hpl 1 (by decide) _ rfl
  have hl3 := hpl 2 (by decide) _ rfl
  set k1 := claimOn first (r.take (s.layout.stacks.getD c1 0))
  set k2 := claimOn second (r.take (s.layout.stacks.getD c2 0))
  set k3 := claimOn fixed (r.take (s.layout.stacks.getD f 0))
  have hP : (proveG (permOf g) wit c bytecode shape root choice).run =
      (do
        let o1 ← someOr (openingWith (permOf g) first k1.point) (stopAt root choice (.opening 0))
        let o2 ← someOr (openingWith (permOf g) second k2.point) (stopAt root choice (.opening 1))
        let o3 ← someOr (openingWith (permOf g) fixed k3.point) (stopAt root choice (.opening 2))
        pure (⟨stream, #v[o1, o2, o3]⟩ : Security.Pi1.Proof) : ExceptT IOut Id _).run := by
    unfold proveG
    rw [Base.run_lift_bind, show ∀ (k : Bytes → Id (Except IOut Security.Pi1.Proof)),
      Spec.Chain.chainStateWith (permOf g) (ivInput c shape root) >>= k = k iv from fun _ ↦ rfl]
    simp only [hs, hwit]
    rw [run_someOr_bind, show streamWith (permOf g) (permOf g) s c w iv choice.1.toList =
      pure (some (stream, first, second)) from hstream, pure_bind]
    dsimp only
    rw [run_someOr_bind, show Spec.LeanPcs.Prover.commit (permOf g) (stackShape s.layout f)
      (stackVector _ (s.fixed.getD · 0)) = pure (some fixed) from hfixed, pure_bind]
    dsimp only
    rw [run_someOr_bind, show three <$> claimsOf (permOf g) s.layout iv choice.1.toList stream =
      pure (some (k1, k2, k3)) from by
        show three (Id.run (claimsOf (permOf g) s.layout iv choice.1.toList stream)) = _
        rw [hclaims]
        rfl, pure_bind]
  set p1 : Vector E (stackShape s.layout c1).n := Vector.ofFn fun i ↦ k1.point.getD i 0
  set p2 : Vector E (stackShape s.layout c2).n := Vector.ofFn fun i ↦ k2.point.getD i 0
  set p3 : Vector E (stackShape s.layout f).n := Vector.ofFn fun i ↦ k3.point.getD i 0
  set b1 := Spec.LeanPcs.claimBytes (stackShape s.layout c1) first.commitment (first.claimAt p1)
  set b2 := Spec.LeanPcs.claimBytes (stackShape s.layout c2) second.commitment (second.claimAt p2)
  set b3 := Spec.LeanPcs.claimBytes (stackShape s.layout f) fixed.commitment (fixed.claimAt p3)
  have e1 : openingWith (permOf g) first k1.point =
      pure ((Id.run (Spec.LeanPcs.Prover.prove (permOf g) first p1)).map fun pf ↦ (b1, pf)) :=
    openingWith_id g first k1.point
  have e2 : openingWith (permOf g) second k2.point =
      pure ((Id.run (Spec.LeanPcs.Prover.prove (permOf g) second p2)).map fun pf ↦ (b2, pf)) :=
    openingWith_id g second k2.point
  have e3 : openingWith (permOf g) fixed k3.point =
      pure ((Id.run (Spec.LeanPcs.Prover.prove (permOf g) fixed p3)).map fun pf ↦ (b3, pf)) :=
    openingWith_id g fixed k3.point
  have hcw : Id.run (claimsWith (permOf g) s.layout iv choice.1.toList stream) = some [b1, b2, b3] := by
    rw [claimsWith_eq_claimsOf, Id.run_map, hclaims]
    simp only [Option.map_some, List.map_cons, List.map_nil]
    rw [show claimBytes k1 = b1 from claimBytes_claimOn rfl first _ hl1,
      show claimBytes k2 = b2 from claimBytes_claimOn rfl second _ hl2,
      show claimBytes k3 = b3 from claimBytes_claimOn rfl fixed _ hl3]
  have hrw : Id.run ((Spec.Inner.record s.layout).runWith (permOf g) iv choice.1.toList stream) = some [b1, b2, b3] :=
    hrec _ s hs g iv _ stream _ hcw
  unfold tailG
  rw [Id.run_map, ExceptT.run_bind, hP]
  simp only [run_someOr_bind, e1, e2, e3, pure_bind, Id.run_bind]
  rcases ho1 : Id.run (Spec.LeanPcs.Prover.prove (permOf g) first p1) with _ | pf1
  · exact Or.inr ⟨0, rfl⟩
  rcases ho2 : Id.run (Spec.LeanPcs.Prover.prove (permOf g) second p2) with _ | pf2
  · exact Or.inr ⟨1, rfl⟩
  rcases ho3 : Id.run (Spec.LeanPcs.Prover.prove (permOf g) fixed p3) with _ | pf3
  · exact Or.inr ⟨2, rfl⟩
  left
  have hck : Id.run (checkClaimsG (permOf g) ⟨⟨stream, #v[(b1, pf1), (b2, pf2), (b3, pf3)]⟩, choice.1⟩
      (some [b1, b2, b3])) = true :=
    checkClaims_honest g (hsz.valid c1 (by decide)) (hsz.valid c2 (by decide)) (hsz.valid f (by decide)) rfl rfl rfl
      hc1 hc2 hfixed p1 p2 p3 ho1 ho2 ho3 stream choice.1
  have hiv' : ∀ (k : Bytes → Id (Option (List Bytes))),
      Spec.Chain.chainStateWith (permOf g) (ivInput c shape root) >>= k = k iv := fun _ ↦ rfl
  simp only [Option.map_some, ExceptT.run_pure, frameS, liftM, Base.run_lift_bind]
  unfold frameG
  simp only [hs, hiv', Id.run_pure]
  simp only [show claimsWith (permOf g) s.layout iv choice.1.toList stream = pure (some [b1, b2, b3]) from hcw,
    show (Spec.Inner.record s.layout).runWith (permOf g) iv choice.1.toList stream = pure (some [b1, b2, b3]) from hrw,
    pure_bind, show checkClaimsG (permOf g) ⟨⟨stream, #v[(b1, pf1), (b2, pf2), (b3, pf3)]⟩, choice.1⟩
      (some [b1, b2, b3]) = pure true from hck]
  rfl

end Pi1.Proof.Game

end
