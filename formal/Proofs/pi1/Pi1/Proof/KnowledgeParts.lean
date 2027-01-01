module

public import Pi1.Proof.KnowledgeOpened
public import Pi1.Statement.Protocol
public import Pi1.Proof.Parts.Deployment
public import Pi1.Proof.KnowledgeEnd
public import Pi1.Proof.KnowledgeStart
public import Pi1.Proof.KnowledgeCount

/-!
# π1's link

The round-by-round argument is set at the reference root of `F` (`refRoot`). An accepted run at a root whose three
claims and `F` are extracted and whose extracted proof fails has, under the commitments of rounds `0` and `1`, the words
that the claims hold of (`extracted_at`). With them the opened transcript is lost at the start, since a start that is
not lost is extracted (`extracts_of_not_lost`), and won at the end, since the last check holds of the true values of
the stacks (`won_of_check`). This is the link of π1's instance of the chain (**`link_of`**).
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open Spec LeanVM.Parameters Spec.Pi1 Pi1.Statement Finset Security Security.Pi1 Pi1.Proof.FiatShamir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Transcript (rootBytes rootHeadOfBytes)
open Pi2.Rounds (RoundSpec Op RbrPiop)
open Pi2.Chain (Words)
open Spec.VerifierCircuit (Circuit)

theorem length_drawChals (k : ℕ) (a : PcsUse.Rate.RateAns) :
    (drawChals (chainLayout.draw k) a).length = if k = 0 then 5 else if k < 8 then 2 else 1 := by
  by_cases h0 : k = 0
  · simp [chainLayout, h0, drawChals, PcsUse.Rate.chalsOf]
  · by_cases h8 : k < 8 <;> simp [chainLayout, h0, h8, drawChals, PcsUse.Rate.chalsOf]

theorem scalarsAt_take (stream : Bytes) (v : ℕ) :
    scalarsAt ((stream.take (24 * (v + 1) + 40)).drop 40) (v + 1) =
      (List.range (v + 1)).map fun k ↦ Spec.Chain.scalarOfBytes ((stream.drop (40 + 24 * k)).take 24) := by
  refine List.map_congr_left fun k hk ↦ ?_
  rw [List.mem_range] at hk
  rw [List.drop_drop, List.drop_take, List.take_take]
  congr 2
  omega

theorem extracted_at {cl : Claim E} {log : Rpm.Log} {sh : Spec.LeanPcs.Shape} {cm : Root}
    (h : PcsUse.ClaimExtracted LeanPcs.pcsExtractor log (claimBytes cl))
    (hsh : (⟨cl.point.length⟩ : Spec.LeanPcs.Shape) = sh) (hv : sh.Valid)
    (hcm : (⟨Spec.LeanPcs.digestOfBytes (rootBytes cl.root.1 cl.root.2)⟩ : Root) = cm) :
    ∃ W : Vector K (2 ^ sh.n), LeanPcs.pcsExtractor sh cm log = some W ∧
      LeanVM.Protocol.Verifier.multilinearEval (W.toList.map ofK) cl.point = cl.value := by
  subst hsh hcm
  exact extracted_of_claim h hv

theorem rowValue_words {n : ℕ} (W : Vector K (2 ^ n)) {p : List E} (hp : p.length = n) (F : ℕ → K)
    (hF : ∀ i < 2 ^ n, W.toList.getD i 0 = F i) :
    LeanVM.Protocol.Verifier.multilinearEval (W.toList.map ofK) p = rowValue (fun y ↦ ofK (F y)) p := by
  rw [multilinearEval_eq_rowValue _ _ (by simp [hp]), rowValue, rowValue]
  refine sum_congr rfl fun y hy ↦ ?_
  rw [mem_range, hp] at hy
  rw [List.getD_eq_getElem _ _ (by simpa using hy), List.getElem_map, ← hF y hy,
    List.getD_eq_getElem _ _ (by simpa using hy)]

variable {m : Protocol} {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
  {serialize : Array UInt64 → Option (Bytes × LeanVM.Protocol.Verifier.BytecodeClaim)}

/-- **π1's link.** An accepted run at the root `root` of `F`, whose claims and `F` are extracted and whose extracted
proof fails, has words under the commitments of rounds `0` and `1` with which it is lost at the start and won at the
end of the round-by-round argument at the reference root. -/
theorem link_of (h : IsPi1 m c bytecode shape)
    (hcc : CircuitCorrect m.program m.capacity (VerifierCircuit.Statement.satisfied m.program c) serialize)
    (hsz : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      SizesFit s shape)
    (hF : Fits c (setupAt c bytecode shape refRoot)) (hfits : SetupFits (setupAt c bytecode shape refRoot))
    (root : Root) (i : Input) (stream : Bytes) (log : Rpm.Log) (done : Done) (tl : List E)
    (hlen : done.length = (roundsOf (setupAt c bytecode shape refRoot).layout).length)
    (hround : ∀ k (hk : k < done.length),
      (done[k]).1 = parseRound chainLayout k
        ((roundsOf (setupAt c bytecode shape refRoot).layout).getD k ⟨false, 0, 0⟩)
        ((chunksFrom chainLayout 0 (roundsOf (setupAt c bytecode shape refRoot).layout) stream).getD k []) ∧
      ((chunksFrom chainLayout 0 (roundsOf (setupAt c bytecode shape refRoot).layout) stream).getD k []).length =
        chainLayout.roundBytes k ((roundsOf (setupAt c bytecode shape refRoot).layout).getD k ⟨false, 0, 0⟩) ∧
      ∃ a, (done[k]).2 = drawChals (chainLayout.draw k) a)
    (hzero : (prog (setupAt c bytecode shape root) (Spec.Record.publicWords i.toList)).ZerosVanish done tl)
    (hclaims : ∀ cl ∈ ((prog (setupAt c bytecode shape root) (Spec.Record.publicWords i.toList)).out done tl).map
      claimBytes, PcsUse.ClaimExtracted LeanPcs.pcsExtractor log cl)
    (hfixed : LeanPcs.pcsExtractor m.fixedShape root log = some m.fixedWords)
    (hno : ¬ Extracts m i (extractor LeanPcs.pcsExtractor c bytecode shape serialize (witnessOf c) root i stream log)) :
    ∃ ws : List (Option Words), (∀ k < (roundsOf (setupAt c bytecode shape refRoot).layout).length,
        WordsOn (specOf (roundsOf (setupAt c bytecode shape refRoot).layout) chainLayout
          (shapesOf (setupAt c bytecode shape refRoot).layout) labelOf) log k
          ((chunksFrom chainLayout 0 (roundsOf (setupAt c bytecode shape refRoot).layout) stream).getD k [])
          (ws.getD k none)) ∧
      (rbr c (setupAt c bytecode shape refRoot) hF).LostWon i.toList (openedOf ws done) := by
  -- The setup at the root.
  obtain ⟨s', hnew, hfitsR, hshape, hwords, -, -⟩ := h.setup root
  obtain rfl := setupAt_eq c bytecode shape hnew
  have hsz' := hsz root _ hnew
  have hroot := setupAt_layout c bytecode shape refRoot root
  have hrows := length_roundsOf (setupAt c bytecode shape refRoot).layout
  -- The rounds' facts.
  have hch (k : ℕ) (hk : k < done.length) :
      (done[k]).2.length = if k = 0 then 5 else if k < 8 then 2 else 1 := by
    obtain ⟨-, -, a, ha⟩ := hround k hk
    rw [ha, length_drawChals]
  obtain ⟨h0, hl0, -⟩ := hround 0 (by omega)
  obtain ⟨h1, hl1, -⟩ := hround 1 (by omega)
  rw [getD_roundsOf _ (by omega), chunk_zero] at h0 hl0
  rw [getD_roundsOf _ (by omega), chunk_one] at h1 hl1
  have hB0 : chainLayout.roundBytes 0 (roundAt (setupAt c bytecode shape refRoot).layout 0) =
      24 * ((setupAt c bytecode shape refRoot).layout.bytecode.vars + 1) + 40 := by
    simp [ChainLayout.roundBytes, chainLayout, roundAt]
  have hB1 : chainLayout.roundBytes 1 (roundAt (setupAt c bytecode shape refRoot).layout 1) = 40 := by
    simp [ChainLayout.roundBytes, chainLayout, roundAt]
  rw [hB0] at h0 hl0
  rw [hB0, hB1] at h1 hl1
  simp only [parseRound, chunkValues, rootStart, chainLayout, roundAt, ↓reduceIte, intsAt, List.range_zero,
    List.map_nil, List.nil_append, Nat.mul_zero, add_zero, zero_add, List.drop_zero, Nat.sub_zero,
    one_ne_zero] at h0 h1
  have hlenS : 24 * ((setupAt c bytecode shape refRoot).layout.bytecode.vars + 1) + 40 ≤ stream.length := by
    rw [List.length_take] at hl0
    omega
  have hlenP : (Spec.Record.publicWords i.toList).length = inputPorts := by
    simp [Spec.Record.publicWords, inputPorts]
  have hd0 : done.getD 0 default = done[0] := List.getD_eq_getElem _ _ _
  have hd1 : done.getD 1 default = done[1] := List.getD_eq_getElem _ _ _
  have hvals0 : (done.getD 0 default).1.2 =
      (Pi1.Statement.portsOf (setupAt c bytecode shape root).layout i stream).drop inputPorts := by
    rw [hd0, h0, Pi1.Statement.portsOf, List.drop_left' hlenP, scalarsAt_take]
    rfl
  have hv0len : (done.getD 0 default).1.2.length = (setupAt c bytecode shape refRoot).layout.bytecode.vars + 1 := by
    rw [hvals0, Pi1.Statement.portsOf, List.drop_left' hlenP, List.length_map, List.length_range]
    rfl
  -- The last check.
  have hcheck : check (setupAt c bytecode shape root) (Spec.Record.publicWords i.toList) done tl = true := by
    have h2 := hzero.2 _ (List.mem_singleton_self _)
    cases hc : check (setupAt c bytecode shape root) (Spec.Record.publicWords i.toList) done tl
    · simp [hc] at h2
    · rfl
  -- The claims.
  have hRlen : ((modelOf (setupAt c bytecode shape root) (Spec.Record.publicWords i.toList) done).point
      (tailChalsOf done)).length = (setupAt c bytecode shape root).layout.packs.rowVars +
        (setupAt c bytecode shape root).layout.slots := by
    simp [Tail.point, modelOf, tailOf]
  have hvalidR := tailOf_valid (setupAt c bytecode shape root) (portsOf (Spec.Record.publicWords i.toList) done)
    hfitsR (packs_log_of_new hnew) (fun _ _ ↦ 0) ((done.getD 0 default).2 ++ (done.getD 1 default).2)
  have hpl (g : ℕ) (hg : g < 3) : (((modelOf (setupAt c bytecode shape root) (Spec.Record.publicWords i.toList)
      done).point (tailChalsOf done)).take (setupAt c bytecode shape root).layout.stacks[g]!).length =
        (setupAt c bytecode shape root).layout.stacks.getD g 0 := by
    have := hvalidR.vars g hg
    rw [List.length_take, hRlen, List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
    exact min_eq_left this
  have hmem (g : ℕ) (hg : g < 3) : claimBytes ⟨[(done.getD 0 default).1.1.getD (0, 0),
      (done.getD 1 default).1.1.getD (0, 0), rootHalves (setupAt c bytecode shape root).layout.fixed][g]!,
      ((modelOf (setupAt c bytecode shape root) (Spec.Record.publicWords i.toList) done).point
        (tailChalsOf done)).take (setupAt c bytecode shape root).layout.stacks[g]!, tl[g]!⟩ ∈
      ((prog (setupAt c bytecode shape root) (Spec.Record.publicWords i.toList)).out done tl).map claimBytes :=
    List.mem_map_of_mem (List.mem_map.2 ⟨g, List.mem_range.2 hg, rfl⟩)
  -- The words under the three roots.
  have hc1 : (⟨Spec.LeanPcs.digestOfBytes (rootBytes ((done.getD 0 default).1.1.getD (0, 0)).1
      ((done.getD 0 default).1.1.getD (0, 0)).2)⟩ : Root) = c1Commitment stream := by
    rw [hd0, h0, Option.getD_some, rootBytes_parse (by rw [hl0]; omega), List.take_take,
      Nat.min_eq_left (by omega)]
    rfl
  obtain ⟨W1, hW1, hH1⟩ := extracted_at (hclaims _ (hmem 0 (by norm_num)))
    (sh := stackShape (setupAt c bytecode shape root).layout c1) (by rw [hpl 0 (by norm_num)]; rfl)
    (hsz'.valid 0 (by norm_num)) hc1
  have hcm1 : (⟨Spec.LeanPcs.digestOfBytes (rootBytes ((done.getD 1 default).1.1.getD (0, 0)).1
      ((done.getD 1 default).1.1.getD (0, 0)).2)⟩ : Root) = chunkCommitment chainLayout 1
        ((stream.drop (24 * ((setupAt c bytecode shape refRoot).layout.bytecode.vars + 1) + 40)).take 40) := by
    rw [hd1, h1, Option.getD_some, rootBytes_parse (by rw [hl1]), chunkCommitment, rootStart]
    rfl
  obtain ⟨W2, hW2, hH2⟩ := extracted_at (hclaims _ (hmem 1 (by norm_num)))
    (sh := stackShape (setupAt c bytecode shape root).layout c2) (by rw [hpl 1 (by norm_num)]; rfl)
    (hsz'.valid 1 (by norm_num)) hcm1
  have hcmF : (⟨Spec.LeanPcs.digestOfBytes (rootBytes (rootHalves (setupAt c bytecode shape root).layout.fixed).1
      (rootHalves (setupAt c bytecode shape root).layout.fixed).2)⟩ : Root) = root := by
    show (⟨Spec.LeanPcs.digestOfBytes (rootBytes (rootHalves (Spec.LeanPcs.digestBytes root.root)).1
      (rootHalves (Spec.LeanPcs.digestBytes root.root)).2)⟩ : Root) = root
    rw [rootBytes_rootHalves, LeanPcs.digestOfBytes_digestBytes]
  obtain ⟨WF, hWF, hHF⟩ := extracted_at (hclaims _ (hmem 2 (by norm_num))) (sh := m.fixedShape)
    (by rw [hpl 2 (by norm_num), hshape]; rfl) (hshape ▸ hsz'.valid 2 (by norm_num)) hcmF
  obtain rfl : WF = m.fixedWords := Option.some.inj (hWF.symm.trans hfixed)
  dsimp only at hH1 hH2 hHF
  -- The values of the stacks at the point.
  have hvalues : ∀ g < 3, tl.getD g 0 = rowValue (fun y ↦ ofK (wordsAt (setupAt c bytecode shape refRoot)
      (wordsOf (some ⟨_, W1⟩)) (fun _ ↦ wordsOf (some ⟨_, W2⟩)) [] g y))
      (((modelOf (setupAt c bytecode shape root) (Spec.Record.publicWords i.toList) done).point
        (tailChalsOf done)).take ((setupAt c bytecode shape refRoot).layout.stacks.getD g 0)) := by
    intro g hg
    have hget : tl[g]! = tl.getD g 0 := by
      rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      rfl
    have hst : (setupAt c bytecode shape root).layout.stacks[g]! =
        (setupAt c bytecode shape refRoot).layout.stacks.getD g 0 := by
      rw [List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
      rfl
    interval_cases g
    · rw [← hget, ← hst, ← hH1]
      exact rowValue_words W1 (hpl 0 (by norm_num)) _ fun y _ ↦ rfl
    · rw [← hget, ← hst, ← hH2]
      exact rowValue_words W2 (hpl 1 (by norm_num)) _ fun y _ ↦ rfl
    · rw [← hget, ← hst, ← hHF]
      refine rowValue_words m.fixedWords (by rw [hpl 2 (by norm_num), hshape]; rfl) _ fun y hy ↦ ?_
      rw [List.getD_eq_getElem _ _ (by simpa using hy), Vector.getElem_toList, hwords y hy]
      rfl
  have hwon := won_of_check (setupAt_layout c bytecode shape refRoot root) hfits hF.packs i.toList (by rw [hlen, hrows])
    hch
    hv0len hcheck hvalues
  -- The words under the commitments of rounds `0` and `1`.
  have hcm0 : chunkCommitment chainLayout 0
      (stream.take (24 * ((setupAt c bytecode shape refRoot).layout.bytecode.vars + 1) + 40)) =
        c1Commitment stream := by
    show (⟨Spec.LeanPcs.digestOfBytes (((stream.take (24 * ((setupAt c bytecode shape refRoot).layout.bytecode.vars
      + 1) + 40)).drop (4 * 0 + 24 * 0)).take 40)⟩ : Root) = ⟨Spec.LeanPcs.digestOfBytes (stream.take 40)⟩
    rw [show 4 * 0 + 24 * 0 = 0 from rfl, List.drop_zero, List.take_take, Nat.min_eq_left (by omega)]
  refine ⟨[some ⟨_, W1⟩, some ⟨_, W2⟩], fun k hk ↦ ?_, ?_⟩
  · unfold WordsOn
    simp only [specOf, shapesOf]
    rcases k with _ | _ | k
    · refine ⟨fun h ↦ by simp at h, fun sh cm hsc ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsc)
      refine ⟨W1, ?_, rfl⟩
      rw [chunk_zero, hB0, hcm0]
      exact hW1
    · refine ⟨fun h ↦ by simp at h, fun sh cm hsc ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsc)
      refine ⟨W2, ?_, rfl⟩
      rw [chunk_one, hB0, hB1]
      exact hW2
    · refine ⟨fun _ ↦ rfl, fun sh cm hsc ↦ ?_⟩
      simp at hsc
  · obtain ⟨p, x, hsplit, hp2, htail, hchals, hprover⟩ :=
      last_facts (setupAt c bytecode shape refRoot) i.toList [some ⟨_, W1⟩, some ⟨_, W2⟩]
        (by rw [hlen, hrows]; omega) hch
    have ha := getD_openedOf [some ⟨_, W1⟩, some ⟨_, W2⟩] (done := done) (k := 0) (by omega)
    rw [hsplit]
    rw [hsplit] at ha
    obtain ⟨⟨am, ac⟩, p', rfl⟩ := List.exists_cons_of_ne_nil (show p ≠ [] by rintro rfl; simp at hp2)
    rw [List.cons_append]
    refine ⟨?_, (am, ac) :: p', x.1, x.2, rfl, ?_⟩
    · show ¬ pre c (setupAt c bytecode shape refRoot) i.toList [] am
      simp only [pre, firstOf, List.headD_nil, List.length_nil, ↓reduceIte, or_false, not_not]
      simp only [List.cons_append, List.getD_cons_zero, Prod.mk.injEq] at ha
      rw [ha.1]
      refine (lost_fixed (setupAt_layout c bytecode shape refRoot root) rfl _ _ _).mp ?_
      by_contra hnl
      exact hno (extracts_of_not_lost h hcc hnew hW1 (by rwa [← hd0, hvals0] at hnl))
    · show post c (setupAt c bytecode shape refRoot) i.toList ((am, ac) :: p') x.1 x.2
      unfold post
      right
      rw [htail, hchals, hprover]
      simp only [List.length_cons] at hp2
      simp only [List.length_cons, show p'.length + 1 ≠ 0 by omega, show p'.length + 1 ≠ 1 by omega, ↓reduceIte]
      exact hwon

end Pi1.Proof.Knowledge

end
