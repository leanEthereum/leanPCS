-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Basic
public import Pi1.Sound.Inst.Claims
import Pi1.Sound.Link.First
public import Pi1.Sound.Decode
import Pi1.Sound.Link.Glue
public import Pi1.Sound.Link.Rounds
public import Pi1.Ids.Checks.Counts
import Pi1.Ids.Final.Link
public import Pi1.Ids.Assemble
public import Pi1.Sound.Code.Link
import Pi1.Sound.Link.Shapes
import Pi1.Bytes
import Base.Evm.Words

/-!
# π1's instance of the chain (`Link.Parts`), from the PIOP and the code link

**`partsOf`**: at a deployment in scope, the chain program of the code link (`Code.prog`, `reduce_obsEq`), C1's and
C2's commitments at rounds `0` and `c2Round` (`shapesOf`), π1-rec4's PIOP (`Pi1.Ids.piop`, on its identity model's
bridges) and the decoding (`decode`) are an instance of the chain (`Link.Parts`). Its link (`link_of`) reads, off an
accepted run: the transcript fitting the rounds, its row counts in range (round `0`'s zeros), the batch's challenges
narrow, the three claims as the rounds' words (`words_of_claim`, `setup_of_claim`, on `OutFacts`), and round `0`'s
relation false of `C1`'s extracted words (`not_relK`); then the PIOP's `lostWon`.
-/

@[expose] public section

open Security

namespace Pi1.Sound.Inst

open Spec Spec.Pi1 Spec.Field Pi1.Rounds Pi1.Sound.Code Pi1.Sound.Link Security.Pi1 LeanPcs.Field

/-- Words read at a shape equal to another are read at it. -/
theorem extracted_at {n : ℕ} {sh : Spec.LeanPcs.Shape} (h : (⟨n, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape) = sh)
    {c : Spec.LeanPcs.Commitment} {log : Rpm.Log} {W : Vector K (2 ^ n)}
    (hW : LeanPcs.pcsExtractor ⟨n, Spec.Frame.logInvRate⟩ c log = some W) :
    ∃ W', LeanPcs.pcsExtractor sh c log = some W' ∧ (⟨n, W⟩ : Chain.Words) = ⟨sh.n, W'⟩ := by
  subst h
  exact ⟨W, hW, rfl⟩

/-- A count read as a 4-byte integer is one below `2^32`, in limb `0`. -/
theorem int_facts (b : Bytes) (hb : b.length ≤ 4) :
    (eK (beWord b)).c1 = 0 ∧ (eK (beWord b)).c2 = 0 ∧ (eK (beWord b)).c0.lane.toNat < 2 ^ 32 := by
  refine ⟨rfl, rfl, ?_⟩
  show (beWord b).toNat < 2 ^ 32
  rw [Pi1.Bytes.toNat_beWord]
  have h1 := Base.Evm.beNat_lt b
  have h2 : (256 : ℕ) ^ b.length ≤ 256 ^ 4 := Nat.pow_le_pow_right (by norm_num) hb
  have h3 : Spec.beNat b < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h3]
  omega

/-- The deployment as the identity model's. -/
def depOf (deployment : Deployment) : Pi1.Ids.Dep := ⟨deployment.shape, deployment.program⟩

theorem wsOf_getD_other (κ : ℕ) (w1 w2 : Chain.Words) {k : ℕ} (h0 : k ≠ 0) (h2 : k ≠ flockEnd κ) :
    (Pi1.Ids.wsOf κ w1 w2).getD k none = none := by
  unfold Pi1.Ids.wsOf
  rw [List.getD_eq_getElem?_getD]
  by_cases hk : k < 29 + κ
  · simp [List.getElem?_map, List.getElem?_range hk, h0, h2]
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem heights_le {S : Shape} (hd : S ∈ shapes) : ∀ r ∈ S.heights, r ≤ 31 := by
  rcases shape_cases hd with rfl | rfl <;> decide +kernel

theorem valid_of {sh : Spec.LeanPcs.Shape} (hr : sh.logInvRate = 1) (h1 : 16 ≤ sh.n) (h2 : sh.n ≤ 32) : sh.Valid :=
  ⟨h1, h2, by omega, by omega⟩

/-- `C1`'s PCS shape is valid at the reference shapes. -/
theorem c1Shape_valid {S : Shape} (hd : S ∈ shapes) : (c1Shape S).Valid := by
  have h : (c1Shape S).n = 27 ∨ (c1Shape S).n = 23 := by
    rcases shape_cases hd with rfl | rfl
    · exact Or.inl c1Vars_reference
    · exact Or.inr c1Vars_bench8
  exact valid_of rfl (by rcases h with h | h <;> rw [h] <;> decide) (by rcases h with h | h <;> rw [h] <;> decide)

/-- `C2`'s PCS shape is valid at the reference shapes. -/
theorem c2Shape_valid {S : Shape} (hd : S ∈ shapes) : (c2Shape S).Valid := by
  have h : (c2Shape S).n = 26 ∨ (c2Shape S).n = 23 := by
    rcases shape_cases hd with rfl | rfl
    · exact Or.inl c2Vars_reference
    · exact Or.inr c2Vars_bench8
  exact valid_of rfl (by rcases h with h | h <;> rw [h] <;> decide) (by rcases h with h | h <;> rw [h] <;> decide)

theorem rounds_c2 (S : Shape) : (rounds S).getD (c2Round S) ⟨false, 0, 0⟩ = ⟨true, Spec.Pi1.kBits + 1, 4⟩ := by
  unfold rounds c2Round
  rw [List.getD_eq_getElem?_getD, show 1 + (flockRounds S).length = (flockRounds S).length + 1 by omega]
  simp only [List.append_assoc, List.cons_append, List.getElem?_cons_succ, List.nil_append]
  rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

/-- `C2`'s round is not round `0`. -/
theorem c2Round_ne_zero (S : Shape) : c2Round S ≠ 0 := by unfold c2Round; omega

/-- **A root's words**: a round with a root and one value after it, parsed from its chunk, whose claim at a point of
`sh`'s variables was extracted, has words at `sh` under the chunk's commitment, which the claim holds of. -/
theorem words_at {L : Layout} {j : ℕ} {s : RoundSpec} (hr : s.root = true)
    (h1 : s.nv - L.ints j - L.pre j = 1) {chunk : Bytes} (hb : chunk.length = L.roundBytes j s)
    (hfit : L.ints j + L.pre j ≤ s.nv) {roots : E × E} {ood : E}
    (hroot : (parseRound L j s chunk).1 = some roots) (hood : (parseRound L j s chunk).2.getLast? = some ood)
    {log : Rpm.Log} {sh : Spec.LeanPcs.Shape} {pt : List E} {v : E}
    (hsh : (⟨pt.length, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape) = sh) (hv : sh.Valid)
    (hext : PcsUse.ClaimExtracted LeanPcs.pcsExtractor log (claimOf (rootBytes roots.1 roots.2) ood pt v)) :
    ∃ W, LeanPcs.pcsExtractor sh (chunkCommitment L j chunk) log = some W ∧ Pi1.Ids.HoldsW ⟨sh.n, W⟩ pt v := by
  obtain ⟨W, hW, hH⟩ := words_of_claim hr h1 hb hfit hroot hood (by rw [hsh]; exact hv) hext
  obtain ⟨W', hW', heq⟩ := extracted_at hsh hW
  exact ⟨W', hW', by rw [← heq]; exact (Pi1.Ids.holdsW_iff _ _ _).mpr ⟨rfl, hH⟩⟩

/-- **The words on the chunks**, as the chain's spec asks: `C1`'s under round `0`'s chunk, `C2`'s under
`c2Round`'s, none elsewhere. -/
theorem wordsOn_wsOf {S : Shape} {log : Rpm.Log} {stream : Bytes} {W1 : Vector K (2 ^ (c1Shape S).n)}
    {W2 : Vector K (2 ^ (c2Shape S).n)}
    (hW1 : LeanPcs.pcsExtractor (c1Shape S)
      (chunkCommitment (layout S) 0 ((chunksFrom (layout S) 0 (rounds S) stream).getD 0 [])) log = some W1)
    (hW2 : LeanPcs.pcsExtractor (c2Shape S) (chunkCommitment (layout S) (c2Round S)
      ((chunksFrom (layout S) 0 (rounds S) stream).getD (c2Round S) [])) log = some W2) (k : ℕ) :
    WordsOn (specOf (rounds S) (layout S) (shapesOf S) labelOf) log k
      ((chunksFrom (layout S) 0 (rounds S) stream).getD k [])
          ((Pi1.Ids.wsOf (kappa S) ⟨_, W1⟩ ⟨_, W2⟩).getD k none) := by
  have hκ : c2Round S = 28 + kappa S := c2Round_eq _
  refine ⟨fun h ↦ ?_, fun sh cm h ↦ ?_⟩
  · simp only [specOf, Option.map_eq_none_iff, shapesOf] at h
    split_ifs at h with h0 h2
    exact wsOf_getD_other _ _ _ h0 (by rw [← hκ]; exact h2)
  · simp only [specOf, Option.map_eq_some_iff, shapesOf] at h
    obtain ⟨sh', hsh, he⟩ := h
    cases he
    split_ifs at hsh with h0 h2
    · cases hsh
      subst h0
      exact ⟨W1, hW1, Pi1.Ids.wsOf_zero _ _ _⟩
    · cases hsh
      subst h2
      refine ⟨W2, hW2, ?_⟩
      rw [hκ]
      exact Pi1.Ids.wsOf_c2 _ _ _

/-- **The row counts read at round `0` are in range**: on a transcript whose round `0` is parsed from the stream and
on which the chain program's zeros vanish, its six counts fit their heights. -/
theorem countsFit_round0 {S : Shape} (hd : S ∈ shapes) (pw : List E) (stream : Bytes) {done : Done} {tl : List E}
    (hdl0 : 0 < done.length)
    (hp0 : (done[0]).1 = parseRound (layout S) 0 ((rounds S).getD 0 ⟨false, 0, 0⟩)
      ((chunksFrom (layout S) 0 (rounds S) stream).getD 0 []))
    (hz : (prog S pw).ZerosVanish done tl) : Pi1.Ids.CountsFit S ((roundAt done 0).1.2.take 6) := by
  have h6 := heights_length hd
  have hrd0 : roundAt done 0 = done[0] := by
    simp [roundAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdl0]
  have hvals0 : (roundAt done 0).1.2 = chunkValues (layout S) 0 ((rounds S).getD 0 ⟨false, 0, 0⟩)
      ((chunksFrom (layout S) 0 (rounds S) stream).getD 0 []) := by
    rw [hrd0, hp0]; rfl
  have htake : (roundAt done 0).1.2.take 6 = intsAt ((chunksFrom (layout S) 0 (rounds S) stream).getD 0 []) 6 := by
    rw [hvals0, chunkValues, show (layout S).ints 0 = 6 by simp [layout, h6], List.append_assoc,
      List.take_left' (length_intsAt _ _)]
  have hz0 : ∀ z ∈ countZerosE S.heights ((roundAt done 0).1.2.take 6), z = 0 := by
    have := hz.1 0 hdl0
    rw [List.take_zero] at this
    intro z hz'
    apply this
    simpa [prog, hrd0, h6] using hz'
  refine Pi1.Ids.countsFit_of_zeros _ _ (by rw [htake, length_intsAt, h6]) (heights_le hd) (fun x hx ↦ ?_) hz0
  rw [htake] at hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact int_facts _ (by simp)

/-- **The batch's rounds drew narrow challenges**: on a transcript whose draws are the layout's, every round from
`c2Round S + 2` on drew one narrow challenge. -/
theorem narrow_of_draws {S : Shape} {done : Done}
    (hdraw : ∀ k (hk : k < done.length), ∃ a, (done[k]).2 = drawChals ((layout S).draw k) a) :
    ∀ x ∈ done.drop (c2Round S + 2), ∃ z, x.2 = [Pi1.Rounds.narrowE z] := by
  intro x hx
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_drop] at hix
  have hj : c2Round S + 2 + i < done.length := by simp at hi; omega
  obtain ⟨a, ha⟩ := hdraw _ hj
  rw [← hix]
  refine narrow_of ?_ ha
  simp only [layout]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

section Link

open Pi1.Ids Pi1.Piop

variable (deployment : Deployment) {F : _root_.KeccakVm.KeccakFlockSpec} (hT : Pi1.Flock.Keccak.TerminalSpecK F)
  {inst : St4 → Lv42.Protocol.M3Instance}
  {stack : (s : St4) → Stk → LeanPcs.Protocol.Column (inst s).μ} {input : (s : St4) → (inst s).Stmt}
  (B : BusModelG inst stack input) (P : St4 → Stk → List E → Done → Stk → List (Polynomial E))
  {d n degBad np : ℕ} (br : Bridges4 (depOf deployment) hT (rel4 deployment) B P d n degBad np)
  (hr : rounds deployment.shape = rec4Rounds 7 (depOf deployment).κ valuesCount np)
  (hP : ∀ (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (x y : UMsg × List E) (c2 : Stk),
    fd.length = 28 + (depOf deployment).κ → P s c1 ch (fd ++ [x]) c2 = P s c1 ch (fd ++ [y]) c2)

/-- **π1's link** (`Parts.link`) from the PIOP's `lostWon`. -/
theorem link_of (fb : FinalBridges (depOf deployment)) (hd : deployment.shape ∈ shapes) (hval : deployment.Valid)
    (hout : OutFacts deployment.shape)
    (pi stream : Bytes) (setup : Spec.LeanPcs.Commitment) (log : Rpm.Log) (done : Done) (tl : List E)
    (_h32 : pi.length = 32) (hdl : done.length = (rounds deployment.shape).length)
    (hparse : ∀ k (hk : k < done.length), (done[k]).1 = parseRound (layout deployment.shape) k
        ((rounds deployment.shape).getD k ⟨false, 0, 0⟩)
        ((chunksFrom (layout deployment.shape) 0 (rounds deployment.shape) stream).getD k []) ∧
      ((chunksFrom (layout deployment.shape) 0 (rounds deployment.shape) stream).getD k []).length =
        (layout deployment.shape).roundBytes k ((rounds deployment.shape).getD k ⟨false, 0, 0⟩) ∧
      ∃ a, (done[k]).2 = drawChals ((layout deployment.shape).draw k) a)
    (htl : tl.length = (prog deployment.shape (publicWords pi)).tail)
    (hz : (prog deployment.shape (publicWords pi)).ZerosVanish done tl)
    (hcl : ∀ i < 3, ∀ c, (claims setup ((prog deployment.shape (publicWords pi)).out done tl))[i]? = some c →
      PcsUse.ClaimExtracted LeanPcs.pcsExtractor log c)
    (hsetup : LeanPcs.pcsExtractor (setupShape deployment.shape) setup log =
      some (setupWords deployment.program deployment.shape))
    (hkv : ¬ Spec.KeccakVm.KvHolds deployment.program pi
      (extractor LeanPcs.pcsExtractor decode deployment pi stream log)) :
    ∃ ws : List (Option Chain.Words), (∀ k < (rounds deployment.shape).length,
        WordsOn (specOf (rounds deployment.shape) (layout deployment.shape) (shapesOf deployment.shape) labelOf)
          log k ((chunksFrom (layout deployment.shape) 0 (rounds deployment.shape) stream).getD k [])
          (ws.getD k none)) ∧
      (piop (depOf deployment) hT B P br hr hP).LostWon pi (openedOf ws done) := by
  have h6 := heights_length hd
  have hdl0 : 0 < done.length := by rw [hdl]; simp [rounds]
  have hd' : DoneFits (rounds deployment.shape) done :=
    doneFits_of _ _ (layout_fits deployment.shape) _ done hdl fun k hk ↦ ⟨(hparse k hk).1, (hparse k hk).2.2⟩
  have htl3 : tl.length = 3 := htl.trans (prog_tail _ _)
  obtain ⟨p1, v1, p2, v2, p3, v3, hop, hl1, hl2, hl3, hr0, ho0, hr2, ho2⟩ := hout (publicWords pi) done tl hd' htl3
  set out := (prog deployment.shape (publicWords pi)).out done tl
  have hcls : claims setup out = [claimOf (rootBytes out.roots.1.1 out.roots.1.2) out.oods.1 p1 v1,
      claimOf (rootBytes out.roots.2.1 out.roots.2.2) out.oods.2 p2 v2,
      claimOf (Spec.LeanPcs.digestBytes setup.root) setup.oodValue p3 v3] := by
    simp [claims, hop]
  have he0 := hcl 0 (by norm_num) _ (by rw [hcls]; rfl)
  have he1 := hcl 1 (by norm_num) _ (by rw [hcls]; rfl)
  have he2 := hcl 2 (by norm_num) _ (by rw [hcls]; rfl)
  -- `C1`'s words, at round `0`.
  have hrd0 : roundAt done 0 = done[0] := by
    simp [roundAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdl0]
  have hc2 := c2Round_ne_zero deployment.shape
  have hs0 : (rounds deployment.shape).getD 0 ⟨false, 0, 0⟩ = ⟨true, deployment.shape.heights.length + 1, 3⟩ := rfl
  have hp0 := hparse 0 hdl0
  obtain ⟨W1, hW1, hH1⟩ := words_at (L := layout deployment.shape) (j := 0)
    (s := (rounds deployment.shape).getD 0 ⟨false, 0, 0⟩) (by rw [hs0]) (by rw [hs0]; simp [layout, h6, Ne.symm hc2])
    hp0.2.1 (by rw [hs0]; exact (layout_fits deployment.shape 0 (by simp [rounds])).1)
    (by rw [← hp0.1, ← hrd0]; exact hr0) (by rw [← hp0.1, ← hrd0]; exact ho0) (by rw [hl1]; rfl) (c1Shape_valid hd) he0
  -- `C2`'s words, at round `c2Round`.
  have hc2l : c2Round deployment.shape < done.length := by
    rw [hdl]; simp [rounds, c2Round]; omega
  have hrd2 : roundAt done (c2Round deployment.shape) = done[c2Round deployment.shape] := by
    simp [roundAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc2l]
  have hp2 := hparse _ hc2l
  obtain ⟨W2, hW2, hH2⟩ := words_at (L := layout deployment.shape) (j := c2Round deployment.shape)
    (s := (rounds deployment.shape).getD (c2Round deployment.shape) ⟨false, 0, 0⟩) (by rw [rounds_c2])
    (by rw [rounds_c2]; simp [layout, hc2]) hp2.2.1 (by rw [rounds_c2]; simp [layout, hc2])
    (by rw [← hp2.1, ← hrd2]; exact hr2) (by rw [← hp2.1, ← hrd2]; exact ho2) (by rw [hl2]; rfl)
    (c2Shape_valid hd) he1
  have hκ : c2Round deployment.shape = 28 + (depOf deployment).κ := c2Round_eq _
  have hWc : LeanPcs.pcsExtractor (c1Shape deployment.shape) (c1Commitment stream) log = some W1 := by
    rw [← chunk0_commitment _ h6 stream]; exact hW1
  refine ⟨Pi1.Ids.wsOf (depOf deployment).κ ⟨_, W1⟩ ⟨_, W2⟩, fun k _ ↦ wordsOn_wsOf hW1 hW2 k, ?_⟩
  -- The PIOP's `lostWon`: the counts in range, the batch's challenges narrow, the three claims on the words.
  have hclaims : ∀ op ∈ out.openings,
      Pi1.Ids.HoldsW (Pi1.Ids.wordsFor (depOf deployment) ⟨_, W1⟩ ⟨_, W2⟩ op.1) op.2.1 op.2.2 := by
    rw [hop]
    intro op hop'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop'
    rcases hop' with rfl | rfl | rfl
    · rw [Pi1.Ids.wordsFor_c1]; exact hH1
    · rw [Pi1.Ids.wordsFor_c2]; exact hH2
    · rw [Pi1.Ids.wordsFor_setup]
      exact setup_of_claim hsetup hl3 (Pi1.Sound.setupShape_valid _ hd) he2
  exact Pi1.Ids.lostWon (depOf deployment) hT B P br hr hP fb pi done tl _ _ hd' htl3 hz
    (countsFit_round0 hd _ stream hdl0 hp0.1 hz) (Pi1.Ids.flockGood_fdD (depOf deployment) done (hr ▸ hd')) h6
    (by rw [show 30 + (depOf deployment).κ = c2Round deployment.shape + 2 by omega]
        exact narrow_of_draws fun k hk ↦ (hparse k hk).2.2) hclaims
    (Pi1.Ids.not_rel4 deployment pi _ _ (not_relK hd hval hWc hkv _))

/-- **π1's instance of the chain** at a deployment in scope, from the code link's result facts, π1-rec4's PIOP on its
identity model's bridges, and the decoding. -/
noncomputable def partsOf (fb : FinalBridges (depOf deployment)) (hd : deployment.shape ∈ shapes)
    (hval : deployment.Valid) (hout : OutFacts deployment.shape) : Parts deployment where
  rounds := rounds deployment.shape
  layout := layout deployment.shape
  prog := prog deployment.shape
  prog_rounds := prog_rounds deployment.shape
  fits := layout_fits deployment.shape
  obs := reduce_obsEq deployment.shape hd
  shapes := shapesOf deployment.shape
  R := piop (depOf deployment) hT B P br hr hP
  decode := decode
  link := link_of deployment hT B P br hr hP fb hd hval hout

end Link

end Pi1.Sound.Inst

end
