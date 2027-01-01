module

public import LeanPcs.Params.Check
public import LeanPcs.Sound.Levels
public import LeanPcs.Protocol.Whir.Params.Deployed
import LeanPcs.Protocol.Whir.Sound.Descent

/-!
# The deployed leanPCS parameters

Level `i` of a valid shape is the code `pcsCodes shape i`: the certificate `pcsCertOf` of the
level and its folds in `ladder`. From `pcsShapeOK_all`:

* `LevelFacts`: what `levelChecks` says of a level, among them the fold group after its grind,
  `(2 L + exc) 2^(securityBits − g) ≤ |E|`, with no factor for the lanes;
* `pcsRounds`: the fold rounds' bounds of every level, each within `pcsEps = 2^-securityBits`
  after the level's own grind;
* `ladderOK_of_chain`: the ladder's groups (`MidOK`, `FinalOK`) within `pcsEps`;
* `Level0Facts`, `candidates_facts`, `candidates_subsingleton`, `traceGood_cands`: level 0,
  analysed in the unique-decoding regime: at its threshold a word has at most one candidate;
* **`deployedOpeningSpec`**: leanPCS's opening from `OpeningPre` at level 0's threshold.
-/

@[expose] public section

namespace LeanPcs

open Spec.LeanPcs LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol.Verifier LeanPcs.Protocol.Compile LeanVM.Prover
  LeanVM.Protocol
open LeanVM.Protocol.Compile (Word)
open LeanPcs.Protocol.Whir LeanPcs.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Params (Cert natMul_inv_pow_le div_card)
open LeanPcs.Protocol.Whir.Params (mkCode mkCode_eq
  div_card_le_pow div_card_lt_one_pow eTail_le_pow eQ_le_pow eQuery_lt_one_pow eQL_le_pow eOod_eq)

noncomputable section

/-- The round-by-round error every verifier message of leanPCS is held to after its grind,
`2^-160`. -/
def pcsEps : ENNReal := 2⁻¹ ^ securityBits

/-! ### The codes -/

/-- The certificate of level `i` of the shape `(n, R)`. -/
def pcsCertOf (n R i : ℕ) : Params.Cert := (pcsCertsOf n R).getD i Params.junkCert

/-- The folds of level `i` of the shape `(n, R)` (`0` off its ladder). -/
def pcsFoldOf (n R i : ℕ) : ℕ := (((Spec.LeanPcs.ladder n R).getD []).map (·.whir.fold)).getD i 0

/-- The codes of a shape's levels. -/
def pcsCodes (shape : Shape) (i : ℕ) : LevelCode :=
  mkCode (pcsCertOf shape.n shape.logInvRate i) (pcsFoldOf shape.n shape.logInvRate i)

/-- Level 0's threshold. -/
def thr0 (shape : Shape) : ℕ := (pcsCodes shape 0).A

/-- Level 0's list bound. -/
def listMax0 (shape : Shape) : ℕ := Protocol.Whir.Sound.LevelCode.listMax (pcsCodes shape 0)

/-- A checked level's code reads its certificate. -/
theorem code_facts {c : Params.Cert} {ℓ : ℕ} (h : c.κ + c.R ≤ 64 ∧ 1 ≤ c.R) :
    (mkCode c ℓ).κ = c.κ ∧ (mkCode c ℓ).R = c.R ∧ (mkCode c ℓ).A = c.A ∧
      (mkCode c ℓ).n = c.n ∧ (mkCode c ℓ).deg = c.D ∧ Protocol.Whir.Sound.LevelCode.listMax (mkCode c ℓ) = c.list :=
  LeanPcs.Protocol.Whir.Params.code_facts h

theorem mkCode_fold (c : Params.Cert) (ℓ : ℕ) : (mkCode c ℓ).ℓ = ℓ := by
  unfold mkCode
  split_ifs <;> rfl

/-! ### The error arithmetic -/

/-- A fold round's escape, `N/|E|`, after a grind of `g ≤ 16` bits is within `pcsEps`, from
`N · 2^(securityBits − g) ≤ |E|`. -/
theorem eFold_grind_le {N g : ℕ} (hg : g ≤ 16) (h : N * 2 ^ (securityBits - g) ≤ 2 ^ 192) :
    (2 : ENNReal)⁻¹ ^ g * ((N : ENNReal) / Fintype.card E) ≤ pcsEps := by
  have hs : securityBits = 160 := rfl
  rw [Params.div_card, pcsEps]
  calc (2 : ENNReal)⁻¹ ^ g * ((N : ENNReal) * 2⁻¹ ^ 192)
        = (N : ENNReal) * 2⁻¹ ^ (g + 192) := by rw [pow_add]; ring
    _ ≤ _ := Params.natMul_inv_pow_le (by
      calc N * 2 ^ securityBits = N * 2 ^ (securityBits - g) * 2 ^ g := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
        _ ≤ 2 ^ 192 * 2 ^ g := Nat.mul_le_mul_right _ h
        _ = 2 ^ (g + 192) := by rw [pow_add, mul_comm])

/-! ### The levels -/

/-- What `levelChecks` checks of a level, `κprev` the variables before its folds. -/
structure LevelFacts (κprev : ℕ) (c : Params.Cert) (level : Level) : Prop where
  ok : c.Valid
  hκ : c.κ + level.whir.fold = κprev
  hrate : level.whir.logInvRate = c.R
  h64 : c.κ + c.R ≤ 64
  hfold : 1 ≤ level.whir.fold
  hgap : c.n * c.D < c.A * c.A
  hg : level.foldGrindingBits ≤ 16
  hF : (2 * c.list + c.exc) * 2 ^ (securityBits - level.foldGrindingBits) ≤ 2 ^ 192
  hq : (c.A - 1) ^ level.whir.queries * 2 ^ (securityBits - LeanVM.Parameters.Whir.queryGrindingBits) ≤
    c.n ^ level.whir.queries

theorem levelFacts_of {κprev : ℕ} {c : Params.Cert} {level : Level}
    (h : levelChecks κprev c level = true) : LevelFacts κprev c level := by
  simp only [levelChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem LevelFacts.hR {κprev : ℕ} {c : Params.Cert} {level : Level} (F : LevelFacts κprev c level) :
    c.κ + c.R ≤ 64 ∧ 1 ≤ c.R := ⟨F.h64, Params.Cert.Valid.hR F.ok⟩

/-- **The fold rounds of a checked level**, at the code `P` that reads its certificate, within
`pcsEps` after the level's grind. -/
noncomputable def roundBoundsMk {κprev : ℕ} {c : Params.Cert} {level : Level} {P : LevelCode}
    (hP : P = mkCode c level.whir.fold) (F : LevelFacts κprev c level) :
    RoundBoundsI P level.foldGrindingBits pcsEps := by
  subst hP
  rw [mkCode_eq F.hR]
  exact
    { mca := c.exc
      hline := fun _ _ _ _ _ dom' ↦ Params.Cert.lineExactA F.ok dom'
      hthr := fun _ ↦ Params.Cert.D_lt_A F.ok
      gap := fun _ ↦ F.hgap
      eF := fun _ ↦ eFold_grind_le F.hg F.hF }

theorem finalOK_of {κprev : ℕ} {c : Params.Cert} {level : Level} (F : LevelFacts κprev c level) :
    FinalOK (mkCode c level.whir.fold) level.whir.queries pcsEps := by
  rw [mkCode_eq F.hR]
  exact { hA := Nat.one_le_of_lt (Params.Cert.D_lt_A F.ok),
          eQ := eQ_le_pow (b := securityBits) (by decide) F.hq,
          eQ1 := eQuery_lt_one_pow (b := securityBits) (by decide) F.hq,
          eT := eTail_le_pow (b := securityBits) (by decide) }

theorem midOK_of {κprev : ℕ} {c c' : Params.Cert} {level level' : Level}
    (F : LevelFacts κprev c level) (F' : LevelFacts c.κ c' level')
    (hl : ((c.A - 1) ^ level.whir.queries * 2 ^ 192 + (level.whir.queries + 1) * c'.list *
        c.n ^ level.whir.queries) * 2 ^ (securityBits - LeanVM.Parameters.Whir.queryGrindingBits) ≤
      c.n ^ level.whir.queries * 2 ^ 192)
    (ho : c'.list.choose 2 * c.κ * 2 ^ securityBits ≤ 2 ^ 192) (h1 : 1 ≤ c.κ) :
    LeanPcs.Protocol.Whir.Sound.MidOK (mkCode c level.whir.fold) (mkCode c' level'.whir.fold) level.whir.queries
      pcsEps := by
  have ho' : (2 : ENNReal)⁻¹ ^ 0 *
      LeanPcs.Protocol.Whir.Sound.eOod (mkCode c level.whir.fold) (mkCode c' level'.whir.fold) ≤ pcsEps := by
    rw [pow_zero, one_mul, eOod_eq (by rw [mkCode_eq F.hR]; exact h1),
      (code_facts F.hR).1, (code_facts F'.hR).2.2.2.2.2]
    exact div_card_le_pow ho
  have hlt : pcsEps < 1 := by
    rw [pcsEps]
    exact pow_lt_one₀ (by positivity) (ENNReal.inv_lt_one.mpr (by norm_num)) (by decide)
  rw [mkCode_eq F.hR, mkCode_eq F'.hR] at *
  refine { hκ := ?_, hℓ := F.hfold, hA := Nat.one_le_of_lt (Params.Cert.D_lt_A F.ok),
           gap := F'.hgap, eO := by simpa using ho', eO1 := lt_of_le_of_lt (by simpa using ho') hlt,
           eQ := eQL_le_pow (bits := securityBits) (by decide) hl,
           eQ1 := eQuery_lt_one_pow (b := securityBits) (by decide) F.hq }
  have := F'.hκ; dsimp only; omega

theorem levelChecks_of_chain {κp : ℕ} {c : Params.Cert} {rest : List Params.Cert} {level : Level}
    {levels : List Level} (h : chainChecks κp (c :: rest) (level :: levels) = true) :
    levelChecks κp c level = true := by
  match rest, levels, h with
  | [], [], h => exact h
  | [], _ :: _, h => simp [chainChecks] at h
  | _ :: _, [], h => simp [chainChecks] at h
  | _ :: _, _ :: _, h =>
    simp only [chainChecks, Bool.and_eq_true] at h
    exact h.1.1.1.1

/-- **The ladder's groups** from the chain's checks. -/
theorem ladderOK_of_chain (codes : ℕ → LevelCode) :
    ∀ (cs : List Params.Cert) (levels : List Level) (κp i : ℕ), chainChecks κp cs levels = true →
      (∀ j (hj : j < cs.length) (hj' : j < levels.length),
        codes (i + j) = mkCode cs[j] levels[j].whir.fold) →
      LeanPcs.Protocol.Whir.Sound.LadderOK codes pcsEps i (levels.map (·.whir))
  | [], _, _, _, h, _ => by simp [chainChecks] at h
  | [_], [], _, _, h, _ => by simp [chainChecks] at h
  | [_], _ :: _ :: _, _, _, h, _ => by simp [chainChecks] at h
  | _ :: _ :: _, [], _, _, h, _ => by simp [chainChecks] at h
  | _ :: _ :: _, [_], _, _, h, _ => by simp [chainChecks] at h
  | [c], [level], κp, i, h, hc => by
    have F := levelFacts_of (κprev := κp) (c := c) (level := level) h
    have h0 : codes i = mkCode c level.whir.fold := hc 0 (by simp) (by simp)
    show LeanPcs.Protocol.Whir.Sound.LadderOK codes pcsEps i [level.whir]
    rw [LeanPcs.Protocol.Whir.Sound.LadderOK, h0]
    refine ⟨(mkCode_fold _ _).symm, ?_, finalOK_of F⟩
    rw [(code_facts F.hR).2.1]
    exact F.hrate
  | c :: c' :: rest, level :: level' :: levels, κp, i, h, hc => by
    have h' := h
    simp only [chainChecks, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨⟨h1, hl⟩, ho⟩, hκ1⟩, hrest⟩ := h'
    have F := levelFacts_of h1
    have F' := levelFacts_of (levelChecks_of_chain hrest)
    have h0 : codes i = mkCode c level.whir.fold := hc 0 (by simp) (by simp)
    have h1' : codes (i + 1) = mkCode c' level'.whir.fold := hc 1 (by simp) (by simp)
    show LeanPcs.Protocol.Whir.Sound.LadderOK codes pcsEps i (level.whir :: level'.whir :: levels.map (·.whir))
    rw [LeanPcs.Protocol.Whir.Sound.LadderOK, h0, h1']
    refine ⟨(mkCode_fold _ _).symm, by rw [(code_facts F.hR).2.1]; exact F.hrate,
      midOK_of F F' hl ho hκ1, ?_⟩
    exact ladderOK_of_chain codes (c' :: rest) (level' :: levels) c.κ (i + 1) hrest
      fun j hj hj' ↦ by
        rw [show i + 1 + j = i + (j + 1) by omega]
        exact hc (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
          (by simp only [List.length_cons] at hj' ⊢; omega)

/-- Every level of a passing chain passes its own checks. -/
theorem chain_levelFacts : ∀ (cs : List Params.Cert) (levels : List Level) (κp : ℕ),
    chainChecks κp cs levels = true → cs.length = levels.length ∧
      ∀ j (hj : j < cs.length) (hj' : j < levels.length),
        ∃ κprev, LevelFacts κprev cs[j] levels[j]
  | [], _, _, h => by simp [chainChecks] at h
  | [_], [], _, h => by simp [chainChecks] at h
  | [_], _ :: _ :: _, _, h => by simp [chainChecks] at h
  | _ :: _ :: _, [], _, h => by simp [chainChecks] at h
  | _ :: _ :: _, [_], _, h => by simp [chainChecks] at h
  | [c], [level], κp, h => ⟨rfl, fun j hj _ ↦ by
      obtain rfl : j = 0 := by simpa using hj
      exact ⟨κp, levelFacts_of h⟩⟩
  | c :: c' :: rest, level :: level' :: levels, κp, h => by
    have h' := h
    simp only [chainChecks, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, hrest⟩ := h'
    obtain ⟨hlen, ih⟩ := chain_levelFacts (c' :: rest) (level' :: levels) c.κ hrest
    refine ⟨by simp only [List.length_cons] at hlen ⊢; omega, fun j hj hj' ↦ ?_⟩
    rcases j with _ | j
    · exact ⟨κp, levelFacts_of h1⟩
    · exact ih j (by simp only [List.length_cons] at hj ⊢; omega)
        (by simp only [List.length_cons] at hj' ⊢; omega)

/-! ### The shapes -/

/-- What `pcsShapeOK` checks. -/
theorem shapeOK_facts {n R : ℕ} (hok : pcsShapeOK n R = true) :
    ∃ levels c rest, Spec.LeanPcs.ladder n R = some levels ∧ pcsCertsOf n R = c :: rest ∧
      chainChecks n (c :: rest) levels = true ∧ c.R = R ∧
      levels.head?.map (·.whir.fold) = some LeanVM.Parameters.Whir.initialFold ∧ c.list = 1 := by
  unfold pcsShapeOK at hok
  rcases hc : Spec.LeanPcs.ladder n R with _ | levels <;> rcases hl : pcsCertsOf n R with _ | ⟨c, rest⟩ <;>
    rw [hc, hl] at hok <;> simp only [Bool.false_eq_true] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  exact ⟨levels, c, rest, rfl, rfl, h1, h2, h3, h4⟩

/-- A level of the ladder reads its certificate and its ladder level. -/
theorem pcsCodes_eq {shape : Shape} {levels : List Level}
    (hc : Spec.LeanPcs.ladder shape.n shape.logInvRate = some levels) (i : ℕ)
    (hi : i < (pcsCertsOf shape.n shape.logInvRate).length) (hi' : i < levels.length) :
    pcsCodes shape i = mkCode (pcsCertsOf shape.n shape.logInvRate)[i] levels[i].whir.fold := by
  simp [pcsCodes, pcsCertOf, pcsFoldOf, hc, List.getElem?_eq_getElem hi, List.getElem?_map,
    List.getElem?_eq_getElem hi']

/-- Every level of a list from level `i` of a shape passes its checks and reads its fold. -/
def LevelsGood (shape : Shape) (i : ℕ) (levels : List Level) : Prop :=
  ∀ j (hj : j < levels.length),
    (∃ κ, LevelFacts κ (pcsCertOf shape.n shape.logInvRate (i + j)) levels[j]) ∧
      pcsFoldOf shape.n shape.logInvRate (i + j) = levels[j].whir.fold

theorem LevelsGood.head {shape : Shape} {i : ℕ} {level : Level} {rest : List Level}
    (h : LevelsGood shape i (level :: rest)) :
    (∃ κ, LevelFacts κ (pcsCertOf shape.n shape.logInvRate i) level) ∧
      pcsFoldOf shape.n shape.logInvRate i = level.whir.fold := by
  exact h 0 (by simp)

theorem LevelsGood.tail {shape : Shape} {i : ℕ} {level : Level} {rest : List Level}
    (h : LevelsGood shape i (level :: rest)) : LevelsGood shape (i + 1) rest := by
  intro j hj
  have := h (j + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- The levels of a valid shape's ladder are good from level `0`. -/
theorem levelsGood {shape : Shape} (h : shape.Valid) {levels : List Level}
    (hc : Spec.LeanPcs.ladder shape.n shape.logInvRate = some levels) : LevelsGood shape 0 levels := by
  obtain ⟨levels', c, rest, hc', hl, hch, -⟩ :=
    shapeOK_facts (pcsShapeOK_all shape.n shape.logInvRate h)
  obtain rfl : levels' = levels := Option.some.inj (hc'.symm.trans hc)
  have hch' : chainChecks shape.n (pcsCertsOf shape.n shape.logInvRate) levels' = true := by
    rw [hl]; exact hch
  obtain ⟨hlen, hF⟩ := chain_levelFacts _ levels' shape.n hch'
  intro j hj
  have hj1 : j < (pcsCertsOf shape.n shape.logInvRate).length := by omega
  refine ⟨?_, ?_⟩
  · obtain ⟨κ, F⟩ := hF j hj1 hj
    refine ⟨κ, ?_⟩
    simpa [pcsCertOf, List.getElem?_eq_getElem hj1] using F
  · simp [pcsFoldOf, hc, List.getElem?_eq_getElem hj]

/-- The fold rounds' bounds of the levels from level `i`, from their facts. -/
noncomputable def pcsRoundsFrom (shape : Shape) :
    (levels : List Level) → (i : ℕ) → LevelsGood shape i levels →
      PRounds (pcsCodes shape) pcsEps i levels
  | [], _, _ => PUnit.unit
  | level :: rest, i, h =>
    (roundBoundsMk (c := pcsCertOf shape.n shape.logInvRate i)
      (by rw [pcsCodes, h.head.2]) h.head.1.choose_spec,
      pcsRoundsFrom shape rest (i + 1) h.tail)

/-- **The fold rounds' bounds of every level** of a valid shape, each after its own grind. -/
noncomputable def pcsRounds {shape : Shape} (h : shape.Valid) {levels : List Level}
    (hc : Spec.LeanPcs.ladder shape.n shape.logInvRate = some levels) :
    PRounds (pcsCodes shape) pcsEps 0 levels :=
  pcsRoundsFrom shape levels 0 (levelsGood h hc)

/-! ### Level 0 -/

/-- Level 0 of a valid shape: its code reads the shape, its threshold exceeds the degree with the
gap of its list, and its list is one (the unique-decoding regime). -/
structure Level0Facts (shape : Shape) (level : Level) (rest : List Level) : Prop where
  hc : Spec.LeanPcs.ladder shape.n shape.logInvRate = some (level :: rest)
  hℓ : level.whir.fold = laneBits
  hμ : laneBits ≤ shape.n
  hκ₀ : (pcsCodes shape 0).κ = shape.n - laneBits
  hR₀ : (pcsCodes shape 0).R = shape.logInvRate
  hthr : (pcsCodes shape 0).deg < (pcsCodes shape 0).A
  h64 : shape.n - laneBits + shape.logInvRate ≤ 64
  hgap : 2 ^ (shape.n - laneBits + shape.logInvRate) * (2 ^ (shape.n - laneBits) - 1) <
    thr0 shape * thr0 shape
  hL : listMax0 shape =
    listBound (2 ^ (shape.n - laneBits + shape.logInvRate)) (thr0 shape) (2 ^ (shape.n - laneBits) - 1)
  hL1 : listMax0 shape = 1
  hA : LeanPcs.Protocol.Whir.Sound.LadderOK (pcsCodes shape) pcsEps 0 ((level :: rest).map (·.whir))

theorem level0Facts {shape : Shape} (h : shape.Valid) :
    ∃ level rest, Level0Facts shape level rest := by
  obtain ⟨levels, c, rest, hc, hl, hch, hR, hf, hL1⟩ :=
    shapeOK_facts (pcsShapeOK_all shape.n shape.logInvRate h)
  obtain ⟨level, crest, rfl⟩ : ∃ level crest, levels = level :: crest := by
    rcases levels with _ | ⟨level, crest⟩
    · rcases rest <;> simp [chainChecks] at hch
    · exact ⟨level, crest, rfl⟩
  have F := levelFacts_of (levelChecks_of_chain hch)
  have hℓ : level.whir.fold = laneBits :=
    (by simpa using hf : level.whir.fold = LeanVM.Parameters.Whir.initialFold)
  have h0 : pcsCodes shape 0 = mkCode c level.whir.fold := by
    rw [pcsCodes_eq hc 0 (by simp [hl]) (by simp)]
    simp [hl]
  have hκ : c.κ = shape.n - laneBits := by have := F.hκ; omega
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := code_facts (ℓ := level.whir.fold) F.hR
  have hthr0 : thr0 shape = c.A := by rw [thr0, h0, e3]
  have hL0 : listMax0 shape = c.list := by rw [listMax0, h0, e6]
  refine ⟨level, crest, ⟨hc, hℓ, by have := F.hκ; omega, by rw [h0, e1, hκ],
    by rw [h0, e2, hR],
    by rw [h0, e5, e3]; exact Params.Cert.D_lt_A F.ok, by have := F.h64; omega, ?_, ?_, hL0 ▸ hL1,
    ladderOK_of_chain _ (c :: rest) _ shape.n 0 hch fun j hj hj' ↦ by
      rw [Nat.zero_add, pcsCodes_eq hc j (by rw [hl]; exact hj) hj']
      simp [hl]⟩⟩
  · rw [hthr0, ← hκ, ← hR]
    exact F.hgap
  · rw [hL0, hthr0, ← hκ, ← hR]
    rfl

/-- **The candidates at level 0's threshold** are finite, at most `listMax0`. -/
theorem candidates_facts {shape : Shape} (h : shape.Valid) (W : Word) :
    (Candidates shape.n shape.logInvRate (thr0 shape) W).Finite ∧
      (Candidates shape.n shape.logInvRate (thr0 shape) W).ncard ≤ listMax0 shape := by
  obtain ⟨_, _, F⟩ := level0Facts h
  have hc := LeanPcs.Protocol.Whir.Sound.candidates_ncard_le (A := thr0 shape) F.hμ F.h64 [(0, 0, W)]
  refine ⟨hc.1, hc.2.trans ?_⟩
  rw [F.hL]
  exact card_tlist_le_listBound _ _ _ _ F.hgap

/-- **Level 0's list is one**: at its threshold, in the unique-decoding regime, a word has at most
one candidate. -/
theorem listMax0_eq_one {shape : Shape} (h : shape.Valid) : listMax0 shape = 1 :=
  (level0Facts h).choose_spec.choose_spec.hL1

/-- **The root binds at most one polynomial**: two candidates of a word at level 0's threshold
are equal. -/
theorem candidates_subsingleton {shape : Shape} (h : shape.Valid) (W : Word) :
    (Candidates shape.n shape.logInvRate (thr0 shape) W).Subsingleton := by
  obtain ⟨hfin, hcard⟩ := candidates_facts h W
  rw [listMax0_eq_one h] at hcard
  exact (Set.ncard_le_one hfin).mp hcard

/-- **A good trace ends on a good candidate** at the deployed parameters. -/
theorem traceGood_cands {shape : Shape} (h : shape.Valid) (Bad : Column shape.n → Prop)
    (tr : WhirTrace) (cs : List (ℕ × ℕ × Word))
    (hg : LeanPcs.Protocol.Whir.Sound.traceGood (pcsCodes shape) 0 (lvl0Pred shape.n Bad) tr cs) :
    ∃ q ∈ Candidates shape.n shape.logInvRate (thr0 shape) (Sound.wordOf cs 0), ¬ Bad q := by
  obtain ⟨level, rest, F⟩ := level0Facts h
  exact LeanPcs.Protocol.Whir.Sound.exists_good_candidate (pcsCodes shape) F.hμ F.hκ₀ F.hR₀
    (by rw [← F.hA.head.1, F.hℓ]) F.hthr Bad tr cs hg

/-! ### The opening -/

/-- **The deployed opening's specification**: every group within `pcsEps = 2^-160` after its
grind. -/
noncomputable def deployedOpeningSpec {shape : Shape} (h : shape.Valid) {levels : List Level}
    (hc : Spec.LeanPcs.ladder shape.n shape.logInvRate = some levels) (point : List E) (value : E)
    (hpoint : point.length = shape.n) (Bad : Column shape.n → Prop) :
    Compile.Spec (verifyWhirG levels shape.n point value)
      (fun h ↦ OpeningPre shape.n shape.logInvRate (thr0 shape) (eqEval point, value) Bad
        (LeanVM.Protocol.Compile.commits h))
      (fun tr h ↦ LeanPcs.Protocol.Whir.Sound.traceGood (pcsCodes shape) 0 (lvl0Pred shape.n Bad) tr
        (LeanVM.Protocol.Compile.commits h)) pcsEps 0 0 :=
  match levels, hc with
  | level :: rest, hc =>
    have F : Level0Facts shape level rest := by
      obtain ⟨level', rest', F⟩ := level0Facts h
      have heq := F.hc
      rw [hc, Option.some.injEq, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact F
    openingSpec (codes := pcsCodes shape) (εmax := pcsEps) point value hpoint F.hℓ F.hμ F.hκ₀
      F.hR₀ F.hthr (pcsRounds h hc) F.hA Bad
  | [], hc => False.elim (by
      obtain ⟨level', rest', F⟩ := level0Facts h
      have h' := F.hc
      rw [hc] at h'
      simp at h')

end

end LeanPcs
