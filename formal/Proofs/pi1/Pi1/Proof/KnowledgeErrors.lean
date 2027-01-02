module

public import Pi1.Proof.KnowledgeRounds
public import Pi1.Proof.KnowledgeFront

/-!
# The errors of π1's rounds

From a lost state, round `0` turns good at `frontError` values of `α, ζ, γ, u, v` at most (the copy argument with the
shuffle, the gate table, the transition), round `1` makes the tail's start true at `identityError` values of `t, η`,
and each tail round makes the tail's claim true at `tailError` values (`3` for a bus round, `4` for `ρ`, `3` for a
cubic round and for each cover, `2` for a slot round). **`rbr`** is π1's round-by-round argument with these errors over
`|E|`.
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Finset Pi2.Rounds
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Pi2.Chain (Words)
open Spec.VerifierCircuit (Circuit)
open scoped ENNReal

/-- The numerator of the identities' error at `t, η`. -/
def identityError (s : Setup) : ℕ :=
  2 ^ (max s.layout.gateVars (s.layout.records.vars + 1) + 2) + (s.layout.blocks.length + 3) - 1

/-- The numerator of tail round `k`'s error with `d` row rounds and covers. -/
def tailError (d k : ℕ) : ℕ := if k < 6 then 3 else if k = 6 then 4 else if k ≤ 6 + d then 3 else 2

/-- **The numerator of round `j`'s error.** -/
def roundError (s : Setup) (j : ℕ) : ℕ :=
  if j = 0 then frontError s else if j = 1 then identityError s
  else tailError (s.layout.rows + s.layout.packs.tables.length) (j - 2)

/-- **The facts of the setup that the rounds' errors take.** -/
structure Fits (c : Circuit) (s : Setup) : Prop where
  wellFormed : WellFormed c
  setup : ∃ bytecode shape root, Setup.new c bytecode shape root = some s
  fits : SetupFits s
  ports : s.layout.ports.length = inputPorts + s.layout.bytecode.vars + 1
  bytecode : s.layout.bytecode.stack = f

theorem length_roundsOf (L : Layout) : (roundsOf L).length = 9 + L.rows + L.packs.tables.length + L.slots := by
  simp [roundsOf]

theorem getD_roundsOf (L : Layout) {j : ℕ} (hj : j < (roundsOf L).length) :
    (roundsOf L).getD j ⟨false, 0, 0⟩ = roundAt L j := by
  rw [length_roundsOf] at hj
  simp [roundsOf, List.getD_eq_getElem?_getD, hj]

theorem count_roundsOf (L : Layout) {j : ℕ} (hj : j < (roundsOf L).length) :
    ((roundsOf L).getD j ⟨false, 0, 0⟩).ns + 1 = if j = 0 then 5 else if j < 8 then 2 else 1 := by
  rw [getD_roundsOf L hj, roundAt]
  split_ifs <;> first | rfl | omega

variable {c : Circuit} {s : Setup}

/-- The setup's ports are the input's four words and the bytecode's point and value, and `F` holds the bytecode. -/
theorem setup_facts {bytecode : List UInt64} {shape root : Spec.Bytes}
    (hnew : Setup.new c bytecode shape root = some s) :
    s.layout.ports.length = inputPorts + s.layout.bytecode.vars + 1 ∧ s.layout.bytecode.stack = f ∧
      s.layout.bytecode.vars = bits bytecode.length := by
  obtain ⟨-, h2, -, rfl⟩ := setup_new c bytecode hnew
  obtain ⟨hlen, hk, -⟩ := place_spec f 0 (fSizes c bytecode)
  have hi : (blockVars c).length + 8 < (fSizes c bytecode).length := by
    simp only [fSizes, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  obtain ⟨hst, hv, -⟩ := hk _ hi
  have hb : (layoutOf c bytecode root).bytecode = (fPlaced c bytecode).1[(blockVars c).length + 8]! := rfl
  have hv' : (fSizes c bytecode)[(blockVars c).length + 8]! = bits bytecode.length := by
    simp [fSizes]
  show (layoutOf c bytecode root).ports.length = inputPorts + (layoutOf c bytecode root).bytecode.vars + 1 ∧
    (layoutOf c bytecode root).bytecode.stack = f ∧ (layoutOf c bytecode root).bytecode.vars = bits bytecode.length
  refine ⟨?_, hb ▸ hst, by rw [hb, fPlaced, hv, hv']⟩
  rw [layoutOf_ports_length, portNodes_length h2, hb, fPlaced, hv, hv']
  rfl

theorem Fits.packs (h : Fits c s) : s.layout.packs.overflow → 3 ≤ s.layout.packs.log := by
  obtain ⟨_, _, _, hnew⟩ := h.setup
  exact packs_log_of_new hnew

/-- The facts of `Fits` from the setup. -/
theorem Fits.of {bytecode : List UInt64} {shape root : Spec.Bytes} (hwf : WellFormed c)
    (hnew : Setup.new c bytecode shape root = some s) (hfits : SetupFits s) : Fits c s :=
  ⟨hwf, ⟨_, _, _, hnew⟩, hfits, (setup_facts hnew).1, (setup_facts hnew).2.1⟩

theorem pr_false (n : ℕ) : Pr{let _ch ← Pi1.Rounds.draws E n}[False] = 0 := by
  classical
  rw [Pi1.Rounds.prEvent_draws_card]
  simp

/-- The tail's bytecode term is the one that round `0` sends, when `F` holds the bytecode. -/
theorem bytecodeTrue_iff (hbc : s.layout.bytecode.stack = f) (ports : List E) (W1 : ℕ → K) (C2 : List E → ℕ → K)
    (x : List E) : BytecodeTrue s ports ↔
      (tailAt s ports W1 C2 x).bytecodeValue = (tailAt s ports W1 C2 x).bytecode := by
  simp only [BytecodeTrue, tailAt, tailOf, wordsAt, hbc, f, c1, c2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
    ↓reduceIte]

/-- **Round `0`'s error.** -/
theorem sound_zero (h : Fits c s) (st : Spec.Bytes) (m : Option Words × List E) :
    Pr{let ch ← Pi1.Rounds.draws E 5}[¬ pre c s st [] m ∧ post c s st [] m ch] ≤
      (frontError s : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
  obtain ⟨bytecode, shape, root, hnew⟩ := h.setup
  have hports : (portsAt s st m.2).length = s.layout.ports.length := by
    rw [portsAt, List.length_append, length_pad, h.ports, Spec.Record.publicWords, List.length_map, List.length_range]
    rfl
  by_cases hsat : c.Satisfied (witnessOf c s.layout (baseWords s (wordsOf m.1)) (portsAt s st m.2))
      (portWords (portsAt s st m.2))
  · refine ((pr_mono 5 _ (fun _ ↦ False) fun ch _ ⟨hpre, hpost⟩ ↦ ?_).trans_eq (pr_false 5)).trans zero_le
    simp only [pre, post, firstOf, List.headD_nil, List.length_nil, ↓reduceIte, or_false] at hpre hpost
    rcases hpost with hn | ⟨_, hB, -⟩
    · exact hpre hn
    · exact hpre fun hl ↦ hl.elim (· hsat) (· hB)
  · refine (pr_mono 5 _ (fun x ↦ ∃ W2 : ℕ → K, Good s (portsAt s st m.2) (wordsOf m.1) (fun _ ↦ W2) x)
      fun ch hch ⟨hpre, hpost⟩ ↦ ?_).trans (pr_front_le s _ _ h.wellFormed hnew h.fits hports hsat)
    simp only [pre, post, firstOf, List.headD_nil, List.length_nil, ↓reduceIte, or_false] at hpre hpost
    rcases hpost with hn | ⟨W2, -, hG⟩
    · exact absurd hn hpre
    · exact ⟨W2, by rwa [pad_of_length hch] at hG⟩

/-- **Round `1`'s error.** -/
theorem sound_one (h : Fits c s) (st : Spec.Bytes) (p0 : (Option Words × List E) × List E)
    (m : Option Words × List E) :
    Pr{let ch ← Pi1.Rounds.draws E 2}[¬ pre c s st [p0] m ∧ post c s st [p0] m ch] ≤
      (identityError s : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
  obtain ⟨bytecode, shape, root, hnew⟩ := h.setup
  obtain ⟨-, -, hhG⟩ := heights_le hnew h.fits
  have hpre : ∀ ch, ¬ pre c s st [p0] m → post c s st [p0] m ch →
      Lost c s st p0.1.1 p0.1.2 ∧ ¬ (BytecodeTrue s (portsAt s st p0.1.2) ∧
        Good s (portsAt s st p0.1.2) (wordsOf p0.1.1) (fun _ ↦ wordsOf m.1) (pad 5 p0.2)) ∧
      StartTrue s (portsAt s st p0.1.2) (wordsOf p0.1.1) (fun _ ↦ wordsOf m.1) (pad 5 p0.2 ++ pad 2 ch) := by
    intro ch hp hq
    simp only [pre, post, firstOf, List.headD_cons, List.length_cons, List.length_nil, zero_add, one_ne_zero,
      ↓reduceIte, List.getD_cons_zero, not_or, not_not] at hp hq
    exact ⟨hp.1, hp.2, hq.resolve_left (not_not.mpr hp.1)⟩
  by_cases hg : Good s (portsAt s st p0.1.2) (wordsOf p0.1.1) (fun _ ↦ wordsOf m.1) (pad 5 p0.2)
  · refine ((pr_mono 2 _ (fun _ ↦ False) fun ch _ hc ↦ ?_).trans_eq (pr_false 2)).trans zero_le
    obtain ⟨-, hn, hst⟩ := hpre ch hc.1 hc.2
    exact hn ⟨(bytecodeTrue_iff h.bytecode _ _ _ _).mpr hst.2.2, hg⟩
  · refine (pr_mono 2 _ (fun y ↦ StartTrue s (portsAt s st p0.1.2) (wordsOf p0.1.1) (fun _ ↦ wordsOf m.1)
      (pad 5 p0.2 ++ y)) fun ch hch hc ↦ ?_).trans
      (pr_start_le s _ _ _ h.fits (setupShape hnew) hhG _ (length_pad 5 _) hg)
    have := (hpre ch hc.1 hc.2).2.2
    rwa [pad_of_length hch] at this

theorem tailCount_le (k : ℕ) : 1 ≤ tailCount k ∧ tailCount k ≤ 2 := by
  unfold tailCount
  split_ifs <;> omega

/-- The tail's bounds over a tail round's challenges sum to its error. -/
theorem sum_bound {t : Tail} (hv : t.Valid) {k : ℕ} :
    ∑ i ∈ range (tailCount k), Tail.bound t (chalsBefore k + i) =
      tailError (t.packs.rowVars + t.packs.tables.length) k := by
  have hrow := rowAt_rowVars hv.packs
  unfold tailCount chalsBefore tailError
  by_cases hk : k < 6
  · simp only [hk, ↓reduceIte, show k ≤ 6 by omega, sum_range_succ, sum_range_zero, zero_add, add_zero,
      Tail.bound, show 2 * k < 12 by omega, show 2 * k + 1 < 12 by omega, Nat.mul_mod_right,
      show (2 * k + 1) % 2 = 1 by omega]
    rfl
  · simp only [hk, ↓reduceIte, sum_range_one, add_zero, Tail.bound]
    split_ifs <;> omega

/-- **A tail round's error.** -/
theorem sound_tail (h : Fits c s) (st : Spec.Bytes) (p : Op Words) (m : Option Words × List E)
    (hp : 2 ≤ p.length) (hj : p.length < (roundsOf s.layout).length) :
    Pr{let ch ← Pi1.Rounds.draws E (tailCount (p.length - 2))}[¬ pre c s st p m ∧ post c s st p m ch] ≤
      (tailError (s.layout.rows + s.layout.packs.tables.length) (p.length - 2) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
  set t := tailAfter s st p m
  set tc := tailChals (p.drop 2)
  set prover := proverAfter p m
  have h0 : p.length ≠ 0 := by omega
  have h1 : p.length ≠ 1 := by omega
  have hpre : ∀ ch, ¬ pre c s st p m → post c s st p m ch →
      ¬ Tail.Won t tc prover ∧ Tail.Won t (tc ++ pad (tailCount (p.length - 2)) ch) prover := by
    intro ch hp' hq
    simp only [pre, post, h0, h1, ↓reduceIte, not_or, not_not] at hp' hq
    exact ⟨hp'.2, hq.resolve_left (not_not.mpr hp'.1)⟩
  by_cases hw : Tail.Won t tc prover
  · exact ((pr_mono _ _ (fun _ ↦ False) fun ch _ hc ↦ (hpre ch hc.1 hc.2).1 hw).trans_eq (pr_false _)).trans
      zero_le
  have hv : t.Valid := tailOf_valid s _ h.fits h.packs _ _
  have hrow := rowAt_rowVars hv.packs
  have hk : p.length - 2 < 7 + s.layout.rows + s.layout.packs.tables.length + s.layout.slots := by
    rw [length_roundsOf] at hj
    omega
  have hlen : tc.length = chalsBefore (p.length - 2) := by
    rw [length_tailChals, List.length_drop]
  obtain ⟨hc1, hc2⟩ := tailCount_le (p.length - 2)
  have hcount : tailCount (p.length - 2) = (tailCount (p.length - 2) - 1) + 1 := by omega
  refine (pr_mono _ _ (fun ch ↦ Tail.Won t (tc ++ ch) prover) fun ch hch hc ↦ ?_).trans ?_
  · have := (hpre ch hc.1 hc.2).2
    rwa [pad_of_length hch] at this
  rw [hcount]
  refine (prob_won_le _ (fun l ↦ Tail.Won t (tc ++ l) prover) (fun i ↦ Tail.bound t (tc.length + i))
    (by simpa using hw) fun pre hl hw' ↦ ?_).trans ?_
  · have hL : (tc ++ pre).length ≤ 5 + t.packs.rowAt t.packs.rowVars + t.slots - 1 := by
      have hcb := chalsBefore_succ (p.length - 2)
      rw [List.length_append, hlen, hrow]
      show chalsBefore (p.length - 2) + pre.length ≤
        5 + (8 + s.layout.rows + s.layout.packs.tables.length) + s.layout.slots - 1
      unfold chalsBefore at hcb ⊢
      split_ifs at hcb ⊢ <;> omega
    have := Tail.step t prover hv hL hw'
    rw [List.length_append] at this
    convert this using 4
    rw [List.append_assoc]
  · rw [← hcount, hlen, sum_bound hv]
    rfl

variable (c s) in
/-- **π1's round-by-round argument** on its rounds, with the errors `roundError / |E|`. -/
noncomputable def rbr (h : Fits c s) : RbrPiop (roundsOf s.layout) Spec.Bytes Words where
  pre := pre c s
  post := post c s
  pre_post := pre_post h.fits h.packs
  err j := (roundError s j : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞)
  sound j st p m hj hp := by
    rw [count_roundsOf s.layout hj]
    rcases p with _ | ⟨p0, _ | ⟨p1, q⟩⟩
    · subst hp
      exact sound_zero h st m
    · subst hp
      exact sound_one h st p0 m
    · have hj2 : 2 ≤ j := by simp only [List.length_cons] at hp; omega
      have hc : (if j = 0 then 5 else if j < 8 then 2 else 1) = tailCount ((p0 :: p1 :: q).length - 2) := by
        rw [hp, tailCount]
        split_ifs <;> omega
      rw [hc, roundError, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ← hp]
      exact sound_tail h st _ m (by simp) (hp ▸ hj)

end Pi1.Proof.Knowledge

end
