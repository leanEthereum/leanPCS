module

public import VerifierCircuit.Proof.FinishWhirUFinalTerminal
import VerifierCircuit.Proof.FinishWhirUFinalRound
import VerifierCircuit.Proof.FinishWhirUClassesReach
import Batteries.Control.Lemmas

/-! # Two readers of each unit cell after a round of the final sumcheck

`UnitsReady` reads each unit cell twice, by gates whose first output limbs reach held words. A sample duplexes, so after
it these readers reach covered words (`sample_read`). A switched round adds its selector as a unit. The selection of the
challenge `sel * r` and the selection of the claim `sel * (next + claim) + claim` each read each cell of the selector by
a new gate, whose first output limb reaches the first limb of the challenge or of the claim (`finalRound_read`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] unitsInvariant
variable {W : Word → Prop}

/-- Two gates read the word as an operand, the first output limb of the first is below that of the second, and the
first output limb of each reaches a word of `P` through the gates. -/
def ReadBy (P : Word → Prop) (b : Builder) (j : Word) : Prop :=
  ∃ g ∈ b.circuit.gates, ∃ g' ∈ b.circuit.gates, g.d[0] < g'.d[0] ∧
    (j ∈ g.a.toList ∨ j ∈ g.b.toList ∨ j ∈ g.c.toList) ∧ (j ∈ g'.a.toList ∨ j ∈ g'.b.toList ∨ j ∈ g'.c.toList) ∧
    Reaches b P g.d[0] ∧ Reaches b P g'.d[0]

/-- `ReadBy` moves to a builder with more gates, where each word of `P` reaches a word of `Q`. -/
theorem ReadBy.move {P Q : Word → Prop} {s b : Builder} {j : Word} (h : ReadBy P s j)
    (gates : ∀ g ∈ s.circuit.gates, g ∈ b.circuit.gates) (f : ∀ i, P i → Reaches b Q i) : ReadBy Q b j :=
  let ⟨g, hg, g', hg', lt, read, read', out, out'⟩ := h
  ⟨g, gates g hg, g', gates g' hg', lt, read, read', out.move gates f, out'.move gates f⟩

/-- Each cell of each unit selector and each word of `W` is read by two gates whose first output limbs reach `P`. -/
def UnitsRead (W P : Word → Prop) (b : Builder) (t : Transcript) : Prop :=
  (∀ x ∈ t.units, ∀ c ∈ x.2.2.cells, ∀ j ∈ c.toList, ReadBy P b j) ∧ ∀ j, W j → ReadBy P b j

/-- `UnitsRead` moves to a builder with more gates, where each word of `P` reaches a word of `Q`. -/
theorem UnitsRead.move {P Q : Word → Prop} {s b : Builder} {t : Transcript} (h : UnitsRead W P s t)
    (gates : ∀ g ∈ s.circuit.gates, g ∈ b.circuit.gates) (f : ∀ i, P i → Reaches b Q i) : UnitsRead W Q b t :=
  ⟨fun x hx c hc j hj => (h.1 x hx c hc j hj).move gates f, fun j hj => (h.2 j hj).move gates f⟩

/-- A gate of `t` past the size of `s` reads the word as an operand, and its first output limb is allocated in `t` and
reaches a word of `P`. -/
def NewReader (P : Word → Prop) (s t : Builder) (i : Word) : Prop :=
  ∃ g ∈ t.circuit.gates, (i ∈ g.a.toList ∨ i ∈ g.b.toList ∨ i ∈ g.c.toList) ∧ s.values.size ≤ g.d[0] ∧
    g.d[0] < t.values.size ∧ Reaches t P g.d[0]

/-- `NewReader` moves to an older start and to a builder that extends the recording, where each word of `P` reaches a
word of `Q`. -/
theorem NewReader.move {P Q : Word → Prop} {r s t u : Builder} {i : Word} (h : NewReader P s t i)
    (le : r.values.size ≤ s.values.size) (g : RecordingGrowth t u) (f : ∀ j, P j → Reaches u Q j) :
    NewReader Q r u i :=
  let ⟨G, hG, read, lo, hi, out⟩ := h
  ⟨G, g.gates G hG, read, le.trans lo, hi.trans_le g.size, out.move g.gates f⟩

/-- The word reaches `P` through its new reader. -/
theorem NewReader.reaches {P : Word → Prop} {s t : Builder} {i : Word} (h : NewReader P s t i) : Reaches t P i :=
  let ⟨_, hG, read, _, _, out⟩ := h
  .gate hG out (by simp only [gateSlots, List.mem_append]; tauto)

/-- A sample from `UnitsCalm` duplexes, so after it the two readers of each unit cell and of each word of `W` reach
covered words. -/
theorem sample_read {m : Nat} {s b : Builder} {t u : Transcript} {v : Val} (h : UnitsCalm W m s t)
    (run : (Transcript.sample.run t).run s = some ((v, u), b)) : UnitsRead W (CoveredWord b) b u := by
  simp only [Transcript.sample, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    StateT.run_monadLift, pure_bind, bind_assoc] at run
  obtain ⟨⟨⟨c, p⟩, a⟩, sample, done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  obtain ⟨g, covered, -⟩ := spongeSample_covers sample h.2 h.1.1.forest h.1.1.queue.rate h.1.1.lanes
  exact UnitsRead.move (W := W) (P := Held s t.sponge) ⟨h.1.1.units, h.1.1.words⟩ g.1.gates
    fun i hi => .here (covered i hi)

/-- After the step of a sumcheck round without an equality factor, from `UnitsCalm`, the two readers of each unit cell
and of each word of `W` reach covered words. -/
theorem roundStep_read {m : Nat} {claim : Val} {s b : Builder} {t u : Transcript} {r next : Val}
    (h : UnitsCalm W m s t)
    (run : ((do
      let cs ← Transcript.sumcheckRoundPoly 3 claim none
      let r ← Transcript.sample
      return (r, ← polyEval cs r) : Walk (Val × Val)).run t).run s = some (((r, next), u), b)) :
    UnitsRead W (CoveredWord b) b u := by
  obtain ⟨cs, t1, s1, h1, k1⟩ := seq_run run
  obtain ⟨r', t2, s2, h2, k2⟩ := seq_run k1
  obtain ⟨v, t3, s3, h3, k3⟩ := seq_run k2
  cases k3
  obtain ⟨hp, rfl⟩ := liftWalk h3
  have g : UnitsGrowth s2 b := KeepsPorts.eq (inv := unitsInvariant) (polyEval_ports _ _) hp
  exact (sample_read ((roundPoly_calm m 3 claim none).run h h1) h2).move g.1.gates
    fun i hi => .here (g.1.covered hi)

theorem limbs_reader {s t : Builder} {x X : Ext} {k : E} (run : (Val.limbs ⟨some x, k⟩).run s = some (X, t)) :
    UnitsGrowth s t ∧
      (X = x ∨ ∃ K, (⟨x, oneExt, K, X⟩ : Gate) ∈ t.circuit.gates ∧ s.values.size ≤ X[0] ∧ Bounded X t) := by
  refine ⟨KeepsPorts.eq (inv := unitsInvariant) (limbs_ports _) run, ?_⟩
  by_cases k0 : k = 0
  · subst k0
    simp only [Val.limbs, ↓reduceIte, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
    exact .inl run.1.symm
  · simp only [Val.limbs, k0, ↓reduceIte, StateT.run_bind] at run
    obtain ⟨⟨K, s₁⟩, hK, g⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨fresh, bound, emitted⟩ := gate_out g
    exact .inr ⟨K, emitted,
      (KeepsPorts.eq (inv := unitsInvariant) (limbs_ports (.constant k)) hK).1.size.trans fresh, bound⟩

/-- The product of a selector that is not a constant 0 or 1 with a value of cells has the cells of a new gate output,
and each cell of the selector has a new reader whose first output limb reaches it. -/
theorem mul_reader {s t : Builder} {sel p : Val} {T : Ext} {k : E} (one : sel ≠ .constant 1)
    (zero : sel ≠ .constant 0) (run : (sel.mul ⟨some T, k⟩).run s = some (p, t)) :
    ∃ P, p.cells = some P ∧ s.values.size ≤ P[0] ∧ Bounded P t ∧ (∃ g ∈ t.circuit.gates, g.d = P) ∧
      ∀ c ∈ sel.cells, ∀ i ∈ c.toList, NewReader (· = P[0]) s t i := by
  obtain ⟨cs, ks⟩ := sel
  cases cs with
  | none =>
    have k0 : ks ≠ 0 := fun h => zero (by subst h; rfl)
    have k1 : ks ≠ 1 := fun h => one (by subst h; rfl)
    simp only [Val.mul, Val.scale, k0, k1, ↓reduceIte, StateT.run_bind] at run
    obtain ⟨⟨K, s₁⟩, lim, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    obtain ⟨fresh, bound, emitted⟩ := gate_out g
    exact ⟨P, rfl, (KeepsPorts.eq (inv := unitsInvariant) (limbs_ports _) lim).1.size.trans fresh, bound,
      ⟨_, emitted, rfl⟩, fun c hc => by simp at hc⟩
  | some x =>
    have operand {u : Builder} {X b c P : Ext} (g : (gate X b c).run u = some (P, t))
        (le : s.values.size ≤ u.values.size)
        (lim : X = x ∨ ∃ K, (⟨x, oneExt, K, X⟩ : Gate) ∈ t.circuit.gates ∧ s.values.size ≤ X[0] ∧ Bounded X t) :
        ∃ P', some P = some P' ∧ s.values.size ≤ P'[0] ∧ Bounded P' t ∧ (∃ g ∈ t.circuit.gates, g.d = P') ∧
          ∀ c ∈ (some x : Option Ext), ∀ i ∈ c.toList, NewReader (· = P'[0]) s t i := by
      obtain ⟨fresh, bound, emitted⟩ := gate_out g
      refine ⟨P, rfl, le.trans fresh, bound, ⟨_, emitted, rfl⟩, fun c hc i hi => ?_⟩
      cases hc
      rcases lim with rfl | ⟨K, hL, lo, hX⟩
      · exact ⟨_, emitted, .inl hi, le.trans fresh, bound _ (by simp), .here rfl⟩
      · exact ⟨_, hL, .inl hi, lo, hX _ (by simp), .gate emitted (.here rfl) (by simp [gateSlots])⟩
    by_cases h1 : ks = 0 ∧ k = 1
    · simp only [Val.mul, h1.1, h1.2, decide_true, Bool.and_self, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact operand g le_rfl (.inl rfl)
    by_cases h2 : ks = 1 ∧ k = 0
    · simp only [Val.mul, h2.1, h2.2, one_ne_zero, decide_false, decide_true, Bool.false_and, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact operand g le_rfl (.inl rfl)
    have c1 : (decide (ks = 0) && decide (k = 1)) = false := by simpa using fun a => (h1 ⟨a, ·⟩)
    have c2 : (decide (ks = 1) && decide (k = 0)) = false := by simpa using fun a => (h2 ⟨a, ·⟩)
    simp only [Val.mul, c1, c2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at run
    obtain ⟨⟨X, s₁⟩, lim, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨z₁, form⟩ := limbs_reader lim
    have grows {u : Builder} (later : UnitsGrowth s₁ u) :
        X = x ∨ ∃ K, (⟨x, oneExt, K, X⟩ : Gate) ∈ u.circuit.gates ∧ s.values.size ≤ X[0] ∧ Bounded X u :=
      form.imp_right fun ⟨K, hK, lo, hX⟩ => ⟨K, later.1.gates _ hK, lo, fun i h => (hX i h).trans_le later.1.size⟩
    by_cases l1 : k = 1
    · simp only [l1, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact operand g z₁.1.size (grows (KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.gate _ _ _) g))
    simp only [l1, ↓reduceIte, StateT.run_bind] at run
    obtain ⟨⟨Y, s₂⟩, lim', run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨P, s₃⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    have z₂ : UnitsGrowth s₁ s₂ := KeepsPorts.eq (inv := unitsInvariant) (limbs_ports _) lim'
    exact operand g (z₁.trans z₂).1.size
      (grows (z₂.trans (KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.gate _ _ _) g)))

/-- The selection `sel * (on + off) + off` of a value of cells against a value of older cells or none, at a selector
that is not a constant 0 or 1, has the cells of a new gate output, and each cell of the selector has a new reader whose
first output limb reaches it. -/
theorem mux_claimReader {s t : Builder} {sel on off v : Val} {n : Ext} (one : sel ≠ .constant 1)
    (zero : sel ≠ .constant 0) (hon : on.cells = some n) (older : ∀ e ∈ off.cells, e[0] < n[0])
    (bound : n[0] < s.values.size) (run : (mux sel on off).run s = some (v, t)) :
    ∃ O, v.cells = some O ∧ s.values.size ≤ O[0] ∧ Bounded O t ∧ (∃ g ∈ t.circuit.gates, g.d = O) ∧
      ∀ c ∈ sel.cells, ∀ i ∈ c.toList, NewReader (· = O[0]) s t i := by
  simp only [mux, one, zero, ↓reduceIte, StateT.run_bind] at run
  obtain ⟨⟨sum, s₁⟩, add, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨p, s₂⟩, mul, last⟩ := Option.bind_eq_some_iff.mp rest
  have z₁ : UnitsGrowth s s₁ := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.add _ _) add
  have z₃ : UnitsGrowth s₂ t := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.add _ _) last
  have cells : ∃ T, sum.cells = some T := by
    rcases add_cases add with ⟨-, e⟩ | ⟨none, -⟩ | ⟨same, -⟩ | ⟨-, -, P, -, -, -, e, -⟩
    · exact ⟨n, e.trans hon⟩
    · simp [hon] at none
    · exact absurd (older n (same ▸ hon)) (Nat.lt_irrefl _)
    · exact ⟨P, e⟩
  obtain ⟨T, hT⟩ := cells
  obtain ⟨cs, k⟩ := sum
  cases hT
  obtain ⟨P, hP, fresh, below, ⟨G, hG, hGd⟩, reads⟩ := mul_reader one zero mul
  have new : s.values.size ≤ P[0] := z₁.1.size.trans fresh
  rcases add_cases last with ⟨-, e⟩ | ⟨none, -⟩ | ⟨same, -⟩ | ⟨x, y, O, hx, -, -, e, emitted, lo, hi⟩
  · exact ⟨P, e.trans hP, new, fun i h => (below i h).trans_le z₃.1.size, ⟨G, z₃.1.gates _ hG, hGd⟩,
      fun c hc i hi => (reads c hc i hi).move z₁.1.size z₃.1 fun _ e => .here e⟩
  · simp [hP] at none
  · exact absurd ((older P (same ▸ hP)).trans bound) (Nat.not_lt.mpr new)
  · rw [hP] at hx
    cases hx
    have top : Reaches t (· = O[0]) P[0] := .gate emitted (.here rfl) (by simp [gateSlots])
    exact ⟨O, e, (z₁.trans (KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.mul _ _) mul)).1.size.trans lo, hi,
      ⟨_, emitted, rfl⟩, fun c hc i hi' => (reads c hc i hi').move z₁.1.size z₃.1 fun _ e => e ▸ top⟩

/-- The selection `sel * on` of a value of cells against the constant 0, at a selector that is not a constant 0 or 1,
has cells, and each cell of the selector has a new reader whose first output limb reaches its first limb. -/
private theorem mux_challengeReader {s t : Builder} {sel on v : Val} (one : sel ≠ .constant 1)
    (zero : sel ≠ .constant 0) (hon : on.cells ≠ none) (run : (mux sel on (Val.constant 0)).run s = some (v, t)) :
    ∃ V, v.cells = some V ∧ ∀ c ∈ sel.cells, ∀ i ∈ c.toList, NewReader (· = V[0]) s t i := by
  simp only [mux, one, zero, ↓reduceIte, StateT.run_bind] at run
  obtain ⟨⟨sum, s₁⟩, add, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨p, s₂⟩, mul, last⟩ := Option.bind_eq_some_iff.mp rest
  have z₁ : UnitsGrowth s s₁ := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.add _ _) add
  have z₃ : UnitsGrowth s₂ t := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.add _ _) last
  obtain ⟨T, hT⟩ : ∃ T, sum.cells = some T := by
    rcases add_cases add with ⟨-, e⟩ | ⟨none, -⟩ | ⟨same, -⟩ | ⟨x, y, P, hx, hy, rest⟩
    · exact Option.ne_none_iff_exists'.mp (e ▸ hon)
    · exact absurd none hon
    · exact absurd same (by simp [Val.constant, hon])
    · simp [Val.constant] at hy
  obtain ⟨cs, k⟩ := sum
  cases hT
  obtain ⟨P, hP, -, -, -, reads⟩ := mul_reader one zero mul
  rcases add_cases last with ⟨-, e⟩ | ⟨none, -⟩ | ⟨same, -⟩ | ⟨x, y, P', hx, hy, rest⟩
  · exact ⟨P, e.trans hP, fun c hc i hi => (reads c hc i hi).move z₁.1.size z₃.1 fun _ e => .here e⟩
  · simp [hP] at none
  · simp [hP, Val.constant] at same
  · simp [Val.constant] at hy

/-- The word is the first limb of the cells of `v`. -/
def ChallengeCell (v : Val) (i : Word) : Prop := ∃ R, v.cells = some R ∧ i = R[0]

/-- A round of the final sumcheck at a selector that is not the constant 0, from `UnitsCalm` and a claim of allocated
cells. After it two gates read each unit cell and each word of `W`, and their first output limbs reach covered words,
the first limb of the challenge, where the new claim is a new gate output, or the first limb of that claim. The
challenge has cells. -/
theorem finalRound_read {m : Nat} {sel claim : Val} {s b : Builder} {t u : Transcript} {p : Val × Val}
    (zero : sel ≠ .constant 0) (h : UnitsCalm W m s t) (hc : ∀ e ∈ claim.cells, e[0] < s.values.size)
    (run : ((Transcript.switched sel (Val.constant 0, claim) (do
      let cs ← Transcript.sumcheckRoundPoly 3 claim none
      let r ← Transcript.sample
      return (r, ← polyEval cs r))).run t).run s = some ((p, u), b)) :
    UnitsGrowth s b ∧ UnitsRead W (fun i => CoveredWord b i ∨ (ChallengeCell p.1 i ∧ ∃ k, ClaimCell s b p.2 k) ∨
      ClaimCell s b p.2 i) b u ∧ p.1.cells ≠ none ∧ ∀ e ∈ p.2.cells, Bounded e b := by
  by_cases one : sel = .constant 1
  · subst one
    rw [switched_one] at run
    obtain ⟨g, -, cells, n, hn, -, bound⟩ := roundStep_covers h run
    exact ⟨g, (roundStep_read h run).move (fun _ => id) fun i hi => .here (.inl hi), cells, fun e he => by
      rw [hn] at he; cases he; exact bound⟩
  obtain ⟨y, v, c, sp, d, hr, hs, ho, rfl⟩ := switched_run one zero run
  obtain ⟨tr', v', r, sponge, units, -, units'⟩ := readIf_units hr
  obtain ⟨y1, y2⟩ := y
  have calm := UnitsCalm.congr h sponge units
  obtain ⟨gc, -, cells, n, hn, lo, hi⟩ := roundStep_covers calm r
  have read := roundStep_read calm r
  have gd : UnitsGrowth c d := KeepsPorts.eq (inv := unitsInvariant) (Mux.sponge_ports _ _ _) hs
  change ((do return (← Mux.mux y1 sel (Val.constant 0), ← Mux.mux y2 sel claim)) : Build _).run d = _ at ho
  obtain ⟨⟨a, d₁⟩, ha, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨⟨e, d₂⟩, he, ho⟩ := Option.bind_eq_some_iff.mp ho
  cases ho
  have g₁ : UnitsGrowth d d₁ := KeepsPorts.eq (inv := unitsInvariant) (mux_ports _ _ _) ha
  have g₂ : UnitsGrowth d₁ b := KeepsPorts.eq (inv := unitsInvariant) (mux_ports _ _ _) he
  change (mux sel y2 claim).run d₁ = some (e, b) at he
  change (mux sel y1 (Val.constant 0)).run d = some (a, d₁) at ha
  obtain ⟨O, hO, newO, belowO, gateO, readO⟩ := mux_claimReader one zero hn (fun x hx => (hc x hx).trans_le lo)
    ((hi _ (by simp)).trans_le (gd.trans g₁).1.size) he
  obtain ⟨A, hA, readA⟩ := mux_challengeReader one zero cells ha
  have late : UnitsGrowth c b := gd.trans (g₁.trans g₂)
  have claimCell : ClaimCell s b e O[0] :=
    ⟨O, hO, rfl, (gc.trans (gd.trans g₁)).1.size.trans newO, belowO, gateO⟩
  have old (j : Word) (h : ReadBy (CoveredWord c) c j) :
      ReadBy (fun i => CoveredWord b i ∨ (ChallengeCell a i ∧ ∃ k, ClaimCell s b e k) ∨ ClaimCell s b e i) b j :=
    h.move late.1.gates fun i hi => .here (.inl (late.1.covered hi))
  refine ⟨gc.trans late, ⟨fun x hx cc hcc j hj => ?_, fun j hj => old j (read.2 j hj)⟩, by simp [hA],
    fun x hx => by rw [hO] at hx; cases hx; exact belowO⟩
  change x ∈ v.units at hx
  rw [units'] at hx
  rcases Array.mem_push.mp hx with hx | rfl
  · exact old j (read.1 x hx cc hcc j hj)
  · obtain ⟨G, hG, rG, -, hiG, outG⟩ := readA cc hcc j hj
    obtain ⟨G', hG', rG', loG', -, outG'⟩ := readO cc hcc j hj
    exact ⟨G, g₂.1.gates _ hG, G', hG', hiG.trans_le loG', rG, rG',
      outG.move g₂.1.gates fun i e => .here (.inr (.inl ⟨⟨A, hA, e⟩, O[0], claimCell⟩)),
      outG'.move (fun _ => id) fun i e => .here (.inr (.inr (e ▸ claimCell)))⟩

end VerifierCircuit.Proof
