-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P): `ZK5End.ProverStartFacts`'s `FirstMsgUniform` and `PowRepeatNoEdge`, proved. leanerVM `mumbai`'s
-- (6175f1a0, MIT OR Apache-2.0) honest prover: `Statement/Prover/Run.lean`'s `findNonceM`, `searchM`, `powStepM`;
-- `Statement/LeanVmVerifier.lean`'s sponge (`duplex`, `absorb`, `squeeze`).
import ZK5End.ProverStartFacts
import ZK5End.ProverIdeal
import ZK5End.AdaptCutFibExp

/-!
# `FirstMsgUniform` and `PowRepeatNoEdge`

* **`firstMsgUniform`**: over the fake table's mask, the first message's constant coefficient `c₀` takes any value
  with probability at most `|E|⁻¹`, for every `λ`. The fake table's mask is `fixMask r = r + ρ(o − ans r)`; on the
  answer's fibre `{r : ans r = o'}` it is the shift `r ↦ r + ρ(o − o')`, so `card_fib_c0_gen` (the rank lemma, any
  shift) counts `c₀ = v` on `1/|E|` of each fibre (`card_c0_fixMask`), hence of all masks.
* **`powRepeatNoEdge`**: the simulator's `π` answers a recorded input from its edges and leaves the state alone
  (`simPerm_run_some`); every computation of sponge steps over it is **replayable** (`RP`: from any later state whose
  lookups extend its final state's, it returns the same value and adds nothing). The successful search's last step
  is the proof-of-work step on the nonce found (`search_last`), and edges on fresh inputs keep the lookups.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile (Sponge)
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false
set_option linter.deprecated false

namespace V5z.StepWT

noncomputable section

/-! ### The first message over the fake table's mask -/

variable (L : V5zCore.Layout)

open Classical in
/-- **`c₀` of the fake table counted over all masks**: the table of data `D'` with the mask moved onto the answer
`o` (`fixMask`) has `c₀ = v` on exactly `1/|E|` of the masks. -/
theorem card_c0_fixMask (hn : 6 ≤ L.n) (D' : Fin L.dataDim → K) (z P : Fin L.n → E)
    (hPa : P ⟨L.n - 6, by omega⟩ = 0) (hinv : ∀ r, (L.maskOf r).eval P = 0) (hza : z ⟨L.n - 6, by omega⟩ ≠ 1)
    (hs : Function.Surjective (ansPairLin L z)) (lam o v : E) :
    (Finset.univ.filter (fun r : Fin L.maskDim → K ↦ firstC0 L.n (List.ofFn z) (List.ofFn P) lam
        (L.table D' (fixMask L D' (List.ofFn z) o r)).toArray = v)).card * Fintype.card E =
      Fintype.card (Fin L.maskDim → K) := by
  set S := Finset.univ.filter (fun r : Fin L.maskDim → K ↦ firstC0 L.n (List.ofFn z) (List.ofFn P) lam
    (L.table D' (fixMask L D' (List.ofFn z) o r)).toArray = v) with hS
  have hfix : ∀ (r : Fin L.maskDim → K) (o' : E), ansOf L D' r (List.ofFn z) = o' →
      fixMask L D' (List.ofFn z) o r = r + maskShift L (List.ofFn z) (o - o') := fun r o' h ↦ by
    subst h; rfl
  have hpiece : ∀ o' : E, (S.filter fun r ↦ ansOf L D' r (List.ofFn z) = o').card * Fintype.card E =
      (fib L D' (List.ofFn z) o').card := by
    intro o'
    have hset : S.filter (fun r ↦ ansOf L D' r (List.ofFn z) = o') = (fib L D' (List.ofFn z) o').filter
        (fun r ↦ firstC0 L.n (List.ofFn z) (List.ofFn P) lam
          (L.table D' (r + maskShift L (List.ofFn z) (o - o'))).toArray = v) := by
      ext r
      simp only [hS, fib, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, by rw [← hfix r o' h2]; exact h1⟩
      · rintro ⟨h2, h1⟩
        exact ⟨by rw [hfix r o' h2]; exact h1, h2⟩
    rw [hset]
    exact card_fib_c0_gen L hn D' D' (maskShift L (List.ofFn z) (o - o')) z P hPa hinv hza hs lam o' v
  calc S.card * Fintype.card E
      = (∑ o' : E, (S.filter fun r ↦ ansOf L D' r (List.ofFn z) = o').card) * Fintype.card E := by
        rw [← card_eq_sum_fibres]
    _ = ∑ o' : E, (S.filter fun r ↦ ansOf L D' r (List.ofFn z) = o').card * Fintype.card E := Finset.sum_mul _ _ _
    _ = ∑ o' : E, (fib L D' (List.ofFn z) o').card := Finset.sum_congr rfl fun o' _ ↦ hpiece o'
    _ = (Finset.univ : Finset (Fin L.maskDim → K)).card := by
        rw [card_eq_sum_fibres Finset.univ (fun r ↦ ansOf L D' r (List.ofFn z))]
        rfl
    _ = Fintype.card (Fin L.maskDim → K) := Finset.card_univ

open Classical in
/-- **`c₀` of the fake table is unpredictable**: over a uniform mask, `c₀ = v` with probability at most `|E|⁻¹`. -/
theorem prEvent_c0_fixMask (hn : 6 ≤ L.n) (D' : Fin L.dataDim → K) (z P : Fin L.n → E)
    (hPa : P ⟨L.n - 6, by omega⟩ = 0) (hinv : ∀ r, (L.maskOf r).eval P = 0) (hza : z ⟨L.n - 6, by omega⟩ ≠ 1)
    (hs : Function.Surjective (ansPairLin L z)) (lam o v : E) :
    Pr{let r ← wordsDist L.maskDim}[firstC0 L.n (List.ofFn z) (List.ofFn P) lam
        (L.table D' (fixMask L D' (List.ofFn z) o r)).toArray = v] ≤ (Fintype.card E : ℝ≥0∞)⁻¹ := by
  have hc := card_c0_fixMask L hn D' z P hPa hinv hza hs lam o v
  set S := Finset.univ.filter (fun r : Fin L.maskDim → K ↦ firstC0 L.n (List.ofFn z) (List.ofFn P) lam
    (L.table D' (fixMask L D' (List.ofFn z) o r)).toArray = v) with hS
  have hμ : ∀ r : Fin L.maskDim → K, Pr{let x ← wordsDist L.maskDim}[x = r] =
      ((Fintype.card (Fin L.maskDim → K) : ℝ≥0∞))⁻¹ := fun r ↦ μm_eq L r
  rw [prEvent_eq_tsum_ite, tsum_fintype, ← Finset.sum_filter, ← hS, Finset.sum_congr rfl fun r _ ↦ hμ r,
    Finset.sum_const, nsmul_eq_mul, ← hc, Nat.cast_mul]
  rcases eq_or_ne S.card 0 with h0 | h0
  · rw [h0]; simp
  · rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast h0)) (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast h0) (ENNReal.natCast_ne_top _), one_mul]

end

end V5z.StepWT

namespace V5z.StepWT.GlueW

noncomputable section

/-- **`FirstMsgUniform`**: `T`'s fake table's first message is unpredictable, for every `λ`. -/
theorem firstMsgUniform : FirstMsgUniform := by
  intro th cT clT lam v hz hpt
  obtain ⟨p, -, hp⟩ := hpt
  unfold tabT tbT
  generalize fakeData tLayout clT.point clT.value = D'
  rw [hp]
  generalize th.2.2 = z at hz ⊢
  obtain ⟨hl, h22, h22', h25, h26, h27, hk, h0, h1⟩ := hz
  set zf : Fin 28 → E := fun b ↦ z.getD b 0 with hzf
  have hzz : List.ofFn zf = z := V5z.MaskUniform.ofFn_getD z hl
  rw [← hzz]
  have hPa : tLayout.point p ⟨28 - 6, by decide⟩ = 0 := by
    show kerPoint p ⟨22, by decide⟩ = 0
    simp [kerPoint]
  have hg : grp zf ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm h25)) (mul_ne_zero (sub_ne_zero.2 (Ne.symm h26)) (sub_ne_zero.2 (Ne.symm h27)))
  exact prEvent_c0_fixMask tLayout (by decide) D' zf (tLayout.point p) hPa
    (fun r ↦ V5zCore.MaskKer.masksInvisible r p) h22' (ansPairT_surjective zf h22 hg hk h0 h1) lam cT.ood v

/-! ### Replayable computations over the simulator's `π` -/

/-- The simulator's lookups at a state: its own edges, then the programmed ones. -/
def look (s : SimState) (x : KeccakState) : Option KeccakState := forwardLookup (s.1 ++ s.2) x

/-- **`s'`'s lookups extend `s`'s.** -/
def Ext (s s' : SimState) : Prop := ∀ x y, look s x = some y → look s' x = some y

theorem Ext.refl (s : SimState) : Ext s s := fun _ _ h ↦ h

theorem Ext.trans {a b c : SimState} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := fun x y h ↦ h2 x y (h1 x y h)

/-- **A replayable computation**: each run ends in a state whose lookups extend the start's, and from any state
whose lookups extend that final state's it returns the same value, adding nothing. -/
def RP {α : Type} (c : StateT SimState ProbComp α) : Prop :=
  ∀ s, ∀ z ∈ support (c.run s), Ext s z.2 ∧ ∀ s₃, Ext z.2 s₃ → c.run s₃ = pure (z.1, s₃)

theorem rp_pure {α : Type} (a : α) : RP (pure a : StateT SimState ProbComp α) := by
  intro s z hz
  rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨Ext.refl _, fun s₃ _ ↦ by rw [StateT.run_pure]⟩

theorem rp_bind {α β : Type} {m : StateT SimState ProbComp α} {k : α → StateT SimState ProbComp β} (hm : RP m)
    (hk : ∀ a, RP (k a)) : RP (m >>= k) := by
  intro s z hz
  rw [StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  obtain ⟨hw1, hw2⟩ := hm s w hw
  obtain ⟨hz1, hz2⟩ := hk w.1 w.2 z hz
  refine ⟨hw1.trans hz1, fun s₃ h3 ↦ ?_⟩
  rw [StateT.run_bind, hw2 s₃ (hz1.trans h3), pure_bind, hz2 s₃ h3]

theorem rp_ite {α : Type} (c : Prop) [Decidable c] {a b : StateT SimState ProbComp α} (ha : RP a) (hb : RP b) :
    RP (if c then a else b) := by
  split_ifs
  · exact ha
  · exact hb

/-- **A recorded input is answered from the edges**, the state unchanged. -/
theorem simPerm_run_some {x y : KeccakState} {s : SimState} (h : look s x = some y) :
    (simPerm x).run s = pure (y, s) := by
  rw [V5z.Tracked.simPerm_run']
  simp only [look] at h
  simp [MerkleHide.permWith, StateT.run_mk, h]

theorem rp_simPerm (x : KeccakState) : RP (simPerm x) := by
  intro s z hz
  cases hx : look s x with
  | some y =>
    rw [simPerm_run_some hx, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨Ext.refl _, fun s₃ h3 ↦ simPerm_run_some (h3 x y hx)⟩
  | none =>
    rw [V5z.Tracked.simPerm_run'] at hz
    simp only [look] at hx
    simp only [MerkleHide.permWith, StateT.run_mk, hx, Functor.map_map, support_map, Set.mem_image] at hz
    obtain ⟨y, -, rfl⟩ := hz
    refine ⟨fun x' y' h ↦ ?_, fun s₃ h3 ↦ simPerm_run_some (h3 x y ?_)⟩
    · simp only [look] at h ⊢
      rw [List.cons_append]
      simp only [forwardLookup]
      split_ifs with he
      · subst he
        rw [hx] at h
        cases h
      · exact h
    · simp [look, forwardLookup]

theorem rp_duplex (sp : Sponge) : RP (Compile.duplex simPerm sp) := by
  unfold Compile.duplex
  exact rp_bind (rp_simPerm _) fun _ ↦ rp_pure _

theorem rp_absorb (sp : Sponge) (x : E) (tag : ℕ) : RP (Compile.absorb simPerm sp x tag) := by
  unfold Compile.absorb
  dsimp only
  split_ifs
  · exact rp_bind (rp_duplex sp) fun _ ↦ rp_pure _
  · exact rp_bind (rp_pure sp) fun _ ↦ rp_pure _

theorem rp_squeeze (sp : Sponge) : RP (Compile.squeeze simPerm sp) := by
  unfold Compile.squeeze
  exact rp_bind (rp_duplex sp) fun _ ↦ rp_pure _

theorem rp_powStepM (sp : Sponge) (n : E) : RP (powStepM simPerm sp n) := by
  unfold powStepM
  exact rp_bind (rp_absorb sp n _) fun _ ↦ rp_squeeze _

/-- **A successful search ends with the proof-of-work step on the nonce found**, replayable from its final state. -/
theorem search_last (bits : ℕ) (sp : Sponge) : ∀ (k count : ℕ) (s : SimState) (m : E) (s₂ : SimState),
    (some m, s₂) ∈ support ((searchM simPerm bits sp k count).run s) →
      ∃ r, ∀ s₃, Ext s₂ s₃ → (powStepM simPerm sp m).run s₃ = pure (r, s₃)
  | _, 0, s, m, s₂, h => by
    simp [searchM] at h
  | k, count + 1, s, m, s₂, h => by
    simp only [searchM, StateT.run_bind, mem_support_bind_iff] at h
    obtain ⟨w, hw, h⟩ := h
    by_cases hok : LeanVM.Protocol.Compile.powOk bits (nonceOf k) w.1.1
    · rw [if_pos hok, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨w.1, fun s₃ h3 ↦ (rp_powStepM sp _ s w hw).2 s₃ h3⟩
    · rw [if_neg hok] at h
      exact search_last bits sp (k + 1) count w.2 m s₂ h

theorem forwardLookup_append_fresh : ∀ (l E' : Edges) (x : KeccakState), (∀ e ∈ l, e.1 ≠ x) →
    forwardLookup (l ++ E') x = forwardLookup E' x
  | [], _, _, _ => rfl
  | e :: l, E', x, h => by
    obtain ⟨a, b⟩ := e
    rw [List.cons_append]
    simp only [forwardLookup]
    rw [if_neg (h (a, b) (by simp))]
    exact forwardLookup_append_fresh l E' x fun e he ↦ h e (List.mem_cons_of_mem _ he)

/-- **`PowRepeatNoEdge`**: after a successful search, the proof-of-work step from a state with new edges on fresh
inputs adds no edge. -/
theorem powRepeatNoEdge : PowRepeatNoEdge := by
  intro bits fuel sp s n s₂ hb hs l s₃ h1 h2 hl z hz
  unfold findNonceM at hs
  rw [if_neg hb] at hs
  obtain ⟨r, hr⟩ := search_last bits sp 0 fuel s n s₂ hs
  have hext : Ext s₂ s₃ := fun x y h ↦ by
    simp only [look] at h ⊢
    rw [h1, h2, List.append_assoc, forwardLookup_append_fresh l _ x fun e he hex ↦ by
      have := hl e he
      rw [hex, h] at this
      cases this]
    exact h
  rw [hr s₃ hext, support_pure, Set.mem_singleton_iff] at hz
  rw [hz]

end

end V5z.StepWT.GlueW

/-- info: 'V5z.StepWT.GlueW.firstMsgUniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.firstMsgUniform

/-- info: 'V5z.StepWT.GlueW.powRepeatNoEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.powRepeatNoEdge
