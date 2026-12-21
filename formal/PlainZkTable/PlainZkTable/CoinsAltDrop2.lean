-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: level 1's top call left untracked).
import PlainZkTable.CoinsAltDrop1
import PlainZkTable.CoinsAltIdeal

/-!
# The coins' computation with level 1's top call untracked (`coinsC1`)

`coinsC1` is `coinsC` with level 1's tree (its leaves, lower levels and top call) one black-box step (`step1`):
**`interpR_coinsC1`**, run for real it is still `coinsM`; **`ideal_coinsC1`**, its ideal run's coins are uniform but
for the proof of work's failure. Its middle (`midC0`) is `midC` without level 1's tree: the out-of-domain point, the
claim's sponge, `λ` and two reads (`pfxC`), then the six lane rounds.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open scoped ENNReal

set_option autoImplicit false

noncomputable section

variable {A α β : Type}

/-- What the middle's prefix hands on: the out-of-domain point, `λ`'s sample, the sponge and script after two reads. -/
abbrev PfxOut : Type := List E × (E × Sponge × Option (Script Unit)) × (Sponge × Option (Script Unit))

/-- **The middle's prefix**: the out-of-domain point, the claim's sponge, the root's halves, `λ`, two reads. -/
def pfxC (n : ℕ) (t : Array K) (point : List E) (r0 : List (Array Digest) × Array Digest) (yT : KeccakState) :
    CProg A PfxOut :=
  (oodC n (tree0 n t r0 yT).root (List.range n)).bind fun zo ↦
  (ofF (Zk5FS.spongeF ⟨(tree0 n t r0 yT).root, tableEval t zo⟩ ⟨point, tableEval t point⟩)).bind fun sp ↦
  absorbC sp (digestScalars (tree0 n t r0 yT).root).1 dsObserve fun sp ↦
  absorbC sp (digestScalars (tree0 n t r0 yT).root).2 dsObserve fun sp ↦
  (sampleC true sp (some (pcsOpeningScript n t zo ⟨(tree0 n t r0 yT).root, tableEval t zo⟩
      ⟨point, tableEval t point⟩))).bind fun r1 ↦
  (readsC 2 r1.2.1 r1.2.2).bind fun r2 ↦
  .ret (zo, r1, r2)

/-- What the middle hands on: the out-of-domain point, `λ`'s sample, the lane rounds' result. -/
abbrev Mid0Out : Type := List E × (E × Sponge × Option (Script Unit)) × (List E × Sponge × Option (Script Unit))

/-- **The middle without level 1's tree**: the prefix, then the six lane rounds. -/
def midC0 (n : ℕ) (t : Array K) (point : List E) (r0 : List (Array Digest) × Array Digest) (yT : KeccakState) :
    CProg A Mid0Out :=
  (pfxC n t point r0 yT).bind fun a ↦ (laneRoundsC 6 a.2.2.1 a.2.2.2).bind fun r3 ↦ .ret (a.1, a.2.1, r3)

/-- **`midC` is `midC0` then level 1's leaves and lower levels.** -/
theorem midC_eq (n : ℕ) (t : Array K) (point : List E) (r0 : List (Array Digest) × Array Digest) (yT : KeccakState) :
    midC (A := A) n t point r0 yT = (midC0 n t point r0 yT).bind fun m ↦
      .step (leafDigestsM edgePerm (n - 7 + 1) (Script.wordOf m.2.2.2.2)) fun l ↦
        .step (Coins.lowM edgePerm (n - 7) l) fun r₁ ↦ .ret (m.1, m.2.1, m.2.2, r₁) := by
  unfold midC midC0 pfxC
  simp only [cbind_assoc, absorbC_bind, CProg.bind]

/-- **The opening up to its query positions, level 1's tree one step.** -/
def coinPrefixC1 (n : ℕ) (t : Array K) (point : List E) (dg : Array Digest) : CProg A (List E × Coins.CoinTail) :=
  .step (Coins.lowM edgePerm (n - 6) dg) fun r0 ↦
  .qn (topIn r0.2) fun yT ↦
  (midC0 n t point r0 yT).bind fun m ↦
  .step (step1 n (Script.wordOf m.2.2.2.2)) fun r ↦
  postC n (m.1, m.2.1, m.2.2, r.1) r.2

/-- **The coins' computation, level 1's tree one step.** -/
def coinsC1 (L : Layout) (nq : ℕ) (p : Fin L.dv → E) (t : Table L.n) : CProg A (OpenCoins L.n 1 nq) :=
  .step (Coins.leafDigs edgePerm L.n t) fun dg ↦
    (coinPrefixC1 L.n t.toArray (List.ofFn (L.point p)) dg).map fun r ↦ Coins.mkCoins L.n nq r.1 r.2

/-! ## Run for real -/

theorem interpR_coinPrefixC1 (n : ℕ) (hn : 7 ≤ n) (t : Array K) (point : List E) (dg : Array Digest) :
    interpR (coinPrefixC1 (A := A) n t point dg).erase = Coins.coinPrefix edgePerm n t point dg := by
  rw [← interpR_coinPrefixC n hn, coinPrefixC_eq]
  unfold coinPrefixC1
  simp only [interpR_step, interpR_qn, interpR_bind, midC_eq, interpR_ret, step1, bind_assoc, pure_bind]

theorem interpR_coinsC1 (L : Layout) (hn : 7 ≤ L.n) (nq : ℕ) (p : Fin L.dv → E) (t : Table L.n) :
    interpR (coinsC1 (A := A) L nq p t).erase = Coins.coinsM edgePerm L nq p t := by
  unfold coinsC1 Coins.coinsM
  simp only [interpR_step, CProg.map, interpR_bind, interpR_coinPrefixC1 _ hn, interpR_ret]

/-! ## The ideal run's coins -/

/-- `coinPrefixC1` flat. -/
theorem coinPrefixC1_flat (n : ℕ) (t : Array K) (point : List E) (dg : Array Digest) :
    coinPrefixC1 (A := A) n t point dg =
      .step (Coins.lowM edgePerm (n - 6) dg) fun r0 ↦
      .qn (topIn r0.2) fun yT ↦
      (oodC n (tree0 n t r0 yT).root (List.range n)).bind fun zo ↦
      (ofF (Zk5FS.spongeF ⟨(tree0 n t r0 yT).root, tableEval t zo⟩ ⟨point, tableEval t point⟩)).bind fun sp ↦
      absorbC sp (digestScalars (tree0 n t r0 yT).root).1 dsObserve fun sp ↦
      absorbC sp (digestScalars (tree0 n t r0 yT).root).2 dsObserve fun sp ↦
      (sampleC true sp (some (pcsOpeningScript n t zo ⟨(tree0 n t r0 yT).root, tableEval t zo⟩
          ⟨point, tableEval t point⟩))).bind fun r1 ↦
      (readsC 2 r1.2.1 r1.2.2).bind fun r2 ↦
      (laneRoundsC 6 r2.1 r2.2).bind fun r3 ↦
      .step (step1 n (Script.wordOf r3.2.2)) fun r ↦
      postC n (zo, r1, r3, r.1) r.2 := by
  unfold coinPrefixC1 midC0 pfxC
  simp only [cbind_assoc, absorbC_bind, CProg.bind]

theorem countC_coinPrefixC1 (n : ℕ) (t : Array K) (point : List E) (dg : Array Digest) :
    CProg.CountC (coinPrefixC1 (A := A) n t point dg) (n + 7 + q0 n) := by
  rw [coinPrefixC1_flat]
  intro r0 yT
  refine CountC.bind' (a := (List.range n).length) (countC_oodC n _ (List.range n)) (b := 7 + q0 n)
    (fun zo ↦ ?_) (by simp; omega)
  refine CountC.bind' (a := 0) (countC_ofF _ 0) (b := 7 + q0 n) (fun sp ↦ ?_) (by omega)
  refine countC_absorbC _ _ _ _ _ fun sp ↦ countC_absorbC _ _ _ _ _ fun sp ↦ ?_
  refine CountC.bind' (a := 1) (countC_sampleC true _ _) (b := 6 + q0 n) (fun r1 ↦ ?_) (by omega)
  refine CountC.bind' (a := 0) (countC_readsC 2 _ _ 0) (b := 6 + q0 n) (fun r2 ↦ ?_) (by omega)
  refine CountC.bind' (a := 6) (countC_laneRoundsC 6 _ _) (b := q0 n) (fun r3 ↦ ?_) (by omega)
  intro r
  unfold postC
  exact countC_absorbC _ _ _ _ _ fun sp ↦ countC_absorbC _ _ _ _ _ fun sp ↦ countC_tailC _ _ _ _ _ _

theorem countC_coinsC1 (L : Layout) (nq : ℕ) (p : Fin L.dv → E) (t : Table L.n) :
    CProg.CountC (coinsC1 (A := A) L nq p t) (L.n + 7 + q0 L.n) := by
  unfold coinsC1 CProg.map
  exact fun dg ↦ CountC.bind' (a := L.n + 7 + q0 L.n) (b := 0) (countC_coinPrefixC1 _ _ _ _) (fun _ ↦ trivial)
    (by omega)

theorem bnd_coinPrefixC1 (n : ℕ) (hn : 7 ≤ n) (hper : 0 < 192 / (n - 5)) (t : Array K) (point : List E)
    (dg : Array Digest) (ys : List KeccakState) :
    Bnd (coinPrefixC1 (A := A) n t point dg) ys
      (fun r ↦ Coins.mkCoins n (q0 n) r.1 r.2 = coinsOfStream n (q0 n) (n - 5) ys) δfail := by
  rw [coinPrefixC1_flat]
  refine bnd_step fun r0 ↦ bnd_qn fun yT ↦ ?_
  refine bnd_bind (exactC_oodC n _ (List.range n)) (sup_oodC n _ (List.range n) ys) fun zo hzo ↦ ?_
  refine bnd_bind0 (exactC_ofF _) sup_true fun sp _ ↦ ?_
  refine bnd_absorbC fun sp ↦ bnd_absorbC fun sp ↦ ?_
  refine bnd_bind (exactC_sampleC_true _ _) (sup_sampleC_true _ _) fun r1 hr1 ↦ ?_
  refine bnd_bind0 (exactC_readsC 2 _ _) sup_true fun r2 _ ↦ ?_
  refine bnd_bind (exactC_laneRoundsC 6 _ _) (sup_laneRoundsC 6 _ _ _) fun r3 hr3 ↦ ?_
  refine bnd_step fun _ ↦ ?_
  unfold postC
  refine bnd_absorbC fun sp ↦ bnd_absorbC fun sp ↦ ?_
  refine bnd_imp (bnd_tailC n hn _ rfl hper _ _ _ _ _ _) fun r hr ↦ ?_
  obtain ⟨h1, h2, h3, qs, h4, h5⟩ := hr
  rcases r with ⟨zo', ⟨lam', α', qs'⟩⟩
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  simp only [List.length_range] at hzo
  simp only [Coins.mkCoins, coinsOfStream, V5zCore.OpenCoins.mk.injEq]
  refine ⟨funext fun _ ↦ funext fun j ↦ ?_, ?_, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · rw [hzo, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt]
    simp only [Option.map_some, Option.getD_some, elementOf_eq]
  · rw [hr1.1, getD_drop', List.length_range, Nat.add_zero]
  · rw [hr3, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
    simp only [Option.map_some, Option.getD_some, getD_drop', List.length_range]
    rw [← Nat.add_assoc]
  · ext
    simp only [Option.getD_some]
    rw [h5 j.val j.isLt, getD_drop', getD_drop', getD_drop', List.length_range,
      show n + (1 + (6 + j.val / (192 / (n - 5)))) = n + 7 + j.val / (192 / (n - 5)) by omega]

theorem bnd_coinsC1 (L : Layout) (hn : 7 ≤ L.n) (hper : 0 < 192 / (L.n - 5)) (p : Fin L.dv → E) (t : Table L.n)
    (ys : List KeccakState) :
    Bnd (coinsC1 (A := A) L (q0 L.n) p t) ys (· = coinsOfStream L.n (q0 L.n) (L.n - 5) ys) δfail := by
  unfold coinsC1 CProg.map
  exact bnd_step fun dg ↦ bnd_map (bnd_coinPrefixC1 L.n hn hper _ _ _ ys)

open Classical in
/-- **The ideal run's coins are uniform but for a failed proof of work** (`coinsC1`, from any state). -/
theorem ideal_coinsC1 (L : Layout) (hn : 7 ≤ L.n) (hper : 0 < 192 / (L.n - 5)) (p : Fin L.dv → E) (t : Table L.n)
    (s : Edges × A) (B : OpenCoins L.n 1 (q0 L.n) → Prop) :
    Pr{let r ← (interpI (coinsC1 (A := A) L (q0 L.n) p t).erase).run s}[B r.1] ≤
      (Finset.univ.filter B).card / Fintype.card (OpenCoins L.n 1 (q0 L.n)) + δfail := by
  rw [(streamC _ _ (countC_coinsC1 L _ p t) s).prEvent_eq, prEvent_bind_eq_tsum]
  calc _ ≤ ∑' ys, Pr{let z ← iidS (L.n + 7 + q0 L.n)}[z = ys] *
          ((if B (coinsOfStream L.n (q0 L.n) (L.n - 5) ys) then 1 else 0) + δfail) := by
        refine ENNReal.tsum_le_tsum fun ys ↦ ?_
        gcongr
        refine (prEvent_mono _ _ (fun r ↦ B (coinsOfStream L.n (q0 L.n) (L.n - 5) ys) ∨
          ¬ r.1 = coinsOfStream L.n (q0 L.n) (L.n - 5) ys) fun r hb ↦ ?_).trans
          ((prEvent_or_le _ _ _).trans (add_le_add ?_ (bnd_coinsC1 L hn hper p t ys s)))
        · by_cases h : r.1 = coinsOfStream L.n (q0 L.n) (L.n - 5) ys
          · exact Or.inl (h ▸ hb)
          · exact Or.inr h
        · split_ifs with hB
          · exact prEvent_le_one _
          · exact le_of_eq ((prEvent_eq_zero_iff _ _).2 fun _ _ h ↦ hB h)
    _ = Pr{let ys ← iidS (L.n + 7 + q0 L.n)}[B (coinsOfStream L.n (q0 L.n) (L.n - 5) ys)] + δfail := by
        rw [tsum_add_const, tsum_ind]
    _ = _ := by
        rw [prEvent_coinsOfStream L.n (q0 L.n) (L.n - 5) (q0 L.n) le_rfl hper (Nat.le_mul_of_pos_right _ hper)]

end

end V5zCore.PlainZkTable.CoinsAlt

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.ideal_coinsC1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.ideal_coinsC1

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.interpR_coinsC1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.interpR_coinsC1
