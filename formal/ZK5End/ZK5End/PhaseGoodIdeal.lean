-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` §2(e), WP-P, `PhaseGood5`). The ideal run of a program with tracked queries is
-- `formal/EndToEnd/ZK/PcsFresh.lean`'s (`interpI`, `idealPerm`); the uniform state as an element and words is
-- `ZK/PcsExtract.lean`'s (`uState_eq_mkDist`); the count of `K` in `E` is `N2Claims.card_s_inK`'s.
import ZK5End.PhaseGoodDefs

/-!
# `PhaseGood5`, the ideal run: the simulator's phase leaves `Good5` with small probability

In the ideal run of `phaseSimF` (`interpI`: every tracked query answered by an independent uniform state, the
edges not looked at), the out-of-domain points `z_W`, `z_T` are independent uniform points (`oodF`'s coordinates are
`laneE ∘ digestOf` of tracked answers, `prEvent_listF_ideal`), and `s` is `challengeOf` of one tracked answer, a
uniform element of `E`. So (**`ideal_bad_le`**) the phase's output leaves `Good5 GW GT` with probability at most
`Pr[z ∉ GW] + Pr[z ∉ GT] + 2^-128` (`prEvent_eDist_range`: `2^64` of the `2^192` elements lie in `K`).

* **`AllRet P Q`**: every return of `P` satisfies `Q` (so does every output of its runs, `AllRet.support`).
* **`IdealLe P Q ε`**: from every state, the ideal run of `P` ends in `Q` with probability at most `ε`; it passes
  through steps, draws, tracked queries and a prefix (`IdealLe.step`, `.r`, `.q`, `.bind`), and is paid at a
  tracked query (`IdealLe.qEv`) or an out-of-domain block (`IdealLe.ood`) on whose answer the event depends.
-/

namespace V5z

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd
open PcsQuotient.EndToEnd.FProg (interpWith interpWith_bind)
open scoped ENNReal

noncomputable section

section Framework

variable {A : Type}

/-- **Every return of `P` satisfies `Q`.** -/
def AllRet {α : Type} : FProg A α → (α → Prop) → Prop
  | .ret a, Q => Q a
  | .step _ k, Q => ∀ b, AllRet (k b) Q
  | .q _ k, Q => ∀ y, AllRet (k y) Q
  | .r k, Q => ∀ e, AllRet (k e) Q

theorem AllRet.bind {α β : Type} {Q : β → Prop} (f : α → FProg A β) (hf : ∀ a, AllRet (f a) Q)
    (P : FProg A α) : AllRet (P.bind f) Q := by
  induction P with
  | ret a => exact hf a
  | step m k ih => exact fun b ↦ ih b
  | q x k ih => exact fun y ↦ ih y
  | r k ih => exact fun e ↦ ih e

/-- **The outputs of a run of `P` satisfy what its returns do.** -/
theorem AllRet.support {α : Type} {Q : α → Prop} (F : KeccakState → StateT (Edges × A) ProbComp KeccakState)
    (P : FProg A α) (hP : AllRet P Q) (s : Edges × A) :
    ∀ o ∈ support ((interpWith F P).run s), Q o.1 := by
  induction P generalizing s with
  | ret a =>
    intro o ho
    simp only [interpWith, StateT.run_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    exact hP
  | step m k ih =>
    intro o ho
    rw [interpWith, StateT.run_bind, mem_support_bind_iff] at ho
    obtain ⟨p, -, hp⟩ := ho
    exact ih p.1 (hP p.1) p.2 o hp
  | q x k ih =>
    intro o ho
    rw [interpWith, StateT.run_bind, mem_support_bind_iff] at ho
    obtain ⟨p, -, hp⟩ := ho
    exact ih p.1 (hP p.1) p.2 o hp
  | r k ih =>
    intro o ho
    rw [interpWith, StateT.run_bind, mem_support_bind_iff] at ho
    obtain ⟨p, -, hp⟩ := ho
    exact ih p.1 (hP p.1) p.2 o hp

/-- An event after a prefix, bounded on the prefix's support. -/
theorem prEvent_run_bind_le {σ β γ : Type} (m : StateT σ ProbComp β) (g : β → StateT σ ProbComp γ) (s : σ)
    (Q : γ → Prop) (ε : ℝ≥0∞) (h : ∀ p ∈ support (m.run s), Pr{let o ← (g p.1).run p.2}[Q o.1] ≤ ε) :
    Pr{let o ← (m >>= g).run s}[Q o.1] ≤ ε := by
  rw [StateT.run_bind, prEvent_bind_eq_tsum]
  exact wavg_le _ _ _ h

/-- **An event after a prefix, paid by the prefix's output**: if every return of the continuation in `Q` comes
with `R` of the prefix's output. -/
theorem prEvent_run_bind_allRet {α β : Type} (m : StateT (Edges × A) ProbComp β) (k : β → FProg A α)
    (Q : α → Prop) (R : β → Prop) (hk : ∀ b, AllRet (k b) fun o ↦ Q o → R b) (s : Edges × A) :
    Pr{let o ← (m >>= fun b ↦ interpI (k b)).run s}[Q o.1] ≤ Pr{let p ← m.run s}[R p.1] := by
  classical
  rw [StateT.run_bind, prEvent_bind_eq_tsum, ← tsum_ind (m.run s) (fun p ↦ R p.1)]
  refine ENNReal.tsum_le_tsum fun p ↦ mul_le_mul_right ?_ _
  split_ifs with hr
  · exact prEvent_le_one _
  · refine le_of_eq ((prEvent_eq_zero_iff _ _).2 fun o ho hq ↦ hr ?_)
    exact AllRet.support idealPerm (k p.1) (hk p.1) p.2 o ho hq

/-- **From every state, the ideal run of `P` ends in `Q` with probability at most `ε`.** -/
def IdealLe {α : Type} (P : FProg A α) (Q : α → Prop) (ε : ℝ≥0∞) : Prop :=
  ∀ s, Pr{let o ← (interpI P).run s}[Q o.1] ≤ ε

variable {α : Type} {Q : α → Prop} {ε : ℝ≥0∞}

theorem IdealLe.step {β : Type} (m : StateT (Edges × A) ProbComp β) (k : β → FProg A α)
    (h : ∀ b, IdealLe (k b) Q ε) : IdealLe (.step m k) Q ε := fun s ↦
  prEvent_run_bind_le m (fun b ↦ interpI (k b)) s Q ε fun p _ ↦ h p.1 p.2

theorem IdealLe.r (k : E → FProg A α) (h : ∀ e, IdealLe (k e) Q ε) : IdealLe (.r k) Q ε := fun s ↦
  prEvent_run_bind_le rDraw (fun e ↦ interpI (k e)) s Q ε fun p _ ↦ h p.1 p.2

theorem IdealLe.q (x : KeccakState) (k : KeccakState → FProg A α) (h : ∀ y, IdealLe (k y) Q ε) :
    IdealLe (.q x k) Q ε := fun s ↦
  prEvent_run_bind_le (idealPerm x) (fun y ↦ interpI (k y)) s Q ε fun p _ ↦ h p.1 p.2

theorem IdealLe.bind {β : Type} (P : FProg A β) (f : β → FProg A α) (h : ∀ b, IdealLe (f b) Q ε) :
    IdealLe (P.bind f) Q ε := fun s ↦ by
  rw [show interpI (P.bind f) = interpI P >>= fun b ↦ interpI (f b) from interpWith_bind _ _ _]
  exact prEvent_run_bind_le _ (fun b ↦ interpI (f b)) s Q ε fun p _ ↦ h p.1 p.2

theorem IdealLe.ret {a : α} (h : ¬ Q a) : IdealLe (FProg.ret (A := A) a) Q ε := fun s ↦ by
  classical
  show Pr{let o ← (pure a : StateT (Edges × A) ProbComp α).run s}[Q o.1] ≤ ε
  rw [StateT.run_pure, prEvent_pure, if_neg h]
  exact zero_le

/-- **A tracked query pays the event**: if every return in `Q` comes with `R` of the query's answer, a uniform
state in the ideal run. -/
theorem IdealLe.qEv (x : KeccakState) (k : KeccakState → FProg A α) (R : KeccakState → Prop)
    (hk : ∀ y, AllRet (k y) fun o ↦ Q o → R y) (hR : Pr{let y ← uState}[R y] ≤ ε) : IdealLe (.q x k) Q ε :=
  fun s ↦ by
    refine (prEvent_run_bind_allRet (idealPerm x) k Q R hk s).trans ?_
    rw [show (idealPerm (A := A) x).run s = (fun y ↦ (y, ((x, y) :: s.1, s.2))) <$> uState from rfl, prEvent_map]
    exact hR

end Framework

/-! ### Uniform states read as elements of `E` -/

/-- `laneE ∘ digestOf` of a uniform state is uniform in `E`, on every observation. -/
theorem tsum_uState_laneE (G : E → ℝ≥0∞) :
    ∑' y, Pr{let z ← uState}[z = y] * G (laneE (digestOf y)) = ∑' e, Pr{let x ← eDist}[x = e] * G e := by
  rw [tsum_evalDistEq uState_eq_mkDist (fun y ↦ G (laneE (digestOf y))), mkDist, tsum_prEvent_bind_mul]
  refine tsum_congr fun e ↦ congrArg _ ?_
  rw [tsum_prEvent_bind_mul]
  have h : ∀ w, ∑' z, Pr{let y ← (pure (mk e w) : ProbComp KeccakState)}[y = z] * G (laneE (digestOf z)) = G e :=
    fun w ↦ tsum_const_on_support _ _ _ fun o ho ↦ by
      rw [support_pure, Set.mem_singleton_iff] at ho
      rw [ho, laneE_digestOf_mk]
  simp only [h, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

theorem prEvent_uState_laneE (R : E → Prop) :
    Pr{let y ← uState}[R (laneE (digestOf y))] = Pr{let e ← eDist}[R e] := by
  classical
  rw [← tsum_ind uState (fun y ↦ R (laneE (digestOf y))), ← tsum_ind eDist R]
  exact tsum_uState_laneE fun e ↦ if R e then 1 else 0

/-- **`2^64` of the `2^192` elements of `E` lie in `K`.** -/
theorem prEvent_eDist_range : Pr{let e ← eDist}[e ∈ Set.range (algebraMap K E)] = ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  classical
  rw [prEvent_eq_tsum_ite]
  simp only [prEvent_eDist]
  rw [tsum_fintype, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun e : E ↦ e ∈ Set.range (algebraMap K E)).card = 2 ^ 64 := by
    rw [show (Finset.univ.filter fun e : E ↦ e ∈ Set.range (algebraMap K E)) =
        Finset.univ.image (algebraMap K E) by ext x; simp [eq_comm],
      Finset.card_image_of_injective _ (algebraMap K E).injective, Finset.card_univ, BF64.card_bf64]
  rw [hc, show c64 * (c64 * c64) = pmax from rfl, pmax_eq, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ≥0∞) ^ 192 = 2 ^ 64 * 2 ^ 128 by rw [← pow_add], ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-! ### The out-of-domain block, ideally -/

section Ood

variable {A : Type}

theorem oodF_eq (n : ℕ) (r : Digest) :
    oodF (A := A) n r = listF (List.range n) fun j ↦ .q (oodX n r j) fun y ↦ .ret (laneE (digestOf y)) := by
  unfold oodF
  refine congrArg _ (funext fun j ↦ ?_)
  rw [keccakF_bind_one _ (by rw [oodInput_len]; rfl)]
  simp only [elementOf_eq]
  rfl

/-- **The ideal run of tracked one-query coordinates draws independent uniform elements.** -/
theorem prEvent_listF_ideal (X : ℕ → KeccakState) : ∀ (l : List ℕ) (s : Edges × A) (R : List E → Prop),
    Pr{let o ← (interpI (listF l fun j ↦ FProg.q (X j) fun y ↦ .ret (laneE (digestOf y)))).run s}[R o.1] =
      Pr{let z ← l.mapM fun _ ↦ eDist}[R z]
  | [], s, R => by
    classical
    show Pr{let o ← (pure [] : StateT (Edges × A) ProbComp (List E)).run s}[R o.1] = _
    rw [StateT.run_pure, List.mapM_nil, prEvent_pure, prEvent_pure]
  | j :: l, s, R => by
    have hcons : interpI (A := A) (listF (j :: l) fun j ↦ FProg.q (X j) fun y ↦ .ret (laneE (digestOf y))) =
        idealPerm (X j) >>= fun y ↦ (fun cs ↦ laneE (digestOf y) :: cs) <$>
          interpI (listF l fun j ↦ FProg.q (X j) fun y ↦ .ret (laneE (digestOf y))) := by
      simp only [listF, FProg.bind, interpWith, interpWith_bind, pure_bind, map_eq_bind_pure_comp,
        Function.comp_def]
    rw [hcons, StateT.run_bind, prEvent_bind_eq_tsum, List.mapM_cons, prEvent_bind_eq_tsum]
    simp only [StateT.run_map, prEvent_map]
    rw [show (idealPerm (A := A) (X j)).run s = (fun y ↦ (y, ((X j, y) :: s.1, s.2))) <$> uState from rfl,
      tsum_map]
    have ih : ∀ a, Pr{let x ← (interpI (listF l fun j ↦ FProg.q (X j) fun y ↦ .ret (laneE (digestOf y)))).run ((X j, a) :: s.1, s.2)}[R (laneE (digestOf a) :: x.1)] =
          Pr{let z ← l.mapM fun _ ↦ eDist}[R (laneE (digestOf a) :: z)] :=
      fun a ↦ prEvent_listF_ideal X l _ (fun cs ↦ R (laneE (digestOf a) :: cs))
    simp only [ih]
    refine (tsum_uState_laneE fun e ↦ Pr{let z ← l.mapM fun _ ↦ eDist}[R (e :: z)]).trans ?_
    refine tsum_congr fun e ↦ congrArg _ ?_
    symm
    rw [show (l.mapM fun _ ↦ eDist) >>= (fun es ↦ pure (e :: es)) = (fun es ↦ e :: es) <$> l.mapM fun _ ↦ eDist
      by rw [map_eq_bind_pure_comp]; rfl, prEvent_map]

theorem prEvent_oodF_ideal (n : ℕ) (r : Digest) (s : Edges × A) (R : List E → Prop) :
    Pr{let o ← (interpI (oodF (A := A) n r)).run s}[R o.1] = Pr{let z ← iidE n}[R z] := by
  rw [oodF_eq, prEvent_listF_ideal]
  rfl

variable {α : Type} {Q : α → Prop} {ε : ℝ≥0∞}

/-- **An out-of-domain block pays the event**: if every return in `Q` comes with `R` of the point, independent
uniform coordinates in the ideal run. -/
theorem IdealLe.ood (n : ℕ) (r : Digest) (f : List E → FProg A α) (R : List E → Prop)
    (hf : ∀ z, AllRet (f z) fun o ↦ Q o → R z) (hR : Pr{let z ← iidE n}[R z] ≤ ε) :
    IdealLe ((oodF n r).bind f) Q ε := fun s ↦ by
  rw [show interpI ((oodF n r).bind f) = interpI (oodF n r) >>= fun z ↦ interpI (f z) from
    interpWith_bind _ _ _]
  refine (prEvent_run_bind_allRet _ f Q R hf s).trans ?_
  rw [prEvent_oodF_ideal]
  exact hR

/-- **A simulated commitment pays the event on its out-of-domain point.** -/
theorem IdealLe.simPre (μ : ℕ) (K : SimPre → FProg A α) (R : List E → Prop)
    (hK : ∀ ys levels root z, AllRet (K ⟨ys, levels, root, z⟩) fun o ↦ Q o → R z)
    (hR : Pr{let z ← iidE μ}[R z] ≤ ε) : IdealLe ((simPreF μ).bind K) Q ε := by
  unfold V5z.simPreF
  refine IdealLe.step _ _ fun pre ↦ IdealLe.step _ _ fun u ↦ ?_
  rw [FProg.bind_assoc]
  refine IdealLe.bind _ _ fun levels ↦ ?_
  rw [FProg.bind_assoc]
  exact IdealLe.ood _ _ _ R (fun z ↦ hK _ _ _ z) hR

end Ood

/-! ### The three events of the simulator's phase -/

section Events

variable {A : Type} (stmt : Statement)

theorem idealLe_W {GW : List E → Prop} {εW : ℝ≥0∞} (hGW : Pr{let z ← iidE (circuit5.cellVars + 2)}[¬ GW z] ≤ εW) :
    IdealLe (phaseSimF (A := A) circuit5 stmt) (fun o ↦ ¬ GW o.pW.z) εW := by
  unfold phaseSimF
  refine IdealLe.step _ _ fun ix ↦ ?_
  refine IdealLe.simPre _ _ (fun z ↦ ¬ GW z) (fun ys levels root z ↦ ?_) hGW
  intro oW ch
  refine AllRet.bind _ (fun pα ↦ ?_) _
  split_ifs
  · exact id
  · refine AllRet.bind _ (fun pT ↦ ?_) _
    intro oT
    refine AllRet.bind _ (fun ps ↦ ?_) _
    intro _ _ _ _
    exact id

theorem idealLe_T {GT : List E → Prop} {εT : ℝ≥0∞} (hGT : Pr{let z ← iidE (circuit5.cellVars + 4)}[¬ GT z] ≤ εT) :
    IdealLe (phaseSimF (A := A) circuit5 stmt) (fun o ↦ ∃ r ∈ o.rest, ¬ GT r.1.z) εT := by
  unfold phaseSimF
  refine IdealLe.step _ _ fun ix ↦ IdealLe.bind _ _ fun pW ↦ IdealLe.r _ fun oW ↦
    IdealLe.step _ _ fun ch ↦ IdealLe.bind _ _ fun pα ↦ ?_
  split_ifs
  · exact IdealLe.ret fun ⟨_, hr, _⟩ ↦ Option.not_mem_none _ hr
  · refine IdealLe.simPre _ _ (fun z ↦ ¬ GT z) (fun ys levels root z ↦ ?_) hGT
    intro oT
    refine AllRet.bind _ (fun ps ↦ ?_) _
    intro _ _ _ _ h
    obtain ⟨r, hr, h⟩ := h
    simp only [Option.mem_def, Option.some.injEq] at hr
    subst hr
    exact h

theorem idealLe_K :
    IdealLe (phaseSimF (A := A) circuit5 stmt) (fun o ↦ ∃ r ∈ o.rest, r.2.2.1 ∈ Set.range (algebraMap K E))
      ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  unfold phaseSimF
  refine IdealLe.step _ _ fun ix ↦ IdealLe.bind _ _ fun pW ↦ IdealLe.r _ fun oW ↦
    IdealLe.step _ _ fun ch ↦ ?_
  rw [squeezeF_bind]
  refine IdealLe.bind _ _ fun st ↦ ?_
  split_ifs
  · exact IdealLe.ret fun ⟨_, hr, _⟩ ↦ Option.not_mem_none _ hr
  · refine IdealLe.bind _ _ fun pT ↦ IdealLe.r _ fun oT ↦ ?_
    rw [squeezeF_bind, keccakF_bind_one _ (by
      simp [chainMsg_length, Chain.absorbCommitment, Chain.absorb, rate])]
    refine IdealLe.qEv _ _ (fun y ↦ challengeOf (digestOf y) ∈ Set.range (algebraMap K E)) (fun y ↦ ?_) ?_
    · intro _ _ _ _ h
      obtain ⟨r, hr, h⟩ := h
      simp only [Option.mem_def, Option.some.injEq] at hr
      subst hr
      exact h
    · simp only [challengeOf_eq]
      rw [prEvent_uState_laneE (fun e ↦ e ∈ Set.range (algebraMap K E)), prEvent_eDist_range]

/-- **The ideal run of the simulator's phase leaves `Good5 GW GT`** with probability at most
`Pr[z ∉ GW] + Pr[z ∉ GT] + 2^-128`, `z` uniform points of `W`'s and `T`'s sizes. -/
theorem ideal_bad_le {GW GT : List E → Prop} {εW εT : ℝ≥0∞}
    (hGW : Pr{let z ← iidE (circuit5.cellVars + 2)}[¬ GW z] ≤ εW)
    (hGT : Pr{let z ← iidE (circuit5.cellVars + 4)}[¬ GT z] ≤ εT) (s : Edges × A) :
    Pr{let o ← (interpI (phaseSimF (A := A) circuit5 stmt)).run s}[¬ Good5 GW GT stmt o.1] ≤
      εW + εT + ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  classical
  set X := (interpI (phaseSimF (A := A) circuit5 stmt)).run s with hX
  have h1 : Pr{let o ← X}[¬ Good5 GW GT stmt o.1] ≤ Pr{let o ← X}[(¬ GW o.1.pW.z ∨
      ∃ r ∈ o.1.rest, ¬ GT r.1.z) ∨ ∃ r ∈ o.1.rest, r.2.2.1 ∈ Set.range (algebraMap K E)] := by
    refine prEvent_mono X _ _ fun o h ↦ ?_
    unfold Good5 at h
    by_cases hw : GW o.1.pW.z
    · have h' : ¬ ∀ r ∈ o.1.rest, GT r.1.z ∧ r.2.2.1 ∉ Set.range (algebraMap K E) := fun h' ↦ h ⟨hw, h'⟩
      push Not at h'
      obtain ⟨r, hr, h2⟩ := h'
      by_cases hg : GT r.1.z
      · exact Or.inr ⟨r, hr, h2 hg⟩
      · exact Or.inl (Or.inr ⟨r, hr, hg⟩)
    · exact Or.inl (Or.inl hw)
  have h2 := prEvent_or_le X (fun o ↦ ¬ GW o.1.pW.z ∨ ∃ r ∈ o.1.rest, ¬ GT r.1.z)
    (fun o ↦ ∃ r ∈ o.1.rest, r.2.2.1 ∈ Set.range (algebraMap K E))
  have h3 := prEvent_or_le X (fun o ↦ ¬ GW o.1.pW.z) (fun o ↦ ∃ r ∈ o.1.rest, ¬ GT r.1.z)
  have hW : Pr{let o ← X}[¬ GW o.1.pW.z] ≤ εW := idealLe_W stmt hGW s
  have hT : Pr{let o ← X}[∃ r ∈ o.1.rest, ¬ GT r.1.z] ≤ εT := idealLe_T stmt hGT s
  have hK : Pr{let o ← X}[∃ r ∈ o.1.rest, r.2.2.1 ∈ Set.range (algebraMap K E)] ≤ ((2 : ℝ≥0∞) ^ 128)⁻¹ :=
    idealLe_K stmt s
  exact h1.trans (h2.trans (add_le_add (h3.trans (add_le_add hW hT)) hK))

end Events

end

/-! ### Axioms -/

/-- info: 'V5z.ideal_bad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ideal_bad_le

end V5z
