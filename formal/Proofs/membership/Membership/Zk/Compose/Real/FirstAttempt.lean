-- New here: the first attempt of an honest masked commitment is refused rarely, in the random-oracle model.
module

public import LeanPcs.Zk.Masked.Main

/-!
# The first attempt of an honest masked commitment

In the two-oracle random-oracle model, after an environment's choice, the honest commitment of a masked layout on
uniform masks (`maskedCommitH`, one attempt) is refused (its out-of-domain point has a coordinate in `K`) with
probability at most `attemptErrorSharp n Q + lazyError L Q`: the honest commitment is coupled with leanPCS's
Merkle-lazy one (`Coupled.zkCommit`) until a planted leaf was asked before or two planted leaves are equal (`M1`, `M2`,
read off the log of the whole Merkle-lazy world, `M1Le`, `M2Le`), and the Merkle-lazy attempt is refused rarely
(`attempt_refused_le_sharp`).

* `realFirst`, `lazyFirst`: the choice, two uniform mask tables, the first attempt, honest or Merkle-lazy.
* `lazyFirstPre_bind`: the Merkle-lazy world on the honest table is `lazyFirstPre` and the rest, so the log of the
  first attempt is a prefix of the world's (`prEvent_log_le`).
* **`realFirst_le`**: the bound.
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanPcs Spec.LeanPcs Spec.Field Spec.LeanIsa
open LeanPcs.Zk.Masked
open LeanPcs.Zk (LSpec RomCache RomSim lazyImpl plainBase loggedBase runRom runS runS_bind runS_pure runS_map runL
  runL_bind runL_pure runL_log_prefix BadX badX_nil M1 M2 LazyEvent Sized LazyCommitted
  attemptErrorSharp m2Error)
open scoped ENNReal

variable {L : ZkLayout}

/-! ## The games -/

/-- **The first attempt of the honest commitment**: the environment's choice and two mask tables (`lazyPre`), then,
on an admitted layout, the honest commitment of the first (`maskedCommitH` on one masks); `true` if it is refused. -/
def realFirst (env : Environment L) : OracleComp LSpec Bool :=
  lazyPre lazyOps env >>= fun r ↦ match r with
    | none => pure false
    | some ⟨choice, (a, _)⟩ =>
      if L.Valid choice.n choice.logInvRate then
        (fun c ↦ c.isNone) <$> maskedCommitH L lazyOps.hash lazyOps.perm choice.logInvRate choice.data [a]
      else pure false

/-- What the Merkle-lazy first attempt leaves: the choice, the second masks and the first attempt's commitment. -/
abbrev FirstResult (L : ZkLayout) : Type :=
  Option ((choice : EnvChoice L) × (Vector K (2 ^ (choice.n + 2)) × Option (LazyCommitted choice.n)))

/-- **The first attempt of the Merkle-lazy commitment** on the honest table (`lazyCommit` on one masks). -/
def lazyFirstPre (env : Environment L) : OracleComp LSpec (FirstResult L) :=
  lazyPre lazyOps env >>= fun r ↦ match r with
    | none => pure none
    | some ⟨choice, (a, b)⟩ =>
      if L.Valid choice.n choice.logInvRate then
        (fun c ↦ some ⟨choice, (b, c)⟩) <$>
          lazyCommit lazyOps (realPick L choice.n choice.data) choice.logInvRate [a]
      else pure none

/-- `true` if the Merkle-lazy first attempt is refused. -/
def firstRefused : FirstResult L → Bool
  | some ⟨_, (_, none)⟩ => true
  | _ => false

/-- The Merkle-lazy first attempt, `true` if refused. -/
def lazyFirst (env : Environment L) : OracleComp LSpec Bool := firstRefused <$> lazyFirstPre env

/-! ## The coupling -/

/-- **The honest and the Merkle-lazy first attempts are coupled** with the same bit, until the log is bad. -/
theorem coupled_first (env : Environment L) :
    Coupled [] (realFirst env) (lazyFirst env) (CacheRel []) fun a b _ _ ↦ a = b := by
  unfold realFirst lazyFirst lazyFirstPre lazyPre
  simp only [map_bind, bind_assoc]
  refine Coupled.bind' (Coupled.ofE [] env) fun c c' ↦ ?_
  refine Coupled.of_pre (fun _ _ h ↦ h.1) fun hc ↦ ?_
  subst hc
  refine Coupled.mono (pre := CacheRel []) ?_ (fun _ _ h ↦ h.2) fun _ _ _ _ h ↦ h
  by_cases hv : L.Valid c.n c.logInvRate
  · simp only [hv, ↓reduceIte, bind_assoc, pure_bind]
    refine Coupled.bind' (Coupled.coins _ [] (CacheRel [])) fun a a' ↦ ?_
    refine Coupled.of_pre (fun _ _ h ↦ h.1) fun ha ↦ ?_
    subst ha
    refine Coupled.mono (pre := CacheRel []) ?_ (fun _ _ h ↦ h.2.2) fun _ _ _ _ h ↦ h
    refine Coupled.bind' (Coupled.coins _ [] (CacheRel [])) fun b b' ↦ ?_
    refine Coupled.of_pre (fun _ _ h ↦ h.1) fun hb ↦ ?_
    subst hb
    refine Coupled.mono (pre := CacheRel []) ?_ (fun _ _ h ↦ h.2.2) fun _ _ _ _ h ↦ h
    simp only [Functor.map_map]
    rw [← bind_pure_comp, ← bind_pure_comp]
    refine Coupled.bind' (Coupled.zkCommit (L := L) c.data [a]) fun x y ↦ ?_
    refine Coupled.pure_pure fun _ _ h ↦ ?_
    obtain ⟨-, hrel, -⟩ := h
    rcases x with _ | x <;> rcases y with _ | y
    · rfl
    · exact absurd hrel (by simp [CommitRel])
    · exact absurd hrel (by simp [CommitRel])
    · rfl
  · simp only [hv, ↓reduceIte, pure_bind]
    exact Coupled.pure_pure fun _ _ _ ↦ rfl

/-! ## The log of the first attempt is a prefix of the whole world's -/

/-- **An event that stays as the log grows**, at the end of a computation, has at most its probability at the end
of any continuation. -/
theorem prEvent_log_le {α β : Type} (P : List LazyEvent → Prop) (hP : ∀ l l', l <+: l' → P l → P l')
    (X : OracleComp LSpec α) (g : α → OracleComp LSpec β) (σ : RomSim) (s : RomCache × List LazyEvent) :
    Pr{let z ← runL X σ s}[P z.2.2] ≤ Pr{let w ← runL (X >>= g) σ s}[P w.2.2] := by
  classical
  rw [runL_bind, prEvent_bind_eq_tsum, prEvent_eq_tsum_ite (runL X σ s) (fun z ↦ P z.2.2)]
  refine tsum_le_tsum fun z ↦ ?_
  by_cases hz : P z.2.2
  · rw [ite_eq_left hz, prEvent_eq_one_of_forall_mem_support _ _ fun w hw ↦
      hP _ _ (runL_log_prefix (g z.1.1) z.1.2 z.2 w hw) hz, mul_one]
  · rw [ite_eq_right hz]
    exact zero_le

/-- `lazyOps.lift` of a bind. -/
theorem lazyOps_lift_bind {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) :
    lazyOps.lift (c >>= f) = lazyOps.lift c >>= fun a ↦ lazyOps.lift (f a) := by
  simp only [lazyOps, Rpm.Free.bind_def, Rpm.Free.interp_bind]

/-- `lazyOps.lift` of a `pure`. -/
theorem lazyOps_lift_pure {α : Type} (a : α) : lazyOps.lift (pure a : Rpm.Comp α) = pure a := rfl

/-- **The rest of the Merkle-lazy world** after the first attempt: the second attempt if the first is refused, then
the opening and the bit (`lazyTail`). -/
def afterFirst : FirstResult L → OracleComp LSpec Bool
  | none => lazyTail lazyOps false (realPick L) none
  | some ⟨choice, (b, res)⟩ =>
    (match res with
      | some c => pure (some c)
      | none => lazyCommit lazyOps (realPick L choice.n choice.data) choice.logInvRate [b]) >>= fun made ↦
      lazyTail lazyOps false (realPick L) (some ⟨choice, made⟩)

/-- **The Merkle-lazy world on the honest table is the first attempt and the rest.** -/
theorem lazyFirstPre_bind (env : Environment L) :
    lazyFirstPre env >>= afterFirst = lazyWorldWith lazyOps false (realPick L) env := by
  rw [lazyWorldWith_eq, lazyHead_eq lazyOps lazyOps_lift_bind lazyOps_lift_pure]
  unfold lazyFirstPre
  simp only [bind_assoc]
  refine bind_congr fun r ↦ ?_
  rcases r with _ | ⟨choice, a, b⟩
  · simp [afterFirst, lazyPost]
  · by_cases hv : L.Valid choice.n choice.logInvRate
    · simp only [hv, ↓reduceIte, lazyPost, bind_assoc, pure_bind, bind_map_left]
      rw [lazyCommit_cons lazyOps (realPick L choice.n choice.data) hv a [b], bind_assoc]
      refine bind_congr fun res ↦ ?_
      rcases res with _ | c <;> simp [afterFirst]
    · simp [hv, lazyPost, afterFirst]

/-! ## The bound -/

/-- **The honest commitment's first attempt is refused rarely**: after the choice of an environment of at most `Q`
calls, on layouts of `n₀` data variables, with probability at most `attemptErrorSharp n₀ Q + lazyError L Q`. -/
theorem realFirst_le [ZkLayoutFacts L] [ZkLayoutM2 L] [ZkLayoutRare L] {env : Environment L} {Q n₀ : Nat}
    (hD : env.CallsAtMost Q) (hn : ∀ n r, L.Valid n r → n = n₀) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (realFirst env))}[b = true] ≤
      ENNReal.ofReal (attemptErrorSharp n₀ Q) + ENNReal.ofReal (lazyError L Q) := by
  set σ₀ : RomSim := Common.SimState.init Common.KState320.zero with hσ₀
  have hrom : runRom (simulateQ (lazyImpl plainBase) (realFirst env)) =
      (fun z ↦ z.1.1) <$> runS (realFirst env) σ₀ ∅ := by
    simp [runRom, runS, StateT.run'_eq, hσ₀]
  have hcoupled := coupled_first env σ₀ ∅ (∅, []) cacheRel_empty
  rw [hrom, prEvent_map]
  -- the real run against the logged Merkle-lazy run
  have h1 : Pr{let z ← runS (realFirst env) σ₀ ∅}[z.1.1 = true] ≤
      Pr{let w ← runL (lazyFirst env) σ₀ (∅, [])}[w.1.1 = true] +
        Pr{let w ← runL (lazyFirst env) σ₀ (∅, [])}[BadX [] w.2.2] := by
    refine (prEvent_le_of_relTriple hcoupled fun z w h hz ↦ ?_).trans (prEvent_or_le _ _ _)
    rcases h with hb | ⟨-, h⟩
    · exact Or.inr hb
    · exact Or.inl (h ▸ hz)
  refine h1.trans (add_le_add ?_ ?_)
  · -- the Merkle-lazy first attempt is refused rarely
    have herase : Pr{let w ← runL (lazyFirst env) σ₀ (∅, [])}[w.1.1 = true] =
        Pr{let z ← runS (lazyFirst env) σ₀ ∅}[z.1.1 = true] := by
      have h := relTriple_runS_runL (lazyFirst env) σ₀ (∅, [])
      exact le_antisymm (prEvent_le_of_relTriple (relTriple_symm h) fun w z hzw hw ↦ by rw [hzw.1]; exact hw)
        (prEvent_le_of_relTriple h fun z w hzw hz ↦ by rw [← hzw.1]; exact hz)
    rw [herase]
    unfold lazyFirst lazyFirstPre
    rw [runS_map, prEvent_map, runS_bind]
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun w hw ↦ ?_
    obtain ⟨⟨r, s⟩, c⟩ := w
    have hreach : LeanPcs.Zk.Reachable Q s c := ⟨_, lazyPre lazyOps env, r, lazyPre_cost hD, hw⟩
    rcases r with _ | ⟨choice, a, b⟩
    · simp [runS_pure, firstRefused]
    · by_cases hv : L.Valid choice.n choice.logInvRate
      · simp only [hv, ↓reduceIte, runS_map, prEvent_map]
        have hs := attempt_refused_le_sharp hreach.sized hv (realPick L choice.n choice.data) a
        have hn' : attemptErrorSharp choice.n Q = attemptErrorSharp n₀ Q := by rw [hn _ _ hv]
        rw [hn'] at hs
        refine le_trans (le_of_eq ?_) hs
        refine prEvent_congr _ _ _ fun z ↦ ?_
        obtain ⟨⟨x, -⟩, -⟩ := z
        cases x <;> simp [firstRefused]
      · simp [hv, runS_pure, firstRefused]
  · -- the log of the first attempt is a prefix of the world's, which turns bad rarely
    have hmap : Pr{let w ← runL (lazyFirst env) σ₀ (∅, [])}[BadX [] w.2.2] =
        Pr{let w ← runL (lazyFirstPre env) σ₀ (∅, [])}[BadX [] w.2.2] := by
      have hm : runL (lazyFirst env) σ₀ (∅, []) =
          (fun z ↦ ((firstRefused z.1.1, z.1.2), z.2)) <$> runL (lazyFirstPre env) σ₀ (∅, []) := by
        simp [lazyFirst, runL]
      rw [hm, prEvent_map]
    rw [hmap]
    refine (prEvent_log_le (BadX []) (fun l l' h hb ↦ BadX.mono hb (List.Sublist.refl _) h)
      (lazyFirstPre env) afterFirst σ₀ (∅, [])).trans ?_
    rw [lazyFirstPre_bind]
    have hlog : lazyWorldLogged env =
        (fun w ↦ (w.1.1, w.2.2)) <$> runL (lazyWorldWith lazyOps false (realPick L) env) σ₀ (∅, []) := by
      simp [lazyWorldLogged, lazyGame, runL, StateT.run'_eq, hσ₀]
    have hbad : Pr{let w ← runL (lazyWorldWith lazyOps false (realPick L) env) σ₀ (∅, [])}[BadX [] w.2.2] =
        Pr{let z ← lazyWorldLogged env}[M1 z.2 ∨ M2 z.2] := by
      rw [hlog, prEvent_map]
      exact prEvent_congr _ _ _ fun w ↦ badX_nil _
    rw [hbad]
    refine (prEvent_or_le _ _ _).trans ((add_le_add (m1_le env Q hD) (m2_le_proved env)).trans ?_)
    rw [← ENNReal.ofReal_add (Rat.cast_nonneg.mpr (m1Error_nonneg Q)) (by unfold m2Error; positivity)]
    exact ENNReal.ofReal_le_ofReal (by unfold lazyError; push_cast; exact le_rfl)

end Membership.Zk.Compose

end
