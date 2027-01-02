module

public import Pi1.Proof.HonestBadLog
public import Pi1.Proof.HonestGameResidual
public import Pi1.Proof.HonestGameCost
public import Pi1.Proof.WitnessSetup
import Base.Facts

/-!
# The bound of the poles

`BadBound` bounds the event that the honest `α` at the function of the final edges is a pole. The honest `α` is the
first challenge of the first draw after `C1`'s commitment (`alphaAt`). That draw is a sponge, a chain of calls of `π`
(`alpha_chain`), and the honest run makes each of these calls after the IV (`fwdLog_tailG`). So each call is an edge
of the final edges with fewer than `Q + 2^31` older edges (`bridge_at`). The older edges come from the calls of the
setup's commitment, of the adversary, of the IV and of the front (`expI_tail_len`, `length_fwdLog_iv`,
`length_fwdLog_front`). The last output's first challenge is a pole, so the edges hold a bad edge of `ChalBad` with
fewer than `Q + 2^31` older edges (**`someBad_of_pole`**). The poles do not depend on the root (`poles_eq`), and there
are at most `2^30` of them (`card_poles_le`). A run ends with such a bad edge with probability at most
`(Q + 2^31) (2^1438 + (Q + 2^31 + 1) 2^1088) / 2^1599` (`Pr_someBad_le`), which is in the bound (**`badBound`**).
-/

@[expose] public section

namespace Pi1.Proof.Bad

open OracleComp OracleSpec
open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Pi1.Statement Pi1.Proof.Honest
open Pi1.Proof.Game Security
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Security.Pi1
open Spec.Transcript (KeccakChannel)
open Spec.VerifierCircuit (Circuit)
open PcsUse.Honest (FComp embed fwdF evalAt evalAt_bind evalAt_fwdF evalAt_morphism_pure liftId liftId_pure
  liftId_bind embed_pure embed_bind embed_fwdF bridge)
open LeanPcs.Zk.Masked.Calls (commitCost)
open PcsUse.Chain (cost_bind cost_bind_always cost_mono cost_pure)

/-! ## The poles -/

/-- The poles of a circuit's setup. -/
def polesOf (c : Circuit) (bytecode : List UInt64) : Finset E := poles (layoutOf c bytecode [])

/-- **The poles do not depend on the root.** -/
theorem poles_eq {c : Circuit} {bytecode : List UInt64} {shape root : Bytes} {s : Setup}
    (hs : Setup.new c bytecode shape root = some s) : poles s.layout = polesOf c bytecode := by
  rw [(setup_new c bytecode hs).2.2.2]
  rfl

/-- **There are at most `2^30` poles** at a setup that fits the sizes. -/
theorem card_poles_le {s : Setup} {shape : Bytes} (hsz : SizesFit s shape) : (poles s.layout).card ≤ 2 ^ 30 := by
  have h := hsz.numerator
  dsimp only [pi1Error] at h
  have h1 : (poles s.layout).card ≤ (positions s.layout).card + 2 ^ s.layout.records.vars := by
    unfold poles
    refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans (le_of_eq ?_))
    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  have h2 : 2 ^ (s.layout.records.vars + 1) = 2 * 2 ^ s.layout.records.vars := by
    rw [pow_succ]
    ring
  omega

/-! ## The honest tail's forward calls -/

/-- The chain's state as forward calls has at `g` its value at `g`. -/
theorem evalAt_chainStateWith (g : KeccakState → KeccakState) (d : Bytes) :
    evalAt g (Spec.Chain.chainStateWith fwdF d) = pure (Id.run (Spec.Chain.chainStateWith (permOf g) d)) := by
  rw [PcsUse.chainStateWith_natural (fun {_} x ↦ evalAt g x) (fun a ↦ evalAt_morphism_pure g a)
    (fun x f ↦ evalAt_bind g x f)]
  have h : (fun x ↦ evalAt g (fwdF x)) = fun x ↦ pure (g x) := funext (evalAt_fwdF g)
  rw [h]
  exact (PcsUse.chainStateWith_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind (permOf g) d).symm

/-- The seed as forward calls has at `g` its value at `g`. -/
theorem evalAt_seedWith (g : KeccakState → KeccakState) (iv input : Bytes) :
    evalAt g (Spec.Pi1.seedWith fwdF iv input) = pure (Id.run (Spec.Pi1.seedWith (permOf g) iv input)) :=
  evalAt_chainStateWith g _

/-- A commitment as forward calls has at `g` its value at `g`. -/
theorem evalAt_commit (g : KeccakState → KeccakState) (sh : Nat) (w : Vector K (2 ^ sh)) :
    evalAt g (Spec.LeanPcs.Prover.commit fwdF sh w) = pure (Id.run (Spec.LeanPcs.Prover.commit (permOf g) sh w)) := by
  rw [LeanPcs.Natural.commit_natural (fun {_} x ↦ evalAt g x) (fun a ↦ evalAt_morphism_pure g a)
    (fun x f ↦ evalAt_bind g x f)]
  have h : (fun x ↦ evalAt g (fwdF x)) = fun x ↦ pure (g x) := funext (evalAt_fwdF g)
  rw [h]
  exact PcsUse.Honest.commit_pure g sh w

theorem fwdLog_prefix (g : KeccakState → KeccakState) {α β : Type} (x : FComp α) (f : α → FComp β) (t : List ℕ) :
    fwdLog g x t <+: fwdLog g (x >>= f) t := by
  rw [fwdLog_bind]
  exact List.prefix_append _ _

theorem fwdLog_bind_pure (g : KeccakState → KeccakState) {α β : Type} {x : FComp α} {v : α}
    (hx : evalAt g x = pure v) (f : α → FComp β) (t : List ℕ) :
    fwdLog g (x >>= f) t = fwdLog g x t ++ fwdLog g (f v) t := by
  rw [fwdLog_bind, hx]
  rfl

/-- **The honest tail's forward calls start with the IV's and the front's**, for the setup of the root and a witness
of the choice. -/
theorem fwdLog_tailG (g : KeccakState → KeccakState) (wit : Input → Bytes → Option (Array UInt64)) (c : Circuit)
    (bytecode : List UInt64) (shape : Bytes) (root : Root) (choice : Choice) {s : Setup} {w : Array UInt64}
    (hs : Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s)
    (hw : wit choice.1 choice.2 = some w) (t : List ℕ) :
    fwdLog g (Spec.Chain.chainStateWith fwdF (ivInput c shape root)) t ++
        fwdLog g (frontWith fwdF fwdF s c w (Id.run (Spec.Chain.chainStateWith (permOf g) (ivInput c shape root)))
          choice.1.toList) t <+:
      fwdLog g (tailG fwdF wit c bytecode shape root choice) t := by
  unfold tailG proveG
  rw [fwdLog_map, bind_assoc, Base.run_lift_bind, fwdLog_bind_pure g (evalAt_chainStateWith g _)]
  refine (List.prefix_append_right_inj _).mpr ?_
  simp only [hs, hw]
  rw [bind_assoc, PcsUse.Honest.run_someOr_bind]
  refine List.IsPrefix.trans ?_ (fwdLog_prefix g _ _ t)
  unfold streamWith
  exact fwdLog_prefix g _ _ t

/-- **The honest `α` is the first challenge of the last call of a chain of calls** of the front, at a function where
`C1`'s commitment is made. -/
theorem alpha_chain (g : KeccakState → KeccakState) (s : Setup) (c : Circuit) (w : Array UInt64) (iv input : Bytes)
    {first : Spec.LeanPcs.Prover.Committed (stackShape s.layout c1)}
    (hc : Id.run (Spec.LeanPcs.Prover.commit (permOf g) (stackShape s.layout c1) (stackVector _ (c1Words s c w))) =
      some first) (t : List ℕ) :
    ∃ (n : ℕ) (x : ℕ → KeccakState), (∀ i ≤ n, x i ∈ fwdLog g (frontWith fwdF fwdF s c w iv input) t) ∧
      capOf (x 0) = capZero ∧ (∀ i < n, capOf (x (i + 1)) = capOf (g (x i))) ∧
      alphaAt g s c w iv input = chalOf (g (x n)) := by
  have hc' : Spec.LeanPcs.Prover.commit (permOf g) (stackShape s.layout c1) (stackVector _ (c1Words s c w)) =
      (pure (some first) : Id _) := hc
  set seed := Id.run (Spec.Pi1.seedWith (permOf g) iv input)
  set D := (writeBytes (KeccakChannel.start seed []) (Spec.LeanPcs.digestBytes first.commitment.root ++
    ((portsOf c w).drop inputPorts).flatMap Spec.Chain.scalarBytes)).absorbing
  obtain ⟨n, x, hmem, h0, hstep, hend⟩ := spongeStateWith_chain g D t
  refine ⟨n, x, fun i hi ↦ ?_, h0, hstep, ?_⟩
  · unfold frontWith
    rw [fwdLog_bind_pure g (evalAt_commit g _ _), hc]
    refine List.mem_append_right _ ?_
    dsimp only
    rw [fwdLog_bind_pure g (evalAt_seedWith g _ _)]
    refine List.mem_append_right _ ((fwdLog_prefix g _ _ t).subset ?_)
    unfold writeRound drawWith KeccakChannel.sampleWideWith Spec.Chain.chainRateWith
    refine (fwdLog_prefix g _ _ t).subset ?_
    rw [fwdLog_map]
    exact hmem i hi
  · obtain ⟨ch, hfront⟩ : ∃ ch, Id.run (frontWith (permOf g) (permOf g) s c w iv input) =
        some (first, (List.range 5).map (Spec.Chain.challengeAt
          (Spec.rateBytes (Id.run (Spec.Chain.spongeStateWith (permOf g) Spec.Chain.chainDomain D)))), ch) := by
      unfold frontWith
      rw [hc', pure_bind]
      exact ⟨_, rfl⟩
    unfold alphaAt
    rw [hfront, ← hend]
    rfl

/-! ## The calls before the draw of `α` -/

theorem embed_chainStateWith (d : Bytes) :
    embed (Spec.Chain.chainStateWith fwdF d) = Spec.Chain.chainStateWith Rpm.queryPermutation d := by
  rw [PcsUse.chainStateWith_natural (fun {_} x ↦ embed x) (fun a ↦ embed_pure a) (fun x f ↦ embed_bind x f)]
  have h : (fun x ↦ embed (fwdF x)) = Rpm.queryPermutation := funext embed_fwdF
  rw [h]

theorem embed_frontWith (s : Setup) (c : Circuit) (w : Array UInt64) (iv input : Bytes) :
    embed (frontWith fwdF fwdF s c w iv input) =
      frontWith Rpm.queryPermutation Rpm.queryPermutation s c w iv input := by
  rw [frontWith_natural (fun {_} x ↦ embed x) (fun a ↦ embed_pure a) (fun x f ↦ embed_bind x f)]
  have h : (fun x ↦ embed (fwdF x)) = Rpm.queryPermutation := funext embed_fwdF
  rw [h]

/-- The IV makes at most `2^10` calls. -/
theorem length_fwdLog_iv (g : KeccakState → KeccakState) (c : Circuit) {shape : Bytes}
    (hshape : shape.length ≤ 2 ^ 16) (root : Root) (t : List ℕ) :
    (fwdLog g (Spec.Chain.chainStateWith fwdF (ivInput c shape root)) t).length ≤ 2 ^ 10 := by
  refine length_fwdLog_le g _ _ t ?_
  rw [embed_chainStateWith]
  exact iv_cost c hshape root

/-- The front makes at most `5 · 2^27 + 9` calls, `C1`'s commitment, the seed and the first round. -/
theorem length_fwdLog_front {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
    {wit : Input → Bytes → Option (Array UInt64)} {x : Pre} (hx : P0 c bytecode shape wit x)
    (hsz : SizesFit x.s shape) (hg : GameSizes x.s) (g : KeccakState → KeccakState) (t : List ℕ) :
    (fwdLog g (frontWith fwdF fwdF x.s c x.w x.iv x.choice.1.toList) t).length ≤ 5 * 2 ^ 27 + (1 + (8 + 0)) := by
  refine length_fwdLog_le g _ _ t ?_
  rw [embed_frontWith]
  unfold frontWith
  refine cost_bind (cost_mono (PcsUse.commit_cost' _ _)
    (commit_le (hsz.valid c1 (by decide)) (hg.stackVars c1 (by decide)))) fun o ↦ ?_
  rcases o with _ | first
  · exact cost_pure _ _
  · exact cost_bind_always (seed_cost hx.2.1 _) (always_seed _ _) fun seed hseed ↦
      cost_bind (firstRound_cost hx hsz first.commitment hseed) fun _ ↦ cost_pure _ 0

/-- **The experiment's outcome is an outcome of the honest tail** at some root and choice, run from at most
`Q + 5 · 2^27` edges. -/
theorem expI_tail_len {m : Protocol} {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
    {wit : Input → Bytes → Option (Array UInt64)}
    (hfv : Spec.LeanPcs.ValidSize m.fixedShape) (hfc : commitCost m.fixedShape ≤ 5 * 2 ^ 27)
    (hv : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s → VerifierProg s)
    (a : Root → Rpm.Comp Choice) (Q : ℕ) (hQ : Budget a Q) (hQs : Q < 2 ^ 200) (r : IOut × PcsUse.Edges)
    (hr : r ∈ support ((simulateQ Common.lazyRandomPermutationOracles
        (Rpm.toOracleComp (expI m c bytecode shape wit a))).run [])) :
    ∃ (root : Root) (q : Choice × PcsUse.Edges), q.2.length ≤ Q + 5 * 2 ^ 27 ∧
      r ∈ support ((simulateQ Common.lazyRandomPermutationOracles
        (Rpm.toOracleComp (embed (tailG fwdF wit c bytecode shape root q.1)))).run q.2) := by
  rw [expI_eq] at hr
  obtain ⟨p, hp, hr⟩ := mem_support_sim_bind hr
  obtain ⟨-, hlen1⟩ := LeanPcs.Complete.ext_of_support ((Rpm.queryCostAtMost_permutationCallCost_iff _ _).1
    (setupC_cost m)) [] (by simp only [List.length_nil, zero_add]; omega) p hp
  simp only [List.length_nil, zero_add] at hlen1
  have hcost := fun c ↦ (Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 (hQ c)
  have hlen : p.2.length + Q < 2 ^ 255 := by omega
  rcases hp1 : p.1 with _ | root
  · set g := LeanPcs.Complete.gOf r.2
    obtain ⟨cs, hcs⟩ := commit_some_id hfv g m.fixedWords
    rw [← embed_setupF] at hp
    obtain ⟨-, hsev⟩ := bridge g (setupF m) [] p hp
    rw [hp1] at hr
    obtain ⟨q, hq, hr⟩ := mem_support_sim_bind hr
    simp only [Rpm.toOracleComp_pure, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨hext, -⟩ := LeanPcs.Complete.ext_of_support (hcost default) p.2 hlen q hq
    obtain ⟨t, ht⟩ := hsev fun x y hxy ↦ LeanPcs.Complete.gOf_agrees r.2 x y (by rw [hr]; exact hext x y hxy)
    rw [evalAt_setupF, hcs, hp1] at ht
    cases ht
  · rw [hp1] at hr
    obtain ⟨q, hq, hr⟩ := mem_support_sim_bind hr
    obtain ⟨-, hlen2⟩ := LeanPcs.Complete.ext_of_support (hcost root) p.2 hlen q hq
    rw [← embed_tailG _ _ _ _ _ _ (hv root)] at hr
    exact ⟨root, q, by omega, hr⟩

/-! ## A pole leaves a bad edge -/

/-- **On every outcome whose honest `α` is a pole, the final edges hold a bad edge of a challenge in the poles** with
fewer than `Q + 2^31` older edges. -/
theorem someBad_of_pole {m : Protocol} {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
    {wit : Input → Bytes → Option (Array UInt64)}
    (hm : IsPi1 m c bytecode shape)
    (hsizes : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      SizesFit s shape)
    (hgame : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      GameSizes s)
    (a : Root → Rpm.Comp Choice) (Q : ℕ) (hQ : Budget a Q) (hQs : Q < 2 ^ 200) (r : IOut × PcsUse.Edges)
    (hr : r ∈ support ((simulateQ Common.lazyRandomPermutationOracles
        (Rpm.toOracleComp (expI m c bytecode shape wit a))).run []))
    (hpole : PoleAt wit c bytecode shape (LeanPcs.Complete.gOf r.2) r.1.root r.1.choice) :
    SomeBad (Capped (ChalBad (polesOf c bytecode)) (Q + 2 ^ 31)) r.2 := by
  have hv (root : Root) (s : Setup) (hs : Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s) :
      VerifierProg s := fun publicInput n _ _ ↦ by
    obtain ⟨s', hs', hfits, -⟩ := hm.setup root
    obtain rfl := Option.some.inj (hs.symm.trans hs')
    exact Knowledge.obsEq_prog hs hfits publicInput n
  obtain ⟨s₀, hs₀, -, hshape₀, -⟩ := hm.setup default
  have hsz₀ := hsizes _ _ hs₀
  have hfv : Spec.LeanPcs.ValidSize m.fixedShape := hshape₀ ▸ hsz₀.valid f (by decide)
  have hfix : commitCost m.fixedShape ≤ 5 * 2 ^ 27 :=
    hshape₀ ▸ commit_le (hsz₀.valid f (by decide)) ((hgame _ _ hs₀).stackVars f (by decide))
  obtain ⟨root, q, hq, hr⟩ := expI_tail_len hfv hfix hv a Q hQ hQs r hr
  set g := LeanPcs.Complete.gOf r.2
  obtain ⟨-, t, ht, hpos⟩ := bridge_at g _ q.2 r hr (LeanPcs.Complete.gOf_agrees r.2)
  rw [evalAt_tailG _ _ _ _ _ _ _ (hv root)] at ht
  have hr1 : Id.run (tailG (permOf g) wit c bytecode shape root q.1) = r.1 := ht
  obtain ⟨hroot, hch⟩ := tailG_root_choice (permOf g) wit c bytecode shape root q.1
  rw [hr1] at hroot hch
  rw [hroot, hch] at hpole
  obtain ⟨s, w, hs, hw, hα⟩ := hpole
  have hsz := hsizes _ _ hs
  set iv := Id.run (Spec.Chain.chainStateWith (permOf g) (ivInput c shape root))
  obtain ⟨first, hfirst⟩ := commit_some_id (hsz.valid c1 (by decide)) g (stackVector _ (c1Words s c w))
  obtain ⟨n, x, hmem, h0, hstep, heq⟩ := alpha_chain g s c w iv q.1.1.toList hfirst t
  obtain ⟨L, hL⟩ := fwdLog_tailG g wit c bytecode shape root q.1 hs hw t
  have hA := length_fwdLog_iv g c hsz.shape root t
  have hiv : iv.length = Spec.Chain.stateBytes := by
    show (List.take _ (Spec.rateBytes _)).length = _
    rw [List.length_take, PcsUse.length_rateBytes]
    rfl
  have hB := length_fwdLog_front (x := ⟨root, q.1, iv, s, w⟩) ⟨hs, hiv, hw⟩ hsz (hgame _ _ hs) g t
  have hpos' : ∀ i ≤ n, ∃ A E', r.2 = A ++ (x i, g (x i)) :: E' ∧ E'.length < Q + 2 ^ 31 := by
    intro i hi
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hmem i hi)
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨A, E', h1, h2⟩ := hpos (_ + j) (x i) (by
      rw [← hL, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_left hjl]
      exact hj)
    exact ⟨A, E', h1, by dsimp only at hB; omega⟩
  choose! A E' hAE hlt using hpos'
  refine chain_bad r.2 x (fun i ↦ g (x i)) n A E' hAE hlt h0 hstep ?_
  rw [← heq, ← poles_eq hs]
  exact hα

end Pi1.Proof.Bad

namespace Pi1.Proof

open OracleComp OracleSpec
open Spec Spec.Pi1 Pi1.Statement Security Security.Pi1
open Spec.VerifierCircuit (Circuit)
open scoped ENNReal

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- The bad edges' bound is within the bound of the poles. -/
theorem someBad_le_bound (Q k : ℕ) (hk : k ≤ 2 ^ 30) :
    ((Q + 2 ^ 31 - 0 : ℕ) : ℝ≥0∞) * (((k * 2 ^ 1408 + (Q + 2 ^ 31 + 1) * 2 ^ 1088 : ℕ) : ℝ≥0∞) / 2 ^ 1599) ≤
      ENNReal.ofReal (((Q : ℚ) + 2 ^ 34) / 2 ^ 160 + ((Q : ℚ) + 2 ^ 34) ^ 2 / 2 ^ 316) := by
  have key : (Q + 2 ^ 31 - 0) * (k * 2 ^ 1408 + (Q + 2 ^ 31 + 1) * 2 ^ 1088) ≤
      (Q + 2 ^ 34) * 2 ^ 1439 + (Q + 2 ^ 34) ^ 2 * 2 ^ 1283 := by
    rw [Nat.sub_zero, mul_add]
    refine Nat.add_le_add ?_ ?_
    · calc (Q + 2 ^ 31) * (k * 2 ^ 1408) ≤ (Q + 2 ^ 34) * (2 ^ 30 * 2 ^ 1408) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hk)
        _ ≤ (Q + 2 ^ 34) * 2 ^ 1439 := Nat.mul_le_mul_left _ (by norm_num)
    · calc (Q + 2 ^ 31) * ((Q + 2 ^ 31 + 1) * 2 ^ 1088) ≤ (Q + 2 ^ 34) * ((Q + 2 ^ 34) * 2 ^ 1283) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by norm_num))
        _ = (Q + 2 ^ 34) ^ 2 * 2 ^ 1283 := by ring
  rw [← mul_div_assoc, ← Nat.cast_mul]
  refine (ENNReal.div_le_div_right (Nat.cast_le.mpr key) _).trans (le_of_eq ?_)
  have e : (((Q : ℚ) : ℝ) + 2 ^ 34) / 2 ^ 160 + (((Q : ℚ) : ℝ) + 2 ^ 34) ^ 2 / 2 ^ 316 =
      (((Q + 2 ^ 34) * 2 ^ 1439 + (Q + 2 ^ 34) ^ 2 * 2 ^ 1283 : ℕ) : ℝ) / 2 ^ 1599 := by
    push_cast
    ring
  rw [e, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]

/-- **The bound of the poles.** On a deployment of π1 whose setups fit the sizes, the honest `α` at the function of the
final edges is a pole with probability at most `(Q + 2^34)/2^160 + (Q + 2^34)^2/2^316`. -/
theorem badBound {m : Protocol} {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
    {wit : Input → Bytes → Option (Array UInt64)}
    (hm : IsPi1 m c bytecode shape)
    (hsizes : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      SizesFit s shape)
    (hgame : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      GameSizes s) : BadBound m c bytecode shape wit := by
  intro a Q hQ hQs
  obtain ⟨s₀, hs₀, -⟩ := hm.setup default
  have hP : (Bad.polesOf c bytecode).card ≤ 2 ^ 30 := Bad.poles_eq hs₀ ▸ Bad.card_poles_le (hsizes _ _ hs₀)
  refine (prEvent_mono_of_support _ _ _ fun r hr h ↦
    Bad.someBad_of_pole hm hsizes hgame a Q hQ hQs r hr h.2).trans ?_
  refine (Bad.Pr_someBad_le (Bad.sparseLen_chalBad _) (fun L L' h ↦ Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (by omega)) _) (M := Q + 2 ^ 31) (by omega) _ [] id).trans ?_
  exact someBad_le_bound Q _ hP

end Pi1.Proof

end
