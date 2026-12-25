-- New here: on the honest run of `hybT2`, the verifier accepts off the degenerate challenges but rarely not.
module

public import Membership.Zk.Compose.EndClose.AlphaRun
public import Membership.Zk.Compose.EndClose.TChal
import Membership.Completeness.Costs

/-!
# The verifier on the honest run

On the honest stream the verifier rejects only at a degenerate challenge (`Completeness.claimsAt_none`): `α`, `s`,
or `t = 1 + s`. It recomputes the prover's `α` and `s`, calls of `π` answered as before (`rerun`), then draws `t` by
two calls of `π` at the digest of `s`'s answer and the revealed values (`verifyWith_stream`). `s`'s first input is new
after `T`'s commitment and its message free in `H` (`commit_readyF_le`), so its second input is new but rarely
(`fresh_second`) and its answer is uniform, and so are `t`'s first input and the message `H` is asked at, but rarely
(`prEvent_tGood_le`); then `t` is a uniform coordinate (`shakeTwoCalls_le`).

* `rerun`: a run of forward calls again, from states that keep the edges it made, is answered by them, with no change;
* `pr_verify_le`, `pr_sRest_le`, `pr_tRest_le`: the verifier, `s`'s call, `T`'s commitment;
* **`verifierAccepts`**: `VerifierAccepts` proved, within `halfError Q`.
-/

@[expose] public section

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Keccak Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanPcs.Zk (EdgesLe FreshAt KeysWithin block320 prEvent_cap_eq simKey LSpec LazyCommitted RomCache RomSim Sized
    blockInput callCost chain
    forwardLookup_cons_of_ne forwardLookup_cons_self lazyImpl length_of_mem_support_draws natCast_div_two_pow oodCoord
    plainBase prEvent_oodCoord_eq runRom runS runS_bind runS_pure simStep simStep_fresh simStep_hit
    sized_of_mem_support_runS stateDigest)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

/-! ## The verifier's stream -/

/-- What the verifier returns after its reduction: the commitments its roots' scalars name, and the claims. -/
def tailOf (o : Option Reduced) : Option (Commitments × Claims) :=
  match o with
  | some reduced =>
    match halvesRoot reduced.roots.1, halvesRoot reduced.roots.2 with
    | some wR, some tR =>
      some (⟨⟨Spec.LeanPcs.digestOfBytes wR, reduced.oods.1⟩, ⟨Spec.LeanPcs.digestOfBytes tR, reduced.oods.2⟩⟩,
        reduced.claims)
    | _, _ => none
  | none => none

/-- **The verifier on a stream of eleven scalars**, the statement well-formed and the checks passed: the label hashed,
four challenges, the claims at them. -/
theorem verifyWith_stream {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)
    (idx : Spec.LeanPcs.Commitment) (st : Statement) (w0 w1 wO t0 t1 tO x c sum nU nV : E) (logRows : Nat)
    (hwf : st.wellFormed = true) (hs : supported logRows = true) (hw : w0.c2 = 0) (ht : t0.c2 = 0) :
    verifyWith π idx st [w0, w1, wO, t0, t1, tO, x, c, sum, nU, nV] logRows =
      (Chain.initWith π (label idx st) >>= fun ch ↦ (ch.absorbAll [w0, w1, wO]).sampleWith π) >>= fun a ↦
        (a.2.absorbAll [t0, t1, tO]).sampleWith π >>= fun b ↦
          (b.2.absorbAll [x, c, sum, nU, nV]).sampleWith π >>= fun cc ↦
            cc.2.sampleWith π >>= fun d ↦
              pure (tailOf ((claimsAt logRows st.words a.1 b.1 cc.1 d.1 x c sum nU nV).map fun claims ↦
                (⟨((w0, w1), (t0, t1)), (wO, tO), claims, (x, c, sum)⟩ : Reduced))) := by
  unfold Spec.Membership.verifyWith
  simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine (bind_congr (g := fun o ↦ pure (tailOf o)) fun o ↦ ?_).trans ?_
  · rcases o with _ | reduced
    · rfl
    · rcases h1 : halvesRoot reduced.roots.1 with _ | wR <;>
        rcases h2 : halvesRoot reduced.roots.2 with _ | tR <;> simp [tailOf, h1, h2]
  unfold Spec.Membership.reduceWith
  simp only [hs, hw, ht, bne_self_eq_false, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    bind_assoc, pure_bind]

/-- With roots' scalars that are halves, the verifier returns none only when the claims are none. -/
theorem tailOf_none {w0 w1 wO t0 t1 tO x c sum : E} {o : Option Claims} (hw : halvesRoot (w0, w1) ≠ none)
    (ht : halvesRoot (t0, t1) ≠ none)
    (h : tailOf (o.map fun claims ↦ (⟨((w0, w1), (t0, t1)), (wO, tO), claims, (x, c, sum)⟩ : Reduced)) = none) :
    o = none := by
  rcases o with _ | cl
  · rfl
  · obtain ⟨wR, hwR⟩ := Option.ne_none_iff_exists'.mp hw
    obtain ⟨tR, htR⟩ := Option.ne_none_iff_exists'.mp ht
    simp [tailOf, hwR, htR] at h

/-- A root's scalars are halves. -/
theorem halvesRoot_ne_none (r : Digest320) : halvesRoot (rootHalves (Spec.LeanPcs.digestBytes r)) ≠ none := by
  rw [Base.Evm.halvesRoot_rootHalves (LeanPcs.digestBytes_length _)]
  simp

/-- The revealed values' last two are `σ_u(s)`, `σ_v(s)`. -/
theorem revealedAt_sigma (u v : Array K) (s : E) :
    (revealedAt (deployedIndex ()) u v s).getD 3 0 = Membership.Completeness.sigmaUE.eval s ∧
      (revealedAt (deployedIndex ()) u v s).getD 4 0 = Membership.Completeness.sigmaVE.eval s := by
  have e : ∀ (u v u' v' : Array K) (k : Nat), 3 ≤ k →
      (revealedAt (deployedIndex ()) u v s).getD k 0 = (revealedAt (deployedIndex ()) u' v' s).getD k 0 := by
    intro u v u' v' k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    simp only [Membership.Completeness.revealedAt_def, List.getD_cons_succ]
  rw [e u v (coefficients 23 0 #[]) (coefficients 23 0 #[]) 3 le_rfl,
    e u v (coefficients 23 0 #[]) (coefficients 23 0 #[]) 4 (by omega), Membership.Completeness.revealedAt_eq]
  exact ⟨rfl, rfl⟩

/-! ## Calls of `π` again -/

/-- Forward calls of `π` alone. -/
abbrev PSpec := KeccakState →ₒ KeccakState

/-- A forward call. -/
def pPerm (x : KeccakState) : OracleComp PSpec KeccakState := liftM (PSpec.query x)

/-- The calls in the game. -/
def pImpl : QueryImpl PSpec (OracleComp LSpec) := fun x ↦ lazyOps.perm x

/-- A computation of forward calls, in the game. -/
def pGame {α : Type} (X : OracleComp PSpec α) : OracleComp LSpec α := simulateQ pImpl X

theorem pGame_pure {α : Type} (a : α) : pGame (pure a : OracleComp PSpec α) = pure a := by
  simp [pGame]

theorem pGame_bind {α β : Type} (X : OracleComp PSpec α) (f : α → OracleComp PSpec β) :
    pGame (X >>= f) = pGame X >>= fun a ↦ pGame (f a) := by
  simp [pGame]

theorem pGame_perm : (fun x ↦ pGame (pPerm x)) = lazyOps.perm := by
  funext x
  simp [pGame, pPerm, pImpl]

section W

/-- A forward call the edges answer is answered by them, with no change. -/
theorem runS_perm_hit {σ : RomSim} {c : RomCache} {x : KeccakState} {y : Common.KState320}
    (h : Common.forwardLookup σ.edges (state320Equiv x) = some y) :
    runS (lazyOps.perm x) σ c = pure ((state320Equiv.symm y, σ), c) := by
  rw [runS_perm, simStep_hit c h, map_pure]

/-- **A run of forward calls keeps every forward call the simulator holds.** -/
theorem pGame_edgesLe {α : Type} (X : OracleComp PSpec α) :
    ∀ (σ : RomSim) (c : RomCache), ∀ z ∈ support (runS (pGame X) σ c), EdgesLe σ z.1.2 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro σ c z hz
    simp only [pGame_pure, runS_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact LeanPcs.Zk.EdgesLe.refl _
  | query_bind t k ih =>
    intro σ c z hz
    simp only [pGame, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      at hz
    rw [runS_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    exact (mem_support_runS_perm (x := t) hw).1.trans (ih w.1.1 w.1.2 w.2 z hz)

/-- **A run of forward calls again, from states that keep the edges it made**, is answered by them, with no change. -/
theorem rerun {α : Type} (X : OracleComp PSpec α) :
    ∀ (σ : RomSim) (c : RomCache), ∀ z ∈ support (runS (pGame X) σ c), ∀ (σ' : RomSim) (c' : RomCache),
      EdgesLe z.1.2 σ' → runS (pGame X) σ' c' = pure ((z.1.1, σ'), c') := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro σ c z hz σ' c' _
    simp only [pGame_pure, runS_pure, support_pure, Set.mem_singleton_iff] at hz ⊢
    subst hz
    rfl
  | query_bind t k ih =>
    intro σ c z hz σ' c' hle
    simp only [pGame, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      at hz ⊢
    rw [runS_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨-, -, y, hy, hwy⟩ := mem_support_runS_perm (x := t) hw
    have hy' : Common.forwardLookup σ'.edges (state320Equiv t) = some y :=
      hle _ _ (pGame_edgesLe _ _ _ z hz _ _ hy)
    rw [runS_bind, show runS (pImpl t) σ' c' = pure ((state320Equiv.symm y, σ'), c') from runS_perm_hit hy',
      pure_bind, ← hwy]
    exact ih w.1.1 w.1.2 w.2 z hz σ' c' hle

/-- `α`'s chain as forward calls. -/
theorem embedE_alphaE_p (statement : Statement) (indexCom wCom : Commitment) :
    embedE (alphaE statement indexCom wCom) = pGame (Chain.initWith pPerm (label indexCom statement) >>= fun ch ↦
      (ch.absorbAll [(rootHalves (Spec.LeanPcs.digestBytes wCom.root)).1, (rootHalves (Spec.LeanPcs.digestBytes
        wCom.root)).2,
        wCom.oodValue]).sampleWith pPerm) := by
  rw [embedE_alphaE_lazy, pGame_bind,
    Membership.Completeness.initWith_natural (fun {_} x ↦ pGame x) pGame_pure pGame_bind, pGame_perm]
  refine bind_congr fun ch ↦ ?_
  rw [Membership.Completeness.sampleWith_natural (fun {_} x ↦ pGame x) pGame_pure pGame_bind, pGame_perm]

/-- **`α`'s chain again**, from states that keep the edges of a run of it, gives that run's result, with no change. -/
theorem alpha_rerun {statement : Statement} {indexCom wCom : Commitment} {σ : RomSim} {c : RomCache}
    {z : ((E × Chain) × RomSim) × RomCache} (hz : z ∈ support (runS (embedE (alphaE statement indexCom wCom)) σ c))
    (σ' : RomSim) (c' : RomCache) (hle : EdgesLe z.1.2 σ') :
    runS (embedE (alphaE statement indexCom wCom)) σ' c' = pure ((z.1.1, σ'), c') := by
  rw [embedE_alphaE_p] at hz ⊢
  exact rerun _ σ c z hz σ' c' hle

/-- The verifier in the game. -/
theorem verifyL_lazy (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (m : Mid)
    (revealed : List E) :
    verifyL statement index m revealed = verifyWith lazyOps.perm (indexComOf index) statement
      (streamOf m.wC.commitment m.tC.commitment revealed) (deployedIndex ()).circuit.logRows := by
  rw [verifyL, Membership.Completeness.verifyWith_natural (fun {_} x ↦ embedE x) embedE_pure' embedE_bind',
    embedE_envOps_perm]

/-! ## The verifier after `s` -/

/-- The bytes `t` hashes: the digest of `s`'s answer, then the revealed values. -/
def tBytes (y : Common.KState320) (vals : List E) : Spec.Bytes :=
  Spec.LeanPcs.digestBytes (stateDigest320 (state320Equiv.symm y)) ++
    vals.flatMap fun x ↦ List.replicate 8 0 ++ Spec.elementBytes x

theorem tBytes_facts (y : Common.KState320) {vals : List E} (hv : vals.length = 5) :
    rate ≤ (tBytes y vals).length ∧ (tBytes y vals).length / rate = 1 ∧
      (tBytes y vals).take 40 = Spec.LeanPcs.digestBytes (stateDigest320 (state320Equiv.symm y)) := by
  have hl : ∀ x : E, (List.replicate 8 (0 : UInt8) ++ Spec.elementBytes x).length = 32 := fun x ↦ by
    simp [Spec.elementBytes, LeanPcs.length_elementBytes]
  have h1 : (vals.flatMap fun x ↦ List.replicate 8 (0 : UInt8) ++ Spec.elementBytes x).length = 160 := by
    rw [List.length_flatMap]
    simp only [hl, List.map_const', List.sum_replicate, hv, smul_eq_mul]
  have h0 := LeanPcs.digestBytes_length (stateDigest320 (state320Equiv.symm y))
  have hlen : (tBytes y vals).length = 200 := by
    rw [tBytes, List.length_append, h0, h1]
  refine ⟨by rw [hlen]; decide, by rw [hlen]; rfl, ?_⟩
  rw [tBytes, List.take_left' h0]

/-- **`s` recomputed from its two edges.** -/
theorem runS_chal_hit {σ : RomSim} {c : RomCache} {st : Spec.Bytes} (hst : st.length = 40) {root : Digest320}
    {v : E} {y1 y : Common.KState320}
    (hy1 : Common.forwardLookup σ.edges (chalState st root v) = some y1)
    (hy2 : Common.forwardLookup σ.edges (Common.absorb y1 chalTail) = some y) :
    runS (shakeStateWith lazyOps.perm (chalData st root v)) σ c = pure ((state320Equiv.symm y, σ), c) := by
  unfold chalTail at hy2
  rw [runS_shakeStateWith_two _ (by rw [chalData_length hst]; rfl),
    List.drop_eq_nil_of_le (as := chalData st root v) (i := rate) (le_of_eq (chalData_length hst root v)),
    show firstInput (chalData st root v) = chalState st root v from rfl, simStep_hit c hy1, pure_bind,
    simStep_hit c hy2, map_pure]

/-- **The verifier after `s`'s answer**: from states at which it recomputes `α` and `s` as the prover, where the two
blocks of `t`'s bytes have a new first input and `H` no answer at their message, it returns no claims off a degenerate
`α` or `s` with probability at most `(|edges| + 1) / 2^512 + 2^-192`. -/
theorem pr_verify_le {σ : RomSim} {c : RomCache} (hok : SimOk σ c) (g : GoodStart) (hwf : g.1.1.wellFormed = true)
    (index : Option (Prover.Committed indexShapeD)) (cols : Columns) (wC : LazyCommitted wDataVars)
    (tC : LazyCommitted tDataVars) (ac : E × Chain) (y1 y : Common.KState320)
    (hre : runS (embedE (alphaE g.1.1 (indexComOf index) wC.commitment)) σ c = pure ((ac, σ), c))
    (hac : ac.2 = ⟨ac.2.state, []⟩) (hst : ac.2.state.length = 40)
    (hy1 : Common.forwardLookup σ.edges (chalState ac.2.state tC.commitment.root tC.commitment.oodValue) = some y1)
    (hy2 : Common.forwardLookup σ.edges (Common.absorb y1 chalTail) = some y)
    (hf : FreshAt σ c (firstInput (tBytes y (revealedAt (deployedIndex ()) cols.uC cols.vC
      (shakeCoord (state320Equiv.symm y))))))
    (hm : HFree σ c (tBytes y (revealedAt (deployedIndex ()) cols.uC cols.vC (shakeCoord (state320Equiv.symm y))))) :
    Pr{let z ← runS (verifyL g.1.1 index ⟨wC, ac.1, tC, shakeCoord (state320Equiv.symm y)⟩
        (revealedAt (deployedIndex ()) cols.uC cols.vC (shakeCoord (state320Equiv.symm y))) >>= fun r ↦
          pure (⟨g, index, cols, ⟨wC, ac.1, tC, shakeCoord (state320Equiv.symm y)⟩,
            revealedAt (deployedIndex ()) cols.uC cols.vC (shakeCoord (state320Equiv.symm y)), r⟩ : Run)) σ c}[
        z.1.1.m.alpha ∉ Membership.Completeness.alphaBadC ∧
          ¬ Membership.Completeness.SBad z.1.1.m.alpha z.1.1.m.s ∧ z.1.1.r = none] ≤
      ((σ.edges.length + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 + 1 / 2 ^ 192 := by
  have h5 := revealedAt_five (deployedIndex ()) cols.uC cols.vC (shakeCoord (state320Equiv.symm y))
  obtain ⟨hσu, hσv⟩ := revealedAt_sigma cols.uC cols.vC (shakeCoord (state320Equiv.symm y))
  generalize revealedAt (deployedIndex ()) cols.uC cols.vC (shakeCoord (state320Equiv.symm y)) = rv
    at h5 hσu hσv hf hm ⊢
  have hv5 : rv.length = 5 := by rw [h5]; rfl
  obtain ⟨-, hlen, -⟩ := tBytes_facts y hv5
  rw [verifyL_lazy]
  simp only [streamOf]
  rw [h5]
  simp only [List.cons_append, List.nil_append]
  rw [verifyWith_stream _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwf
    (by rw [Membership.Completeness.logRows_circuit]; rfl) rfl rfl, ← embedE_alphaE_lazy]
  simp only [bind_assoc]
  rw [runS_bind, hre, pure_bind, hac, sampleWith_chal]
  simp only [bind_map_left]
  rw [runS_bind, runS_chal_hit hst hy1 hy2, pure_bind]
  -- `t`'s two calls
  have habs : ((⟨Spec.LeanPcs.digestBytes (stateDigest320 (state320Equiv.symm y)), []⟩ : Chain).absorbAll
      [rv.getD 0 0, rv.getD 1 0, rv.getD 2 0, rv.getD 3 0, rv.getD 4 0]) =
      ⟨Spec.LeanPcs.digestBytes (stateDigest320 (state320Equiv.symm y)), rv⟩ := by
    rw [Completeness.absorbAll_eq, List.nil_append, ← h5]
  simp only [habs, sampleWith_shake, bind_map_left]
  rw [show (Spec.LeanPcs.digestBytes (stateDigest320 (state320Equiv.symm y)) ++
      rv.flatMap fun x ↦ List.replicate 8 0 ++ Spec.elementBytes x) = tBytes y rv from rfl, runS_bind]
  refine (pr_bind_le_of_support _ _ (fun w ↦ shakeCoord w.1.1 = 1 + shakeCoord (state320Equiv.symm y)) _
    fun w b hb hev ↦ ?_).trans ?_
  · have hb' := mem_support_runS_fst hb
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb'
    obtain ⟨d, -, _, rfl, he⟩ := hb'
    rw [he] at hev
    obtain ⟨hα, hsb, hr⟩ := hev
    have hcl := tailOf_none (halvesRoot_ne_none _) (halvesRoot_ne_none _) hr
    rw [Membership.Completeness.logRows_circuit, hσu, hσv] at hcl
    rcases Membership.Completeness.claimsAt_none _ hcl with h | h | h
    · exact absurd h hα
    · exact absurd h hsb
    · exact h
  · refine (shakeTwoCalls_le hok _ hlen hf hm (fun t ↦ t = 1 + shakeCoord (state320Equiv.symm y))).trans ?_
    gcongr
    exact prEvent_shakeCoord_eq _

/-- **`s`'s two calls and the verifier**: from states of size at most `N` at which `s`'s first input is new with its
message free and `α`'s chain is answered as the prover's run, the verifier returns no claims off a degenerate `α` or
`s` with probability at most `(N + 1) / 2^512 + 2^-512 + (3 (N + 1) + 2) / 2^320 + (N + 3) / 2^512 + 2^-192`. -/
theorem pr_sRest_le {N : Nat} {σ : RomSim} {c : RomCache} (hok : SimOk σ c) (hsz : Sized N σ c)
    (g : GoodStart) (hwf : g.1.1.wellFormed = true) (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wC : LazyCommitted wDataVars) (ac : E × Chain) (hac : ac.2 = ⟨ac.2.state, []⟩) (hst : ac.2.state.length = 40)
    (hre : ∀ σ' c', EdgesLe σ σ' → runS (embedE (alphaE g.1.1 (indexComOf index) wC.commitment)) σ' c' =
      pure ((ac, σ'), c'))
    (C : LazyCommitted tDataVars) (hr : ReadyF σ c (chalFamily ac.2.state C.commitment.root))
    (hh : HReady σ c (chalFamily ac.2.state C.commitment.root) chalTail) :
    Pr{let z ← runS (((⟨ac.2.state, []⟩ : Chain).absorbAll [(rootHalves (Spec.LeanPcs.digestBytes C.commitment.root)).1,
        (rootHalves (Spec.LeanPcs.digestBytes C.commitment.root)).2, C.commitment.oodValue]).sampleWith lazyOps.perm >>=
          fun sc ↦
          verifyL g.1.1 index ⟨wC, ac.1, C, sc.1⟩ (revealedAt (deployedIndex ()) cols.uC cols.vC sc.1) >>= fun r ↦
            pure (⟨g, index, cols, ⟨wC, ac.1, C, sc.1⟩, revealedAt (deployedIndex ()) cols.uC cols.vC sc.1, r⟩ : Run))
          σ c}[
        z.1.1.m.alpha ∉ Membership.Completeness.alphaBadC ∧
          ¬ Membership.Completeness.SBad z.1.1.m.alpha z.1.1.m.s ∧ z.1.1.r = none] ≤
      ((N + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 + (1 / 2 ^ 512 + ((3 * (N + 1) + 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 +
        (((N + 3 : ℕ) : ℝ≥0∞) / 2 ^ 512 + 1 / 2 ^ 192)) := by
  obtain ⟨hs, L, hLN, hL⟩ := hsz
  set x1 := chalState ac.2.state C.commitment.root C.commitment.oodValue with hx1
  have hfx : FreshAt σ c x1 := hr _ ⟨_, rfl⟩
  have hhx : HFreeAt σ c x1 chalTail := hh _ ⟨_, rfl⟩
  have hx1cap : x1.2 = Common.KState320.zero.2 := chalState_cap _ _ _
  obtain ⟨r, β, hch⟩ := chainOf_zero hok hx1cap
  obtain ⟨next1, hdist1, hnext1⟩ := simStep_fresh_rooted hfx hch
  rw [sampleWith_chal, bind_map_left, runS_bind, runS_shakeStateWith_two _ (by rw [chalData_length hst]; rfl),
    List.drop_eq_nil_of_le (as := chalData _ _ _) (i := rate) (le_of_eq (chalData_length hst _ _)),
    show firstInput (chalData ac.2.state C.commitment.root C.commitment.oodValue) = x1 from rfl,
    bind_assoc, (hdist1.bind_left _).prEvent_eq, bind_map_left]
  refine (prEvent_bind_le_prEvent_add _ _ (fun y1 : Common.KState320 ↦
      ¬ RandCap Common.KState320.zero.2 σ.edges y1.2) _
    (ε := 1 / 2 ^ 512 + ((3 * (N + 1) + 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 + (((N + 3 : ℕ) : ℝ≥0∞) / 2 ^ 512 + 1 / 2 ^ 192))
    fun y1 hy1 ↦ ?_).trans (add_le_add ((prEvent_not_randCap_le _ (fun y : Common.KState320 ↦ y.2) prEvent_cap_eq _
      _).trans (ENNReal.div_le_div_right (by exact_mod_cast Nat.add_le_add_right hs 1) _)) le_rfl)
  -- the state after the first call
  set σ1 : RomSim := ⟨(x1, y1) :: σ.edges, (y1, β ++ [Common.blockTo r x1]) :: σ.chains⟩ with hσ1
  have hok1 : SimOk σ1 (next1 y1) := hok.rooted hfx.1 hch fun z hz ↦
    hnext1 y1 _ fun e ↦ by
      rcases simKey_cases σ x1 with h1 | ⟨_, _, _, -, -, h1⟩ <;> rw [h1] at e
      · exact hz (Sum.inr.inj e)
      · cases e
  have hs1 : σ1.edges.length ≤ N + 1 := by simp [hσ1, hs]
  have hL1 : KeysWithin (next1 y1) (simKey σ x1 :: L) := hL.cons fun t ht ↦ hnext1 y1 t ht
  have hfresh2 := fresh_second hok hx1cap hch hnext1 (B := chalTail) hhx (not_not.mp hy1)
  obtain ⟨next, hdist, hnext⟩ := simStep_fresh hfresh2
  simp only [bind_map_left]
  rw [show block320 (shakePadBlock []) = chalTail from rfl, (hdist.bind_left _).prEvent_eq, bind_map_left]
  have hdata : ∀ y, rate ≤
      (tBytes y (revealedAt (deployedIndex ()) cols.uC cols.vC (shakeCoord (state320Equiv.symm y)))).length ∧
      (tBytes y (revealedAt (deployedIndex ()) cols.uC cols.vC (shakeCoord (state320Equiv.symm y)))).take 40 =
        Spec.LeanPcs.digestBytes (stateDigest320 (state320Equiv.symm y)) := fun y ↦
    have h := tBytes_facts y (vals := revealedAt (deployedIndex ()) cols.uC cols.vC
      (shakeCoord (state320Equiv.symm y))) (by rw [revealedAt_five]; rfl)
    ⟨h.1, h.2.2⟩
  have hsim : Pr{let y ← $ᵗ Common.KState320}[¬ SimOk (next y).1 (next y).2] = 0 := by
    have := hdist.prEvent_eq fun w ↦ ¬ SimOk w.1.2 w.2
    rw [prEvent_map] at this
    rw [← this]
    exact prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hn ↦ hn (hok1.simStep _ hw)
  refine (prEvent_bind_le_prEvent_add _ _ (fun y ↦ ¬ ((y.2 ≠ Common.KState320.zero.2 ∧
      FreshAt (next y).1 (next y).2 (firstInput (tBytes y (revealedAt (deployedIndex ()) cols.uC cols.vC
        (shakeCoord (state320Equiv.symm y))))) ∧ HFree (next y).1 (next y).2 (tBytes y (revealedAt
          (deployedIndex ()) cols.uC cols.vC (shakeCoord (state320Equiv.symm y))))) ∧ SimOk (next y).1 (next y).2)) _
    (ε := ((N + 3 : ℕ) : ℝ≥0∞) / 2 ^ 512 + 1 / 2 ^ 192) fun y hy ↦ ?_).trans (add_le_add ?_ le_rfl)
  · obtain ⟨⟨-, hf, hm⟩, hok'⟩ := not_not.mp hy
    have hσ1x : ∀ x' y', Common.forwardLookup σ.edges x' = some y' →
        Common.forwardLookup σ1.edges x' = some y' := fun x' y' h ↦ by
      show Common.forwardLookup ((x1, y1) :: σ.edges) x' = some y'
      rw [forwardLookup_cons_of_ne fun e ↦ by rw [← e, hfx.1] at h; cases h]
      exact h
    have hle : EdgesLe σ (next y).1 := fun x' y' hx' ↦ by
      have h1 := hσ1x x' y' hx'
      rw [(hnext y).1, forwardLookup_cons_of_ne fun e ↦ by rw [← e, hfresh2.1] at h1; cases h1]
      exact h1
    refine (pr_verify_le hok' g hwf index cols wC C ac y1 y (hre _ _ hle) hac hst ?_ ?_ hf hm).trans ?_
    · rw [(hnext y).1, forwardLookup_cons_of_ne fun e ↦ (not_not.mp hy1).1 (by
        rw [show y1.2 = (Common.absorb y1 chalTail).2 from rfl, e, hx1cap])]
      exact forwardLookup_cons_self _ _ _
    · rw [(hnext y).1]
      exact forwardLookup_cons_self _ _ _
    · have hl : (next y).1.edges.length + 1 ≤ N + 3 := by
        rw [(hnext y).1]
        simp only [List.length_cons]
        omega
      exact add_le_add (ENNReal.div_le_div_right (by exact_mod_cast hl) _) le_rfl
  · refine (prEvent_mono _ _ _ fun y hy ↦ not_and_or.mp hy).trans ((prEvent_or_le _ _ _).trans ?_)
    rw [hsim, add_zero]
    exact prEvent_tGood_le hok1 hs1 _ hL1 (by simp; omega) next hnext _ hdata

end W

section T

/-- **`T`'s commitment, `s` and what follows**: from states of size at most `N`, an event that the continuation after
`s` meets with probability at most `ε` (from states at which `s`'s input is new) has probability at most
`commitBoundF + ε`. -/
theorem pr_tRest_le {γ : Type} {N : Nat} {σ : RomSim} {c : RomCache} (hσ : Sized N σ c) (hok : SimOk σ c)
    (st : Spec.Bytes) (hst : st.length = 40) (m₁ m₂ : Vector K (2 ^ (tDataVars + 2)))
    (K' : Option (LazyCommitted tDataVars) → E × Chain → OracleComp LSpec γ) (Ev : γ → Prop) {ε : ℝ≥0∞}
    (hK : ∀ (C : LazyCommitted tDataVars) (σ' : RomSim) (c' : RomCache), SimOk σ' c' →
      Sized (N + 2 ^ 33) σ' c' → EdgesLe σ σ' → ReadyF σ' c' (chalFamily st C.commitment.root) →
      HReady σ' c' (chalFamily st C.commitment.root) chalTail →
      Pr{let z ← runS (((⟨st, []⟩ : Chain).absorbAll [(rootHalves (Spec.LeanPcs.digestBytes C.commitment.root)).1,
          (rootHalves (Spec.LeanPcs.digestBytes C.commitment.root)).2, C.commitment.oodValue]).sampleWith lazyOps.perm
            >>=
            fun sc ↦ K' (some C) sc) σ' c'}[Ev z.1.1] ≤ ε) :
    Pr{let z ← runS (lazyCommit lazyOps (fakePick tZkLayout tDataVars) Spec.Frame.logInvRate [m₁, m₂] >>=
        fun made ↦ embedE (((⟨st, []⟩ : Chain).absorbAll
          [(rootHalves (Spec.LeanPcs.digestBytes (made.getD (LeanPcs.Zk.LazyCommitted.none
            tDataVars)).commitment.root)).1,
            (rootHalves (Spec.LeanPcs.digestBytes (made.getD (LeanPcs.Zk.LazyCommitted.none
              tDataVars)).commitment.root)).2,
            (made.getD (LeanPcs.Zk.LazyCommitted.none tDataVars)).commitment.oodValue]).sampleWith envOps.perm) >>=
          fun sc ↦ K' made sc) σ c}[Ev z.1.1] ≤
      commitBoundF tDataVars (tDataVars - 4 + Spec.Frame.logInvRate) N + ε := by
  rw [runS_bind]
  refine (prEvent_bind_le_prEvent_add _ _ (fun w ↦ ¬ ((∃ C, w.1.1 = some C ∧
      (ReadyF w.1.2 w.2 (chalFamily st C.commitment.root) ∧
        HReady w.1.2 w.2 (chalFamily st C.commitment.root) chalTail)) ∧ SimOk w.1.2 w.2 ∧
      Sized (N + 2 ^ 33) w.1.2 w.2 ∧ EdgesLe σ w.1.2)) _ (ε := ε) fun w hw ↦ ?_).trans (add_le_add ?_ le_rfl)
  · obtain ⟨⟨C, hC, hr, hh⟩, hok', hsz, hle⟩ := not_not.mp hw
    rw [hC, Option.getD_some, embedE_sampleWith_lazy]
    exact hK C _ _ hok' hsz hle hr hh
  · refine (prEvent_le_of_support _ _ _ fun w hws hn ↦ ?_).trans
      (commit_readyF_le hσ hok tValidL (fakePick tZkLayout tDataVars) m₁ m₂ hst)
    by_contra hg
    have hfwd := hws
    rw [← lazyCommit_fwd] at hfwd
    refine hn ⟨?_, simOk_of_mem_support_runS _ hok w hws,
      sized_of_mem_support_runS _ (lazyCommit_two_cost tValidL _ m₁ m₂) hσ w hws, fwd_edgesLe _ _ _ w hfwd⟩
    rcases hC : w.1.1 with _ | C
    · exact absurd (Or.inl hC) hg
    · exact ⟨C, rfl, by by_contra hn'; exact hg (Or.inr ⟨C, hC, hn'⟩)⟩

end T

section W2

/-- A statement in the relation with an empty key is well-formed (`Completeness.wellFormed_of_valid`). -/
theorem wellFormed_of_rel {st : Statement} {w : Witness} (hrel : Relation st w)
    (hwf : Security.Membership.WellFormed st) : st.wellFormed = true := by
  obtain ⟨a, hal, -, hkey⟩ := hwf
  have hy : st.y.length = 32 := by rw [hrel.2.2.2.2.1]; exact Membership.Completeness.pair_length _ _
  have hr : st.root.length = 32 := by rw [hrel.2.2.2.2.2]; exact Membership.Completeness.root_length _
  have h20 : (20 : ℕ) = a.length := by rw [hal]; rfl
  simp only [Statement.wellFormed, hy, hr, hkey, Spec.Frame.emptyKey, List.length_append, hal, List.length_replicate,
    Spec.Frame.piopBytes, beq_self_eq_true, Bool.true_and]
  rw [h20, List.drop_left]
  simp

-- `sCalls Q + 2 ^ 33`: the calls before `s` and those of `T`'s lazy commitment (`lazyCommit_two_cost`), not a proof's.
/-- **The verifier on the honest run of `hybT2`**: after a first phase of at most `Q` calls, the decision is not
constant, `α` and `s` not degenerate and the verifier returns no claims with probability at most `commitBoundF` at
`T`'s shape and the terms of `pr_sRest_le`. -/
theorem pr_preA_t_le (start : OracleComp ESpec GoodStart) (Q : Nat)
    (hQ : StartBudget start (fun s ↦ s.1.2.2) Q) :
    Pr{let z ← runS (preAWith wCommitLazy start) (Common.SimState.init Common.KState320.zero) ∅}[
      ¬ IsConst z.1.1.g ∧ z.1.1.m.alpha ∉ Membership.Completeness.alphaBadC ∧
        ¬ Membership.Completeness.SBad z.1.1.m.alpha z.1.1.m.s ∧ z.1.1.r = none] ≤
      commitBoundF tDataVars (tDataVars - 4 + Spec.Frame.logInvRate) (sCalls Q) +
        (((sCalls Q + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 +
          (1 / 2 ^ 512 + ((3 * (sCalls Q + 2 ^ 33 + 1) + 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 +
            (((sCalls Q + 2 ^ 33 + 3 : ℕ) : ℝ≥0∞) / 2 ^ 512 + 1 / 2 ^ 192))) := by
  refine pr_preA_le_of_start start Q hQ _ (fun z he ↦ he.1) fun zg hzg hg hc hrel ↦ ?_
  unfold preAFrom midWith padL
  simp only [bind_assoc, pure_bind]
  have hokg : SimOk zg.1.2 zg.2 := simOk_of_mem_support_runS _ simOk_init zg hzg
  have hst : zg.1.1.1.1.resolvedClaim.bytes.length ≤ 2 ^ 80 := claimBounded _ _ hrel.1 hrel.2
  have hwf : zg.1.1.1.1.wellFormed = true := wellFormed_of_rel hrel.1 hrel.2
  refine pr_step _ _ _ _ _ fun zi hzi ↦ ?_
  have hi := sized_of_mem_support_runS _ (embedE_cost callCost askE_callCost _ _ indexCommit_cost) hg zi hzi
  have hoki : SimOk zi.1.2 zi.2 := simOk_of_mem_support_runS _ hokg zi hzi
  generalize paddingCount = n
  refine pr_step _ _ _ _ _ fun zp hzp ↦ ?_
  have hp := sized_of_mem_support_runS _ (lift_liftCoins_cost (Security.LeanPcs.draws n Security.LeanPcs.uniformWord))
    hi zp hzp
  have hokp : SimOk zp.1.2 zp.2 := simOk_of_mem_support_runS _ hoki zp hzp
  refine pr_step _ _ _ _ _ fun zw hzw ↦ ?_
  have hw := sized_of_mem_support_runS _
    (lift_liftCoins_cost (draws zkAttempts (uniformTable (wDataVars + 2)))) hp zw hzw
  have hokw : SimOk zw.1.2 zw.2 := simOk_of_mem_support_runS _ hokp zw hzw
  have hlen : zw.1.1.length = 2 := length_of_mem_support_draws _ _ _ (mem_support_runS_liftCoins_val hzw)
  obtain ⟨m₁, m₂, hm⟩ : ∃ m₁ m₂, zw.1.1 = [m₁, m₂] := by
    match zw.1.1, hlen with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  refine pr_step _ _ _ _ _ fun zc hzc ↦ ?_
  have hcm := sized_of_mem_support_runS _
    (show Common.QueryCostAtMost (wCommitLazy zw.1.1) callCost (2 ^ 33) by
      rw [hm]; exact lazyCommit_two_cost wValidL _ m₁ m₂) hw zc hzc
  have hokc : SimOk zc.1.2 zc.2 := simOk_of_mem_support_runS _ hokw zc hzc
  refine pr_step _ _ _ _ _ fun za hza ↦ ?_
  have ha := sized_of_mem_support_runS _ (embedE_cost callCost askE_callCost _ _ (alphaE_cost _ _ _)) hcm za hza
  have hoka : SimOk za.1.2 za.2 := simOk_of_mem_support_runS _ hokc za hza
  have hre := alpha_rerun hza
  obtain ⟨hac, hst32⟩ := alphaRun_chain hza
  have hsz : Sized (sCalls Q) za.1.2 za.2 := ha.mono (by
    have := blocks_label_le hst (indexComOf zi.1.1)
    unfold sCalls commitCalls
    omega)
  rw [hac]
  refine pr_step _ _ _ _ _ fun zt hzt ↦ ?_
  obtain ⟨ht1, ht2⟩ := mem_support_runS_liftCoins hzt
  have hlent : zt.1.1.length = 2 := length_of_mem_support_draws _ _ _ (mem_support_runS_liftCoins_val hzt)
  obtain ⟨t₁, t₂, htm⟩ : ∃ t₁ t₂, zt.1.1 = [t₁, t₂] := by
    match zt.1.1, hlent with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  rw [htm]
  refine pr_tRest_le (by rw [ht1, ht2]; exact hsz) (by rw [ht1, ht2]; exact hoka) _ hst32 t₁ t₂ _
    (fun x : Run ↦ ¬ IsConst x.g ∧ x.m.alpha ∉ Membership.Completeness.alphaBadC ∧
      ¬ Membership.Completeness.SBad x.m.alpha x.m.s ∧ x.r = none)
    (fun C σ' c' hok' hsz' hle hr hh ↦ ?_)
  refine (prEvent_mono _ _ _ fun z hz ↦ hz.2).trans ?_
  simp only [Option.getD_some]
  exact pr_sRest_le hok' hsz' zg.1.1 hwf zi.1.1 _ _ za.1.1 hac hst32
    (fun σ'' c'' hle' ↦ hre σ'' c'' (by rw [ht1] at hle; exact hle.trans hle')) C hr hh

-- `sCalls Q + 2 ^ 33`: the calls before `s` and those of `T`'s lazy commitment (`lazyCommit_two_cost`), not a proof's.
-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 600 in
/-- **The verifier's bound in closed form**: for a first phase of fewer than `2^197` calls, within `halfError Q`. -/
theorem tBound_le {Q : Nat} (hQ : Q < 2 ^ 197) :
    commitBoundF tDataVars (tDataVars - 4 + Spec.Frame.logInvRate) (sCalls Q) +
        (((sCalls Q + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 +
          (1 / 2 ^ 512 + ((3 * (sCalls Q + 2 ^ 33 + 1) + 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 +
            (((sCalls Q + 2 ^ 33 + 3 : ℕ) : ℝ≥0∞) / 2 ^ 512 + 1 / 2 ^ 192))) ≤ ENNReal.ofReal (halfError Q) := by
  have hl : (labelCalls : ℝ) ≤ 2 ^ 80 := by
    have : labelCalls ≤ 2 ^ 80 := by
      unfold labelCalls LeanPcs.Zk.Calls.blocks
      norm_num
    exact_mod_cast this
  have hN : ((sCalls Q : ℕ) : ℝ) ≤ Q + 2 ^ 81 := by
    unfold sCalls commitCalls
    push_cast
    linarith
  refine (add_le_add (commitBoundF_s_le hQ) le_rfl).trans ?_
  rw [one_div_two_pow 512, one_div_two_pow 192, natCast_div_two_pow, natCast_div_two_pow, natCast_div_two_pow,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  unfold halfError
  push_cast at hN ⊢
  linarith

/-- **The verifier accepts the honest stream, off the degenerate challenges, but rarely not.** After a first phase in
scope of at most `Q` calls, the decision is not constant, `α ∉ alphaBadC`, `s` not degenerate at `α`, and the
verifier returns no claims with probability at most `halfError Q`: it recomputes the prover's `α` and `s`, and then
returns no claims only at `t = 1 + s` (`Completeness.claimsAt_none`), `t` a fresh answer after `s`'s. -/
def VerifierAccepts : Prop :=
  ∀ (start : OracleComp ESpec GoodStart) (Q : Nat), StartBudget start (fun s ↦ s.1.2.2) Q →
    Pr{let x ← runRom (simulateQ (lazyImpl plainBase) (preAWith wCommitLazy start))}[
      ¬ IsConst x.g ∧ x.m.alpha ∉ Membership.Completeness.alphaBadC ∧
        ¬ Membership.Completeness.SBad x.m.alpha x.m.s ∧ x.r = none] ≤ ENNReal.ofReal (halfError Q)

/-- **`VerifierAccepts`, proved.** -/
theorem verifierAccepts : VerifierAccepts := by
  intro start Q hQ
  rw [pr_runRom]
  by_cases hbig : 2 ^ 197 ≤ Q
  · exact (prEvent_le_one _).trans (ENNReal.one_le_ofReal.mpr (one_le_halfError hbig))
  · exact (pr_preA_t_le start Q hQ).trans (tBound_le (not_le.mp hbig))

end W2

end Membership.Zk.Compose

end
