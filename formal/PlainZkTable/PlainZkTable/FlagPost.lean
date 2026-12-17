-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: `hflag`, the honest prover with its path, over a function and over a feed).
-- The simulation lemmas are leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `simulateQ_levelsM`,
-- `simulateQ_absorb`) and this repository's (`E2ECompleteness.Pcs`: `simulateQ_oodPointWithH`,
-- `simulateQ_pcsSpongeWithH`).
import PlainZkTable.FlagFeed
import WhirView.PrefixTrace
import WhirView.PrefixView

/-!
# The honest prover with its path

`postA H F` is the honest prover after the leaf digests (`postH`) returning, besides its output, the out-of-domain
points it computes and the path of its opening (`postA_fst`: its output is `postH`'s). One oracle computation
`postA'` (Keccak-256 and Keccak-f[1600] expanded into calls of `π`) gives:

* over a function `F` (`valF`, the run answering each call by `F`): the opening's coins `idCoins` (`idCoins_eq`);
* over a feed answering its calls by `F` (`feed_bridge`): the same values.
-/

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common
open PcsQuotient E2ECompleteness.Pcs WhirView
open LeanVM.Prover (Tree levelsWithHash stackWordFast)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile.Rom (implH implF)

noncomputable section

/-! ## Runs over a function and over a feed -/

section Bridge

variable (F : KeccakState → KeccakState) {α : Type}

/-- `π` answered by `F`, the calls logged. -/
def logImpl : QueryImpl (KeccakState →ₒ KeccakState) (StateM (List KeccakState)) :=
  fun x ↦ modifyGet fun l ↦ (F x, l ++ [x])

/-- The calls of the run over `F`. -/
def callsF (c : OracleComp (KeccakState →ₒ KeccakState) α) : List KeccakState :=
  ((simulateQ (logImpl F) c).run []).2

/-- The value of the run over `F`. -/
def valF (c : OracleComp (KeccakState →ₒ KeccakState) α) : α := ((simulateQ (logImpl F) c).run []).1

theorem run_logImpl (c : OracleComp (KeccakState →ₒ KeccakState) α) :
    ∀ l, (simulateQ (logImpl F) c).run l = (valF F c, l ++ callsF F c) := by
  induction c using OracleComp.inductionOn with
  | pure a =>
    intro l
    show (a, l) = (a, l ++ [])
    simp
  | query_bind x κ ih =>
    intro l
    have e : ∀ l', (simulateQ (logImpl F) ((liftM ((KeccakState →ₒ KeccakState).query x) :
        OracleComp (KeccakState →ₒ KeccakState) KeccakState) >>= κ)).run l' =
        (simulateQ (logImpl F) (κ (F x))).run (l' ++ [x]) := fun l' ↦ by
      rw [simulateQ_bind, simulateQ_spec_query]
      rfl
    unfold valF callsF
    rw [e, e, ih, ih]
    simp

/-- **A feed answering the calls by `F`**: the run on it is the run over `F`. -/
theorem feed_bridge (c : OracleComp (KeccakState →ₒ KeccakState) α) :
    ∀ (L R : List KeccakState),
      (simulateQ fimpl c).run ((callsF F c).map F ++ R, L) = (valF F c, (R, L ++ callsF F c)) := by
  induction c using OracleComp.inductionOn with
  | pure a =>
    intro L R
    show (a, (List.map F [] ++ R, L)) = (a, (R, L ++ []))
    simp
  | query_bind x κ ih =>
    intro L R
    have e : (simulateQ (logImpl F) ((liftM ((KeccakState →ₒ KeccakState).query x) :
        OracleComp (KeccakState →ₒ KeccakState) KeccakState) >>= κ)).run [] =
        (simulateQ (logImpl F) (κ (F x))).run [x] := by
      rw [simulateQ_bind, simulateQ_spec_query]
      rfl
    have hv : valF F (liftM ((KeccakState →ₒ KeccakState).query x) >>= κ) = valF F (κ (F x)) := by
      show ((simulateQ (logImpl F) _).run []).1 = _
      rw [e, run_logImpl]
    have hc : callsF F (liftM ((KeccakState →ₒ KeccakState).query x) >>= κ) = x :: callsF F (κ (F x)) := by
      unfold callsF; rw [e, run_logImpl]; rfl
    rw [run_query_bind_fimpl, hv, hc]
    simp only [List.map_cons, List.cons_append, List.headD_cons, List.tail_cons]
    rw [ih]
    simp

/-- `π` answered by `F`, in `Id`. -/
def idImpl : QueryImpl (KeccakState →ₒ KeccakState) Id := fun x ↦ F x

theorem valF_eq (c : OracleComp (KeccakState →ₒ KeccakState) α) : valF F c = simulateQ (idImpl F) c := by
  induction c using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind x κ ih =>
    unfold valF
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
    show ((simulateQ (logImpl F) (κ (F x))).run [x]).1 = simulateQ (idImpl F) (κ (F x))
    rw [run_logImpl, ← ih]

theorem callsF_map {β : Type} (f : α → β) (c : OracleComp (KeccakState →ₒ KeccakState) α) :
    callsF F (f <$> c) = callsF F c := by
  unfold callsF
  rw [simulateQ_map, StateT.run_map]
  rfl

theorem valF_map {β : Type} (f : α → β) (c : OracleComp (KeccakState →ₒ KeccakState) α) :
    valF F (f <$> c) = f (valF F c) := by
  unfold valF
  rw [simulateQ_map, StateT.run_map]
  rfl

/-- Keccak-256 and Keccak-f[1600] over `F`, in `Id`. -/
def idImplK : QueryImpl KeccakCalls Id := fun q ↦ simulateQ (idImpl F) (implP q)

theorem simulateQ_idImpl_implP {β : Type} (X : OracleComp KeccakCalls β) :
    simulateQ (idImpl F) (simulateQ implP X) = simulateQ (idImplK F) X := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q κ ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]
    rfl

theorem implH_idImplK : implH (idImplK F) = KeccakHash.keccak256With (m := Id) F := by
  funext x
  show simulateQ (idImpl F) (KeccakHash.keccak256With _ x) = _
  rw [Common.simulateQ_keccak256With]
  rfl

theorem implF_idImplK : implF (idImplK F) = F := rfl

end Bridge

/-! ## The honest prover with its path -/

/-- **The honest prover after the leaf digests, with its out-of-domain points and its opening's path.** -/
def postA {m : Type → Type} [Monad m] (H : Bytes → m Digest) (F : KeccakState → m KeccakState) (L : Layout)
    (p : Fin L.dv → E) (t : Table L.n) (arr : Array Digest) : m (OpenOut × List E × List E × List TEv) := do
  let levels ← levelsWithHash H (L.n - laneFold + logInvRate) arr
  let tree : Tree := ⟨L.n - laneFold + logInvRate, stackWordFast L.n logInvRate t.toArray, levels.toArray⟩
  let z ← oodPointWithH H L.n tree.root
  let com : Commitment := ⟨tree.root, tableEval t.toArray z⟩
  let claim : Claim := ⟨List.ofFn (L.point p), tableEval t.toArray (List.ofFn (L.point p))⟩
  let sp ← pcsSpongeWithH H F com claim
  let sp ← Compile.absorb F sp (digestScalars tree.root).1 dsObserve
  let sp ← Compile.absorb F sp (digestScalars tree.root).2 dsObserve
  let z' ← oodPointWithH H claim.point.length com.root
  let r ← runFromTH H F nonceFuel (verifyStackedOpening claim.point.length logInvRate
    (pcsStackClaims z' com claim)) (some (pcsOpeningScript claim.point.length t.toArray z' com claim)) sp [tree]
  pure ((com, r.1.map fun u ↦ ⟨(digestScalars tree.root).1 :: (digestScalars tree.root).2 :: u.1, u.2⟩),
    z, z', r.2)

variable (L : Layout)

theorem postA_fst (p : Fin L.dv → E) (t : Table L.n) (arr : Array Digest) :
    (fun r ↦ r.1) <$> postA callKeccak256 callKeccakF1600 L p t arr = postH L p t arr := by
  simp only [postA, postH, proveClaimWithH, map_bind, map_pure, bind_assoc, pure_bind]
  refine bind_congr fun levels ↦ bind_congr fun z ↦ bind_congr fun sp ↦ bind_congr fun sp ↦ bind_congr fun sp ↦
    bind_congr fun z' ↦ ?_
  rw [← fst_runFromTH, bind_map_left]

theorem simulateQ_postA {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl KeccakCalls r)
    (p : Fin L.dv → E) (t : Table L.n) (arr : Array Digest) :
    simulateQ impl (postA callKeccak256 callKeccakF1600 L p t arr) = postA (implH impl) (implF impl) L p t arr := by
  simp only [postA, simulateQ_bind, LeanVM.Protocol.Compile.simulateQ_levelsM, simulateQ_oodPointWithH,
    simulateQ_pcsSpongeWithH, LeanVM.Protocol.Compile.Rom.simulateQ_absorb, simulateQ_runFromTH, simulateQ_pure]

/-- The honest prover with its path, its calls of Keccak-256 and Keccak-f[1600] expanded into calls of `π`. -/
def postA' (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) :
    OracleComp (KeccakState →ₒ KeccakState) (OpenOut × List E × List E × List TEv) :=
  simulateQ implP (postA callKeccak256 callKeccakF1600 L p t (Array.ofFn dg))

theorem post_eq_map (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) :
    post L p t dg = (fun r ↦ r.1) <$> postA' L p t dg := by
  rw [postA', ← simulateQ_map, postA_fst]
  rfl

theorem postA'_feed (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) :
    simulateQ fimpl (postA' L p t dg) = postA (KeccakHash.keccak256With fpop) fpop L p t (Array.ofFn dg) := by
  rw [postA', simulateQ_fimpl_implP, simulateQ_postA, implH_fimplK, implF_fimplK]

theorem postA'_id (F : KeccakState → KeccakState) (p : Fin L.dv → E) (t : Table L.n)
    (dg : Fin (nLeaves L) → Digest) :
    valF F (postA' L p t dg) = postA (m := Id) (KeccakHash.keccak256With (m := Id) F) F L p t (Array.ofFn dg) := by
  rw [valF_eq, postA', simulateQ_idImpl_implP, simulateQ_postA, implH_idImplK, implF_idImplK]

/-- **The coins of the run over `F` are read off the prover with its path** run over `F`. -/
theorem idCoins_eq (nq : ℕ) (p : Fin L.dv → E) (F : KeccakState → KeccakState) (t : Table L.n)
    (dg : Fin (nLeaves L) → Digest) :
    idCoins L nq p F t dg = pathCoins L.n nq (valF F (postA' L p t dg)).2.1 (valF F (postA' L p t dg)).2.2.2 := by
  rw [postA'_id]
  have ht : hybTree F L.n t (Array.ofFn dg) = ⟨L.n - laneFold + logInvRate, stackWordFast L.n logInvRate t.toArray,
      (levelsWithHash (m := Id) (KeccakHash.keccak256With F) (L.n - laneFold + logInvRate) (Array.ofFn dg)).toArray⟩ := by
    unfold hybTree treeOfLeaves
    rw [LeanVM.Prover.levelsM_eq_withHash]
    rfl
  unfold idCoins openTrace
  rw [ht]
  dsimp only
  rw [← snd_runFromTH_id]
  rfl

end

end V5zCore.PlainZkTable
