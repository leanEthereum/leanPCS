-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: the prefix congruence of the honest opening). `runFromTH` is leanerVM
-- `mumbai`'s (6175f1a0, MIT OR Apache-2.0) `runFromWithHash` (`LeanVM/Protocol/WithHash.lean`) with its path; its
-- simulation lemma follows `E2ECompleteness.Pcs.simulateQ_runFromWithHash`, from mumbai's `simulateQ_absorb`,
-- `simulateQ_squeeze`, `simulateQ_findNonceM`, `simulateQ_powStepM`, `simulateQ_buildTreeM`.

import WhirView.PrefixRun
import LeanVM.Protocol.Compile.Rom.Prover
import LeanVM.Protocol.WithHashBridge

/-!
# A run with its path, in any monad

`runFromTH H F` is mumbai's `runFromWithHash H F` returning the path too: its proof is `runFromWithHash`'s
(`fst_runFromTH`), its path over a function is `traceRun`'s (`snd_runFromTH_id`), over the feed `traceF`'s
(`snd_runFromTH_feed`), and it commutes with simulations (`simulateQ_runFromTH`). So the path of a run over a
function and over a feed answering its calls alike are one value of one oracle computation.
-/

namespace WhirView

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover OracleComp OracleSpec
open LeanVM.Protocol.Compile.Rom (implH implF)

set_option autoImplicit false

section Def

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest) (F : KeccakState → m KeccakState) (fuel : ℕ)

/-- **`runFromWithHash` with its path.** -/
def runFromTH {α β : Type} :
    Prog α → Option (Script β) → Sponge → List Tree → m (Option (List E × List Opening) × List TEv)
  | .ret _, _, _, _ => pure (some ([], []), [])
  | .fail, _, _, _ => pure (some ([], []), [])
  | .read k, S, sp, cs => do
    let sp' ← absorb F sp (Script.msgOf S) dsObserve
    let r ← runFromTH (k (Script.msgOf S)) (Script.afterSend S) sp' cs
    pure (r.1.map fun t ↦ (Script.msgOf S :: t.1, t.2), r.2)
  | .sample k, S, sp, cs => do
    let r ← squeeze F sp
    let q ← runFromTH (k r.1) (Script.afterSample r.1 S) r.2 cs
    pure (q.1, .chal r.1 :: q.2)
  | .grind bits k, S, sp, cs => do
    match ← findNonceM F bits sp fuel with
    | none => pure (none, [])
    | some n => do
      let r ← powStepM F sp n
      let t ← runFromTH k (Script.afterGrind S) r.2 cs
      pure (t.1.map fun t ↦ (n :: t.1, t.2), t.2)
  | .commit ht _ k, S, sp, cs => do
    let tree ← buildTreeWithHash H ht (Script.wordOf S)
    let sp0 ← absorb F sp (digestScalars tree.root).1 dsObserve
    let sp1 ← absorb F sp0 (digestScalars tree.root).2 dsObserve
    let r ← runFromTH k (Script.afterCommit S) sp1 (cs ++ [tree])
    pure (r.1.map fun t ↦ ((digestScalars tree.root).1 :: (digestScalars tree.root).2 :: t.1, t.2), r.2)
  | .query i ps k, S, sp, cs => match cs[i]? with
    | none => pure (some ([], []), [])
    | some tree => do
      let rows := ps.map fun q ↦ tree.word (q % 2 ^ tree.height)
      let r ← runFromTH (k rows) (Script.afterQuery rows S) sp cs
      pure (r.1.map fun t ↦ (t.1, ps.map tree.opening ++ t.2), .qry i ps :: r.2)

end Def

/-- **Its proof is `runFromWithHash`'s.** -/
theorem fst_runFromTH {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m Digest)
    (F : KeccakState → m KeccakState) (fuel : ℕ) {α β : Type} (P : Prog α) :
    ∀ (S : Option (Script β)) (sp : Sponge) (cs : List Tree),
      Prod.fst <$> runFromTH H F fuel P S sp cs = runFromWithHash H F fuel P S sp cs := by
  induction P with
  | ret a => intros; simp [runFromTH, runFromWithHash]
  | fail => intros; simp [runFromTH, runFromWithHash]
  | read k ih =>
    intro S sp cs
    simp only [runFromTH, runFromWithHash, map_bind, ← ih]
    simp
  | sample k ih =>
    intro S sp cs
    simp only [runFromTH, runFromWithHash, map_bind, ← ih]
    simp
  | grind bits k ih =>
    intro S sp cs
    simp only [runFromTH, runFromWithHash, map_bind]
    refine bind_congr fun r ↦ ?_
    rcases r with _ | n
    · simp
    · simp only [map_bind, ← ih]
      simp
  | commit ht w k ih =>
    intro S sp cs
    simp only [runFromTH, runFromWithHash, map_bind, ← ih]
    simp
  | query i ps k ih =>
    intro S sp cs
    simp only [runFromTH, runFromWithHash]
    cases cs[i]? with
    | none => simp
    | some t =>
      simp only [map_bind, ← ih]
      simp

/-- **Over a function, its path is `traceRun`'s.** -/
theorem snd_runFromTH_id (F : KeccakState → KeccakState) (fuel : ℕ) {α β : Type} (P : Prog α) :
    ∀ (S : Option (Script β)) (sp : Sponge) (cs : List Tree),
      (runFromTH (m := Id) (keccak256With (m := Id) F) F fuel P S sp cs).2 = traceRun F fuel P S sp cs := by
  induction P with
  | ret a => intros; rfl
  | fail => intros; rfl
  | read k ih => intro S sp cs; exact ih _ _ _ _
  | sample k ih => intro S sp cs; exact congrArg _ (ih _ _ _ _)
  | grind bits k ih =>
    intro S sp cs
    simp only [runFromTH, traceRun]
    cases findNonceM (m := Id) F bits sp fuel with
    | none => rfl
    | some n => exact ih _ _ _
  | commit ht w k ih =>
    intro S sp cs
    simp only [runFromTH, traceRun]
    rw [← buildTreeM_eq_withHash]
    exact ih _ _ _
  | query i ps k ih =>
    intro S sp cs
    simp only [runFromTH, traceRun]
    cases cs[i]? with
    | none => rfl
    | some t => exact congrArg _ (ih _ _ _ _)

/-- **Over the feed, its path is `traceF`'s.** -/
theorem snd_runFromTH_feed (fuel : ℕ) {α β : Type} (P : Prog α) :
    ∀ (S : Option (Script β)) (sp : Sponge) (cs : List Tree) (s : FS),
      ((runFromTH (keccak256With fpop) fpop fuel P S sp cs).run s).1.2 = traceF fuel P S sp cs s := by
  induction P with
  | ret a => intros; rfl
  | fail => intros; rfl
  | read k ih => intro S sp cs s; exact ih _ _ _ _ _
  | sample k ih => intro S sp cs s; exact congrArg _ (ih _ _ _ _ _)
  | grind bits k ih =>
    intro S sp cs s
    simp only [traceF, runFromTH]
    rw [run_bind']
    generalize (findNonceM fpop bits sp fuel).run s = r
    rcases r with ⟨_ | n, s'⟩
    · rfl
    · exact ih _ _ _ _
  | commit ht w k ih =>
    intro S sp cs s
    simp only [traceF, commitF]
    rw [buildTreeM_eq_withHash]
    exact ih _ _ _ _
  | query i ps k ih =>
    intro S sp cs s
    simp only [runFromTH, traceF]
    cases cs[i]? with
    | none => rfl
    | some t => exact congrArg _ (ih _ _ _ _ _)

/-- **It commutes with simulations** of Keccak-256 and Keccak-f[1600]. -/
theorem simulateQ_runFromTH {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl KeccakCalls r)
    (fuel : ℕ) {α β : Type} (P : Prog α) :
    ∀ (S : Option (Script β)) (sp : Sponge) (cs : List Tree),
      simulateQ impl (runFromTH callKeccak256 callKeccakF1600 fuel P S sp cs) =
        runFromTH (implH impl) (implF impl) fuel P S sp cs := by
  induction P with
  | ret a => intros; simp [runFromTH]
  | fail => intros; simp [runFromTH]
  | read k ih =>
    intro S sp cs
    simp only [runFromTH, simulateQ_bind, LeanVM.Protocol.Compile.Rom.simulateQ_absorb, simulateQ_pure, ih]
  | sample k ih =>
    intro S sp cs
    simp only [runFromTH, simulateQ_bind, LeanVM.Protocol.Compile.Rom.simulateQ_squeeze, simulateQ_pure, ih]
  | grind bits k ih =>
    intro S sp cs
    simp only [runFromTH, simulateQ_bind, LeanVM.Protocol.Compile.simulateQ_findNonceM]
    congr 1
    funext r
    cases r with
    | none => simp
    | some n => simp only [simulateQ_bind, LeanVM.Protocol.Compile.simulateQ_powStepM, simulateQ_pure, ih]
  | commit ht w k ih =>
    intro S sp cs
    simp only [runFromTH, simulateQ_bind, LeanVM.Protocol.Compile.simulateQ_buildTreeM,
      LeanVM.Protocol.Compile.Rom.simulateQ_absorb, simulateQ_pure, ih]
  | query i ps k ih =>
    intro S sp cs
    simp only [runFromTH]
    split
    · simp
    · simp only [simulateQ_bind, simulateQ_pure, ih]

end WhirView
