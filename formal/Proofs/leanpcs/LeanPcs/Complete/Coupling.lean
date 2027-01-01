module

public import LeanPcs.OpenPruned
public import LeanVM.Protocol.Whir.Complete.Script
public import LeanVM.Protocol.EndToEnd.Sound.Moves
public import LeanPcs.Protocol.Compile.Rom.Prover
public import Spec.LeanPcs.Prover
public import LeanPcs.Protocol.Compile.SpecRules.Grind
public import LeanPcs.Protocol.Compile.Prover
public import LeanPcs.Protocol.Compile.Prog
public import LeanVM.Protocol.Compile.Spec

/-!
# An honest script beside the verifier's program, compiled

`run_runFrom`: for every permutation `π`, if the prover's script `S` follows the verifier's
program `P` (`Follows`) from the commitments `cs`, and every proof of work of `P` is
followed at once by a challenge (`Moves`), then every proof the prover's run
(`Prover.runFrom`) produces is accepted by the verifier's run (`Spec.LeanPcs.run`) from the same sponge
and the roots of the same trees, with every byte read. The hashes of the tree are never opened:
the statement holds for the tree of any leaf and node hash.
-/

@[expose] public section

namespace LeanPcs.Complete

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanPcs.Protocol LeanPcs.Protocol.Compile LeanVM.Protocol
  LeanVM.Protocol.Compile
open LeanVM.Semantics (KeccakState)
open LeanVM.Prover
open LeanVM.Protocol.Whir.Complete (Follows Commits answerOf)
open LeanVM.Protocol.EndToEnd.Sound (Moves)
open LeanVM.Prover (Script grindTries)
open LeanVM.Prover (findNonceBelow)

variable (π : KeccakState → Id KeccakState)

/-- The tree of a word over `π`. -/
abbrev treeOf (height : ℕ) (word : Word) : Prover.Tree :=
  Prover.buildTreeM (M := Id) π height word

/-- The prover's trees of the commitments. -/
def treesOf (cs : Whir.Complete.Commits) : List Prover.Tree :=
  cs.map fun c ↦ treeOf π c.1 c.2.2

/-- The verifier's roots of the commitments. -/
def rootsOf (cs : Whir.Complete.Commits) : List (Digest320 × ℕ × ℕ) :=
  cs.map fun c ↦ ((treeOf π c.1 c.2.2).root, c.1, c.2.1)

/-- Every committed word has its commitment's leaf width. -/
def WordsOK (cs : Whir.Complete.Commits) : Prop := ∀ c ∈ cs, WellShaped c.2.1 c.2.2

/-- A well-shaped commitment appended to well-shaped commitments. -/
theorem WordsOK.snoc {cs : Whir.Complete.Commits} (h : WordsOK cs) {ht w : ℕ} {W : Word}
    (hW : WellShaped w W) : WordsOK (cs ++ [(ht, w, W)]) := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact h c hc
  · obtain rfl := List.mem_singleton.1 hc
    exact hW

/-- The trees of an appended commitment are the trees so far and the new tree. -/
theorem treesOf_snoc (cs : Whir.Complete.Commits) (ht w : ℕ) (W : Word) :
    treesOf π (cs ++ [(ht, w, W)]) = treesOf π cs ++ [treeOf π ht W] := by
  rw [treesOf, List.map_append]
  rfl

/-- The roots of an appended commitment are the roots so far and the new root. -/
theorem rootsOf_snoc (cs : Whir.Complete.Commits) (ht w : ℕ) (W : Word) :
    rootsOf π (cs ++ [(ht, w, W)]) = rootsOf π cs ++ [((treeOf π ht W).root, ht, w)] := by
  rw [rootsOf, List.map_append]
  rfl

/-- The word, the tree and the root of a commitment in place. -/
theorem WordsOK.getElem? {cs : Whir.Complete.Commits} (h : WordsOK cs) {i : ℕ} {C : ℕ × ℕ × Word}
    (hC : cs[i]? = some C) :
    WellShaped C.2.1 C.2.2 ∧ (treesOf π cs)[i]? = some (treeOf π C.1 C.2.2) ∧
      (rootsOf π cs)[i]? = some ((treeOf π C.1 C.2.2).root, C.1, C.2.1) :=
  ⟨h C (List.mem_of_getElem? hC), by simp only [treesOf, List.getElem?_map, hC, Option.map_some],
    by simp only [rootsOf, List.getElem?_map, hC, Option.map_some]⟩

/-! ## The sponge and the root -/

/-- An absorption keeps the waiting challenge. -/
theorem absorb_ground (sp : Sponge) (x : E) (t : ℕ) :
    (absorb (m := Id) π sp x t).ground = sp.ground := by
  unfold absorb duplex
  split <;> rfl

/-- A squeeze leaves no challenge waiting. -/
theorem squeeze_ground (sp : Sponge) : (squeeze (m := Id) π sp).2.ground = none := by
  unfold squeeze
  split
  · rfl
  · unfold duplex
    simp only [bind, pure]
    assumption

/-- **A root sent as its two scalars is read back.** -/
theorem takeRoot_rootScalars (root : Digest320) (rest : Bytes) :
    takeRoot ((Spec.LeanPcs.rootScalars root).1.toBytes ++ (Spec.LeanPcs.rootScalars root).2.toBytes ++ rest) =
      some (root, (Spec.LeanPcs.rootScalars root).1, (Spec.LeanPcs.rootScalars root).2, rest) := by
  have hroot : (#v[root[0], root[1], root[2], root[3], root[4]] : Digest320) = root := by
    refine Vector.ext fun i hi ↦ ?_
    interval_cases i <;> rfl
  simp only [takeRoot, List.append_assoc, takeScalar_toBytes_append, bind, Option.bind_some]
  simp [Spec.LeanPcs.rootScalars, hroot]

/-! ## The simulation -/

/-- `run_runFrom`'s statement at the program `P`. -/
abbrev RunsCompiled {α β : Type} (R : Whir.Complete.Commits → α → β → Prop) (g : ℕ → Prop) (c : Prop)
    (Q : β → Prop) (P : VerifierProgram β) : Prop :=
  ∀ (S : Script α) (cs : Whir.Complete.Commits) (sp : Sponge) (bs : Bytes) (read : Read),
    Whir.Complete.Follows R S P cs → EndToEnd.Sound.Moves g c Q (fun _ ↦ False) P → WordsOK cs →
    (sp.ground = none ∨ P.StartsSample fun _ ↦ False) →
    Prover.runFrom (M := Id) π P (some S) sp (treesOf π cs) = some bs →
    ∃ res s', Spec.LeanPcs.run (M := Id) π P ⟨sp, bs, rootsOf π cs, read⟩ = some (res, s') ∧
      s'.proof = [] ∧ ∃ a cs', R cs' a res

/-- A proof of work found by the prover's search is accepted by the verifier's check. -/
theorem runsCompiled_grind {α β : Type} {R : Whir.Complete.Commits → α → β → Prop} {g : ℕ → Prop} {c : Prop}
    {Q : β → Prop} {bits : ℕ} {k : VerifierProgram β} (ih : RunsCompiled π R g c Q k) :
    RunsCompiled π R g c Q (.grind bits k) := by
  intro S cs sp bs read hf hm hrows hg hp
  cases S <;> simp only [Whir.Complete.Follows] at hf
  next S =>
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    simp only [Prover.runFrom, Script.afterGrind] at hp
    have hsearch : LeanVM.Prover.findNonceM (m := Id) π bits sp =
        findNonceBelow (m := Id) π bits sp grindTries := rfl
    rw [hsearch, Protocol.Compile.findNonceBelow_id] at hp
    rcases hn : LeanPcs.Protocol.Compile.findNonce π bits sp grindTries with _ | n
    · rw [hn] at hp
      cases hp
    rw [hn] at hp
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨res, s', hrun, hs, hR⟩ := ih S cs _ t { read with scalars := read.scalars ++ [n] } hf
      hm.2.2 hrows (.inr hm.2.1) ht
    refine ⟨res, s', ?_, hs, hR⟩
    have hpow := LeanPcs.Protocol.Compile.powOk_of_findNonce π hn
    simp only [Spec.LeanPcs.run, takeScalar_toBytes_append, hg0]
    change (if powOk bits (absorbNonce (m := Id) π sp n).1 = true then _ else _) = _
    simp only [powStep, Id.run] at hpow
    simp only [hpow, ↓reduceIte]
    exact hrun

/-- A committed tree's root, absorbed by the prover, is read by the verifier. -/
theorem runsCompiled_commit {α β : Type} {R : Whir.Complete.Commits → α → β → Prop} {g : ℕ → Prop} {c : Prop}
    {Q : β → Prop} {ht w : ℕ} {k : VerifierProgram β} (ih : RunsCompiled π R g c Q k) :
    RunsCompiled π R g c Q (.commit ht w k) := by
  intro S cs sp bs read hf hm hrows hg hp
  cases S <;> simp only [Whir.Complete.Follows] at hf
  next W S =>
    obtain ⟨hW, hf⟩ := hf
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    simp only [Prover.runFrom, Script.wordOf, Script.afterCommit] at hp
    obtain ⟨t, htt, rfl⟩ := Option.map_eq_some_iff.mp hp
    set tree := treeOf π ht W with htree
    have htt' : Prover.runFrom (M := Id) π k (some S)
        (absorb (m := Id) π (absorb (m := Id) π sp (Spec.LeanPcs.rootScalars tree.root).1 dsObserve)
          (Spec.LeanPcs.rootScalars tree.root).2 dsObserve)
        (treesOf π (cs ++ [(ht, w, W)])) = some t := by
      rw [treesOf_snoc π]
      exact htt
    obtain ⟨res, s', hrun, hs, hR⟩ := ih S _ _ t
      { read with scalars := read.scalars ++
          [(Spec.LeanPcs.rootScalars tree.root).1, (Spec.LeanPcs.rootScalars tree.root).2] } hf
      hm.2 (hrows.snoc hW)
      (.inl (by rw [absorb_ground, absorb_ground]; exact hg0)) htt'
    refine ⟨res, s', ?_, hs, hR⟩
    rw [rootsOf_snoc π] at hrun
    simp only [Spec.LeanPcs.run, takeRoot_rootScalars, hg0]
    exact hrun

/-- The rows the prover opens, with their paths, are read by the verifier. -/
theorem runsCompiled_query {α β : Type} {R : Whir.Complete.Commits → α → β → Prop} {g : ℕ → Prop} {c : Prop}
    {Q : β → Prop} {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram β}
    (ih : ∀ rows, RunsCompiled π R g c Q (k rows)) :
    RunsCompiled π R g c Q (.query i ps k) := by
  intro S cs sp bs read hf hm hrows hg hp
  cases S <;> simp only [Whir.Complete.Follows] at hf
  next S =>
    obtain ⟨rows, hans, hlt, hf⟩ := hf
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    rw [Whir.Complete.answerOf] at hans
    obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hans
    obtain ⟨hW, htree, hroot⟩ := hrows.getElem? π hC
    simp only [Prover.runFrom, htree, Script.afterQuery, buildTreeM_height, buildTreeM_word] at hp
    obtain ⟨t, htt, rfl⟩ := Option.map_eq_some_iff.mp hp
    have hopen := openWith_openingBytes π hW ps (hlt C hC) t
    obtain ⟨⟨openings, rest⟩, ho, hor⟩ := Option.map_eq_some_iff.mp hopen
    obtain ⟨hleaves, rfl⟩ := Prod.mk.inj hor
    obtain ⟨res, s', hrun, hs, hR⟩ := ih _ (S _) cs sp rest
      { read with openings := read.openings ++ [openings] } hf (hm _) hrows (.inl hg0) htt
    refine ⟨res, s', ?_, hs, hR⟩
    simp only [Spec.LeanPcs.run, hroot]
    change (match Spec.LeanPcs.openWith (M := Id) π _ C.1 C.2.1 ps
        (rest ++ (treeOf π C.1 C.2.2).openingBytes ps) with
      | some (openings, rest) => Spec.LeanPcs.run (M := Id) π (k (openings.map (·.leaf : Opening → _)))
          ⟨sp, rest, rootsOf π cs, { read with openings := read.openings ++ [openings] }⟩
      | none => none) = _
    rw [ho]
    dsimp only
    rw [hleaves]
    exact hrun

/-- **The compiled run of a script that follows the program.** For every permutation `π`: if `S`
follows `P` from the commitments `cs`, every proof of work of `P` is followed at once by a
challenge, and no challenge waits in the sponge `sp` unless `P` samples first, then every proof
the prover's run produces from `sp` and the trees of `cs` is accepted by the verifier's run of `P`
from the same sponge and the roots of `cs`, every byte read, at a result related by `R` to one
of the script's. -/
theorem run_runFrom {α β : Type} {R : Whir.Complete.Commits → α → β → Prop} {g : ℕ → Prop}
    {c : Prop} {Q : β → Prop} (P : VerifierProgram β) :
    ∀ (S : Script α) (cs : Whir.Complete.Commits) (sp : Sponge) (bs : Bytes) (read : Read),
      Whir.Complete.Follows R S P cs → EndToEnd.Sound.Moves g c Q (fun _ ↦ False) P → WordsOK cs →
      (sp.ground = none ∨ P.StartsSample fun _ ↦ False) →
      Prover.runFrom (M := Id) π P (some S) sp (treesOf π cs) = some bs →
      ∃ res s', Spec.LeanPcs.run (M := Id) π P ⟨sp, bs, rootsOf π cs, read⟩ = some (res, s') ∧
        s'.proof = [] ∧ ∃ a cs', R cs' a res := by
  induction P with
  | ret b =>
    intro S cs sp bs read hf _ _ _ hp
    cases S <;> simp only [Whir.Complete.Follows] at hf
    simp only [Prover.runFrom] at hp
    cases hp
    exact ⟨b, _, rfl, rfl, _, _, hf⟩
  | fail =>
    intro S cs sp bs read hf
    cases S <;> simp only [Whir.Complete.Follows] at hf
  | read k ih =>
    intro S cs sp bs read hf hm hrows hg hp
    cases S <;> simp only [Whir.Complete.Follows] at hf
    next x S =>
      have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
      simp only [Prover.runFrom, Script.msgOf, Script.afterSend] at hp
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hp
      obtain ⟨res, s', hrun, hs, hR⟩ := ih x S cs _ t { read with scalars := read.scalars ++ [x] } hf
        (hm x) hrows
        (.inl (by rw [absorb_ground]; exact hg0)) ht
      refine ⟨res, s', ?_, hs, hR⟩
      simp only [Spec.LeanPcs.run, takeScalar_toBytes_append, hg0]
      exact hrun
  | sample k ih =>
    intro S cs sp bs read hf hm hrows _ hp
    cases S <;> simp only [Whir.Complete.Follows] at hf
    next S =>
      simp only [Prover.runFrom, Script.afterSample] at hp
      exact ih _ (S (squeeze (m := Id) π sp).1) cs _ bs read (hf _) (hm _) hrows
        (.inl (squeeze_ground π sp)) hp
  | grind bits k ih => exact runsCompiled_grind π ih
  | commit ht w k ih => exact runsCompiled_commit π ih
  | query i ps k ih => exact runsCompiled_query π ih

end LeanPcs.Complete

end
