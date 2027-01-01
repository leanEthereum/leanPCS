module

public import VerifierCircuit.Proof.FinishPoolTopology
public import VerifierCircuit.Proof.FinishWhirUTopologyLevel
public import VerifierCircuit.Proof.LeafClaimsUnits
import all VerifierCircuit.Proof.FinishPoolTopology

/-! # Topology of the Merkle openings of the pool

Two runs of an opening with row one-hots that agree up to their values record one topology. The leaves of one run have
one length, which the value of the row one-hot fixes. The first leaf of a successful run goes into the fold, so two
successful runs with a fold of one width (`OneWidth`) read leaves of one length.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open Spec.VerifierCircuit.Universal.Merkle

/-- All paths of a list have leaves of one length. -/
def SameLeaves (ps : List Spec.Verifier.Compile.Opening) : Prop := ∃ n, ∀ p ∈ ps, p.leaf.length = n

private theorem bind_run {α β : Type} {f : Build α} {g : α → Build β} {s t : Builder} {b : β}
    (h : (f >>= g).run s = some (b, t)) : ∃ a u, f.run s = some (a, u) ∧ (g a).run u = some (b, t) := by
  rw [StateT.run_bind] at h
  obtain ⟨⟨a, u⟩, first, rest⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨a, u, first, rest⟩

theorem guard_holds {p : Prop} [Decidable p] {s t : Builder} {x : Unit}
    (run : (guard p : Build Unit).run s = some (x, t)) : p := by
  by_cases h : p
  · exact h
  · simp [h, StateT.run_failure, Option.failure_eq_none] at run

/-- Both branches of `readPaths` keep the builder and the transcript and give leaves of one length. -/
theorem paths_same {sorted : List Nat} {height row leaf : Nat} {x y : Transcript} {s t : Builder}
    {ps : List Spec.Verifier.Compile.Opening}
    (run : ((readPaths sorted height row leaf).run x).run s = some ((ps, y), t)) :
    t = s ∧ SameTranscript x y ∧ SameLeaves ps := by
  simp only [readPaths, StateT.run_bind, StateT.run_get, pure_bind] at run
  split at run
  · cases run; exact ⟨rfl, ⟨rfl, rfl⟩, leaf, by simp⟩
  · obtain ⟨-, leaves⟩ := read_shape sorted height row leaf _ _ _ _ _ run
    exact ⟨readPaths_builder run, readPaths_transcript run, _, leaves⟩

/-- `entries` of two trees with other hints and any row values reads leaves of one length in each run. -/
theorem entries_leaves {p q : Pool} (same : SamePool p q) (t t' : Tree) (qs : List Val) (r r' n : Nat) :
    WalkPair (entries p t qs r n) (entries q t' qs r' n) fun a b =>
      SameLeaves (a.1.map (·.path)) ∧ SameLeaves (b.1.map (·.path)) ∧ SamePool a.2 b.2 := by
  unfold entries
  apply (values_pair qs).bind; intro _ _ _
  dsimp only
  refine WalkPair.bind (R := fun ps ps' => SameLeaves ps ∧ SameLeaves ps') ⟨?_⟩ ?_
  · intro x y st s _ _ _ ⟨ps, x'⟩ ⟨ps', y'⟩ top left right
    obtain ⟨rfl, hx, hp⟩ := paths_same left
    obtain ⟨rfl, hy, hp'⟩ := paths_same right
    exact ⟨top, ⟨hp, hp'⟩, hx.1.symm.trans (st.1.trans hy.1), hx.2.symm.trans (st.2.trans hy.2)⟩
  rintro ps ps' ⟨⟨m, hp⟩, ⟨m', hp'⟩⟩
  apply (WalkPair.liftRuns (option_runs (R := SamePool) fun a b ha hb => by
    rw [read_keeps ha, read_keeps hb]; exact ⟨same.gives, same.takes, same.units, same.openings⟩)).bind
  intro a b sameRead
  have leaves {ps : List Spec.Verifier.Compile.Opening} {m : Nat} (hp : ∀ x ∈ ps, x.leaf.length = m)
      (os : List (Nat × Nat)) (rs : List Bool) : ∀ e ∈ ((os.zip (rs.zip ps)).map
        (fun x => (⟨x.1.2, x.2.1, x.2.2⟩ : Entry))).map (·.path), e.leaf.length = m := by
    intro e he
    obtain ⟨⟨⟨_, _⟩, _, path⟩, mem, rfl⟩ := List.mem_map.mp (List.map_map ▸ he)
    exact hp _ (List.of_mem_zip (List.of_mem_zip mem).2).2
  exact .pure ⟨⟨m, leaves hp _ _⟩, ⟨m', leaves hp' _ _⟩, sameRead⟩

/-- A successful `leaf` gives one word for each word of the path's leaf. -/
private theorem leaf_words {path : Spec.Verifier.Compile.Opening} {rowWords : OneHot} {leafWords : Nat}
    {s t : Builder} {row : List Word} (run : (leaf path rowWords leafWords).run s = some (row, t)) :
    row.length = path.leaf.length := by
  unfold leaf at run
  obtain ⟨_, _, -, run⟩ := bind_run run
  obtain ⟨_, _, -, run⟩ := bind_run run
  obtain ⟨ws, _, mapped, run⟩ := bind_run run
  obtain ⟨_, _, -, run⟩ := bind_run run
  cases run
  simpa using mapM_run_length _ _ mapped

/-- A successful `opening` has an entry for each query, at least one query, and folds the row of its first entry. -/
private theorem opening_folds {p : Pool} {t : Tree} {qs : List Val} {es : List Entry} {r : OneHot} {n : Nat}
    {fold : List Word → Build Val} {s u : Builder} {x : List Val × Pool}
    (run : (opening p t qs es r n fold).run s = some (x, u)) :
    es.length = qs.length ∧ ∃ e rest, es = e :: rest ∧
      ∃ ws s' v t', ws.length = e.path.leaf.length ∧ (fold ws).run s' = some (v, t') := by
  unfold opening at run
  obtain ⟨_, _, hg, run⟩ := bind_run run
  obtain ⟨ne, len⟩ := guard_holds hg
  have nonempty : es ≠ [] := by rintro rfl; exact ne (List.length_eq_zero_iff.mp (by simpa using len.symm))
  obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  refine ⟨len, e, rest, rfl, ?_⟩
  obtain ⟨_, _, -, run⟩ := bind_run run
  obtain ⟨_, _, -, run⟩ := bind_run run
  obtain ⟨_, _, -, run⟩ := bind_run run
  obtain ⟨_, _, -, run⟩ := bind_run run
  obtain ⟨_, _, loop, -⟩ := bind_run run
  rw [List.zip_cons_cons, List.foldlM_cons] at loop
  obtain ⟨_, _, step, -⟩ := bind_run loop
  obtain ⟨_, _, -, step⟩ := bind_run step
  obtain ⟨row, _, leafRun, step⟩ := bind_run step
  obtain ⟨_, _, -, step⟩ := bind_run step
  obtain ⟨v, _, folded, -⟩ := bind_run step
  exact ⟨row, _, v, _, leaf_words leafRun, folded⟩

/-- `open` records one topology for two trees and two row one-hots that agree up to their values, for a fold of one
width. -/
theorem open_topology {p q : Pool} (same : SamePool p q) {a b : Tree}
    (tree : { a with height := Erase.oneHot a.height } = { b with height := Erase.oneHot b.height })
    (positions : List Val) {r r' : OneHot} (rowWords : Erase.oneHot r = Erase.oneHot r') (leafWords : Nat)
    {fold : List Word → Build Val} (fixed : ∀ ws, FixedBuild (fold ws)) (width : OneWidth fold) :
    WalkPair («open» p a positions r leafWords fold) («open» q b positions r' leafWords fold)
      fun x y => x.1 = y.1 ∧ SamePool x.2 y.2 := by
  have sameRow : SameOneHot r r' := by
    obtain ⟨_, _, _⟩ := r; obtain ⟨_, _, _⟩ := r'
    simp only [Erase.oneHot, OneHot.mk.injEq] at rowWords
    exact ⟨rowWords.1, rowWords.2.2⟩
  have sameTree : SameTree a b := by
    obtain ⟨_, _, ⟨_, _, _⟩, _⟩ := a; obtain ⟨_, _, ⟨_, _, _⟩, _⟩ := b
    simp only [Erase.oneHot, Tree.mk.injEq, OneHot.mk.injEq] at tree
    exact ⟨tree.1, tree.2.1, ⟨tree.2.2.1.1, tree.2.2.1.2.2⟩, tree.2.2.2⟩
  unfold «open»
  apply (entries_leaves same a b positions r.value r'.value leafWords).bind
  rintro ⟨es, p⟩ ⟨fs, q⟩ ⟨⟨m, hl⟩, ⟨m', hl'⟩, same⟩
  apply WalkPair.liftRuns
  intro s t u v x y top left right
  obtain ⟨len, e, es, rfl, ws, _, _, _, hw, fw⟩ := opening_folds left
  obtain ⟨len', f, fs, rfl, ws', _, _, _, hw', fw'⟩ := opening_folds right
  have one : m = m' := by
    have := width fw fw'
    rwa [hw, hw', hl _ (by simp), hl' _ (by simp)] at this
  have pairs : List.Forall₂ (fun a b : Entry => a.path.leaf.length = b.path.leaf.length) (e :: es) (f :: fs) :=
    List.forall₂_iff_get.mpr ⟨len.trans len'.symm, fun i _ _ =>
      (hl _ (List.mem_map_of_mem (List.getElem_mem _))).trans
        (one ▸ (hl' _ (List.mem_map_of_mem (List.getElem_mem _))).symm)⟩
  exact (opening_topology same sameTree positions pairs sameRow leafWords fixed).sameRuns top left right

/-- The Merkle openings of the pool record one topology for pools that agree up to the hints. -/
theorem poolOpenings_topology : OpeningsTopology Universal.Merkle.openings SamePool where
  default := ⟨rfl, rfl, rfl, .nil⟩
  «open» := open_topology
  keeps := open_keepsUnits
  close same sizes := Pool.close_topology same sizes

end VerifierCircuit.Proof
