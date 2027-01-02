module

public import VerifierCircuit.Proof.FinishPoolTopology
public import VerifierCircuit.Proof.FinishWhirUTopologyLevel
public import VerifierCircuit.Proof.LeafClaimsUnits

/-! # Topology of the Merkle openings of the pool

Two runs of an opening with row one-hots that agree up to their values record one topology. The leaves of one run have
one length, which the value of the row one-hot fixes. The first leaf of a successful run goes into the fold, so two
successful runs with a fold of one width (`OneWidth`) read leaves of one length.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Merkle

/-- All paths of a list have leaves of one length. -/
def SameLeaves (ps : List LeanVM.Protocol.Compile.Opening) : Prop := ∃ n, ∀ p ∈ ps, p.leaf.length = n

private theorem bind_run {α β : Type} {f : Build α} {g : α → Build β} {s t : Builder} {b : β}
    (h : (f >>= g).run s = some (b, t)) : ∃ a u, f.run s = some (a, u) ∧ (g a).run u = some (b, t) := by
  rw [StateT.run_bind] at h
  obtain ⟨⟨a, u⟩, first, rest⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨a, u, first, rest⟩

/-- Both branches of `readPaths` keep the builder and the transcript and give leaves of one length. -/
theorem paths_same {sorted : List Nat} {height row : Nat} {x y : Transcript} {s t : Builder}
    {ps : List LeanVM.Protocol.Compile.Opening}
    (run : ((readPaths sorted height row).run x).run s = some ((ps, y), t)) :
    t = s ∧ SameTranscript x y ∧ SameLeaves ps := by
  simp only [readPaths, StateT.run_bind, StateT.run_get, pure_bind] at run
  split at run
  · cases run; exact ⟨rfl, ⟨rfl, rfl⟩, row, by simp⟩
  · obtain ⟨-, leaves⟩ := read_shape sorted height row _ _ _ _ _ run
    exact ⟨readPaths_builder run, readPaths_transcript run, _, leaves⟩

/-- `entries` of two trees with other hints and any row values reads leaves of one length in each run. -/
theorem entries_leaves {p q : Pool} (same : SamePool p q) (t t' : Tree) (qs : List Val) (r r' : Nat) :
    WalkPair (entries p t qs r) (entries q t' qs r') fun a b =>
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
  have leaves {ps : List LeanVM.Protocol.Compile.Opening} {m : Nat} (hp : ∀ x ∈ ps, x.leaf.length = m)
      (os : List (Nat × Nat)) (rs : List Bool) : ∀ e ∈ ((os.zip (rs.zip ps)).map
        (fun x => (⟨x.1.2, x.2.1, x.2.2⟩ : Entry))).map (·.path), e.leaf.length = m := by
    intro e he
    obtain ⟨⟨⟨_, _⟩, _, path⟩, mem, rfl⟩ := List.mem_map.mp (List.map_map ▸ he)
    exact hp _ (List.of_mem_zip (List.of_mem_zip mem).2).2
  exact .pure ⟨⟨m, leaves hp _ _⟩, ⟨m', leaves hp' _ _⟩, sameRead⟩

/-- `open` records one topology for two trees and two row one-hots that agree up to their values, for a fold of one
width. -/
theorem open_topology {p q : Pool} (same : SamePool p q) {a b : Tree}
    (tree : { a with height := Erase.oneHot a.height } = { b with height := Erase.oneHot b.height })
    (positions : List Val) {r r' : OneHot} (rowWords : Erase.oneHot r = Erase.oneHot r')
    {fold : List Word → Build Val} (fixed : ∀ ws, FixedBuild (fold ws)) (_width : OneWidth fold) :
    WalkPair («open» p a positions r fold) («open» q b positions r' fold)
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
  apply (entries_leaves same a b positions r.value r'.value).bind
  rintro ⟨es, p⟩ ⟨fs, q⟩ ⟨⟨m, hl⟩, ⟨m', hl'⟩, same⟩
  apply WalkPair.liftRuns
  intro s t u v x y top left right
  have length {p : Pool} {t : Tree} {es : List Entry} {r : OneHot} {a b : Builder} {z}
      (run : (opening p t positions es r fold).run a = some (z,b)) : es.length = positions.length := by
    unfold opening at run
    obtain ⟨_, _, guard, _⟩ := bind_run run
    exact (guard_run guard).1.2
  exact (opening_topology same sameTree positions ((length left).trans (length right).symm) sameRow fixed).sameRuns
    top left right

/-- The Merkle openings of the pool record one topology for pools that agree up to the hints. -/
theorem poolOpenings_topology : OpeningsTopology Universal.Merkle.openings SamePool where
  default := ⟨rfl, rfl, rfl, .nil⟩
  «open» := open_topology
  keeps := open_keepsUnits
  close same sizes := Pool.close_topology same sizes

end VerifierCircuit.Proof
