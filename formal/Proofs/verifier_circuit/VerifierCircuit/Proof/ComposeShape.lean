module

public import VerifierCircuit.Proof.FinishHeight
public import Spec.VerifierCircuit.Walk
public import VerifierCircuit.Statement

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Parameters
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier

private theorem ceil_pow (n : Nat) : log2Ceil (2^n) = n := by
  have upper := (log2Ceil_le (2^n) n).mpr (Nat.le_refl _)
  have lower := (log2Ceil_le (2^n) (log2Ceil (2^n))).mp (Nat.le_refl _)
  exact Nat.le_antisymm upper ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp lower)

private def heights (ns fs : List Nat) := List.zipWith (fun n f => max (log2Ceil n) f) ns fs

private theorem canonical (ns fs : List Nat) (same : ns.length = fs.length)
    (rows : ∀ n ∈ ns, n ≤ 2^30) (floors : ∀ f ∈ fs, f ≤ 30) :
    let hs := heights ns fs
    hs.length = ns.length ∧ (∀ h ∈ hs, h ≤ 30) ∧ heights (hs.map (2^·)) fs = hs := by
  induction ns generalizing fs with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff,eq_comm (a := 0)] at same
    subst fs; simp [heights]
  | cons n ns ih =>
    cases fs with
    | nil => simp at same
    | cons f fs =>
      obtain ⟨len,bound,stable⟩ := ih fs (by simpa using same) (fun n hn => rows _ (.tail _ hn))
        (fun f hf => floors _ (.tail _ hf))
      let h := max (log2Ceil n) f
      have h30 : h ≤ 30 := max_le ((log2Ceil_le n 30).mpr (rows n (by simp))) (floors f (by simp))
      change (h :: heights ns fs).length = _ ∧ (∀ k ∈ h :: heights ns fs, k ≤ 30) ∧
        max (log2Ceil (2^h)) f :: heights ((heights ns fs).map (2^·)) fs = _
      rw [ceil_pow,stable,max_eq_left (le_max_right (log2Ceil n) f)]
      exact ⟨by simp [len],fun k hk => (List.mem_cons.mp hk).elim (fun he => he ▸ h30) (bound k),rfl⟩

/-- The stock verifier's admitted heights give a successful fixed layout at the upper row counts. -/
theorem admitted_layout {p : LeanVM.Semantics.LeanIsaProgram} {s : Shape} (admitted : ∃ rows layout, buildLayout
                                                                            (LeanVM.bytecodeWords p) s.logMemory rows =
                                                                                some layout ∧
        layout.tableLogHeights = s.tableLogHeights ∧ (Whir.ladder layout.stackLog s.logInvRate).isSome) :
    ∃ l, s.layout (LeanVM.bytecodeWords p) = some l ∧ l.tableLogHeights = s.tableLogHeights := by
  obtain ⟨rows,layout,stock,same,ladder⟩ := admitted
  let code := LeanVM.bytecodeWords p
  change buildLayout code s.logMemory rows = some layout at stock
  unfold buildLayout at stock
  split at stock <;> try contradiction
  rename_i ll log
  split at stock <;> try contradiction
  rename_i ok
  obtain ⟨hll,hmin,hmax,bound,hlen,nrows⟩ := ok
  have floors : ∀ f ∈ tableLogFloors, f ≤ 30 := by decide
  obtain ⟨len,upper,stable⟩ := canonical rows tableLogFloors (nrows.trans (by rfl))
    (fun n hn => of_decide_eq_true (List.all_eq_true.mp bound _ hn)) floors
  cases stock
  change heights rows tableLogFloors = s.tableLogHeights at same
  let hs := s.tableLogHeights
  have okrows : (hs.map (2^·)).all (· ≤ 2^30) = true := by
    apply List.all_eq_true.mpr
    intro n hn
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hn
    exact decide_eq_true (Nat.pow_le_pow_right (by decide) (upper h (same ▸ hh)))
  have size : (hs.map (2^·)).length = tables.length := by simp [hs,← same,len,nrows]
  have fixed : heights (hs.map (2^·)) tableLogFloors = hs := by simpa [hs,← same] using stable
  have rate : 1 ≤ s.logInvRate ∧ s.logInvRate ≤ 4 := by
    unfold Whir.ladder at ladder
    split at ladder
    · rename_i ha; exact ha.2.2
    · contradiction
  change Whir.ladder (placementsOf (columnKappas s.logMemory (ll-busBits) (heights rows tableLogFloors))).2.1
      s.logInvRate |>.isSome at ladder
  rw [same] at ladder
  dsimp only [hs] at okrows size fixed
  unfold heights at fixed
  change log2Strict code.length = some ll at log
  change ∃ l, s.layout code = some l ∧ _
  cases levels : Whir.ladder (placementsOf (columnKappas s.logMemory (ll-busBits)
      s.tableLogHeights)).2.1 s.logInvRate with
  | none => simp [levels] at ladder
  | some ls =>
    have powers : ∀ x ∈ s.tableLogHeights, 2^x ≤ 2^maxLogRows := by
      simpa [maxLogRows] using okrows
    simp [Shape.layout,buildLayout,rate,log,hll,hmin,hmax,hlen,size,fixed]
    rw [ite_eq_left powers]
    simp [levels,discard]
    exact ⟨_,rfl,rfl⟩

end VerifierCircuit.Proof
