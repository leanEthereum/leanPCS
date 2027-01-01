module

public import VerifierCircuit.Proof.ComposeShape
public import VerifierCircuit.Proof.BusLayoutRows

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

def rowHeights (ns : List Nat) := ns.zipWith (fun n f => max (log2Ceil n) f) tableLogFloors

/-- Keep every layout field and replace only the live row count of each bus block. -/
def withRows (l : Layout) (ns : List Nat) :=
  {l with push := l.push.map (atRows ns), pull := l.pull.map (atRows ns), count := l.count.map (atRows ns)}

private theorem each_row_le {ns fs : List Nat} (same : ns.length = fs.length)
    {k : Nat} (upper : ∀ h ∈ ns.zipWith (fun n f => max (log2Ceil n) f) fs, h ≤ k) :
    ∀ n ∈ ns, n ≤ 2^k := by
  induction ns generalizing fs with
  | nil => simp
  | cons n ns ih =>
    cases fs with
    | nil => simp at same
    | cons floor fs =>
      intro m member
      rcases List.mem_cons.mp member with rfl | hm
      · exact (log2Ceil_le _ _).mp (le_trans (le_max_left _ floor) (upper _ (by simp)))
      · exact ih (by simpa using same) (fun h hh => upper _ (.tail _ hh)) _ hm

/-- A fixed layout records its stock layout, height class, rate range and ladder. -/
theorem fixed_facts {s : Shape} {code : List K} {l : Layout} (fixed : s.layout code = some l) :
    buildLayout code s.logMemory (s.tableLogHeights.map (2^·)) = some l ∧
      l.tableLogHeights = s.tableLogHeights ∧
      (1 ≤ s.logInvRate ∧ s.logInvRate ≤ 4) ∧ (Whir.ladder l.stackLog s.logInvRate).isSome := by
  unfold Shape.layout at fixed
  by_cases rate : 1 ≤ s.logInvRate ∧ s.logInvRate ≤ 4
  · cases built : buildLayout code s.logMemory (s.tableLogHeights.map (2^·)) with
    | none => simp [rate,built] at fixed
    | some x =>
      by_cases same : x.tableLogHeights = s.tableLogHeights
      · cases ladder : Whir.ladder x.stackLog s.logInvRate with
        | none => simp [rate,built,same,ladder,discard] at fixed; contradiction
        | some ls =>
          simp [rate,built,same,ladder,discard] at fixed
          change some x = some l at fixed
          cases fixed; exact ⟨rfl,same,rate,by simp [ladder]⟩
      · simp [rate,built,same] at fixed
  · simp [rate] at fixed

private theorem floors_zip (ns fs : List Nat) (len : ns.length = fs.length)
    (small : ∀ h ∈ ns.zipWith (fun n f => max (log2Ceil n) f) fs, h < 64) :
    List.Forall₂ (fun h f => f ≤ h ∧ h < 64) (ns.zipWith (fun n f => max (log2Ceil n) f) fs) fs := by
  induction ns generalizing fs with
  | nil =>
    obtain rfl : fs = [] := by simpa [eq_comm] using len
    exact .nil
  | cons n ns ih =>
    cases fs with
    | nil => simp at len
    | cons f fs =>
      exact .cons ⟨le_max_right _ _,small _ (.head _)⟩
        (ih _ (by simpa using len) (fun _ hh => small _ (.tail _ hh)))

theorem fixed_rows_valid {s : Shape} {code : List K} {l : Layout} (fixed : s.layout code = some l) :
    s.logMemory < 2^64 ∧ s.tableLogHeights.length = tables.length ∧
      List.Forall₂ (fun h f => f ≤ h ∧ h < 64) s.tableLogHeights tableLogFloors ∧
      ∀ h ∈ s.tableLogHeights, h ≤ 30 := by
  obtain ⟨built,heights,_,_⟩ := fixed_facts fixed
  unfold buildLayout at built
  split at built <;> try contradiction
  split at built <;> try contradiction
  rename_i accepted
  obtain ⟨_,_,maxMem,small,_,len⟩ := accepted
  cases built
  have hbound (h : Nat) (hh : h ∈ s.tableLogHeights) : h ≤ 30 := by
    have hp := of_decide_eq_true (List.all_eq_true.mp small (2^h) (List.mem_map.mpr ⟨h,hh,rfl⟩))
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  have valid := floors_zip _ tableLogFloors (len.trans (by rfl))
    (fun h hh => Nat.lt_of_le_of_lt (hbound h (heights ▸ hh)) (by decide))
  exact ⟨Nat.lt_of_le_of_lt maxMem (by decide),by simpa using len,heights ▸ valid,hbound⟩

/-- Checked announced rows in the fixed height class give the stock layout with those live rows. -/
theorem layout_of_row_classes {s : Shape} {code : List K} {l : Layout} (fixed : s.layout code = some l)
    (ns : List Nat) (len : ns.length = tables.length) (classes : rowHeights ns = s.tableLogHeights) :
    buildLayout code s.logMemory ns = some (withRows l ns) := by
  obtain ⟨base,heights,_,_⟩ := fixed_facts fixed
  let upper := s.tableLogHeights.map (2^·)
  change buildLayout code s.logMemory upper = some l at base
  unfold buildLayout at base
  split at base <;> try contradiction
  rename_i ll log
  split at base <;> try contradiction
  rename_i passed
  obtain ⟨codeMin,memMin,memMax,small,codeMax,lenUpper⟩ := passed
  cases base
  change rowHeights upper = s.tableLogHeights at heights
  have lenH : s.tableLogHeights.length = tables.length := by simpa [upper] using lenUpper
  have heightBound : ∀ h ∈ s.tableLogHeights, h ≤ 30 := by
    intro h hh
    have hpow := of_decide_eq_true (List.all_eq_true.mp small (2^h) (List.mem_map.mpr ⟨h,hh,rfl⟩))
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have rows : ns.all (· ≤ 2^maxLogRows) := List.all_eq_true.mpr (fun n hn => decide_eq_true
    (each_row_le (fs := tableLogFloors) (len.trans (by rfl)) (fun _ hh => heightBound _ (classes ▸ hh)) n hn))
  have blocks := busBlocks_rows s.tableLogHeights ns upper lenH len lenUpper
  simp only [buildLayout,log,codeMin,memMin,memMax,rows,codeMax,len,and_self,ite_true]
  unfold rowHeights at heights classes
  rw [classes,heights,blocks]
  rfl

theorem fixed_layout_limits {s : Shape} {code : List K} {l : Layout} (fixed : s.layout code = some l) :
    1 ≤ s.logInvRate ∧ s.logInvRate ≤ 4 ∧
      Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ Whir.maxLogStack := by
  obtain ⟨_,_,rate,ladder⟩ := fixed_facts fixed
  unfold Whir.ladder at ladder
  split at ladder
  · rename_i h; exact ⟨rate.1,rate.2,h.1,h.2.1⟩
  · contradiction

end VerifierCircuit.Proof
