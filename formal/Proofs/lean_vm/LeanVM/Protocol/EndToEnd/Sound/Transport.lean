/-
  LeanVM.Protocol.EndToEnd.Sound.Transport

  Histories of reads, the transport of reachability, escape and boundaries past a prefix without
  commitments, and words as scalars: the statement-free part of leanVM's `Statements.lean`, the rest
  of which is not vendored.
-/

module

public import LeanVM.Protocol.Compile.Rom.Sound

/-!
# Transport past a prefix without commitments

A history of reads is reachable (`reachable_of_after_reads`); past a prefix without commitments,
reachability, escape and boundaries are those of the node at the prefix (`reachable_drop`,
`esc_drop`, `boundary_drop`); a word is read as a scalar's first limb (`wordE`, `limb_wordE`) and
as a number (`kNat`). Read by leanPCS's soundness (`Pcs/Sound/AnyProgram.lean`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Histories of reads -/

/-- A history of reads: the program's node at it, if any, is reached through read nodes. -/
theorem reachable_of_after_reads {P : VerifierProgram Bool} :
    ∀ (l : List E) {p : VerifierProgram Bool}, P.after (l.map Ev.read) = some p →
      P.Reachable (l.map Ev.read) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intros; exact VerifierProgram.Reachable.nil
  | append_singleton l e ih =>
    intro p hp
    rw [List.map_append, List.map_singleton, VerifierProgram.after_append] at hp
    rcases hq : P.after (l.map Ev.read) with _ | q
    · rw [hq] at hp; cases hp
    · rw [hq, Option.bind_some] at hp
      cases q with
      | read k =>
        rw [List.map_append, List.map_singleton]
        exact VerifierProgram.Reachable.read e (ih hq) hq
      | _ => simp [VerifierProgram.after] at hp

/-! ## Transport past a prefix without commitments -/

section Transport

variable {P p : VerifierProgram Bool} {h₀ : List Ev}

theorem answer_append (hc : commits h₀ = []) (h : List Ev) (i : ℕ) (ps : List ℕ) :
    answer (h₀ ++ h) i ps = answer h i ps := by
  simp [answer, Compile.commits_append, hc]

/-- A history one event past a split one splits at the same place. -/
private theorem split_concat {h₀ h h' : List Ev} {a b : Ev} (he : h ++ [a] = h₀ ++ h'.concat b) :
    h = h₀ ++ h' ∧ a = b := by
  rw [List.concat_eq_append, ← List.append_assoc] at he
  obtain ⟨h1, h2⟩ := List.append_inj' he rfl
  exact ⟨h1, List.singleton_inj.mp h2⟩

/-- A reachable history past a prefix without commitments is a reachable history of the node
at the prefix. -/
theorem reachable_drop (ha : P.after h₀ = some p) (hc : commits h₀ = []) :
    ∀ {h : List Ev}, P.Reachable h → ∀ h', h = h₀ ++ h' → p.Reachable h' := by
  intro h hr
  have hk' : ∀ {h''} {q : VerifierProgram Bool}, P.after (h₀ ++ h'') = some q → p.after h'' = some q :=
    fun h ↦ by rwa [VerifierProgram.after_append, ha, Option.bind_some] at h
  induction hr with
  | nil =>
    intro h' he
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact VerifierProgram.Reachable.nil
  | @read h k x hr hk ih =>
    intro h' he
    rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
    · exact VerifierProgram.Reachable.nil
    obtain ⟨rfl, rfl⟩ := split_concat he
    rw [List.concat_eq_append]
    exact VerifierProgram.Reachable.read (k := k) x (ih h'' rfl) (hk' hk)
  | @sample h k c hr hk ih =>
    intro h' he
    rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
    · exact VerifierProgram.Reachable.nil
    obtain ⟨rfl, rfl⟩ := split_concat he
    rw [List.concat_eq_append]
    exact VerifierProgram.Reachable.sample (k := k) c (ih h'' rfl) (hk' hk)
  | @grind h b k hr hk ih =>
    intro h' he
    rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
    · exact VerifierProgram.Reachable.nil
    obtain ⟨rfl, rfl⟩ := split_concat he
    rw [List.concat_eq_append]
    exact VerifierProgram.Reachable.grind (k := k) (ih h'' rfl) (hk' hk)
  | @commit h ht w r k word hr hk hw ih =>
    intro h' he
    rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
    · exact VerifierProgram.Reachable.nil
    obtain ⟨rfl, rfl⟩ := split_concat he
    rw [List.concat_eq_append]
    exact VerifierProgram.Reachable.commit (k := k) word (ih h'' rfl) (hk' hk) hw
  | @query h i ps k rows hr hk hans ih =>
    intro h' he
    rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
    · exact VerifierProgram.Reachable.nil
    obtain ⟨rfl, rfl⟩ := split_concat he
    rw [List.concat_eq_append]
    exact VerifierProgram.Reachable.query (i := i) (ps := ps) (k := k) (ih h'' rfl) (hk' hk)
      (by rwa [answer_append hc] at hans)

theorem after_drop (ha : P.after h₀ = some p) (h' : List Ev) :
    P.after (h₀ ++ h') = p.after h' := by
  rw [VerifierProgram.after_append, ha, Option.bind_some]

/-- Escape probabilities past a prefix without commitments, for doom predicates that agree
past it. -/
theorem esc_drop (hc : commits h₀ = []) {D D' : List Ev → Prop}
    (hD : ∀ h', D (h₀ ++ h') ↔ D' h') :
    ∀ (h' : List Ev) (q : VerifierProgram Bool), esc D (h₀ ++ h') q = esc D' h' q
  | h', .sample k => by
    rw [esc_sample, esc_sample]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [List.append_assoc]
    exact esc_drop hc hD _ _
  | h', .query i ps k => by
    rw [esc_query, esc_query, answer_append hc]
    split
    · rw [List.append_assoc]; exact esc_drop hc hD _ _
    · rfl
  | h', .ret true => by
    simp only [esc]
    by_cases hd : D' h'
    · simp [hd, (hD h').mpr hd]
    · simp [hd, mt (hD h').mp hd]
  | h', .ret false => rfl
  | h', .fail => rfl
  | h', .read k => by
    simp only [esc]
    by_cases hd : D' h'
    · simp [hd, (hD h').mpr hd]
    · simp [hd, mt (hD h').mp hd]
  | h', .grind b k => by
    simp only [esc]
    by_cases hd : D' h'
    · simp [hd, (hD h').mpr hd]
    · simp [hd, mt (hD h').mp hd]
  | h', .commit ht w r k => by
    simp only [esc]
    by_cases hd : D' h'
    · simp [hd, (hD h').mpr hd]
    · simp [hd, mt (hD h').mp hd]

/-- A boundary history ending in one more event. -/
theorem boundary_append_of {h h' : List Ev} {e : Ev} (hb : Boundary (h ++ [e])) :
    Boundary (h' ++ [e]) := by
  cases e with
  | read x => exact boundary_append_read _ _
  | grind b => exact boundary_append_grind _ _
  | commit ht w W => exact boundary_append_commit _ _ _ _
  | sample c => exact absurd hb (not_boundary_append_sample _ _)
  | query rows => exact absurd hb (not_boundary_append_query _ _)

/-- A boundary past a prefix is a boundary of the rest. -/
theorem boundary_drop {h' : List Ev} (hb : Boundary (h₀ ++ h')) : Boundary h' := by
  rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
  · trivial
  · rw [List.concat_eq_append] at hb ⊢
    rw [← List.append_assoc] at hb
    exact boundary_append_of hb

end Transport

/-- A word as a scalar: its first limb. -/
def wordE (k : K) : E := E.ofLimbs k 0 0

/-- The value of a word, as a natural number. -/
def kNat (k : K) : ℕ := k.toBitVec.toNat

theorem limb_wordE (k : K) : (wordE k).limb 0 = k := by simp [wordE]

theorem kNat_ofBits {n : ℕ} (hn : n < 2 ^ 64) : kNat (K.ofBits n) = n := by
  change (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

end

end LeanVM.Protocol.EndToEnd.Sound
