-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Link.Bound
public import Pi1.Bytes

/-!
# What `Parts.link`'s hypotheses give

The facts an instance of `Parts.link` reads off its hypotheses:

* `doneFits_of`: a transcript read off whole chunks with drawn challenges fits the rounds (`DoneFits`);
* `narrow_of`: a narrow round's challenges are one narrowed challenge;
* `claimExtracted_claimOf`: an extracted claim of `Spec.Pi1.claimOf` holds of the words leanPCS's extractor reads under
  the root and answer it names.
-/

@[expose] public section

namespace Pi1.Sound.Link

open Spec Spec.Pi1 LeanVM.Parameters Pi1.Rounds Pi1.Sound.Code Pi1.Sound.Rate

theorem doneFits_iff : ∀ (rs : List Pi1.Rounds.RoundSpec) (done : Done),
    DoneFits rs done ↔ done.length = rs.length ∧ ∀ k (hk : k < done.length) (hk' : k < rs.length),
      done[k].1.Fits rs[k] ∧ done[k].2.length = rs[k].ns + 1
  | [], [] => by simp [DoneFits]
  | [], _ :: _ => by simp [DoneFits]
  | _ :: _, [] => by simp [DoneFits]
  | s :: rs, (m, c) :: d => by
    rw [DoneFits, doneFits_iff rs d]
    constructor
    · rintro ⟨hm, hc, hl, h⟩
      refine ⟨by simp [hl], fun k hk hk' ↦ ?_⟩
      rcases k with _ | k
      · exact ⟨hm, hc⟩
      · exact h k (by simpa using hk) (by simpa using hk')
    · rintro ⟨hl, h⟩
      have h0 := h 0 (by simp) (by simp)
      refine ⟨h0.1, h0.2, by simpa using hl, fun k hk hk' ↦ h (k + 1) (by simpa using hk) (by simpa using hk')⟩

/-- `intsAt b n` has length `n`. -/
theorem length_intsAt (b : Bytes) (n : ℕ) : (intsAt b n).length = n := by simp [intsAt]

theorem length_scalarsAt (b : Bytes) (n : ℕ) : (scalarsAt b n).length = n := by simp [scalarsAt]

theorem parseRound_fits (L : Layout) (j : ℕ) (s : Pi1.Rounds.RoundSpec) (h : L.ints j + L.pre j ≤ s.nv)
    (b : Bytes) : (parseRound L j s b).Fits s := by
  refine ⟨by unfold parseRound; split <;> simp_all, ?_⟩
  simp only [parseRound, chunkValues, List.length_append, length_intsAt, length_scalarsAt]
  omega

theorem length_drawChals' (d : Draw) (a : RateAns) : (drawChals d a).length = d.count := by
  cases d <;> simp [drawChals, Draw.count, chalsOf]

/-- **A transcript read off chunks with drawn challenges fits the rounds.** -/
theorem doneFits_of (L : Layout) (rounds : List Pi1.Rounds.RoundSpec) (hfit : L.Fits rounds) (chunks : List Bytes)
    (done : Done) (hl : done.length = rounds.length)
    (h : ∀ k (hk : k < done.length), (done[k]).1 = parseRound L k (rounds.getD k ⟨false, 0, 0⟩) (chunks.getD k []) ∧
      ∃ a, (done[k]).2 = drawChals (L.draw k) a) :
    DoneFits rounds done := by
  refine (doneFits_iff rounds done).mpr ⟨hl, fun k hk hk' ↦ ?_⟩
  obtain ⟨h1, a, h2⟩ := h k hk
  have hg : rounds.getD k ⟨false, 0, 0⟩ = rounds[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
  rw [hg] at h1
  refine ⟨h1 ▸ parseRound_fits L k _ (hfit k hk').1 _, ?_⟩
  rw [h2, length_drawChals', (hfit k hk').2]

/-- **A narrow round's challenges** are one narrowed challenge. -/
theorem narrow_of {c : List E} {d : Draw} (hd : d = .narrow) {a : RateAns} (h : c = drawChals d a) :
    ∃ z, c = [Pi1.Rounds.narrowE z] := by
  subst hd h
  exact ⟨_, rfl⟩

/-- **An extracted claim of `claimOf`** holds of the words leanPCS's extractor reads under the root and answer it
names, at a valid shape. -/
theorem claimExtracted_claimOf {log : Rpm.Log} {root : Bytes} {ood : E} {pt : List E} {v : E}
    (hv : (⟨pt.length, Spec.Frame.logInvRate⟩ : LeanPcs.Shape).Valid)
    (h : PcsUse.ClaimExtracted LeanPcs.pcsExtractor log (claimOf root ood pt v)) :
    ∃ words, LeanPcs.pcsExtractor ⟨pt.length, Spec.Frame.logInvRate⟩ ⟨LeanPcs.digestOfBytes root, ood⟩ log =
      some words ∧ (⟨⟨pt.toArray, rfl⟩, v⟩ : LeanPcs.PcsClaim pt.length).Holds words :=
  h _ (PcsUse.decodeClaim_claimBytes hv _ _)

/-- **A round's root and out-of-domain answer read off a whole chunk are the commitment the chunk names**: its root's
two halves written back are the chunk's root bytes, and its last value (the one scalar after the root) is the answer. -/
theorem parseRound_commitment (L : Layout) (j : ℕ) (s : Pi1.Rounds.RoundSpec) (hr : s.root = true)
    (h1 : s.nv - L.ints j - L.pre j = 1) (b : Bytes) (hb : b.length = L.roundBytes j s) (hfit : L.ints j + L.pre j ≤ s.nv) :
    ∃ hd tl, (parseRound L j s b).1 = some (hd, tl) ∧
      LeanPcs.digestOfBytes (rootBytes hd tl) = (chunkCommitment L j b).root ∧
      (parseRound L j s b).2.getLast? = some (chunkCommitment L j b).oodValue := by
  have hN : L.roundBytes j s = rootStart L j + 40 + 24 := by
    unfold Layout.roundBytes rootStart
    rw [hr]
    simp only [↓reduceIte]
    omega
  refine ⟨rootHeadOfBytes ((b.drop (rootStart L j)).take 16), scalarOfBytes ((b.drop (rootStart L j + 16)).take 24),
    by simp [parseRound, hr], ?_, ?_⟩
  · simp only [chunkCommitment]
    congr 1
    rw [Pi1.Bytes.rootBytes_of_bytes (by simp; omega) (by simp; omega), show (40 : ℕ) = 16 + 24 from rfl,
      List.take_add, List.drop_drop]
  · simp only [parseRound, chunkValues, hr, ↓reduceIte, h1]
    simp [scalarsAt, chunkCommitment, List.getLast?_append]

end Pi1.Sound.Link

end
