-- New here: a wide draw's first two challenges are three lanes each of the permutation's answer.
module

public import Pi1.Graph.Bytes
public import Pi1.Complete.Bad.Sets.Count

/-!
# A wide draw's challenges are lanes of the answer

A wide draw's challenge `k` (`Spec.Pi1.challengeAt` of the answer's rate bytes) is read from the answer's lanes
`1 + 3k`, `2 + 3k`, `3 + 3k` (`window`; `challengeAt_zero`, `challengeAt_one`), and determines them
(`lanes_of_challenge`): the bus draw's `c` is lanes `1 … 3`, its `β` lanes `4 … 6`, the point draw's `t` lanes
`1 … 3`. A state is its lanes (`ext_lanes`).
-/

@[expose] public section

namespace Pi1.Complete.Bad

open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash Spec Spec.Pi1 LeanVM.RpmVcv

/-- **The 24 bytes challenge `k` is read from**: lanes `1 + 3k`, `2 + 3k`, `3 + 3k`. -/
def window (y : KeccakState) (k : Nat) : Bytes :=
  wordBytes (Keccak.lane y (1 + 3 * k)) ++ (wordBytes (Keccak.lane y (2 + 3 * k)) ++
    wordBytes (Keccak.lane y (3 + 3 * k)))

theorem length_window (y : KeccakState) (k : Nat) : (window y k).length = 24 := by
  simp [window, wordBytes_len]

theorem challengeAt_zero (y : KeccakState) : challengeAt (rateBytes y) 0 = scalarOfBytes (window y 0) := by
  have h17 : List.range 17 = 0 :: 1 :: 2 :: 3 :: List.range' 4 13 := by decide
  have hr : rateBytes y = wordBytes (Keccak.lane y 0) ++
      (window y 0 ++ (List.range' 4 13).flatMap fun i ↦ wordBytes (Keccak.lane y i)) := by
    simp [rateBytes, h17, window, List.append_assoc]
  unfold challengeAt
  rw [hr, show 8 + 24 * 0 = 8 from rfl, List.drop_left' (wordBytes_len _), List.take_left' (length_window y 0)]

theorem challengeAt_one (y : KeccakState) : challengeAt (rateBytes y) 1 = scalarOfBytes (window y 1) := by
  have h17 : List.range 17 = 0 :: 1 :: 2 :: 3 :: 4 :: 5 :: 6 :: List.range' 7 10 := by decide
  have hr : rateBytes y = (wordBytes (Keccak.lane y 0) ++ (wordBytes (Keccak.lane y 1) ++
      (wordBytes (Keccak.lane y 2) ++ wordBytes (Keccak.lane y 3)))) ++
      (window y 1 ++ (List.range' 7 10).flatMap fun i ↦ wordBytes (Keccak.lane y i)) := by
    simp [rateBytes, h17, window, List.append_assoc]
  unfold challengeAt
  rw [hr, show 8 + 24 * 1 = 32 from rfl, List.drop_left' (by simp [wordBytes_len]),
    List.take_left' (length_window y 1)]

/-- The window's lanes read back. -/
theorem lanes_of_window {y y' : KeccakState} {k : Nat} (h : window y k = window y' k) :
    Keccak.lane y (1 + 3 * k) = Keccak.lane y' (1 + 3 * k) ∧ Keccak.lane y (2 + 3 * k) = Keccak.lane y' (2 + 3 * k) ∧
      Keccak.lane y (3 + 3 * k) = Keccak.lane y' (3 + 3 * k) := by
  have h1 := congrArg bytesLane h
  have h2 := congrArg (fun b ↦ bytesLane (b.drop 8)) h
  have h3 := congrArg (fun b ↦ bytesLane (((b.drop 8).drop 8) ++ [])) h
  simp only [window] at h1 h2 h3
  rw [bytesLane_wordBytes_append, bytesLane_wordBytes_append] at h1
  rw [List.drop_left' (wordBytes_len _), List.drop_left' (wordBytes_len _), bytesLane_wordBytes_append,
    bytesLane_wordBytes_append] at h2
  rw [List.drop_left' (wordBytes_len _), List.drop_left' (wordBytes_len _), List.drop_left' (wordBytes_len _),
    List.drop_left' (wordBytes_len _), bytesLane_wordBytes_append, bytesLane_wordBytes_append] at h3
  exact ⟨h1, h2, h3⟩

/-- A challenge's lanes determine its window. -/
theorem window_congr {y y' : KeccakState} {k : Nat}
    (h1 : Keccak.lane y (1 + 3 * k) = Keccak.lane y' (1 + 3 * k))
    (h2 : Keccak.lane y (2 + 3 * k) = Keccak.lane y' (2 + 3 * k))
    (h3 : Keccak.lane y (3 + 3 * k) = Keccak.lane y' (3 + 3 * k)) : window y k = window y' k := by
  simp only [window, h1, h2, h3]

/-- **A challenge determines its lanes.** -/
theorem window_of_scalar {y y' : KeccakState} {k : Nat}
    (h : scalarOfBytes (window y k) = scalarOfBytes (window y' k)) : window y k = window y' k := by
  have := congrArg scalarBytes h
  rwa [Pi1.Graph.scalarBytes_scalarOfBytes (length_window y k),
    Pi1.Graph.scalarBytes_scalarOfBytes (length_window y' k)] at this

/-- **A state is its lanes.** -/
theorem ext_lanes {y y' : KeccakState} (h : ∀ j < 25, Keccak.lane y j = Keccak.lane y' j) : y = y' := by
  refine Vector.ext fun j hj ↦ ?_
  have := h j hj
  simpa [Keccak.lane, Array.getD, hj] using this

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.challengeAt_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.challengeAt_one

/-- info: 'Pi1.Complete.Bad.lanes_of_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.lanes_of_window
