-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.RelCount
public import Pi1.Ids.RingIn
public import Pi1.Sound.Link.Shapes
public import Pi1.Ids.DegBound
-- The tables' column names are strings; the kernel evaluates their tests with the core string functions' bodies.
import all Init.Data.String.Basic
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String

@[expose] public section

/-!
# π1-rec4's rounds at the reference shapes

**`rounds_rec4`**: at a shape of six tables whose batch is over `2 np + 1` variables, the code link's rounds are
π1-rec4's (`rec4Rounds 7 κ valuesCount np`); `np = 13` at the reference shape (`27` variables), `11` at the
benchmark's (`23`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Pi1.Sound.Code Pi1.Piop

/-- **The code link's rounds are π1-rec4's.** -/
theorem rounds_rec4 (S : Shape) (np : ℕ) (h6 : S.heights.length = 6) (hb : batchVars S = 2 * np + 1) :
    rounds S = rec4Rounds 7 (kappa S) valuesCount np := by
  have e1 : (2 * np + 1) / 2 = np := by omega
  have e2 : (2 * np + 1) % 2 = 1 := by omega
  rw [Pi1.Sound.Code.rounds_eq, hb, h6]
  simp [rec4Rounds, kRoundsMid, batchRounds, e1, e2, Spec.Pi1.kBits]

/-- The batch's pair rounds at a shape. -/
def npOf (S : Shape) : ℕ := batchVars S / 2

theorem shapes_cases {S : Shape} (hs : S ∈ Security.Pi1.shapes) : S = Data.reference ∨ S = Data.bench8 := by
  simpa [Security.Pi1.shapes] using hs

theorem heights_six {S : Shape} (hs : S ∈ Security.Pi1.shapes) : S.heights.length = 6 := by
  rcases shapes_cases hs with rfl | rfl <;> decide +kernel

theorem batchVars_odd {S : Shape} (hs : S ∈ Security.Pi1.shapes) : batchVars S = 2 * npOf S + 1 := by
  unfold npOf
  rcases shapes_cases hs with rfl | rfl
  · rw [Pi1.Sound.Link.batchVars_reference]
  · rw [Pi1.Sound.Link.batchVars_bench8]

/-- **`hr`** at the reference shapes. -/
theorem rounds_rec4_of {S : Shape} (hs : S ∈ Security.Pi1.shapes) :
    rounds S = rec4Rounds 7 (kappa S) valuesCount (npOf S) :=
  rounds_rec4 S (npOf S) (heights_six hs) (batchVars_odd hs)

/-- **`vars`** at the reference shapes. -/
theorem batchV_odd {S : Shape} (hs : S ∈ Security.Pi1.shapes) : batchV S = 2 * npOf S + 1 := by
  rw [batchV_eq]
  exact batchVars_odd hs

theorem batchSmall_of {S : Shape} (hs : S ∈ Security.Pi1.shapes) : batchV S ≤ 64 := by
  rcases shapes_cases hs with rfl | rfl
  · exact batchSmall_reference
  · exact batchSmall_bench8

theorem npOf_reference : npOf Data.reference = 13 := by
  unfold npOf; rw [Pi1.Sound.Link.batchVars_reference]

theorem npOf_bench8 : npOf Data.bench8 = 11 := by
  unfold npOf; rw [Pi1.Sound.Link.batchVars_bench8]

/-! ## The relations' number -/

set_option maxRecDepth 100000 in
theorem tablesRels_eq : tablesRels = 166 := by decide +kernel

theorem relCountOf_reference : relCountOf Data.reference = 187 := by
  unfold relCountOf
  rw [tablesRels_eq, Pi1.Sound.Link.heap_reference]
  decide +kernel

theorem relCountOf_bench8 : relCountOf Data.bench8 = 189 := by
  unfold relCountOf
  rw [tablesRels_eq, Pi1.Sound.Link.heap_bench8]
  decide +kernel

/-! ## The identities' degrees -/

theorem m1_reference : m1 Data.reference = 20 := by decide +kernel

theorem m1_bench8 : m1 Data.bench8 = 18 := by decide +kernel

theorem m3_reference : m3 Data.reference = 22 := by decide +kernel

theorem m3_bench8 : m3 Data.bench8 = 22 := by decide +kernel

set_option maxRecDepth 100000 in
theorem m2_reference : m2 Data.reference = 22 := by
  unfold m2
  rw [leafChunksOf_code]
  unfold Pi1.Sound.Code.leafChunksOf
  rw [Pi1.Sound.Link.heap_reference, Pi1.Sound.Link.constraintCount_reference]
  decide +kernel

set_option maxRecDepth 100000 in
theorem m2_bench8 : m2 Data.bench8 = 20 := by
  unfold m2
  rw [leafChunksOf_code]
  unfold Pi1.Sound.Code.leafChunksOf
  rw [Pi1.Sound.Link.heap_bench8, Pi1.Sound.Link.constraintCount_bench8]
  decide +kernel

/-- `degTotal` with `m1`, `m2`, `m3`, the heap and the constraints' count as arguments. -/
def degTotalWith (S : Shape) (a1 a2 a3 : ℕ) (H : HeapLayout) (cc : ℕ) : ℕ :=
  let r := S.heights.getD KeccakVm.opSha3 0
  (2 ^ 1 + (2 * 2 ^ a2 + (2 ^ a2 + 2 ^ a2))) + (2 ^ H.h + (2 ^ a2 + (2 ^ H.h + 2 ^ a2))) +
    (0 + ((2 * 2 ^ r + ((S.constraintVars * 2 ^ S.constraintVars +
      (3 * 2 ^ a1 + maxCounts * 2 ^ a1 + (r + qflockRowBits) * 2 ^ r + 1)) +
        ((2 ^ a2 + ((chunks cc).map (2 ^ ·)).sum) + 2 ^ S.constraintVars))) +
      (H.blocks.map (blockB S.heights a1 a2 a3)).sum))

/-- **`degTotal` at a shape whose numbers are known**, stated for any shape so that the kernel compares the open
terms and never evaluates the shape's numbers (which it would, comparing them closed). -/
theorem degTotal_le_of {S : Shape} {a1 a2 a3 cc : ℕ} {H : HeapLayout} (h1 : m1 S = a1) (h2 : m2 S = a2)
    (h3 : m3 S = a3) (hH : S.heap = H) (hc : constraintCount S = cc) (h : degTotalWith S a1 a2 a3 H cc ≤ 2 ^ 31) :
    degTotal S ≤ 2 ^ 31 := by
  subst h1 h2 h3 hH hc
  exact h

set_option maxRecDepth 100000 in
/-- **The identities' degrees at the reference shape**: at most `2^31`. -/
theorem degTotal_reference : degTotal Data.reference ≤ 2 ^ 31 :=
  degTotal_le_of m1_reference m2_reference m3_reference Pi1.Sound.Link.heap_reference
    Pi1.Sound.Link.constraintCount_reference (by decide +kernel)

set_option maxRecDepth 100000 in
/-- **The identities' degrees at the benchmark's shape**: at most `2^31`. -/
theorem degTotal_bench8 : degTotal Data.bench8 ≤ 2 ^ 31 :=
  degTotal_le_of m1_bench8 m2_bench8 m3_bench8 Pi1.Sound.Link.heap_bench8
    Pi1.Sound.Link.constraintCount_bench8 (by decide +kernel)

theorem degTotal_le {S : Shape} (hs : S ∈ Security.Pi1.shapes) : degTotal S ≤ 2 ^ 31 := by
  rcases shapes_cases hs with rfl | rfl
  · exact degTotal_reference
  · exact degTotal_bench8

end Pi1.Ids

end

/-- info: 'Pi1.Ids.rounds_rec4_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.rounds_rec4_of
