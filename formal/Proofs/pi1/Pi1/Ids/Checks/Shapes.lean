-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Checks.Counts
public import Pi1.Sound.End

@[expose] public section

/-!
# π1-rec4's rounds at the reference shapes

At 8 signatures (`Spec.Pi1.Data.bench8`: `κ = 11`, the batch over `23` variables, `11` pair rounds) and at 128
(`Spec.Pi1.Data.reference`: `κ = 15`, `27` variables, `13` pair rounds), the code link's rounds are
`rec4Rounds 7 κ valuesCount np`. Here: `κ` at both (`kappa_bench8`, `kappa_reference`); the batch's variables are not
evaluated here (`StackLayout.new` and `HeapLayout.new` sort by `List.mergeSort`, which `decide` does not unfold).
-/

namespace Pi1.Ids

open Spec Spec.Pi1 Pi1.Sound.Code Pi1.Piop

theorem kappa_bench8 : kappa Data.bench8 = 11 := by decide

theorem kappa_reference : kappa Data.reference = 15 := by decide

end Pi1.Ids

end
