module

/-!
# The runners' verdict

Every runner ends by `verdict` (or `runCases`, which runs its cases first): it fails when a check failed or when a
kind of case it requires never ran, so that an absent, empty or cut input does not pass.
-/

@[expose] public section

namespace Test

/-- **A runner's verdict**: `FAIL <name>: no <kind>` for each kind of case it requires of which none ran, then its
summary; exit code `0` if each kind ran and no check failed, else `1`. -/
def verdict (name : String) (ran : List (String × Nat)) (failed : Nat) : IO UInt32 := do
  let missing := ran.filter (·.2 == 0)
  for (kind, _) in missing do IO.println s!"FAIL {name}: no {kind}"
  IO.println s!"{name}: {", ".intercalate (ran.map fun (kind, n) ↦ s!"{n} {kind}")} run, {failed} failed"
  return if missing.isEmpty && failed == 0 then 0 else 1

/-- **Runs `check` on each case** (it prints what fails) and returns the verdict: a failed check, or no case, fails. -/
def runCases {α : Type} (name : String) (cases : List α) (check : α → IO Bool) : IO UInt32 := do
  let mut failed := 0
  for c in cases do
    if !(← check c) then failed := failed + 1
  verdict name [("cases", cases.length)] failed

end Test

end
