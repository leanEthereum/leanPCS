-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public meta import Lean

/-!
# The axiom audit

`#audit_axioms P₁ P₂ …` checks every declaration of the imported modules named `Pᵢ` or `Pᵢ.…`
(theorems, definitions, instances, inductive types and what the elaborator generates for them):
each depends on no axiom beyond Lean's own, `propext`, `Classical.choice` and `Quot.sound`. It
fails naming each declaration that does, with the axioms beyond these (`sorryAx` is a `sorry`;
`Lean.ofReduceBool`, `Lean.trustCompiler` and the `…._native.native_decide.ax_…` axioms an
evaluation by the compiler, such as `native_decide`), and fails if no imported module matches a
`Pᵢ`. It prints nothing when the audit passes.

Each proof package has one audit, `<Package>/Axioms.lean`, which imports every module of the
package and is a root of its library (`lake build <Package>` builds it). It reads the axioms Lean
records for each declaration when it writes the declaration's module (`Lean.collectAxioms`), so it
walks no proof; a private declaration no public one uses is audited only if its module's private
part is loaded.

This module imports only Lean, so that a package without Mathlib (the `Test` library) can use it.
-/

public meta section

namespace LeanPcs.AxiomAudit

open Lean Elab Command

/-- The axioms every declaration may depend on: Lean's own. -/
def allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- What an axiom beyond `allowed` usually means. -/
def explain (ax : Name) : String :=
  if ax == ``sorryAx then s!"{ax} (a sorry)"
  else if ax == .str `Lean "ofReduceBool" || ax == `Lean.trustCompiler || ax.components.contains `_native then
    s!"{ax} (native_decide or another evaluation by the compiler)"
  else s!"{ax}"

/-- The declarations of the imported modules named `p` or `p.…` for a prefix `p`, and how many
modules matched each prefix. -/
def declsOf (env : Environment) (ps : Array Name) : Array Name × Array Nat := Id.run do
  let mut decls : Array Name := #[]
  let mut counts : Array Nat := ps.map fun _ ↦ 0
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    let hits := ps.mapIdx fun j p ↦ (j, p.isPrefixOf m)
    if hits.any (·.2) then
      for (j, hit) in hits do
        if hit then counts := counts.modify j (· + 1)
      decls := decls ++ (env.header.moduleData[i]!).constNames
  return (decls, counts)

/-- Fail unless every declaration of the modules named by the prefixes depends on `allowed` alone. -/
def audit (ps : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let (decls, counts) := declsOf env ps
  for (p, n) in ps.zip counts do
    if n == 0 then throwError "#audit_axioms: no imported module is named {p} or {p}.…"
  let mut bad : Array MessageData := #[]
  for c in decls do
    let extra := (← collectAxioms c).filter (!allowed.contains ·)
    unless extra.isEmpty do
      bad := bad.push m!"{c}: {", ".intercalate (extra.map explain).toList}"
  unless bad.isEmpty do
    throwError "#audit_axioms: {bad.size} of {decls.size} declarations depend on axioms beyond \
      {allowed.toList}:{indentD (MessageData.joinSep bad.toList Format.line)}"

/-- `#audit_axioms P₁ P₂ …`: every declaration of the imported modules named `Pᵢ` or `Pᵢ.…` depends
on `propext`, `Classical.choice` and `Quot.sound` alone (the module's header). -/
syntax (name := auditAxioms) "#audit_axioms " ident+ : command

elab_rules : command
  | `(#audit_axioms $ps*) => audit (ps.map (·.getId))

end LeanPcs.AxiomAudit

end
