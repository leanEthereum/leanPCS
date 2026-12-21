-- Vendored from Clean (https://github.com/Verified-zkEVM/clean), commit 42fe4b268132a46604d40cc73f642a1995f26547,
-- file Clean/Table/SimpTable.lean. MIT (formal/clean/LICENSE, Copyright (c) 2024-2025 zkSecurity, LLC). Changes: none.
module

public import Mathlib.Init
public meta import Lean.Meta.Tactic.Simp.SimpTheorems
public import Lean.Meta.Tactic.Simp.SimpTheorems
public meta import Lean.Meta.Tactic.Simp.RegisterCommand
public import Lean.Meta.Tactic.Simp.RegisterCommand
public import Lean.LabelAttribute

public meta section

register_simp_attr table_norm
register_simp_attr table_assignment_norm
