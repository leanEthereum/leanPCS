-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPcs.Sound.Main
public import LeanPcs.Complete.Theorem
public import LeanPcs.Complete.ZkTheorem
public import LeanPcs.Zk.Main

open LeanPCS

public section

/-! # The end theorems of leanPCS

`LeanPcs.theorems_hold`: every statement of `LeanPCS/Security/LeanPcs.lean` (`Security.LeanPcsTheorems`) at leanPCS's
commitment extractor and its zero-knowledge simulator, with no hypothesis. The construction is explained in
`docs/leanpcs/zk_for_free.tex`. -/

/-- **Every end theorem of leanPCS**, `LeanPCS/Security/LeanPcs.lean`, at the commitment extractor
`LeanPcs.pcsExtractor` (`Sound/PcsExtractor.lean`) and the simulator `LeanPcs.Zk.zkSimulator`
(`Zk/IdealWorld.lean`), two Lean functions: extraction (`Sound/Main.lean`), completeness
(`Complete/Theorem.lean`), completeness in the zero-knowledge layout (`Complete/ZkTheorem.lean`) and zero
knowledge (`Zk/Main.lean`). Its axioms are pinned in `LeanPcs/Axioms.lean`. -/
theorem LeanPcs.theorems_hold :
    Security.LeanPcsTheorems LeanPcs.pcsExtractor LeanPcs.Zk.zkSimulator where
  extraction := LeanPcs.extraction_holds
  completeness := LeanPcs.Complete.completeness_holds
  zkCompleteness := LeanPcs.Complete.zkCompleteness_holds
  zeroKnowledge := LeanPcs.Zk.zeroKnowledge_holds

end
