module

public import LeanVM.Pcs.Sound.Main
public import LeanVM.Pcs.Complete.Theorem
public import LeanVM.Pcs.Complete.ZkTheorem
public import LeanVM.Pcs.Zk.Main

public section

/-! # The end theorems of leanPCS

Trimmed from leanVM `3f48028f`'s `LeanVM.lean`: only `LeanPcs.theorems_hold` (the rest of that file
states leanVM's own end theorems, outside this vendored closure). -/

/-- **Every end theorem of leanPCS**, `Security/LeanPcs.lean`, at the commitment extractor
`LeanPcs.pcsExtractor` (`Pcs/Sound/PcsExtractor.lean`) and the simulator `LeanPcs.Zk.zkSimulator`
(`Pcs/Zk/Simulator.lean`), two Lean functions: extraction (`Pcs/Sound/Main.lean`), completeness
(`Pcs/Complete/Theorem.lean`), completeness in the zero-knowledge layout
(`Pcs/Complete/ZkTheorem.lean`) and zero knowledge (`Pcs/Zk/Main.lean`). -/
theorem LeanPcs.theorems_hold :
    Security.LeanPcsTheorems LeanPcs.pcsExtractor LeanPcs.Zk.zkSimulator where
  extraction := LeanPcs.extraction_holds
  completeness := LeanPcs.Complete.completeness_holds
  zkCompleteness := LeanPcs.Complete.zkCompleteness_holds
  zeroKnowledge := LeanPcs.Zk.zeroKnowledge_holds

/-- info: 'LeanPcs.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanPcs.theorems_hold

end
