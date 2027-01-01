import Stock
import LeanPCS.Security.Middle

/-! Check the two fields from a client that imports the complete chain. -/

open LeanPCS

open Security.Middle

example (d : Deployment) : StockKnowledgeSoundness d.program (Stock.extractor d.program) :=
  Stock.stockKnowledgeSoundness d.program

example (d : Deployment) : StockCompleteness d Stock.prover :=
  Stock.stockCompleteness d
