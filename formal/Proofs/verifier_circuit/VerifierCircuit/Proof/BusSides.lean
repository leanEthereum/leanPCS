module

public import VerifierCircuit.Proof.BusRaw
public import VerifierCircuit.Proof.BusSideAllocation
public import VerifierCircuit.Proof.BusLayoutRows

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (tables busLayout Layout)

def grid0 : FormGrid := Array.replicate tables.length (Array.replicate 3 ({} : SymForm))
def stockGrid0 : StockGrid := tables.map (fun _ => [{},{},{}])

def stockThree (l : Layout) (pt ws : List E) (beta : E) (trees push pull : List E) : StockGrid × List E :=
  let front := [0,1,l.logMemory,l.logBytecode]
  let (a,x) := LeanVM.Protocol.Verifier.accumulateSide stockGrid0 0 l.push (busLayout front l.push) push ws beta pt
                (trees.getD 0
      0)
  let (b,y) := LeanVM.Protocol.Verifier.accumulateSide a 1 l.pull (busLayout front l.pull) pull ws beta pt (trees.getD
                                                                                                             1 0)
  let (c,z) := LeanVM.Protocol.Verifier.accumulateSide b 2 l.count (busLayout [] l.count) [] [1] 0 pt (trees.getD 2 0)
  (c,[x,y,z])

end VerifierCircuit.Proof
