module

public import VerifierCircuit.Proof.KeccakLayerHead
public import VerifierCircuit.Proof.KeccakInputWindows
public import VerifierCircuit.Proof.KeccakSlot

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def sliceTerm (u v gamma : Val) (a b words : List Val) (z : Nat) : Build Val := do
  (← u.mul a[z]!).add (← (← v.mul gamma).mul (← b[z]!.add (← gamma.mul words[z]!)))

def termValueAt (u v g : E) (a b words : List E) (z : Nat) : E :=
  u * a.getD z 0 + (v*g) * (b.getD z 0 + g * words.getD z 0)

private theorem sliceTerm_reads (w : Word → UInt64) (h : BaseWords w) (u v gamma : Val) (a b words : List Val)
    (z : Nat) :
    Reads w (sliceTerm u v gamma a b words z) (fun y => eval w y =
    termValueAt (eval w u) (eval w v) (eval w gamma) (a.map (eval w)) (b.map (eval w)) (words.map (eval w)) z) := by
  let A := a[z]!
  let B := b[z]!
  let W := words[z]!
  let g := eval w gamma
  suffices Reads w (sliceTerm u v gamma a b words z) (fun y => eval w y = eval w u * eval w A +
    (eval w v*g) * (eval w B + g*eval w W)) by simpa only [termValueAt,A,B,W,g,eval_getElem!] using this
  apply Reads.calc (v := eval w) (fun x => x+(eval w v*g)*(eval w B+g*eval w W)) (mul_reads w h.oneExt h.zeroExt u A)
  intro x
  apply Reads.calc (v := eval w) (fun y => eval w x+y*(eval w B+g*eval w W)) (mul_reads w h.oneExt h.zeroExt v gamma)
  intro y
  apply Reads.calc (v := eval w) (fun k => eval w x+eval w y*(eval w B+k)) (mul_reads w h.oneExt h.zeroExt gamma W)
  intro k
  apply Reads.calc (v := eval w) (fun p => eval w x+eval w y*p) (Emits.reads (add_emits w h.oneExt B k))
  intro p
  apply Reads.calc (v := eval w) (eval w x + ·) (mul_reads w h.oneExt h.zeroExt y p)
  exact fun q => Emits.reads (add_emits w h.oneExt x q)

def sliceProducts (u v g : Val) (a b words slices : List Val) : Build Val := do
  let ws ← (List.range 64).mapM (sliceTerm u v g a b words)
  dot ws slices

def sliceProductsValue (u v g : E) (a b words slices : List E) : E :=
  LeanVM.Protocol.Verifier.dot ((List.range 64).map (termValueAt u v g a b words)) slices

theorem sliceProducts_stock (w : Word → UInt64) (h : BaseWords w) (u v g : Val) (a b words slices : List Val) :
    Reads w (sliceProducts u v g a b words slices) (fun y => eval w y =
      sliceProductsValue (eval w u) (eval w v) (eval w g) (a.map (eval w)) (b.map (eval w)) (words.map (eval w))
          (slices.map (eval w))) := by
  exact Reads.calc (fun ws => LeanVM.Protocol.Verifier.dot ws (slices.map (eval w)))
    (Reads.mapList _ (eval w) (sliceTerm_reads w h u v g a b words) (List.range 64)) (fun ws => dot_reads w h ws slices)

def sliceTerminal (n : Nat) (c first : Claim) (inst ins : List Val) (gamma : Val)
    (pt slices : List Val) : Build Val := do
  let (step,slot) := pt.splitAt n
  let slots ← eqKernel slot
  let u ← (← multilinearEval c.mu (step.take 4)).mul (← eqEval (c.point.take (n-4)) (step.drop 4))
  let v ← eqEval inst step
  let a ← slotRow n c 0 LeanVM.Protocol.Verifier.keccakSegments slots
  let b ← slotRow n first 1 (LeanVM.Protocol.Verifier.keccakSegments-1) slots
  let ws ← weightsOf LeanVM.Protocol.Verifier.inputWordWindows ins (64*2^LeanVM.Protocol.Verifier.qkeccakSlotBits)
  let words ← (Weights.dense ws).row slots
  sliceProducts u v gamma a b words slices

def stockSliceTerminal (n : Nat) (c first : LeanVM.Protocol.Verifier.KeccakClaim) (inst ins : List E) (g : E)
    (pt slices : List E) : E :=
  let step := pt.take n
  let slots := LeanVM.Protocol.Verifier.eqKernel (pt.drop n)
  let u := LeanVM.Protocol.Verifier.multilinearEval c.mu (step.take 4) * LeanVM.Protocol.Verifier.eqEval (c.point.take
                                                                                                           (n-4))
                                                                                                               (step.drop 4)
  let v := LeanVM.Protocol.Verifier.eqEval inst step
  sliceProductsValue u v g (LeanVM.Protocol.Verifier.keccakSlotRow n c 0 LeanVM.Protocol.Verifier.keccakSegments slots)
    (LeanVM.Protocol.Verifier.keccakSlotRow n first 1 (LeanVM.Protocol.Verifier.keccakSegments-1) slots)
        (LeanVM.Protocol.Verifier.keccakInputSliceWeights ins slots) slices

private theorem withSlots (w : Word → UInt64) (h : BaseWords w) (n : Nat) (c first : Claim) (ins : List Val)
    (gamma u v : Val) (slots slices : List Val) (hc : weightShape w c.weights) (hf : weightShape w first.weights)
    (ni : ins.length = LeanVM.Protocol.Verifier.keccakInputWords) (ns : 2^LeanVM.Protocol.Verifier.qkeccakSlotBits ≤
                                                                    slots.length) :
    Reads w (do let a ← slotRow n c 0 LeanVM.Protocol.Verifier.keccakSegments slots let b ← slotRow n first 1
                 (LeanVM.Protocol.Verifier.keccakSegments-1) slots let ws ← weightsOf
                     LeanVM.Protocol.Verifier.inputWordWindows ins (64*2^LeanVM.Protocol.Verifier.qkeccakSlotBits)
                let words ← (Weights.dense ws).row slots
                sliceProducts u v gamma a b words slices)
      (fun y => eval w y = sliceProductsValue (eval w u) (eval w v) (eval w gamma)
        (LeanVM.Protocol.Verifier.keccakSlotRow n (claimValue w c) 0 LeanVM.Protocol.Verifier.keccakSegments (slots.map
                                                                                                               (eval
                                                                                                                   w)))
        (LeanVM.Protocol.Verifier.keccakSlotRow n (claimValue w first) 1 (LeanVM.Protocol.Verifier.keccakSegments-1)
            (slots.map (eval w)))
        (LeanVM.Protocol.Verifier.keccakInputSliceWeights (ins.map (eval w)) (slots.map (eval w))) (slices.map (eval
                                                                                                                 w)))
                                                                                                                     :=
                                                                                                                         by
  let out := fun a b ws => sliceProductsValue (eval w u) (eval w v) (eval w gamma) a b ws (slices.map (eval w))
  let B := LeanVM.Protocol.Verifier.keccakSlotRow n (claimValue w first) 1 (LeanVM.Protocol.Verifier.keccakSegments-1)
            (slots.map (eval w))
  let W := LeanVM.Protocol.Verifier.keccakInputSliceWeights (ins.map (eval w)) (slots.map (eval w))
  apply Reads.calc (v := List.map (eval w)) (fun a => out a B W) (slotRow_stock w h n c 0 _ slots hc)
  intro a
  apply Reads.calc (v := List.map (eval w)) (fun b => out (a.map (eval w)) b W) (slotRow_stock w h n first 1 _ slots hf)
  intro b
  have tail := Reads.calc (v := List.map (eval w)) (out (a.map (eval w)) (b.map (eval w)))
    (inputSlices_stock w h ins slots ni ns) (fun words => sliceProducts_stock w h u v gamma a b words slices)
  simpa only [bind_assoc] using tail

theorem sliceTerminal_stock (w : Word → UInt64) (h : BaseWords w) (n : Nat) (c first : Claim)
    (inst ins : List Val) (g : Val) (pt slices : List Val) (hc : weightShape w c.weights)
    (hf : weightShape w first.weights)
    (ni : ins.length = LeanVM.Protocol.Verifier.keccakInputWords) (np : pt.length =
                                                                    n+LeanVM.Protocol.Verifier.qkeccakSlotBits) :
    Reads w (sliceTerminal n c first inst ins g pt slices) (fun y => eval w y =
      stockSliceTerminal n (claimValue w c) (claimValue w first) (inst.map (eval w)) (ins.map (eval w))
        (eval w g) (pt.map (eval w)) (slices.map (eval w))) := by
  let step := pt.take n
  let slotsPt := pt.drop n
  let T := fun u v (ss : List E) => sliceProductsValue u v (eval w g)
    (LeanVM.Protocol.Verifier.keccakSlotRow n (claimValue w c) 0 LeanVM.Protocol.Verifier.keccakSegments ss)
    (LeanVM.Protocol.Verifier.keccakSlotRow n (claimValue w first) 1 (LeanVM.Protocol.Verifier.keccakSegments-1) ss)
    (LeanVM.Protocol.Verifier.keccakInputSliceWeights (ins.map (eval w)) ss) (slices.map (eval w))
  let mi := LeanVM.Protocol.Verifier.multilinearEval (c.mu.map (eval w)) ((step.take 4).map (eval w))
  let eq := LeanVM.Protocol.Verifier.eqEval ((c.point.take (n-4)).map (eval w)) ((step.drop 4).map (eval w))
  let iv := LeanVM.Protocol.Verifier.eqEval (inst.map (eval w)) (step.map (eval w))
  have tail (slots : List Val) (ns : 2^LeanVM.Protocol.Verifier.qkeccakSlotBits ≤ slots.length) : Reads w (do
      let u ← (← multilinearEval c.mu (step.take 4)).mul (← eqEval (c.point.take (n-4)) (step.drop 4))
      let v ← eqEval inst step
      let a ← slotRow n c 0 LeanVM.Protocol.Verifier.keccakSegments slots
      let b ← slotRow n first 1 (LeanVM.Protocol.Verifier.keccakSegments-1) slots
      let ws ← weightsOf LeanVM.Protocol.Verifier.inputWordWindows ins (64*2^LeanVM.Protocol.Verifier.qkeccakSlotBits)
      let words ← (Weights.dense ws).row slots
      sliceProducts u v g a b words slices) (fun y => eval w y = T (mi*eq) iv (slots.map (eval w))) := by
    apply Reads.calc (v := eval w) (fun x => T (x*eq) iv (slots.map (eval w))) (multilinearEval_reads w h.oneExt
        h.zeroExt _ _)
    intro x
    apply Reads.calc (v := eval w) (fun y => T (eval w x*y) iv (slots.map (eval w))) (eqEval_reads w h _ _)
    intro y
    apply Reads.calc (v := eval w) (fun u => T u iv (slots.map (eval w))) (mul_reads w h.oneExt h.zeroExt x y)
    intro u
    apply Reads.calc (v := eval w) (fun v => T (eval w u) v (slots.map (eval w))) (eqEval_reads w h inst step)
    exact fun v => withSlots w h n c first ins g u v slots slices hc hf ni ns
  have valid {s b : Builder} {ss : List Val} (he : (eqKernel slotsPt).run s = some (ss,b)) :
      2^LeanVM.Protocol.Verifier.qkeccakSlotBits ≤ ss.length := by
    rw [eqKernel_size slotsPt he]
    simp [slotsPt,np]
  constructor
  rintro s y b he hb
  simp only [sliceTerminal,List.splitAt_eq] at he
  change ((eqKernel slotsPt).run s).bind _ = _ at he
  obtain ⟨⟨ss,d⟩,left,right⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨hd,hy⟩ := (tail ss (valid left)).read right hb
  obtain ⟨hs,hss⟩ := (eqKernel_reads w h slotsPt).read left hd
  refine ⟨hs,?_⟩
  simpa only [T,mi,eq,iv,slotsPt,step,hss,stockSliceTerminal,claimValue,List.map_take,List.map_drop] using hy

end VerifierCircuit.Proof
