module

public import VerifierCircuit.Proof.FinishURingWeight
public import VerifierCircuit.Proof.WalkForwardQuiet

/-! # The weight of the ring switch at a height that is data replays at stack points

The coefficients of the ring switch are bounded in the builder after the walk, so its weight replays at each later
bounded stack point of `n` coordinates when `height.high ≤ n` (`ringWeightU_replay`). This is the form of the ring
weight in `stackBasis_replay`, `stackBasis_records` and `stackBasis_forward`. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The walk allocates its target, and its weight replays in each later allocated builder at each bounded point of
`n` coordinates. The Keccak point and the one-hot are bounded, the one-hot has an entry, and its largest height is at
most the length of the Keccak point and at most `n`. -/
theorem ringSwitchU_weightStage {s : Builder} {t : Transcript} {n : Nat} (hs : Allocated s) (ht : Ready t s)
    (pt xs : List Val) (height : OneHot) (hp : ListBound pt s) (hx : ListBound xs s)
    (ho : ∀ e ∈ height.entries, ValBound e s) (entries : height.entries ≠ []) (fit : height.high ≤ pt.length)
    (long : height.high ≤ n) :
    Stage s t (Universal.ringSwitch pt xs height) (fun q b => ValBound q.1 b ∧
      ∀ r x, Allocated r → b.values.size ≤ r.values.size → ListBound x r → x.length = n →
        Replay r (q.2 x) ValBound) := by
  unfold Universal.ringSwitch
  apply (samples_stage hs ht 16).bind
  intro cs u b hb sb hu hc
  simp only [List.splitAt_eq]
  have hf : ListBound (cs.take 8) b := fun x hx => hc x (List.mem_of_mem_take hx)
  have hg : ListBound (cs.drop 8) b := fun x hx => hc x (List.mem_of_mem_drop hx)
  apply (Stage.liftBuild hu (ringCoefficients_replay hb _ _ hf hg)).bind
  intro co v d hd bd hv hco
  apply (Stage.liftBuild hv (ringTarget_replay hd xs _ _ (hx.lift (sb.trans bd)) (hf.lift bd) (hg.lift bd))).bind
  intro y _ e he de h hy
  have se := (sb.trans bd).trans de
  exact Stage.pure he h ⟨hy, fun r x hr le hx len => ringWeightU_replay (hp.lift se) (hco.lift de)
    (fun a ha => (ho a ha).lift se) entries fit hr le hx (len ▸ long)⟩

/-- The honest run of `ringSwitchU_forward` with the post of `ringSwitchU_weightStage`. -/
theorem ringSwitchU_weightForward {s : Builder} {n : Nat} (t : Transcript) (pt xs : List Val) (height : OneHot)
    (p vs : List E) (k : Nat) (bound : ListBound xs s) (onehot : ∀ w, Agrees w s → OneHotAt w height k)
    (point : NamedValue s (fun w => List.map (eval w)) pt (insertZeros k (height.high - k) p))
    (values : NamedValue s (fun w => List.map (eval w)) xs vs) (fit : k ≤ p.length) (hp : ListBound pt s)
    (ho : ∀ e ∈ height.entries, ValBound e s) (entries : height.entries ≠ []) (high : height.high ≤ pt.length)
    (long : height.high ≤ n) :
    Forward s t (Universal.ringSwitch pt xs height) (LeanVM.Protocol.Verifier.ringSwitch p vs)
      (fun q b => ValBound q.1 b ∧ ∀ r x, Allocated r → b.values.size ≤ r.values.size → ListBound x r →
        x.length = n → Replay r (q.2 x) ValBound)
      (fun w => RingReadsFrom w pt.length) := by
  apply Forward.ofCursor _ (fun sync _ =>
    ringSwitchU_weightStage sync.allocated sync.ready pt xs height hp bound ho entries high long)
  · intro w base hw
    simpa only [values w hw] using ringSwitchU_stock w base pt xs height p k (onehot w hw) (point w hw) fit
  · apply KeepsCursor.bind (samples_keepsCursor 16)
    intro cs
    apply KeepsCursor.bind (KeepsCursor.lift _)
    intro coeffs
    apply KeepsCursor.bind (KeepsCursor.lift _)
    exact fun _ => KeepsCursor.pure _

end VerifierCircuit.Proof
