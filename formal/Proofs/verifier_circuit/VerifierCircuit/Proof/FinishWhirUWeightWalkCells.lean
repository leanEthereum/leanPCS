module

public import VerifierCircuit.Proof.FinishWhirUWeightWalkBasis
public import VerifierCircuit.Proof.FinishWhirUUnitsWalk
public import VerifierCircuit.Proof.AsmUWalkChecked
import VerifierCircuit.Proof.AsmUCheckedTail
import VerifierCircuit.Proof.FinishWhirUUnitsSwitch

/-! # The samples of the walk have cells

A sample from `UnitsCalm` has cells (`sample_covers`). So a switched sample is the constant 0 or has cells, and it has
cells at the selector 1 (`switchedSample_cells`). The mask of the stack one-hot starts with the constant 1, so the
out-of-domain point of the walk has entries of the constant 0 or with cells, and its first entry has cells
(`oodPoint_cells`). The powers of a value with cells have cells from the second on (`powers_last`), so the last scale of
the stacked batch has cells (`batchTailU_scales`). The front claims and the Keccak phase keep `UnitsCalm`.
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout)
open Pins.Front (build_bind walk_bind lift_run)
attribute [local instance] unitsInvariant
variable {W : Word → Prop}

/-- From the second on, the powers of a value with cells have cells. -/
theorem powers_last {r : Val} (hr : r.cells ≠ none) (n : Nat) :
    BuildReturns (powers r n) (fun xs => 2 ≤ xs.length → ∃ a, xs.getLast? = some a ∧ a.cells ≠ none) := by
  let step := fun (p : Val × Array Val) (_ : Nat) => do
    return (← p.1.mul r, p.2.push p.1)
  let I := fun (p : Val × Array Val) => (p.2.size = 0 ∧ p.1 = .constant 1) ∨
    (p.1.cells ≠ none ∧ (2 ≤ p.2.size → ∃ a, p.2.toList.getLast? = some a ∧ a.cells ≠ none))
  have go (xs : List Nat) (p : Val × Array Val) (hp : I p) : BuildReturns (xs.foldlM step p) I := by
    refine BuildReturns.fold hp fun _ _ q hq => ⟨fun {s b y} run => ?_⟩
    change (do let m ← q.1.mul r; pure (m, q.2.push q.1)).run s = some (y, b) at run
    obtain ⟨m, c, mr, rest⟩ := build_bind run
    cases rest
    rcases hq with ⟨h₀, h₁⟩ | ⟨hc, -⟩
    · exact .inr ⟨mul_cells mr (.inl h₁) (.inr hr) (.inr hr), fun h => by simp [h₀] at h⟩
    · exact .inr ⟨mul_cells mr (.inr hc) (.inr hr) (.inl hc), fun _ => ⟨q.1, by simp, hc⟩⟩
  have loop := forIn_fold (m := Build) step (List.range' 0 n) (.constant 1, #[])
  simp only [step, bind_assoc, pure_bind] at loop
  simp only [powers, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, loop]
  refine (go _ _ (.inl ⟨rfl, rfl⟩)).bind fun p h => BuildReturns.pure fun len => ?_
  rcases h with ⟨h₀, -⟩ | ⟨-, h⟩
  · simp [h₀] at len
  · exact h (by simpa using len)

private theorem add_zero_cells {a v : Val} {s t : Builder} (run : (a.add (.constant 0)).run s = some (v, t)) :
    v.cells = a.cells := by
  rcases add_cases run with ⟨-, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨_, _, _, _, h, _⟩
  · exact e
  · rw [e, h]; rfl
  · rw [e, h]; rfl
  · simp [Val.constant] at h

private theorem val_constant {v : Val} (h : v.cells = none) : v = .constant v.offset := by
  obtain ⟨c, o⟩ := v
  simp only at h
  subst h
  rfl

/-- A switched sample from `UnitsCalm` is the constant 0 at the selector 0, and else has cells. -/
theorem switchedSample_cells {m : Nat} {s b : Builder} {t u : Transcript} {sel v : Val} (h : UnitsCalm W m s t)
    (run : ((Transcript.switched sel (Val.constant 0) Transcript.sample).run t).run s = some ((v, u), b)) :
    sel = .constant 0 ∧ v = .constant 0 ∨ v.cells ≠ none := by
  by_cases one : sel = .constant 1
  · subst one
    rw [switched_one] at run
    exact .inr (sample_covers h run).2.2.2.1
  by_cases zero : sel = .constant 0
  · subst zero
    rw [switched_zero] at run
    cases run
    exact .inl ⟨rfl, rfl⟩
  obtain ⟨y, _, c, _, d, hr, _, ho, _⟩ := switched_run one zero run
  obtain ⟨tr', _, r, sponge, units, _, _⟩ := readIf_units hr
  have hy := (sample_covers (UnitsCalm.congr h sponge units) r).2.2.2.1
  change (Spec.VerifierCircuit.mux sel y (Val.constant 0)).run d = some (v, b) at ho
  simp only [Spec.VerifierCircuit.mux, one, zero, ↓reduceIte] at ho
  obtain ⟨p, d₁, r₁, ho⟩ := build_bind ho
  obtain ⟨q, d₂, r₂, ho⟩ := build_bind ho
  have hp : p.cells ≠ none := by rw [add_zero_cells r₁]; exact hy
  have hq : q.cells ≠ none := by
    rcases mul_cases r₂ with ⟨-, ⟨sn, pn | so⟩ | ⟨pn, -⟩⟩ | ⟨pn, -, -⟩ | ⟨sn, so, -⟩ | ⟨P, e, -⟩
    · exact absurd pn hp
    · exact absurd (by rw [val_constant sn, so]) zero
    · exact absurd pn hp
    · exact absurd pn hp
    · exact absurd (by rw [val_constant sn, so]) one
    · simp [e]
  exact .inr (by rw [add_zero_cells ho]; exact hq)

/-- The switched samples from `UnitsCalm` are the constant 0 or have cells, and the first has cells where its selector
is the constant 1. -/
theorem switchedSamples_cells {m : Nat} : ∀ {sels : List Val} {s b : Builder} {t u : Transcript} {z : List Val},
    UnitsCalm W m s t → ((switchedSamples sels).run t).run s = some ((z, u), b) →
      (∀ v ∈ z, v = .constant 0 ∨ v.cells ≠ none) ∧
        (sels.head? = some (.constant 1) → ∃ v, z.head? = some v ∧ v.cells ≠ none)
  | [], _, _, _, _, _, _, last => by cases last; simp
  | sel :: sels, _, _, _, _, _, h, last => by
    unfold switchedSamples at last
    rw [List.mapM_cons] at last
    obtain ⟨v, t₁, s₁, r₁, last⟩ := walk_bind last
    obtain ⟨vs, t₂, s₂, r₂, last⟩ := walk_bind last
    cases last
    have hv := switchedSample_cells h r₁
    have rest := (switchedSamples_cells (sels := sels) ((sampleSwitch_units m sel).run h r₁) r₂).1
    refine ⟨fun w hw => (List.mem_cons.mp hw).elim (fun e => by subst e; exact hv.imp_left (·.2)) (rest w),
      fun e => ?_⟩
    simp only [List.head?_cons, Option.some.injEq] at e
    subst e
    exact ⟨v, rfl, hv.resolve_left fun k => constant_one_ne_zero k.1.symm⟩

/-- The mask of a one-hot with a positive `low` starts with the constant 1. -/
theorem mask_head {o : OneHot} {s t : Builder} {m : List Val} (low : 1 ≤ o.low) (run : o.mask.run s = some (m, t)) :
    m.head? = some (.constant 1) := by
  unfold OneHot.mask at run
  obtain ⟨⟨above, other⟩, c, -, run⟩ := build_bind run
  change some (List.replicate o.low (Val.constant 1) ++ above, c) = some (m, t) at run
  cases run
  obtain ⟨k, hk⟩ : ∃ k, o.low = k + 1 := ⟨o.low - 1, by omega⟩
  simp [hk, List.replicate_succ]

/-- The out-of-domain point of a stack one-hot with a positive `low`, sampled from `UnitsCalm`, has entries of the
constant 0 or with cells, and its first entry has cells. -/
theorem oodPoint_cells {m : Nat} {stack : OneHot} {s b : Builder} {t u : Transcript} {q : List Val × Val}
    (h : UnitsCalm W m s t) (low : 1 ≤ stack.low) (run : ((oodPoint stack).run t).run s = some ((q, u), b)) :
    (∀ v ∈ q.1, v = .constant 0 ∨ v.cells ≠ none) ∧ ∃ v, q.1.head? = some v ∧ v.cells ≠ none := by
  have form : oodPoint stack = (do
      let mask ← liftM stack.mask
      let z ← switchedSamples mask
      let v ← Transcript.nextScalar
      pure (z, v)) := rfl
  rw [form] at run
  obtain ⟨mask, t₁, s₁, r₁, k₁⟩ := walk_bind run
  have calm := (lift_calm (OneHot.mask_ports _)).run h r₁
  obtain ⟨maskRun, rfl⟩ := lift_run r₁
  obtain ⟨z, t₂, s₂, r₂, k₂⟩ := walk_bind k₁
  obtain ⟨v, t₃, s₃, -, k₃⟩ := walk_bind k₂
  cases k₃
  have cells := switchedSamples_cells calm r₂
  exact ⟨cells.1, cells.2 (mask_head low maskRun)⟩

/-- The front claims keep `UnitsCalm`. -/
theorem frontClaimsU_units (m : Nat) (l : Layout) (counts : Counts) (placements : Placements)
    (rows : List (List Val)) (input : Digest) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (frontClaimsU l counts placements rows input) := by
  unfold frontClaimsU
  repeat first
    | with_reducible apply WalkPost.seq | intro _ | with_reducible apply WalkPost.pureStep
    | with_reducible apply WalkPost.forList | with_reducible apply lift_ports
    | with_reducible exact busBalanceU_units m _ _ _ _ _
    | with_reducible exact sample_calm m | with_reducible exact tableSumcheckU_units m _ _ _ _ _ _
    | with_reducible apply powers_ports | with_reducible apply dot_ports | with_reducible apply mle_ports

/-- The Keccak phase and the ring switch keep `UnitsCalm`. -/
theorem keccakRingU_units (m : Nat) (l : Layout) (counts : Counts) (ev : List TableEvaluations) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (keccakRingU l counts ev) := by
  unfold keccakRingU
  repeat first
    | with_reducible apply WalkPost.seq | intro _
    | with_reducible exact keccakClaimsU_units m _ _ | with_reducible exact keccakReductionU_units m _ _ _ _ _ _ _
    | with_reducible exact ringSwitchU_units m _ _ _
    | bind_port
    | exact ⟨fun _ run => by simp [Option.failure_eq_none] at run⟩

/-- The exposure of a bytecode value keeps the ports of `unitsInvariant`. Its proof follows `afterGrowth` of
`FinishRecordedDigest`. -/
private theorem exposed (v : Val) : PortsKept (m := Build) (bytecodeExpose v) := by
  unfold bytecodeExpose
  apply PortActions.bind (keepPorts_limbs v); intro e
  let step (w : Word) (_ : PUnit) : Build (ForInStep PUnit) := do Word.expose w; pure (.yield ())
  change PortsKept (m := Build) (do let _ ← forIn e.toArray PUnit.unit step; pure e)
  rw [← Array.forIn_toList]
  exact PortActions.bind (keepPorts_for _ _ (fun w _ => PortActions.bind (expose_units w) fun _ =>
    PortActions.pure _)) fun _ => PortActions.pure _

/-- The end of the walk from `UnitsCalm` has a basis that is the dot product of bounded scales with the parts of the
basis, and the last scale has cells. -/
theorem batchTailU_scales {s b : Builder} {t u : Transcript} (hs : Allocated s) (ht : Ready t s) {m : Nat}
    (calm : UnitsCalm W m s t) (counts : Counts) (placements : Placements) (root : Digest) {bus : BusResult}
    {claims : List ColumnClaim} {ring : Val × Weight} {ood : StackClaim} (hb : BusBound bus s)
    {res : Universal.WalkResult}
    (run : ((batchTailU counts placements root bus claims ring ood).run t).run s = some ((res, u), b)) :
    s.values.size ≤ b.values.size ∧ ∃ scales, ListBound scales b ∧
      (∃ a, scales.getLast? = some a ∧ a.cells ≠ none) ∧
      res.opening.basis = fun x =>
        basisParts placements ring.2 (claims.filter (placements.commits ·.column)) ood.1 x >>= dot scales := by
  rw [batchTailU_eq] at run
  unfold tailU at run
  obtain ⟨pt, t₁, s₁, r₁, k₁⟩ := walk_bind run
  have calm₁ := (lift_calm (keepPorts_list (m := Build) _ exposed)).run calm r₁
  obtain ⟨b₁, rfl⟩ := lift_run r₁
  obtain ⟨a₁, x₁, -⟩ := (Replay.listMap bus.bytecodePoint hs (fun h e => h.lift e) (P := Bounded)
    (fun v hit d hd sd => (bytecodeExpose_replay hd v (valBound_grow (hb.bytecodePoint v hit) sd)).imp
      (fun _ _ _ _ h => h.1))).partial.run b₁
  obtain ⟨bv, t₂, s₂, r₂, k₂⟩ := walk_bind k₁
  have calm₂ := (lift_calm (exposed _)).run calm₁ r₂
  obtain ⟨b₂, rfl⟩ := lift_run r₂
  obtain ⟨a₂, x₂, -⟩ := (bytecodeExpose_replay a₁ bus.bytecodeValue (hb.bytecodeValue.lift x₁)).partial.run b₂
  obtain ⟨q, t₃, s₃, r₃, k₃⟩ := walk_bind k₂
  cases k₃
  generalize hv : [ring.1] ++ (claims.filter (placements.commits ·.column)).map (·.value) ++ [ood.2] = values at r₃
  by_cases ok : values.length ≤ LeanVM.Protocol.Verifier.maxStackedClaims
  swap
  · simp [stackBatchU, ok, Option.failure_eq_none] at r₃
  simp only [stackBatchU, ok, guard_true, pure_bind] at r₃
  obtain ⟨r, t₄, s₄, sr, k₄⟩ := walk_bind r₃
  obtain ⟨a₄, x₄, -, hr⟩ := (sample_stage a₂ ((ht.lift x₁).lift x₂).1).partial.run sr
  have cells := (sample_covers calm₂ sr).2.2.2.1
  obtain ⟨scales, t₅, s₅, pr, k₅⟩ := walk_bind k₄
  obtain ⟨powRun, rfl⟩ := lift_run pr
  obtain ⟨-, x₅, hscales⟩ := (powers_replay a₄ r hr _).partial.run powRun
  have len := (powers_returns r _).run powRun
  have last := (powers_last cells _).run powRun
  obtain ⟨target, t₆, s₆, dr, k₆⟩ := walk_bind k₅
  obtain ⟨dotRun, rfl⟩ := lift_run dr
  cases k₆
  have x₆ := (KeepsPorts.eq (inv := unitsInvariant) (dot_ports _ _) dotRun).1.size
  refine ⟨by have := x₁.size; have := x₂.size; have := x₄.size; have := x₅.size; omega, scales,
    listBound_grow hscales x₆, last ?_, rfl⟩
  rw [len, ← hv]
  simp only [List.length_append, List.length_singleton]
  omega

end VerifierCircuit.Proof
