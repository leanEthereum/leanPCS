module

public import VerifierCircuit.Proof.FinishWhirUWeightWalkCells
public import VerifierCircuit.Proof.AsmUTraceBounds
import VerifierCircuit.Proof.AsmUCheckedBasis

/-! # The basis of the walk of a range ends with a new gate

The walk from `UnitsCalm` returns the stacked basis of bounded parts, whose last scale and first out-of-domain entry
have cells (`batchTailU_scales`, `oodPoint_cells`). So at each point of fresh coordinates its basis gives the cells of a
gate output past the start of the call (`walkU_basisNew`). Each front recording of the range of a capacity starts
`UnitsCalm` from the seed, so its basis is `BasisNew` at the size of the builder after the walk
(`recordedU_basisNew`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout)
open Security.Pi1 (Input)
open Pins.Front (walk_bind lift_run)
variable {W : Word → Prop}

/-- The basis of a run of the walk of the range of a capacity from `UnitsCalm` is `BasisNew` at the size of the
builder after the walk. -/
theorem walkU_basisNew {s b : Builder} {t u : Transcript} (hs : Allocated s) (ht : Ready t s) {m : Nat}
    (calm : UnitsCalm W m s t) {r : Range} {code : List K} {l : Layout} {cap : Nat}
    (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) (input : Digest) (hi : Bounded input s)
    {res : Universal.WalkResult} (run : ((Universal.walk l r input).run t).run s = some ((res, u), b)) :
    BasisNew res.opening.basis b.values.size := by
  rw [walkU_split] at run
  obtain ⟨⟨counts, rows⟩, t₁, s₁, sizesRun, run⟩ := walk_bind run
  obtain ⟨P, t₂, s₂, placeRun, run⟩ := walk_bind run
  obtain ⟨root, t₃, s₃, rootRun, run⟩ := walk_bind run
  obtain ⟨ood, t₄, s₄, oodRun, run⟩ := walk_bind run
  have calm₃ := (digest_calm m).run ((lift_ports m (Placements.new_ports _ _)).run
    ((readAnnouncedU_units m l r).run calm sizesRun) placeRun) rootRun
  have calm₄ := (readOodU_units m _).run calm₃ oodRun
  rw [afterOodU_split] at run
  obtain ⟨⟨bus, ev, claims⟩, t₅, s₅, frontRun, run⟩ := walk_bind run
  obtain ⟨ring, t₆, s₆, ringRun, tailRun⟩ := walk_bind run
  have calm₆ := (keccakRingU_units m l counts ev).run ((frontClaimsU_units m l counts P rows input).run calm₄
    frontRun) ringRun
  have facts := (readAnnouncedU_runFacts hc hr).run sizesRun
  have base : BaseWords (fun i : Word => i.toUInt64) := ⟨rfl, rfl⟩
  obtain ⟨a₁, g₁, r₁, countsBound, -, rowsBound, -⟩ :=
    readAnnouncedU_blocks ladderOf_ladderChecked hr hs ht sizesRun
  obtain ⟨placeBuild, rfl⟩ := lift_run placeRun
  have stacking := (readAnnouncedU_stackingFacts hc hr).run sizesRun
  obtain ⟨a₂, g₂, hP, -⟩ := (placements_checked a₁ counts.stacking l countsBound.2.2.2 stacking.stackTop
    stacking.depthTop stacking.few stacking.kappaWithin stacking.alone).check placeBuild
  obtain ⟨⟨root', t₃'⟩, s₃', e₃, a₃, x₃, r₃, -⟩ := frontDigest_stage a₂ (r₁.grow g₂)
  rw [rootRun] at e₃
  cases e₃
  rw [readOod_point] at oodRun
  obtain ⟨q, t₄', s₄', pointRun, oodRun⟩ := walk_bind oodRun
  cases oodRun
  obtain ⟨a₄, g₄, r₄, ⟨hz, hoodValue⟩, -⟩ := (oodPoint_at a₃ r₃ base counts.stacking.stack 0
    (countsBound.2.2.2.1.grow (g₂.trans x₃.size))).check pointRun
  have cells := oodPoint_cells calm₃ facts.stackLow pointRun
  have g₁₄ := g₂.trans (x₃.size.trans g₄)
  obtain ⟨a₅, g₅, r₅, busBound, evBound, claimsBound, -, widths, -, -⟩ :=
    frontClaimsU_stock a₄ r₄ hr (hi.grow (g₁.trans g₁₄)) (countsBound.grow g₁₄) (hP.grow (x₃.size.trans g₄))
      (fun row m => listBound_grow (rowsBound row m) g₁₄) facts.count frontRun
  obtain ⟨a₆, g₆, r₆, ringBound, ringBasis, -⟩ := keccakRingU_stock a₅ r₅ hr (countsBound.grow (g₁₄.trans g₅))
    evBound widths facts.keccak facts.keccakFits ringRun
  obtain ⟨g₇, scales, hscales, last, form⟩ := batchTailU_scales a₆ r₆ calm₆ counts P root (busBound.grow g₆)
    tailRun
  rw [form, ← stackBasis_parts]
  intro _ _ _ _
  exact stackBasis_new (hP.grow (x₃.size.trans (g₄.trans (g₅.trans (g₆.trans g₇)))))
    (fun q x hq sq hx => ringBasis q x hq (g₇.trans sq) hx) hscales last
    (fun c m => listBound_grow (claimsBound c (List.mem_of_mem_filter m)).1 (g₆.trans g₇))
    (listBound_grow hz (g₅.trans (g₆.trans g₇))) cells.1 cells.2

/-- The basis of each front recording of the range of a capacity is `BasisNew` at the size of the builder where the
walk ends and WHIR starts. -/
theorem recordedU_basisNew : ∀ {code : List K} {cap : Nat} {r : Range} {l : Layout},
    Range.ofCapacity code cap = some r → r.layout code = some l → ∀ {i : Input} {u : Bytes} {f : FrontTraceU},
      recordedFrontU l r code i u f → BasisNew f.result.opening.basis f.builder.values.size := by
  intro code cap r l hc hr i u f front
  obtain ⟨ws, b, t, a, pub, seed, walk⟩ := frontU_parts front
  have forest : ForestReady b := (KeepsPorts.eq (inv := growthInvariant) (public_growth i) pub).forest initial_forest
  obtain ⟨alloc, ready, inputs, -⟩ := initial_prefix pub seed rfl
  intro _ _ _ _
  exact walkU_basisNew alloc ready (seed_units forest.toFinishReady
    (fun _ _ loaded k => public_lane_uncached pub loaded k) seed) hc hr ws inputs walk

end VerifierCircuit.Proof
