module

public import VerifierCircuit.Count.Parameters
public import VerifierCircuit.Count.Keccak
import VerifierCircuit.Proof.FinishFuse
import VerifierCircuit.Proof.FinishCells

/-!
# The sizes of the universal circuit

The walk, the WHIR verification and the compaction at the end give a circuit with at most `2^16` Keccak-f calls and
`2^19` shuffle records, and the two sides of each shuffle have one length.
-/

@[expose] public section

namespace VerifierCircuit.Count

open Spec LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)
open Statement (circuit)

variable {p : LeanIsaProgram} {cap : Security.Pi1.Capacity} {c : Circuit} {e : Universal.PoolEncoding}

/-- The recording of `Universal.run` before the compaction. -/
def record (code : List K) (l : LeanVM.Protocol.Verifier.Layout) (r : Universal.Range) (input : Vector UInt8 32)
    (proof : List UInt8) :=
  (do
    let ws ← publicWords input
    let t ← Transcript.new proof (LeanVM.Protocol.Verifier.fiatShamirIv code) ws
    let (result, t) ← (Universal.walk l r ws).run t
    let ((_, pool), t) ← (Universal.Whir.verifyWhir Universal.Merkle.openings result.opening).run t
    pure (result, pool, t) : Build _)

theorem circuit_record (hc : circuit (bytecodeWords p) cap = some (c, e)) :
    ∃ r l x b, Universal.Range.ofCapacity (bytecodeWords p) cap = some r ∧ r.layout (bytecodeWords p) = some l ∧
      (record (bytecodeWords p) l r (Vector.replicate 32 0) []).run {} = some (x, b) ∧
      c = b.finishWithWires.circuit := by
  simp only [Statement.circuit, Universal.circuit, Universal.run] at hc
  obtain ⟨r, hr, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨recorded, hrec, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨l, hl, hrec⟩ := Option.bind_eq_some_iff.mp hrec
  obtain ⟨⟨x, b⟩, hrun, hrec⟩ := Option.bind_eq_some_iff.mp hrec
  cases hrec; cases hc
  exact ⟨r, l, x, b, hr, hl, hrun, rfl⟩

theorem publicWords_costs (input : Vector UInt8 32) : Costs (publicWords input) ⟨4 * 438, 0, 0⟩ := by
  unfold publicWords
  refine costs_le (vector_mapM (k := ⟨438, 0, 0⟩) _ fun k ↦ ?_) (by sizes_le)
  count_auto

theorem sponge_new_costs (iv : LeanVM.Protocol.Digest256) (input : Digest) :
    costs (Sponge.new iv input) ⟨0, 1, 0⟩ fun s ↦ s.pending = [] := by
  unfold Sponge.new
  exact costs_le (costs_bind (vector_mapM iv constant_costs) fun ws ↦ Counted.bind (keccak_costs _) fun st _ ↦
    Counted.pure rfl) (by sizes_le)

theorem transcript_new_costs (proof : List UInt8) (iv : LeanVM.Protocol.Digest256) (input : Digest) :
    costs (Transcript.new proof iv input) ⟨0, 1, 0⟩ Ready := by
  unfold Transcript.new
  exact costs_le (Counted.bind (sponge_new_costs iv input) fun s hs ↦ Counted.pure (by simp [Ready, hs]))
    (by sizes_le)

private theorem fuseAt_size (m : Proof.Products) (p : Array Bool) (u : Array Nat) (gs : Array (Option Gate)) (i : Nat) :
    (Proof.fuseAt m p u gs i).size = gs.size := by
  unfold Proof.fuseAt
  dsimp only
  split
  · split
    · simp [Proof.combine]
    · split <;> simp [Proof.combine]
  · rfl

theorem fuse_size_le (c : Circuit) (p : Array Bool) : (fuse c p).size ≤ c.gates.size := by
  rw [Proof.fuse_fold]
  refine Nat.le_trans Array.size_filterMap_le (Nat.le_of_eq ?_)
  have step : ∀ (is : List Nat) (gs : Array (Option Gate)),
      (is.foldl (Proof.fuseAt (Proof.productMap c) p (uses c p.size)) gs).size = gs.size := by
    intro is; induction is with
    | nil => intro gs; rfl
    | cons i is ih => intro gs; rw [List.foldl_cons, ih, fuseAt_size]
  rw [step, Array.size_map]

theorem live_size_le (c : Circuit) (p : Array Bool) : (live c p).size ≤ c.gates.size := by
  simpa using (Proof.live_sublist c p).length_le

private theorem finish_circuit (b : Builder) : ∃ (f : Word → Word) (n : Nat) (pins : Array (Word × UInt64)),
    b.finishWithWires.circuit = { renumber (Proof.prepare b).body f with cells := n, constants := pins } :=
  ⟨_, _, _, rfl⟩

theorem renumber_shuffles (c : Circuit) (f : Word → Word) :
    (renumber c f).shuffles.toList.map (fun s ↦ (s.src.length, s.dst.length)) =
      c.shuffles.toList.map (fun s ↦ (s.src.length, s.dst.length)) := by
  simp [renumber, Function.comp_def]

/-- The compaction keeps the calls and the shuffles and removes gates. -/
theorem finish_sizes (b : Builder) (hb : Balanced b) :
    b.finishWithWires.circuit.permutations.size = b.circuit.permutations.size ∧
      b.finishWithWires.circuit.gates.size ≤ b.circuit.gates.size ∧
      (b.finishWithWires.circuit.shuffles.toList.map (·.src.length)).sum =
        (b.circuit.shuffles.toList.map (·.src.length)).sum ∧
      (b.finishWithWires.circuit.shuffles.all fun s ↦ s.src.length = s.dst.length) = true := by
  obtain ⟨f, n, pins, h⟩ := finish_circuit b
  have lengths := (renumber_shuffles (Proof.prepare b).body f).trans (renumber_shuffles b.circuit _)
  have sums := congrArg (fun l ↦ (l.map Prod.fst).sum) lengths
  simp only [List.map_map, Function.comp_def] at sums
  rw [h]
  refine ⟨by simp [renumber, Proof.prepare], ?_, sums, ?_⟩
  · simp only [renumber, Array.size_map, Proof.prepare]
    exact Nat.le_trans (fuse_size_le _ _) (Nat.le_trans (live_size_le _ _) (by simp))
  · simp only [Array.all_eq_true_iff_forall_mem]
    intro s hs
    have mem : (s.src.length, s.dst.length) ∈ b.circuit.shuffles.toList.map (fun s ↦ (s.src.length, s.dst.length)) := by
      rw [← lengths]; exact List.mem_map.mpr ⟨s, Array.mem_toList_iff.mpr hs, rfl⟩
    obtain ⟨t, ht, eq⟩ := List.mem_map.mp mem
    simp only [Prod.mk.injEq] at eq
    simpa [← eq.1, ← eq.2] using hb t (Array.mem_toList_iff.mp ht)


theorem recording_costs (code : List K) (l : LeanVM.Protocol.Verifier.Layout) (r : Universal.Range) (input : Vector
                                                                                                      UInt8 32)
    (proof : List UInt8) {walkSizes whirSizes : Sizes} {P : Universal.WalkResult → Prop}
    (hwalk : ∀ ws, costs (Universal.walk l r ws) walkSizes P)
    (hwhir : ∀ w, P w → Costs (Universal.Whir.verifyWhir Universal.Merkle.openings w.opening) whirSizes) :
    Costs (record code l r input proof) (⟨4 * 438, 1, 0⟩ + walkSizes + whirSizes) := by
  unfold record
  exact costs_le (costs_bind (publicWords_costs input) fun ws ↦ Counted.bind (transcript_new_costs _ _ ws)
    fun t ht ↦ Counted.bind (hwalk ws t ht) fun w hw ↦ Counted.bind (hwhir w.1 hw.2 w.2 hw.1) fun _ _ ↦
      Counted.pure trivial) (by sizes_le)

theorem powers_length (base : Val) (count : Nat) :
    costs (powers base count) (count • ⟨3, 0, 0⟩) fun xs ↦ xs.length = count := by
  simp only [powers, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  refine costs_le (Counted.bind (costs_forIn_index _ (I := fun i (b : Val × Array Val) ↦ b.2.size = i)
    (n := ⟨3, 0, 0⟩) (fun i _ b _ _ hb ↦ ?_) rfl) fun b hb ↦ Counted.pure (by simpa using hb)) (by sizes_le)
  exact costs_le (Counted.bind (mul_costs _ _) fun _ _ ↦ Counted.pure ⟨_, rfl, by simp [hb]⟩) (by sizes_le)

theorem mask_length (o : OneHot) :
    costs o.mask (o.entries.length • ⟨1, 0, 0⟩) fun m ↦ m.length = o.low + (o.entries.length - 1) := by
  unfold OneHot.mask
  refine costs_le (Counted.bind (costs_foldlM_index _ (I := fun i (b : List Val × Val) ↦ b.1.length = i)
    (n := ⟨1, 0, 0⟩) (fun i b _ _ _ hb ↦ ?_) rfl) fun b hb ↦ Counted.pure (by simp [hb])) (by sizes_le)
  exact Counted.bind (add_costs _ _) fun _ _ ↦ Counted.pure (by simp [hb])

/-- The OOD sample has one coordinate for each mask entry of the stack log. -/
theorem readOod_costs (stack : OneHot) :
    costs (Universal.readOod stack)
      (stack.entries.length • ⟨1, 0, 0⟩ + (stack.low + (stack.entries.length - 1)) • ⟨89, 1, 0⟩ + ⟨4, 1, 0⟩)
      fun r ↦ ∀ x, Costs (r.1 x) ((stack.low + (stack.entries.length - 1)) • ⟨5, 0, 0⟩) := by
  unfold Universal.readOod
  exact costs_le (Counted.bind (lift_costs (mask_length stack)) fun m hm ↦
    Counted.bind (costs_mapM_length m hm fun _ _ ↦ switched_costs sample_costs trivial fun x ↦ muxVal_costs _ x _)
      fun z hz ↦ Counted.bind nextScalar_costs fun _ _ ↦
        Counted.pure fun x ↦ eqEval_costs z x (Nat.le_of_eq hz.1))
    (by sizes_le)

theorem liftM_walk {α : Type} (f : Walk α) : (liftM f : Walk α) = f := rfl

theorem exposeWalk_costs (v : Val) : Costs (m := Walk) (do
    let limbs ← liftM v.limbs
    for w in limbs do liftM (Word.expose w)
    return limbs) ⟨1, 0, 0⟩ := by
  refine costs_le (costs_bind (lift_costs (limbs_costs v)) fun limbs ↦ costs_bind (?_ : Costs (m := Walk)
    (forIn limbs PUnit.unit fun w _ ↦ do liftM (Word.expose w); pure (ForInStep.yield PUnit.unit)) 0) fun _ ↦
      costs_pure _) (by sizes_le)
  rcases limbs with ⟨xs, h⟩
  rw [Vector.forIn_mk, ← Array.forIn_toList]
  exact costs_le (costs_forIn_le (n := 0) _ _ (Nat.le_refl _) fun w _ _ ↦ costs_bind (lift_costs (expose_costs w))
    fun _ ↦ costs_pure _) (by sizes_le)

/-- The gates of the bus balance grow with the bus depth. -/
theorem busBalance_mono {l : LeanVM.Protocol.Verifier.Layout} {depth width heights selectors degree : Nat} {select :
                                                                                                             Sizes}
    (h : depth ≤ 30) :
    busBalanceCost l depth width heights select selectors degree ≤
      busBalanceCost l 30 width heights select selectors degree := by
  have table : ∀ a < 15, (gkrCost a).gates ≤ (gkrCost ((30 + 1) / 2 - 1)).gates ∧
      (gkrCost a).calls ≤ (gkrCost ((30 + 1) / 2 - 1)).calls ∧
      (gkrCost a).records ≤ (gkrCost ((30 + 1) / 2 - 1)).records := by decide
  obtain ⟨g₁, g₂, g₃⟩ := table ((depth + 1) / 2 - 1) (by omega)
  have prod : heights * (width + 12 * depth + 4) ≤ heights * (width + 12 * 30 + 4) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold busBalanceCost
  sizes_le

/-- The sizes of the walk. They are the sums of the announced sizes, the placements, the bus balance, the table
sumcheck, the Keccak claims and reduction, the ring switch and the batching of the stacked claims. -/
def walkCost (h : Nat) (read place bus table : Sizes) : Sizes :=
  read + place + bus + ((LeanVM.Protocol.Verifier.tables.map (·.nConstraints)).sum + 3) • ⟨3, 0, 0⟩ + table +
    Verifier.keccakWordBits • ⟨5, 1, 0⟩ + 2 ^ Verifier.keccakWordBits • ⟨4, 0, 0⟩ + ⟨18432, 0, 0⟩ +
    (LeanVM.Protocol.Verifier.keccakOutputWords + LeanVM.Protocol.Verifier.keccakInputWords) • ⟨4, 0, 0⟩ +
    keccakCost h +
    ⟨8 + 32 + 31 * 89 + 4 + 5 + 12 + 5 + 15 + 9200 + 34 + 1 + 5 + 512 * 7, 2 + 31 + 1 + 1 + 1 + 16 + 1, 0⟩

/-- The walk adds at most the sum of its phases. The stacking, the placements and their steps enter through their
bounds, with the shapes `Shape` and `Placed` that their lemmas keep. -/
theorem walk_costs (l : LeanVM.Protocol.Verifier.Layout) (r : Range) (input : Digest) {read place select atSize above
                                                                                        on : Sizes}
    {Q : Whir.Ladder → Prop} {Shape : Stacking → Prop} {Placed : Placements → Prop}
    {selectors : Nat}
    (hread : costs (readAnnounced l r) read fun x ↦ Shape x.1.stacking ∧ Q x.1.ladder ∧
      x.1.memory.entries.length ≤ 32 ∧ x.1.heights.length = LeanVM.Protocol.Verifier.tables.length ∧
      ∀ h ∈ x.1.heights, h.entries.length ≤ 32 ∧ h.high ≤ 30)
    (hshape : ∀ s, Shape s → s.stack.low + (s.stack.entries.length - 1) ≤ 31 ∧ s.stack.entries.length ≤ 32 ∧
      s.depth.high ≤ 30)
    (hplace : ∀ s, Shape s → costs (Placements.new s l) place Placed)
    (hselect : ∀ side (point : List Val) p, Placed p → point.length ≤ 30 →
      costs ((Placements.busSelectors side point).run p) select
        fun r ↦ Placed r.2 ∧ r.1[0].length ≤ selectors ∧ r.1[1].length ≤ selectors)
    (hat : ∀ p (x : List Val), Placed p → x.length ≤ 30 → costs (p.atStack x) atSize fun shared ↦ shared.point = x)
    (habove : ∀ p (shared : At), Placed p → shared.point.length ≤ 30 → Costs (p.above LeanVM.Protocol.Verifier.qkeccak
                                                                               shared) above)
    (hon : ∀ p claims (shared : At), Placed p → claims.length ≤ 510 → shared.point.length ≤ 30 →
      Costs (p.onStack claims shared) on)
    (hblocks : BlocksWithin l 2) :
    costs (Universal.walk l r input)
      (walkCost l.tableLogHeights[LeanVM.Protocol.Verifier.opKeccak]! read place
        (busBalanceCost l 30 32 LeanVM.Protocol.Verifier.tables.length select selectors 2)
        (tableCost LeanVM.Protocol.Verifier.tables LeanVM.Protocol.Verifier.tables.length 30 32 (formsBound l) 2 3))
      fun w ↦ Q w.opening.ladder ∧
      ∀ x : List Val, x.length ≤ 30 → Costs (w.opening.basis x)
        (atSize + above + ringWeightCost l.tableLogHeights[LeanVM.Protocol.Verifier.opKeccak]! + ⟨3, 0, 0⟩ + on + ⟨155,
                                                                                                                    0,
                                                                                                                        0⟩ +
          512 • ⟨4, 0, 0⟩) := by
  unfold Universal.walk
  apply costs_le
  apply Counted.bind hread
  rintro ⟨counts, rows⟩ ⟨hs, hq, hmemory, hlength, hheights⟩
  dsimp only at hs hq hmemory hlength hheights ⊢
  obtain ⟨hstack, hentries, hdepth⟩ := hshape _ hs
  apply Counted.bind (lift_costs (hplace _ hs))
  rintro placements hp
  apply costs_bind nextDigest_costs
  rintro root
  apply Counted.bind (costs_le (readOod_costs _) (k := ⟨32 + 31 * 89, 31, 0⟩ + ⟨4, 1, 0⟩) (by sizes_le))
   
  rintro ⟨oodWeight, oodValue⟩ hood
  replace hood : ∀ x, Costs (oodWeight x) ⟨155, 0, 0⟩ := fun x ↦ costs_le (hood x) (by sizes_le)
  apply Counted.bind (costs_le (verifyBusBalance_costs l counts placements rows input (width := 32) hp hblocks hmemory
    (fun h hh ↦ (hheights h hh).1) (select := select) (selectors := selectors)
    fun side point pl hv hlen ↦ Counted.mono (hselect side point pl hv (by omega)) (Sizes.le_refl _)
      fun _ h ↦ ⟨h.2.1, h.2.2, h.1⟩)
    (k := busBalanceCost l 30 32 LeanVM.Protocol.Verifier.tables.length select selectors 2)
    (by rw [← hlength]; exact busBalance_mono hdepth))
  rintro bus hbus
  obtain ⟨hpoint, hbytecode, -, hforms⟩ := hbus
  apply Counted.bind sample_costs
  rintro xiBase _
  apply Counted.bind (lift_costs (powers_length _ _))
  rintro xi hxi
  simp only [List.splitAt_eq]
  apply Counted.bind (lift_costs (dot_costs _ _ (k := 3) (by simp [hxi])))
  rintro target₀ _
  apply Counted.bind (costs_le (tableSumcheck_costs LeanVM.Protocol.Verifier.tables counts bus.forms _ bus.point
                                 target₀
    (rounds := 30) (entries := 32) (fun h hh ↦ ⟨(hheights h hh).2, (hheights h hh).1⟩) hforms)
    (by rw [hlength, List.length_drop, hxi, Nat.add_sub_cancel_left]; exact Sizes.le_refl _))
  rintro ev hev
  apply Counted.bind sample_costs
  rintro c _
  apply Counted.bind (costs_forIn_le (n := ⟨5, 0, 0⟩) _ _ (k := 3) (by simp) fun ⟨⟨a, b⟩, col⟩ _ _ ↦
    costs_le (Counted.bind (lift_costs (multilinearEval_costs [a, b] [c] (k := 2) (l := 1) (by simp) (by simp)))
      fun _ _ ↦ Counted.pure trivial) (by sizes_le))
  rintro claims _
  split
  rename_i height _
  apply Counted.bind (keccakClaims_costs _ _ (P := fun _ ↦ True) fun ws hws ↦ outputWeights_costs ws hws)
   
  rintro ⟨⟨out, ov⟩, ins, iv⟩ _
  dsimp only
  apply Counted.bind (verifyKeccak_costs height l.tableLogHeights[LeanVM.Protocol.Verifier.opKeccak]! _ _ _ _ _)
   
  rintro ⟨kpt, slices⟩ ⟨hhigh, hkpt, hslices⟩
  dsimp only at hhigh hkpt hslices ⊢
  apply Counted.bind (ringSwitch_costs kpt slices height (by omega) hslices)
  rintro ⟨target₁, weight⟩ hring
  dsimp only
  rw [liftM_walk]
  apply Counted.bind (costs_mapM_le (n := ⟨1, 0, 0⟩) _ (k := 34)
    (by rw [hbytecode]; simp only [LeanVM.Protocol.Verifier.busBits]; omega) fun v _ ↦ exposeWalk_costs v)
   
  rintro bytecodePoint _
  apply Counted.bind (exposeWalk_costs _)
  rintro bytecodeValue _
  apply Counted.bind (guard_walk _)
  rintro _ hvalues
  apply Counted.bind sample_costs
  rintro scaleBase _
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
              LeanVM.Protocol.Verifier.maxStackedClaims]
    at hvalues
  apply Counted.bind (costs_le (lift_costs (powers_length _ _)) (k := 512 • ⟨3, 0, 0⟩)
    (Sizes.smul_le_smul_right _ (by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]; omega)))
  rintro scales hscales
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at hscales
  apply Counted.bind (lift_costs (dot_costs scales _ (k := 512) (by omega)))
  rintro target _
  apply Counted.pure
  refine ⟨hq, fun x hx ↦ ?_⟩
  refine costs_le (Counted.bind (hat _ x hp hx) fun shared hshared ↦
    costs_bind (habove _ shared hp (by rw [hshared]; exact hx)) fun _ ↦ costs_bind (hring x) fun _ ↦
      costs_bind (mul_costs _ _) fun _ ↦ costs_bind (hon _ _ shared hp (by omega) (by rw [hshared]; exact hx))
        fun _ ↦ costs_bind (hood x) fun _ ↦ dot_costs scales _ (k := 512) (by omega)) (by rw [hhigh]; sizes_le)
  · exact Counted.bind (keccakClaims_costs _ _ (P := fun _ ↦ True) fun ws hws ↦ outputWeights_costs ws hws)
      fun _ _ ↦ failure_walk
  unfold walkCost
  sizes_le

/-- The sizes of the WHIR verification at the worst ladder, without the basis. -/
def whirBound : Sizes := ⟨1250000, 11000, 15000⟩

/-- A ladder of some list lengths `s` whose WHIR verification fits `whirBound`. -/
def LadderOk (ladder : Whir.Ladder) : Prop :=
  ∃ s, LadderFits ladder s ∧ (∀ l ∈ s.levels, 0 < l.low ∧ 1 ≤ l.queries) ∧ s.high ≤ 30 ∧ s.lanes ≤ 64 ∧
    whirCost s openBound 0 (closeBound s 7000) ≤ whirBound ∧ ∀ c ∈ ladder.configs.flatten, poolNodes c ≤ 7000

theorem openingCost_mono {q q' h h' m m' w w' : Nat} {fold : Sizes} (hq : q ≤ q') (hh : h ≤ h') (hm : m ≤ m')
    (hw : w ≤ w') : openingCost q h m w fold ≤ openingCost q' h' m' w' fold := by
  obtain ⟨g₁, g₂, g₃⟩ := hashCost_mono hw
  unfold openingCost
  simp only [Sizes.le_def, Sizes.add_gates, Sizes.add_calls, Sizes.add_records, Sizes.smul_gates, Sizes.smul_calls,
    Sizes.smul_records]
  exact ⟨Nat.add_le_add (Nat.mul_le_mul hq (by omega)) (by omega),
    Nat.add_le_add (Nat.mul_le_mul hq (by omega)) (by omega), Nat.add_le_add (Nat.mul_le_mul hq (by omega)) (by omega)⟩

theorem sum_take_succ {α : Type} (f : α → Nat) {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    ((l.take (i + 1)).map f).sum = ((l.take i).map f).sum + f a := by
  simp [List.take_add_one, h]

theorem sum_take_le_succ {α : Type} (f : α → Nat) (l : List α) (i : Nat) :
    ((l.take i).map f).sum ≤ ((l.take (i + 1)).map f).sum := by
  cases h : l[i]? with
  | none => simp [List.take_add_one, h]
  | some a => rw [sum_take_succ f h]; omega

theorem sum_le_of_getElem? {α β : Type} (f : α → Nat) (g : β → Nat) :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      (∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → f x ≤ g y) → (xs.map f).sum ≤ (ys.map g).sum
  | [], [], _, _ => by simp
  | x :: xs, y :: ys, hl, h => by
    simp only [List.map_cons, List.sum_cons]
    have := h 0 x y rfl rfl
    have := sum_le_of_getElem? f g (xs := xs) (ys := ys) (by simpa using hl) fun i a b ha hb ↦ h (i + 1) a b ha hb
    omega
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- The WHIR verification of a ladder of `LadderOk` with a basis of at most `basis`. -/
theorem whir_costs (opening : Universal.Opening) (hladder : LadderOk opening.ladder) {basis : Sizes}
    (hbasis : ∀ x : List Val, x.length ≤ 30 → Costs (opening.basis x) basis) :
    Costs (Whir.verifyWhir Merkle.openings opening) (whirBound + basis) := by
  obtain ⟨s, sized, lows, hhigh, hlanes, hcost, hnodes⟩ := hladder
  let inv : Nat → Merkle.Pool → Prop := fun n pool ↦ pool.gives.size ≤ ((s.levels.take n).map (·.queries)).sum
  refine costs_le (verifyWhir_costs Merkle.openings opening s sized lows inv (by simp [inv, Merkle.openings])
    (fun n pool h ↦ Nat.le_trans h (sum_take_le_succ _ _ n)) openBound ?_ (closeBound s 7000) ?_ basis
    fun x hx ↦ hbasis x (by omega)) ?_
  · intro i l pool tree positions rowWords fold hl hinv _ hpos hheights _ hleaf hrow hvalue hfold
    refine Counted.mono (open_costs pool tree positions rowWords fold hfold) ?_ fun r hr ↦ ?_
    · refine openingCost_mono hpos (by omega) (by omega) ?_
      have : 64 ≤ max 64 (3 * 2 ^ l.count) := Nat.le_max_left _ _
      omega
    · show r.2.gives.size ≤ _
      rw [sum_take_succ _ hl]; omega
  · intro pool sizes hinv hpool
    obtain ⟨units, hunits, hnew⟩ := Option.bind_eq_some_iff.mp hpool
    obtain ⟨-, -, rfl⟩ := sizes_new hnew
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.max?_mem hunits)
    have hunit : poolNodes c ≤ 7000 := hnodes c hc
    have hgives : pool.gives.size ≤ (s.levels.map (·.queries)).sum := by
      simp only [inv, List.take_length] at hinv; exact hinv
    have hentries : (opening.ladder.levels.map (·.queries.length)).sum ≤ (s.levels.map (·.queries)).sum :=
      sum_le_of_getElem? _ _ sized.1 fun i level l hlevel hl ↦ (sized.2.1 i level l hlevel hl).2.1
    refine costs_le (close_costs pool _) ?_
    simp only [closeCost, closeBound, sized.1]
    unfold poolNodes at hunit
    sizes_le
  · have := hcost
    simp only [whirCost, lastCost, whirBound] at this ⊢
    sizes_le

/-- A `mapM` of steps that return the values of `g` returns the `mapM` of `g`. -/
theorem mapM_option {α β : Type} {f : α → Build β} {g : α → Option β} (h : ∀ x, costs (f x) 0 fun y ↦ g x = some y) :
    ∀ xs : List α, costs (xs.mapM f) 0 fun ys ↦ xs.mapM g = some ys
  | [] => Counted.pure rfl
  | x :: xs => by
    rw [List.mapM_cons]
    exact costs_le (Counted.bind (h x) fun y hy ↦ Counted.bind (mapM_option h xs) fun ys hys ↦
      Counted.pure (by simp [List.mapM_cons, hy, hys])) (by sizes_le)

theorem new_empty (stack rate lanes : OneHot) {n : Sizes} {P : Whir.Ladder → Prop} :
    costs (Whir.Ladder.new stack rate lanes []) n P := by
  intro b x t _ run
  simp [Whir.Ladder.new, guard] at run

/-- The ladder of each stacking of `l` and each rate from 1 to 4 fits `LadderOk`. -/
theorem ladderOf_costs (l : LeanVM.Protocol.Verifier.Layout) : LadderCosts l ⟨210000, 0, 0⟩ LadderOk := by
  intro s rate hs hlow hhigh
  unfold ladderOf
  simp only [hlow, hhigh, Nat.add_sub_cancel]
  refine costs_le (n := 0 + ⟨210000, 0, 0⟩) (Counted.bind (mapM_option (g := fun k ↦ (List.range' 1 4).mapM
    fun r ↦ do return (⟨k, ← LeanVM.Parameters.Whir.ladder k r⟩ : Whir.Config)) (fun k ↦ mapM_option (fun r ↦
      Counted.bind (option_eq (LeanVM.Parameters.Whir.ladder k r)) fun x hx ↦ Counted.pure (by rw [hx]; rfl)) _) _)
    fun configs hconfigs ↦ ?_) (by sizes_le)
  by_cases hne : configs = []
  · subst hne; exact new_empty _ _ _
  obtain ⟨hnodes, t, hsizes, hlows, hhigh', hcost, hlanes, hnew⟩ := ladder_bounds hs.2.1 hne hconfigs
  exact costs_le (Counted.mono (new_costs s.stack rate s.lanes configs (n := 64) hs.2.2.2.1
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hlow]; exact hsizes)) (Sizes.le_refl _) fun ladder ⟨hfits, hconf⟩ ↦
      ⟨t, hfits, hlows, hhigh', hlanes, hcost, hconf ▸ hnodes⟩) hnew

/-- The sizes of the recording at the Keccak height `h`. They are the sizes of the front, of the walk and of the WHIR
verification with the basis. -/
def recordBound (h : Nat) : Sizes :=
  ⟨4 * 438, 1, 0⟩ +
    walkCost h (announcedCost + (⟨48696, 0, 0⟩ + ⟨210000, 0, 0⟩)) ⟨52240, 0, 0⟩ ⟨157932, 1754, 0⟩ ⟨17245, 384, 0⟩ +
    (whirBound + (atCost 11 11 30 + weightCost 30 + ringWeightCost h + ⟨3, 0, 0⟩ + 510 • claimCost 30 + ⟨155, 0, 0⟩ +
      512 • ⟨4, 0, 0⟩))

/-- The recording of the circuit of a program of at most `2^27` instructions fits `recordBound` at a Keccak height up
to 30. -/
theorem circuit_builder (hlog : p.logSize ≤ 27) (hc : circuit (bytecodeWords p) cap = some (c, e)) :
    ∃ b h, h ≤ 30 ∧ c = b.finishWithWires.circuit ∧ Balanced b ∧ sizesOf b ≤ recordBound h := by
  obtain ⟨r, l, x, b, hr, hl, hrun, rfl⟩ := circuit_record hc
  have hb := layout_bounds hlog hr hl
  obtain ⟨hnc, htables, -⟩ := tables_bounds
  have hlen : LeanVM.Protocol.Verifier.opKeccak < l.tableLogHeights.length := by rw [hb.heightsLength, htables]; decide
  have hkeccak : l.tableLogHeights[LeanVM.Protocol.Verifier.opKeccak]! ≤ 30 := by
    rw [getElem!_pos l.tableLogHeights _ hlen]; exact hb.heights _ (List.getElem_mem hlen)
  have hwalk (ws : Digest) := costs_le (walk_costs l r ws (Shape := StackingShape l) (Placed := PlacementsShape l)
    (selectors := 60) (costs_le (readAnnounced_costs l r (ladderOf_costs l) hb.range hb.stackLog
      (by have := hb.logBytecode; omega)) (k := announcedCost + (⟨48696, 0, 0⟩ + ⟨210000, 0, 0⟩))
      (by have := hb.stacking; sizes_le))
    (fun s hs ↦ by obtain ⟨h₁, h₂, h₃, -⟩ := hs; simp only [OneHot.high] at h₂; omega)
    (fun s hs ↦ costs_le (placements_new_costs s l hs ⟨hb.columns, hb.pushSide, hb.countSide⟩) hb.placements)
    (fun side point pl hp hk ↦ Counted.mono (busSelectors_costs l pl side point hp hk) (hb.bus 30 (Nat.le_refl _))
      fun _ h ↦ ⟨h.1, Nat.le_trans h.2.1 hb.sideLength, Nat.le_trans h.2.2 hb.sideLength⟩)
    (fun pl x hp hk ↦ costs_le (atStack_costs l pl x hp hk)
      (by have := hb.groups; have := hb.kappas; simp only [atCost]; sizes_le) (k := atCost 11 11 30))
    (fun pl shared hp hk ↦ above_costs l pl _ shared hp hk)
    (fun pl claims shared hp hc hk ↦ onStack_costs l pl claims shared hp hc hk) hb.blocks)
    (k := walkCost l.tableLogHeights[LeanVM.Protocol.Verifier.opKeccak]! (announcedCost + (⟨48696, 0, 0⟩ + ⟨210000, 0,
                                                                                                             0⟩))
      ⟨52240, 0, 0⟩ ⟨157932, 1754, 0⟩ ⟨17245, 384, 0⟩)
    (by unfold walkCost; have := hb.balance; have := hb.table; sizes_le)
  obtain ⟨hle, hbal, -⟩ := recording_costs _ l r _ _ hwalk (fun w hw ↦ whir_costs w.opening hw.1 hw.2)
    balanced_empty hrun
  obtain ⟨g, k, n⟩ := hle
  exact ⟨b, _, hkeccak, rfl, hbal, Nat.le_trans g (Nat.le_of_eq (Nat.zero_add _)),
    Nat.le_trans k (Nat.le_of_eq (Nat.zero_add _)), Nat.le_trans n (Nat.le_of_eq (Nat.zero_add _))⟩

/-- The circuit of a program of at most `2^27` instructions has at most `2^16` Keccak-f calls and `2^19` shuffle
records, and the two sides of each shuffle have one length. -/
theorem circuit_sizes (hlog : p.logSize ≤ 27)
    (hc : circuit (bytecodeWords p) cap = some (c, e)) :
    c.permutations.size ≤ 2 ^ 16 ∧ (c.shuffles.toList.map (·.src.length)).sum ≤ 2 ^ 19 ∧
      (c.shuffles.all fun s ↦ s.src.length = s.dst.length) = true := by
  obtain ⟨b, h, hh, rfl, hbal, -, hcalls, hrecs⟩ := circuit_builder hlog hc
  obtain ⟨hperm, -, hrecords, hall⟩ := finish_sizes b hbal
  rw [hperm, hrecords]
  refine ⟨Nat.le_trans hcalls ?_, Nat.le_trans hrecs ?_, hall⟩ <;> clear hcalls hrecs <;> revert hh <;>
    revert h <;> decide +kernel

/-- The circuit of a program of at most `2^27` instructions has at most `2^22` gates. -/
theorem circuit_gates (hlog : p.logSize ≤ 27) (hc : circuit (bytecodeWords p) cap = some (c, e)) :
    c.gates.size ≤ 2 ^ 22 := by
  obtain ⟨b, h, hh, rfl, hbal, hgates, -⟩ := circuit_builder hlog hc
  refine Nat.le_trans (finish_sizes b hbal).2.1 (Nat.le_trans hgates ?_)
  clear hgates; revert hh; revert h; decide +kernel

end VerifierCircuit.Count

end
