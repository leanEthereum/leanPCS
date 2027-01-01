module

public import VerifierCircuit.Proof.AsmUWalkChecked
public import VerifierCircuit.Proof.AsmUAfterOodBus
public import VerifierCircuit.Proof.AsmUAfterOodKeccak
public import VerifierCircuit.Proof.WalkConstruct

/-! # The honest walk of a range after the out-of-domain sample

Where the hints read the class `c` of the range, its placements and its out-of-domain claim, the rest of the walk
(`afterOodU`) replays the stock front program of the class after its out-of-domain sample (`afterOodU_forwardOn`). It
runs in the three parts of `afterOodU_split`: the bus, the table sumcheck and the public claims
(`frontClaimsU_forward`), the Keccak reduction and the ring switch (`keccakRingU_forwardOn`), and the batch
(`batchTailU_forward`). The replay reads only the bytecode claim, so the batch needs the values of the stacked claims
and not the weights of the basis.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables opKeccak)

private theorem liftVector {n : Nat} (e : Vector Word n) {β : Type} (init : β) (f : Word → β → Build (ForInStep β)) :
    (liftM (forIn e init f) : Walk β) = forIn e init (fun x b => liftM (f x b)) := by
  change (liftM (forIn e.toArray init f) : Walk β) = forIn e.toArray init _
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  exact lift_forIn ..

private theorem claimReads_values {w : Word → UInt64} {cs : List ColumnClaim} {ds : List
                                                                                LeanVM.Protocol.Verifier.ColumnClaim}
    (h : List.Forall₂ (ClaimReads w) cs ds) : cs.map (fun c => eval w c.value) = ds.map (·.value) := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h.2.2, ih]

/-- Where the placements read as those of the stock layout `lc`, the bus, the claims, the ring target and the
out-of-domain value read as the stock ones, the end of the walk of a range replays the stock batch to a boundary with
the bytecode claim of the bus. -/
theorem batchTailU_forward {s : Builder} (t : Transcript) (lc : Layout) (rate : Nat) (counts : Universal.Counts)
    (placements : Universal.Placements) (root : Digest) (bus : BusResult) (claims : List ColumnClaim)
    (ring : Val × Weight) (ood : StackClaim) (stockBus : LeanVM.Protocol.Verifier.BusResult)
    (ds : List LeanVM.Protocol.Verifier.ColumnClaim) (stockRing : E × (List E → E)) (oodStock :
                                                                                      LeanVM.Protocol.Verifier.StackClaim)
    (hb : BusBound bus s) (hcl : ColumnsBound claims s) (hring : ValBound ring.1 s) (hood : ValBound ood.2 s)
    (named : ∀ w, Agrees w s → (∃ value, PlacementsReads w value placements lc) ∧ BusMatchesU w bus stockBus ∧
      List.Forall₂ (ClaimReads w) claims ds ∧ eval w ring.1 = stockRing.1 ∧ eval w ood.2 = oodStock.2) :
    ForwardU s t (batchTailU counts placements root bus claims ring ood)
      (stockBatchTail lc rate stockBus ds stockRing oodStock) (fun _ _ => True)
      (fun w res cut => cut.claim = ⟨res.bytecodePoint.map (readExt w), readExt w res.bytecodeValue⟩) := by
  obtain ⟨target, weight⟩ := ring
  obtain ⟨oodWeight, oodValue⟩ := ood
  let kept := claims.filter (placements.commits ·.column)
  let values := [target] ++ kept.map (·.value) ++ [oodValue]
  have grouped : batchTailU counts placements root bus claims (target, weight) (oodWeight, oodValue) = (do
      let bp ← (liftM (bus.bytecodePoint.mapM bytecodeExpose) : Walk (List Ext))
      let bv ← (liftM (bytecodeExpose bus.bytecodeValue) : Walk Ext)
      let q ← stackBatchU values (basisParts placements weight kept oodWeight)
      pure ⟨⟨root, counts.ladder, q.1, q.2⟩, bp, bv⟩) := by
    simp only [batchTailU, stackBatchU, basisParts, bytecodeExpose, walk_lift_map, liftVector, liftM_bind, liftM_pure,
      bind_assoc, pure_bind]
    rfl
  let stack := LeanVM.Protocol.Verifier.ringSwitchClaim lc stockRing.1 stockRing.2 :: ds.filterMap (·.onStack lc) ++
                [oodStock]
  have hv (w : Word → UInt64) (hw : Agrees w s) : values.map (eval w) = stack.map Prod.snd := by
    obtain ⟨⟨value, reads⟩, -, rel, ringValue, oodRead⟩ := named w hw
    obtain ⟨keptReads, onStack⟩ := commits_filter reads rel
    have middle : kept.map (fun c => eval w c.value) = _ := claimReads_values keptReads
    simp only [values, stack, onStack, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      ringValue, oodRead, List.singleton_append, middle]
    rfl
  have hc : ListBound values s := by
    intro v hv'
    simp only [values, List.mem_append, List.mem_singleton, List.mem_map] at hv'
    rcases hv' with (rfl | ⟨c, hc', rfl⟩) | rfl
    · exact hring
    · exact (hcl c (List.mem_of_mem_filter hc')).2
    · exact hood
  rw [grouped]
  unfold stockBatchTail
  refine (ForwardU.lift (bus.bytecodePoint.mapM bytecodeExpose) stockBus.bytecodePoint
    (R := fun w es y => es.map (readExt w) = y)
    (fun hs => Replay.listMap bus.bytecodePoint hs (fun h e => h.lift e) (P := Bounded)
      (fun v hit z hz bz => (bytecodeExpose_replay hz v (valBound_grow (hb.bytecodePoint v hit) bz)).imp
        fun _ _ _ _ h => h.1))
    fun w base hw => (Reads.mapList (eval w) (readExt w) (bytecodeExpose_reads w base) bus.bytecodePoint).imp
      fun _ h => h.trans (named w hw).2.1.bytecodePoint).recordValue fun bp u b pre _ vbp => ?_
  refine (ForwardU.lift (bytecodeExpose bus.bytecodeValue) stockBus.bytecodeValue (R := fun w e y => readExt w e = y)
    (fun hs => (bytecodeExpose_replay hs _ (valBound_grow hb.bytecodeValue pre.size)).imp fun _ _ _ _ h => h.1)
    fun w base hw => (bytecodeExpose_reads w base _).imp
      fun _ h => h.trans (named w (pre.agrees w hw)).2.1.bytecodeValue).recordValue fun bv u' b' pre' _ vbv => ?_
  have back := pre.trans pre'
  refine (stackBatchU_forwardAt u' 0 1 values (basisParts placements weight kept oodWeight) stack
    (listBound_grow hc back.size) (fun w hw => hv w (back.agrees w hw))
    fun w _ xs y hy hl hx => absurd (hy.1.trans_eq hx) (by omega)).bind fun q v e y pre'' _ _ => ?_
  exact ForwardU.pure _ _ trivial fun w hw => by
    rw [← vbp w (pre'.agrees w (pre''.agrees w hw)), ← vbv w (pre''.agrees w hw)]

/-- The honest walk of a range after the out-of-domain sample. Where the hints read the class `c` of the range, its
placements, the bits of its row counts and its out-of-domain value, the walk replays the stock program of the class
after its out-of-domain sample to a boundary with the bytecode claim of the walk. -/
theorem afterOodU_forwardOn {s : Builder} (t : Transcript) {code : List K} {r : Universal.Range} {l : Layout}
    (hl : r.layout code = some l) {c : Shape} {lc : Layout} {ns : List Nat} (has : r.has c = true)
    (fixed : c.layout code = some lc) (len : ns.length = tables.length) (classes : rowHeights ns = c.tableLogHeights)
    {counts : Universal.Counts} {placements : Universal.Placements} {rows : List (List Val)} {input : Digest}
    {digest : Digest256} (root : Digest) {ood : StackClaim} {oodStock : LeanVM.Protocol.Verifier.StackClaim}
    (reads : t.reads = true)
    (tops : ∀ o ∈ counts.heights, o.high ≤ counts.stacking.depth.high)
    (keccak : ∃ o, counts.heights[opKeccak]? = some o ∧ o.high = l.tableLogHeights[opKeccak]! ∧
      0 < o.entries.length)
    (hi : Bounded input s) (hcounts : CountsBound counts s) (hp : PlacementsBound placements s)
    (selectorsFit : SelectorsFit placements counts.stacking.depth.high) (hrows : ∀ row ∈ rows, ListBound row s)
    (hood : ValBound ood.2 s)
    (named : ∀ w, Agrees w s → input.map w = digest ∧ CountsRead w counts c lc ∧
      (∃ value, PlacementsReads w value placements (withRows lc ns)) ∧
      rows.map (List.map (eval w)) = List.zipWith (fun o n => padBits n o.high) counts.heights ns ∧
      eval w ood.2 = oodStock.2) :
    ForwardOnU s t (afterOodU l counts placements rows input root ood)
      (stockAfterOod (withRows lc ns) c.logInvRate digest oodStock) (fun _ _ => True)
      (fun w res cut => cut.claim = ⟨res.bytecodePoint.map (readExt w), readExt w res.bytecodeValue⟩) := by
  obtain ⟨-, heights, -, -⟩ := fixed_facts fixed
  rw [afterOodU_split, stockAfterOod_split]
  refine (frontClaimsU_forward t reads hl has fixed len classes tops hi hcounts hp selectorsFit hrows
    fun w hw => ⟨(named w hw).1, (named w hw).2.1, (named w hw).2.2.1, (named w hw).2.2.2.1⟩).onRecording.bindRun ?_
  rintro ⟨bus, ev, claims⟩ u b ⟨a, z, ds⟩ - pre ⟨hb, hev, widths, hcl⟩ front
  obtain ⟨o, ho, top, entries⟩ := keccak
  have heights' : (withRows lc ns).tableLogHeights = c.tableLogHeights := heights
  refine (keccakRingU_forwardOn u l (withRows lc ns) counts ev z o ho top entries
    (fun x hx => valBound_grow (hcounts.2.1 o (List.mem_of_getElem? ho) x hx) pre.size)
    (show 4 ≤ lc.tableLogHeights[opKeccak]! from fixed_keccak_height fixed) hev widths fun w hw => ?_).bindRun ?_
  · rw [heights']
    exact ⟨(forall₂_oneHotReads_iff_oneHotAt w _ _).mp (named w (pre.agrees w hw)).2.1.2.1, (front w hw).2.1,
      (front w hw).2.2.1⟩
  · rintro ring v d y - pre' hring ringRead
    have back := pre.trans pre'
    exact (batchTailU_forward v (withRows lc ns) c.logInvRate counts placements root bus claims ring ood a ds y
      oodStock (hb.grow pre'.size) (hcl.grow pre'.size) hring (valBound_grow hood back.size) fun w hw =>
        ⟨(named w (back.agrees w hw)).2.2.1, (front w (pre'.agrees w hw)).1, (front w (pre'.agrees w hw)).2.2.2,
          ringRead w hw, (named w (back.agrees w hw)).2.2.2.2⟩).onRecording

end VerifierCircuit.Proof
