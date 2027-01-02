module

public import VerifierCircuit.Proof.ComposeRowLayout
public import VerifierCircuit.Proof.BusGeometry
public import VerifierCircuit.Proof.WalkClaims

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout Placement Table tables columnKappas placementsOf globalColumnBases keccakSlot
  keccakVirtualColumns tableWidths qkeccakSlotBits)

private theorem block_le (K : List Nat) {c : Nat} (hc : c < K.length) (slot : keccakSlot c = none)
    (real : c ∉ keccakVirtualColumns) : K.getD c 0 ≤ (placementsOf K).2.1 := by
  unfold placementsOf; dsimp only
  apply le_max_of_le_right
  apply (stackOffsets_dimensions _).2
  exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨List.mem_range.mpr hc,by simp [slot,real]⟩,rfl⟩

theorem placed_size (K : List Nat) {c : Nat} {p : Placement} (hp : (placementsOf K).1[c]? = some (some p)) :
    c < K.length ∧ p.variableCount = K.getD c 0 ∧ (keccakSlot c = none → p.variableCount ≤ (placementsOf K).2.1) := by
  have entry := hp
  unfold placementsOf at entry; dsimp only at entry
  rw [List.getElem?_map,List.getElem?_zipIdx] at entry
  cases hk : K[c]? with
  | none => simp [hk] at entry
  | some k =>
    have hc : c < K.length := (List.getElem?_eq_some_iff.mp hk).1
    have get : K.getD c 0 = k := by simp [List.getD_eq_getElem?_getD,hk]
    simp only [hk,Option.map_some,Option.some.injEq,Nat.zero_add] at entry
    cases slot : keccakSlot c with
    | some s =>
      simp only [slot,Option.some.injEq] at entry
      subst p
      exact ⟨hc,get.symm,fun h => nomatch h⟩
    | none =>
      by_cases virtual : c ∈ keccakVirtualColumns
      · simp [slot,virtual] at entry
      · simp only [slot,virtual,ite_false,Option.some.injEq] at entry
        subst p
        exact ⟨hc,get.symm,fun _ => get ▸ block_le K hc slot virtual⟩

theorem placed_some (K : List Nat) {c : Nat} (hc : c < K.length) (slot : keccakSlot c = none)
    (real : c ∉ keccakVirtualColumns) : ∃ p, (placementsOf K).1[c]? = some (some p) := by
  unfold placementsOf; dsimp only
  simp [hc,slot,real]

private theorem flat_getD (ts : List Table) (g : Table → Nat) (i k : Nat) (hi : i < ts.length) (hk : k < ts[i].width) :
    (ts.flatMap fun t => List.replicate t.width (g t)).getD (((ts.map Table.width).take i).sum + k) 0 = g ts[i] := by
  induction ts generalizing i with
  | nil => cases hi
  | cons t ts ih =>
    cases i with
    | zero => simp_all [List.getD_eq_getElem?_getD,List.getElem?_append_left]
    | succ i =>
      have next := ih i (by simpa using hi) (by simpa using hk)
      simp only [List.getD_eq_getElem?_getD] at next ⊢
      simp only [List.flatMap_cons,List.map_cons,List.take_succ_cons,List.sum_cons,Nat.add_assoc]
      rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.add_sub_cancel_left,next]
      rfl

private theorem base_getD {t : Nat} (ht : t < tables.length) :
    globalColumnBases.getD t 0 = 6 + (tableWidths.take t).sum := by
  simp [globalColumnBases,List.getD_eq_getElem?_getD,ht,LeanVM.Protocol.Verifier.globalColumnCount]

theorem table_kappa (lm lb : Nat) (hs : List Nat) {t k : Nat} (ht : t < tables.length)
    (hk : k < tables[t].width) :
    (columnKappas lm lb hs).getD (globalColumnBases.getD t 0 + k) 0 = hs.getD t 0 := by
  have opcode : ∀ t (h : t < tables.length), tables[t].opcode = t := by decide
  have flat := flat_getD tables (fun x => hs.getD x.opcode 0) t k ht hk
  rw [opcode t ht] at flat
  rw [base_getD ht,← flat]
  simp only [columnKappas,List.getD_eq_getElem?_getD,Nat.add_assoc]
  rw [List.getElem?_append_right (by simp)]
  simp [tableWidths]

private theorem slot_kappa (lm lb : Nat) (hs : List Nat) {c s : Nat} (slot : keccakSlot c = some s)
    (hc : c < (columnKappas lm lb hs).length) : (columnKappas lm lb hs).getD c 0 = hs.getD 5 0 := by
  have five : 5 < tables.length := by decide
  have low : globalColumnBases.getD 5 0 ≤ c := by
    unfold keccakSlot at slot
    split at slot
    · assumption
    · contradiction
  have total : (tableWidths.take 5).sum + (tables[5]'(by decide)).width = tableWidths.sum := by decide +kernel
  have len : (columnKappas lm lb hs).length = 6 + tableWidths.sum := by
    simp only [columnKappas,List.length_append,List.length_cons,List.length_nil,List.length_flatMap,
      List.length_replicate,tableWidths]
  rw [base_getD five] at low
  have kappa := table_kappa lm lb hs five (k := c - globalColumnBases.getD 5 0) (by rw [base_getD five]; omega)
  rwa [Nat.add_sub_cancel' (base_getD five ▸ low)] at kappa

private theorem fixed_layout {sh : Shape} {code : List K} {l : Layout} (fixed : sh.layout code = some l) :
    l.placements = (placementsOf (columnKappas l.logMemory l.logBytecode l.tableLogHeights)).1 ∧
      l.stackLog = (placementsOf (columnKappas l.logMemory l.logBytecode l.tableLogHeights)).2.1 ∧ 1 ≤ l.logMemory := by
  obtain ⟨built,_⟩ := fixed_facts fixed
  unfold LeanVM.Protocol.Verifier.buildLayout at built
  split at built <;> try contradiction
  split at built <;> try contradiction
  rename_i ok
  cases built
  exact ⟨rfl,rfl,ok.2.1⟩

/-- A fixed layout places each column at its log-size inside the stack. -/
theorem fixed_placed {sh : Shape} {code : List K} {l : Layout} (fixed : sh.layout code = some l) {c : Nat}
    {p : Placement} (hp : l.placements[c]?.join = some p) :
    p.variableCount = (columnKappas l.logMemory l.logBytecode l.tableLogHeights).getD c 0 ∧
    p.variableCount ≤ l.stackLog := by
  obtain ⟨placements,stack,_⟩ := fixed_layout fixed
  let K := columnKappas l.logMemory l.logBytecode l.tableLogHeights
  rw [placements,Option.join_eq_some_iff] at hp
  obtain ⟨hc,size,block⟩ := placed_size K hp
  refine ⟨size,stack ▸ ?_⟩
  cases slot : keccakSlot c with
  | none => exact block slot
  | some s =>
    have top := block_le K (by simp [K,columnKappas] : 5 < K.length) (by decide) (by decide)
    rw [size,slot_kappa _ _ _ slot hc]
    exact (Nat.le_add_right _ qkeccakSlotBits).trans top

theorem placement_eq {l : Layout} {c : Nat} {p : Placement} (hp : l.placements[c]? = some (some p)) :
    l.placement c = p := by
  change (l.placements.getD c none).getD default = p
  rw [List.getD_eq_getElem?_getD,hp]; rfl

/-- The `q_keccak` placement has the `KECCAK` log-height plus the slot bits and fits the stack. -/
theorem fixed_ring {sh : Shape} {code : List K} {l : Layout} (fixed : sh.layout code = some l) :
    (l.placement LeanVM.Protocol.Verifier.qkeccak).variableCount = l.tableLogHeights.getD 5 0 + qkeccakSlotBits ∧
      (l.placement LeanVM.Protocol.Verifier.qkeccak).variableCount ≤ l.stackLog := by
  obtain ⟨placements,_⟩ := fixed_layout fixed
  obtain ⟨p,hp⟩ := placed_some (columnKappas l.logMemory l.logBytecode l.tableLogHeights) (c := 5)
    (by simp [columnKappas]) (by decide) (by decide)
  rw [← placements] at hp
  obtain ⟨size,fit⟩ := fixed_placed fixed (by simp [hp] : l.placements[5]?.join = some p)
  rw [placement_eq (c := LeanVM.Protocol.Verifier.qkeccak) hp]
  exact ⟨size.trans rfl,fit⟩

end VerifierCircuit.Proof
