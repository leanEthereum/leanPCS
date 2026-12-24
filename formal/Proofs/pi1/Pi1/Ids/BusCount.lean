-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/Ids/BusCount.lean (`busBoundK`, `pushes_eqK`, `pulls_eqK`,
-- `busCountK_le`, `kvBusCount`) and `IdsNum/Counts.lean` (`busBoundK_ref`), on `Spec.KeccakVm.tables`.
module

public import Pi1.Ids.BusRel

/-!
# The Keccak VM's bus counts (the bus model's `N`, `hpush`, `hpull`)

**`busCount_le`**: at row counts that fit the shape, each side of the Keccak VM's bus has at most `busBound D.shape`
tuples: every table's flushes (the verifier's push tuples, as many as the instance's on either side, `pushes_eq`,
`pulls_eq`) times its height, the memory's and the bytecode's blocks, the state boundary. **`busBound_reference`**,
**`busBound_bench8`**: `3,227,649` and `468,993`.
-/

@[expose] public section

namespace Pi1.Ids

open LeanVM.Parameters Spec Spec.Pi1

/-- **The bus bound** at a shape. -/
def busBound (S : Shape) : ℕ :=
  ∑ j ∈ Finset.range 6, (Spec.KeccakVm.tables.getD j default).flushes.push.length * 2 ^ S.heights.getD j 0 +
    2 ^ max S.logMemory 1 + 2 ^ S.logBytecode + 1

/-- **The instance's push flushes are the verifier's**, table by table. -/
theorem pushes_eq : ∀ j : Fin 6,
    ((_root_.KeccakVm.KeccakIsa.flushes ⟨j.val + 3, by omega⟩).filter fun f ↦
      decide (f.1 = Lv42.Protocol.Side.push)).length = (Spec.KeccakVm.tables.getD j.val default).flushes.push.length := by
  decide +kernel

/-- **The instance's pull flushes are as many**, table by table. -/
theorem pulls_eq : ∀ j : Fin 6,
    ((_root_.KeccakVm.KeccakIsa.flushes ⟨j.val + 3, by omega⟩).filter fun f ↦
      decide (f.1 = Lv42.Protocol.Side.pull)).length = (Spec.KeccakVm.tables.getD j.val default).flushes.push.length := by
  decide +kernel

/-- A side of the bus has at most `busBound` tuples at counts that fit. -/
theorem busCount_le (D : Dep) (hp : D.program.Valid) (hlb : D.program.logSize = D.shape.logBytecode)
    (s : St4) (hfit : Pi1.Sound.CountsFit D.shape (countsNat s)) (side : Lv42.Protocol.Side)
    (hside : ∀ j : Fin 6, ((_root_.KeccakVm.KeccakIsa.flushes ⟨j.val + 3, by omega⟩).filter fun f ↦
      decide (f.1 = side)).length = (Spec.KeccakVm.tables.getD j.val default).flushes.push.length) :
    Heap.busCount (instK D hp s) side ≤ busBound D.shape := by
  have hb : (((instK D hp s).boundary.filter fun b ↦ decide (b.side = side)).map fun b ↦ 2 ^ b.κ).sum =
      2 ^ 0 + (2 ^ max D.shape.logMemory 1 + (2 ^ D.shape.logBytecode + 0)) := by
    have hl : (KeccakVmProofs.progOf D.program hp).logSize = D.shape.logBytecode := hlb
    cases side <;> simp [_root_.KeccakVm.KeccakIsa.boundary, hl, sizesK, Pi1.Stack.sizesOf]
  let g : ℕ → ℕ := fun j ↦ if 3 ≤ j then
    (Spec.KeccakVm.tables.getD (j - 3) default).flushes.push.length * 2 ^ D.shape.heights.getD (j - 3) 0 else 0
  have hle : ∀ j : Fin (instK D hp s).ntab,
      (((instK D hp s).flushes j).filter fun f ↦ decide (f.1 = side)).length * (instK D hp s).rows j ≤ g j.val := by
    intro j
    rcases j with ⟨_ | _ | _ | j, hj⟩
    · have h0 : (instK D hp s).flushes ⟨0, hj⟩ = [] := rfl
      rw [h0]
      simp
    · have h0 : (instK D hp s).flushes ⟨1, hj⟩ = [] := rfl
      rw [h0]
      simp
    · have h0 : (instK D hp s).flushes ⟨2, hj⟩ = [] := rfl
      rw [h0]
      simp
    · have hj6 : j < 6 := by
        have h9 : (instK D hp s).ntab = 9 := rfl
        omega
      have hlen : (((instK D hp s).flushes ⟨j + 1 + 1 + 1, hj⟩).filter fun f ↦
          decide (f.1 = side)).length = (Spec.KeccakVm.tables.getD j default).flushes.push.length := hside ⟨j, hj6⟩
      have hrows : (instK D hp s).rows ⟨j + 1 + 1 + 1, hj⟩ = (countsNat s).getD j 0 := rfl
      have hg : g (j + 1 + 1 + 1) =
          (Spec.KeccakVm.tables.getD j default).flushes.push.length * 2 ^ D.shape.heights.getD j 0 := by
        simp only [g, show 3 ≤ j + 1 + 1 + 1 by omega, show j + 1 + 1 + 1 - 3 = j by omega, ↓reduceIte]
      rw [hlen, hrows]
      show _ ≤ g (j + 1 + 1 + 1)
      rw [hg]
      exact Nat.mul_le_mul_left _ (hfit.2 j hj6)
  have hA : ((List.finRange (instK D hp s).ntab).map fun j ↦
      (((instK D hp s).flushes j).filter fun f ↦ decide (f.1 = side)).length * (instK D hp s).rows j).sum ≤
        ∑ j ∈ Finset.range 6, (Spec.KeccakVm.tables.getD j default).flushes.push.length *
          2 ^ D.shape.heights.getD j 0 := by
    rw [← Fin.sum_univ_def]
    calc _ ≤ ∑ j : Fin 9, g j.val := Finset.sum_le_sum fun j _ ↦ hle j
      _ = ∑ j ∈ Finset.range 9, g j := Fin.sum_univ_eq_sum_range g 9
      _ = ∑ j ∈ Finset.range 3, g j + ∑ x ∈ Finset.range 6, g (3 + x) := Finset.sum_range_add g 3 6
      _ = _ := by
        rw [Finset.sum_eq_zero (fun x hx ↦ by
          have : x < 3 := Finset.mem_range.mp hx
          simp only [g, show ¬ 3 ≤ x by omega, ↓reduceIte]), zero_add]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [g, show 3 ≤ 3 + x by omega, show 3 + x - 3 = x by omega, ↓reduceIte]
  unfold Heap.busCount busBound
  rw [hb]
  omega

/-- **The bus counts**: at counts that fit, at most `busBound` tuples on each side. -/
theorem busCount_push_pull (D : Dep) (hp : D.program.Valid) (hlb : D.program.logSize = D.shape.logBytecode)
    (s : St4) (hfit : Pi1.Sound.CountsFit D.shape (countsNat s)) :
    Heap.busCount (instK D hp s) .push ≤ busBound D.shape ∧ Heap.busCount (instK D hp s) .pull ≤ busBound D.shape :=
  ⟨busCount_le D hp hlb s hfit _ pushes_eq, busCount_le D hp hlb s hfit _ pulls_eq⟩

/-- The bus bound at the reference shape (128 signatures). -/
theorem busBound_reference : busBound Data.reference = 3227649 := by decide +kernel

/-- The bus bound at the benchmark's shape (8 signatures). -/
theorem busBound_bench8 : busBound Data.bench8 = 468993 := by decide +kernel

end Pi1.Ids

end

/-- info: 'Pi1.Ids.busCount_push_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.busCount_push_pull
