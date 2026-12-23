-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.BTower

@[expose] public section

/-!
# The verifier's ring-switch target is the tower's: `targetE = towerTarget`

The code link's `targetE slices map` (`Spec.Pi1.Tower.target` on `E`) adds the 64 leaves by the `XOR` network, then
runs six levels; `UniStatement.Flock.towerTarget` (whose value `FlockSound.Uni.towerTarget_eq` gives,
`Σ_i x^i Φ(s_i)`) sums each leaf's slices directly.

* **The leaves** (`leaves_eq`): `Spec.Pi1.Tower.leaves = towerLeaves` (the same decomposition over the tower: one by
  pushes, `splitLevel`, one by `set!`, `leafSplit`);
* **the leaves' sums** (`nodes_eq`): the network's sums are `towerTarget`'s leaf nodes (`netInv_xorNetwork`);
* **the levels** (`targetPairsE_eq`, `toList_targetLevel`): `targetLevelE` is `towerTarget`'s level on lists.

**`targetE_eq`**: at 64 slices and a map of 6, `targetE slices map = towerTarget slices map`.
-/

namespace Pi1.Ids.TowerNet

open LeanVM.Parameters Spec.Pi1.Tower Pi1.Sound.Code FlockSound.Uni

/-! ## Scalars -/

theorem frob_eq_sqn : ∀ (x : E) (k : ℕ), frob x k = UniStatement.sqn x k
  | _, 0 => rfl
  | x, k + 1 => frob_eq_sqn (x * x) k

theorem squareNE_eq_sqn : ∀ (x : E) (k : ℕ), squareNE x k = UniStatement.sqn x k
  | _, 0 => rfl
  | x, k + 1 => squareNE_eq_sqn (x * x) k

theorem conjugate_eq_flock (c : E) (j : ℕ) : conjugate c j = UniStatement.Flock.conjugate c j :=
  frob_eq_sqn c (2 ^ j)

theorem gen_eq_gen : Spec.Pi1.gen = UniStatement.gen := rfl

theorem intoSubfield_eq (j : ℕ) : intoSubfield Spec.Pi1.gen j = UniStatement.Flock.intoSubfield UniStatement.gen j := by
  unfold intoSubfield UniStatement.Flock.intoSubfield
  rw [epow_eq]
  rfl

theorem theta_getD (j : ℕ) : theta.getD j 0 = UniStatement.Flock.towerTheta.getD j 0 := by
  unfold theta UniStatement.Flock.towerTheta
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  simp only [Array.getElem?_map, Array.getElem?_range, List.getElem?_map]
  by_cases hj : j < 6
  · have h1 : j < stages := hj
    have h2 : j < UniStatement.Flock.towerStages := hj
    rw [List.getElem?_range h2]
    simp only [h1, ite_true, Option.map_some, Option.getD_some, intoSubfield_eq]
  · have h1 : ¬ j < stages := hj
    have h2 : ¬ j < UniStatement.Flock.towerStages := hj
    rw [List.getElem?_eq_none (by simpa using h2)]
    simp only [h1, ite_false, Option.map_none, Option.getD_none]

/-! ## The leaves -/

theorem getD_flatMap_pair (F S : E → E) : ∀ (l : List E) (t : ℕ), t < 2 * l.length →
    (l.flatMap fun c ↦ [F c, S c]).getD t 0 = if t % 2 = 0 then F (l.getD (t / 2) 0) else S (l.getD (t / 2) 0)
  | [], t, h => by simp at h
  | c :: l, 0, _ => by simp
  | c :: l, 1, _ => by simp
  | c :: l, t + 2, h => by
    rw [List.flatMap_cons, show [F c, S c] ++ l.flatMap (fun c ↦ [F c, S c]) =
      F c :: S c :: l.flatMap (fun c ↦ [F c, S c]) from rfl, List.getD_cons_succ, List.getD_cons_succ,
      getD_flatMap_pair F S l t (by simp at h; omega), show (t + 2) / 2 = t / 2 + 1 by omega,
      List.getD_cons_succ, show (t + 2) % 2 = t % 2 by omega]

theorem length_flatMap_pair (F S : E → E) (l : List E) : (l.flatMap fun c ↦ [F c, S c]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega

theorem splitLevel_toList (parts : Array E) (j : ℕ) :
    (splitLevel parts j).toList = parts.toList.flatMap fun c ↦
      [c + theta.getD j 0 * ((c + conjugate c j) * (theta.getD j 0 + conjugate (theta.getD j 0) j)⁻¹),
        (c + conjugate c j) * (theta.getD j 0 + conjugate (theta.getD j 0) j)⁻¹] := by
  unfold splitLevel
  rw [← Array.foldl_toList]
  generalize parts.toList = l
  suffices h : ∀ (acc : Array E), (l.foldl (fun next c ↦ (next.push (c + theta.getD j 0 *
      ((c + conjugate c j) * (theta.getD j 0 + conjugate (theta.getD j 0) j)⁻¹))).push
      ((c + conjugate c j) * (theta.getD j 0 + conjugate (theta.getD j 0) j)⁻¹)) acc).toList =
      acc.toList ++ l.flatMap fun c ↦ [c + theta.getD j 0 * ((c + conjugate c j) *
        (theta.getD j 0 + conjugate (theta.getD j 0) j)⁻¹),
        (c + conjugate c j) * (theta.getD j 0 + conjugate (theta.getD j 0) j)⁻¹] by
    simpa using h #[]
  induction l with
  | nil => simp
  | cons c l ih => intro acc; rw [List.foldl_cons, ih]; simp

theorem arr_ext {a b : Array E} (hs : a.size = b.size) (h : ∀ t < a.size, a.getD t 0 = b.getD t 0) : a = b := by
  refine Array.ext hs fun t h1 h2 ↦ ?_
  have := h t h1
  rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at this

theorem splitLevel_eq (parts : Array E) (j : ℕ) :
    splitLevel parts j = leafSplit UniStatement.Flock.towerTheta j parts := by
  have hl := splitLevel_toList parts j
  have hsz : (splitLevel parts j).size = 2 * parts.size := by
    rw [← Array.length_toList, hl, length_flatMap_pair, Array.length_toList]
  refine arr_ext (by rw [hsz, leafSplit_size]) fun t ht ↦ ?_
  rw [hsz] at ht
  rw [leafSplit_getD _ _ _ _ ht, ← toList_getD, hl, getD_flatMap_pair _ _ _ _ (by rwa [Array.length_toList]),
    toList_getD]
  simp only [splitFirst, splitSecond, theta_getD, conjugate_eq_flock]

theorem leaves_eq : leaves = UniStatement.Flock.towerLeaves := by
  rw [towerLeaves_eq, kBits_eq, towerStages_eq]
  unfold leaves leavesModel leafMark leafParts
  have hk : Spec.Pi1.Tower.kBits = 64 := rfl
  have hs : stages = 6 := rfl
  rw [hk, hs, show (List.range 6).reverse = [5, 4, 3, 2, 1, 0] from rfl, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, splitLevel_eq, epow_eq]
  rfl

/-! ## The leaves' sums -/

theorem foldl_add_getElem! (vs : Array E) : ∀ (l : List ℕ) (acc : E), (∀ v ∈ l, v < vs.size) →
    l.foldl (fun acc v ↦ acc + vs[v]!) acc = acc + rowSum vs l
  | [], acc, _ => by simp [rowSum]
  | v :: l, acc, h => by
    rw [List.foldl_cons, foldl_add_getElem! vs l _ fun w hw ↦ h w (List.mem_cons_of_mem _ hw),
      getElem!_eq_getD (h v List.mem_cons_self)]
    simp only [rowSum, List.map_cons, List.sum_cons]
    ring

theorem foldl_ite_add (p : ℕ → Bool) (f : ℕ → E) : ∀ (l : List ℕ) (acc : E),
    l.foldl (fun acc i ↦ if p i = true then acc + f i else acc) acc = acc + ((l.filter p).map f).sum
  | [], acc => by simp
  | i :: l, acc => by
    rw [List.foldl_cons, foldl_ite_add p f l, List.filter_cons]
    by_cases hp : p i = true
    · simp only [hp, ite_true, List.map_cons, List.sum_cons]; ring
    · simp only [hp, ite_false, Bool.false_eq_true]

theorem size_mark (parts : Array E) (i : ℕ) : ∀ (ws : List ℕ) (L : Array ℕ),
    (ws.foldl (fun leaves w ↦ if (parts.getD w 0 == 1) = true then leaves.modify w (· ||| 2 ^ i) else leaves)
      L).size = L.size
  | [], _ => rfl
  | w :: ws, L => by
    rw [List.foldl_cons, size_mark parts i ws]
    split <;> simp

theorem leaves_size : leaves.size = 64 := by
  unfold leaves
  have key : ∀ (l : List ℕ) (L : Array ℕ), (l.foldl (fun leaves i ↦
      let parts := (List.range stages).reverse.foldl splitLevel #[Spec.Pi1.gen ^ i]
      (List.range parts.size).foldl (fun leaves w ↦
        if (parts.getD w 0 == 1) = true then leaves.modify w (· ||| 2 ^ i) else leaves) leaves) L).size = L.size := by
    intro l
    induction l with
    | nil => intro L; rfl
    | cons i l ih =>
      intro L
      rw [List.foldl_cons, ih]
      exact size_mark _ _ _ _
  rw [key]
  rfl

/-- **The network's sums are `towerTarget`'s leaf nodes.** -/
theorem nodes_eq (s : List E) (hs : s.length = 64) :
    xorNetwork.2.toList.map (fun sum ↦ sum.foldl (fun acc v ↦ acc + (netVals s.toArray xorNetwork.1)[v]!) 0) =
      (leafNodes 64 UniStatement.Flock.towerLeaves s).toList := by
  have h := netInv_xorNetwork
  have hss : s.toArray.size = Spec.Pi1.Tower.kBits := by rw [List.size_toArray, hs]; rfl
  have hsz : (netVals s.toArray xorNetwork.1).size = Spec.Pi1.Tower.kBits + xorNetwork.1.size := by
    rw [netVals_size, hss]
  refine List.ext_getElem (by simp [leafNodes, h.size, leaves_size]) fun w h1 h2 ↦ ?_
  simp only [List.getElem_map, Array.getElem_toList]
  have hw : w < xorNetwork.2.size := by simpa using h1
  rw [foldl_add_getElem! _ _ _ fun v hv ↦ hsz ▸ h.lt _ (by simp) v hv, zero_add, h.sum _ hss w hw]
  have hw64 : w < 64 := by simpa [leafNodes] using h2
  simp only [leafNodes]
  rw [Array.getElem_ofFn, foldl_ite_add, zero_add, leaves_eq]
  simp only [rowSum, leafRow]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  simp

/-! ## The levels -/

/-- `towerTarget`'s level on a list. -/
def lvl (t f : E) (j : ℕ) (l : List E) : List E :=
  (List.range (l.length / 2)).map fun q ↦
    l.getD (2 * q) 0 + t * l.getD (2 * q + 1) 0 +
      f * (UniStatement.sqn (l.getD (2 * q) 0) (2 ^ j) + t * UniStatement.sqn (l.getD (2 * q + 1) 0) (2 ^ j))

theorem targetPairsE_eq (t f : E) (j : ℕ) : ∀ (l : List E), targetPairsE t f j l = lvl t f j l
  | [] => rfl
  | [_] => by simp [targetPairsE, lvl]
  | a :: b :: rest => by
    rw [targetPairsE, targetPairsE_eq t f j rest]
    unfold lvl
    rw [show (a :: b :: rest).length / 2 = rest.length / 2 + 1 by simp; omega, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    simp only [squareNE_eq_sqn, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
      Function.comp_def]
    congr 1

theorem toList_targetLevel (map : List E) (nodes : Array E) (j : ℕ) :
    (FlockSound.Uni.targetLevel UniStatement.Flock.towerTheta map nodes j).toList =
      lvl (theta.getD j 0) (map.getD j 0) j nodes.toList := by
  unfold FlockSound.Uni.targetLevel lvl
  refine List.ext_getElem (by simp) fun q h1 h2 ↦ ?_
  simp only [Array.toList_ofFn, List.getElem_ofFn, List.getElem_map, List.getElem_range, toList_getD, theta_getD]

theorem levels_eq (map : List E) : ∀ (js : List ℕ) (nodes : Array E),
    (js.foldl (fun n j ↦ targetLevelE n j (map.getD j 0)) nodes.toList) =
      (js.foldl (FlockSound.Uni.targetLevel UniStatement.Flock.towerTheta map) nodes).toList
  | [], _ => rfl
  | j :: js, nodes => by
    rw [List.foldl_cons, List.foldl_cons, ← levels_eq map js, toList_targetLevel]
    unfold targetLevelE
    rw [targetPairsE_eq]

/-! ## The target -/

theorem targetE_unfold (s map : List E) :
    targetE s map = ((map.zip (List.range map.length)).foldl (fun nodes fj ↦ targetLevelE nodes fj.2 fj.1)
      (xorNetwork.2.toList.map fun sum ↦ sum.foldl (fun acc v ↦ acc + (netVals s.toArray xorNetwork.1)[v]!) 0)).getD
      0 0 := by
  show (match (map.zip (List.range map.length)).foldl (fun nodes fj ↦ targetLevelE nodes fj.2 fj.1)
      (xorNetwork.2.toList.map fun sum ↦ sum.foldl (fun acc v ↦ acc + (netVals s.toArray xorNetwork.1)[v]!) 0) with
      | root :: _ => root
      | [] => 0) = _
  split <;> (rename_i h; rw [h]; rfl)

theorem zip_range_six (map : List E) (hm : map.length = 6) :
    map.zip (List.range map.length) = (List.range 6).map fun j ↦ (map.getD j 0, j) := by
  refine List.ext_getElem (by simp [hm]) fun i h1 h2 ↦ ?_
  simp only [List.getElem_zip, List.getElem_range, List.getElem_map, List.getD_eq_getElem?_getD]
  have : i < map.length := by simp at h1; omega
  simp [List.getElem?_eq_getElem this]

/-- **The verifier's target is the tower's**, at 64 slices and a map of 6. -/
theorem targetE_eq (s map : List E) (hs : s.length = 64) (hm : map.length = 6) :
    targetE s map = UniStatement.Flock.towerTarget s map := by
  rw [targetE_unfold, towerTarget_eq_model, kBits_eq, towerStages_eq, zip_range_six map hm, List.foldl_map,
    nodes_eq s hs]
  simp only [targetModel]
  rw [levels_eq map, toList_getD]

end Pi1.Ids.TowerNet

end

/-- info: 'Pi1.Ids.TowerNet.targetE_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.TowerNet.targetE_eq
