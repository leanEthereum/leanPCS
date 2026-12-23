module

public import PcsUse.Zk.Layouts
public import PcsUse.Zk.Masks
import Mathlib.Algebra.CharP.Two

/-!
# The prover's mask draws and the uniform table: the general coupling

The honest prover (`Spec.Membership.proveCellsWith`) draws each mask run on its own (`draw stream count`) and stores it
in an array of runs (`set!`); the zero-knowledge layouts read the masks from one table of uniform words, each run at
its own positions (`PcsUse.Zk.Layouts`: `wMaskLow`, `wMaskHigh`, `tMaskWords`). Both are functions of the words the
table reads:

* `forIn_set_eq`: the prover's loop is its runs drawn in order (`mapM`), then stored (`setAll`);
* `mapM_draws_zUniformOn`: runs of fresh uniform words are uniform on the lists of their lengths (`Shape`);
* `read_zUniformOn`: what a function `Γ` of the uniform table is uniform on its range `S` if an encoding of `S`,
  injective, reads `Γ v` back as the table's words at distinct positions `P` (`readAt`): a shift of the table moves
  every value of the words at `P` to any other (`pr_readAt_eq`);
* `getD_setAll_map`: the run stored at a key is the run drawn for it, the keys distinct;
* `nodup_blocks`: positions in distinct blocks are distinct.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Membership.Zk.Compose

open LeanVM.Parameters LeanPcs

/-! ## The prover's loop -/

/-- **The prover's array of mask runs** after its loop over the draws `l` with the runs `ws`: entry `key a` holds the
run drawn for `a` (`set!`, as `Spec.Membership.proveCellsWith`). -/
def setAll {α : Type} (key : α → Nat) (l : List α) (ws : List (List K)) (init : Array (Array K)) :
    Array (Array K) :=
  (l.zip ws).foldl (fun r aw ↦ r.set! (key aw.1) aw.2.toArray) init

theorem setAll_cons {α : Type} (key : α → Nat) (a : α) (l : List α) (w : List K) (ws : List (List K))
    (init : Array (Array K)) :
    setAll key (a :: l) (w :: ws) init = setAll key l ws (init.set! (key a) w.toArray) := rfl

section Loop

variable {M : Type → Type} [Monad M] [LawfulMonad M]

/-- **The prover's loop is its runs drawn in order, then stored**: a loop whose body draws `g a` and stores it at
`key a`. -/
theorem forIn_set_eq {α : Type} (key : α → Nat) (g : α → M (List K))
    (f : α → Array (Array K) → M (ForInStep (Array (Array K))))
    (hf : ∀ a r, f a r = g a >>= fun w ↦ pure (ForInStep.yield (r.set! (key a) w.toArray))) :
    ∀ (l : List α) (init : Array (Array K)),
      forIn l init f = (fun ws ↦ setAll key l ws init) <$> l.mapM g
  | [], init => by simp [setAll]
  | a :: l, init => by
    rw [List.forIn_cons, List.mapM_cons, hf]
    simp only [bind_assoc, pure_bind, map_bind]
    refine bind_congr fun w ↦ ?_
    rw [forIn_set_eq key g f hf l, map_eq_pure_bind]
    simp only [map_pure, setAll_cons]

end Loop

/-! ## The runs are uniform -/

/-- **The lists of runs** of the lengths `count a` of the draws `l`. -/
def Shape {α : Type} (count : α → Nat) (l : List α) : Set (List (List K)) :=
  {ws | List.Forall₂ (fun w a ↦ w.length = count a) ws l}

/-- **Runs of fresh uniform words are uniform on `Shape`.** -/
theorem mapM_draws_zUniformOn {α : Type} (count : α → Nat) (l : List α) :
    (l.mapM fun a ↦ draws (count a) uniformWord).ZUniformOn (Shape count l) := by
  have := Rpm.zUniformOn_mapM (fun a ↦ draws (count a) uniformWord)
    (fun a ↦ {w : List K | w.length = count a ∧ ∀ x ∈ w, x ∈ (Set.univ : Set K)}) l
    (fun a _ ↦ Zk.draws_zUniformOn Zk.uniformWord_zUniformOn (count a))
  convert this using 1
  ext ws
  simp [Shape]

/-- The words of a run list of `Shape`, in order, number the sum of the lengths. -/
theorem length_flatten_of_shape {α : Type} (count : α → Nat) :
    ∀ (l : List α) (ws : List (List K)), ws ∈ Shape count l → ws.flatten.length = (l.map count).sum
  | [], ws, h => by
    have : ws = [] := List.forall₂_nil_right_iff.mp h
    simp [this]
  | a :: l, ws, h => by
    obtain ⟨w, ws', hw, hws, rfl⟩ := List.forall₂_cons_right_iff.mp h
    simp [length_flatten_of_shape count l ws' hws, hw]

/-- **A run list of `Shape` is its words in order**: `flatten` is injective on `Shape`. -/
theorem flatten_injOn {α : Type} (count : α → Nat) :
    ∀ l : List α, Set.InjOn List.flatten (Shape count l)
  | [], ws, h, ws', h', _ => by
    rw [List.forall₂_nil_right_iff.mp h, List.forall₂_nil_right_iff.mp h']
  | a :: l, ws, h, ws', h', he => by
    obtain ⟨w, vs, hw, hvs, rfl⟩ := List.forall₂_cons_right_iff.mp h
    obtain ⟨w', vs', hw', hvs', rfl⟩ := List.forall₂_cons_right_iff.mp h'
    simp only [List.flatten_cons] at he
    obtain ⟨h1, h2⟩ := List.append_inj he (hw.trans hw'.symm)
    rw [h1, flatten_injOn count l hvs hvs' h2]

/-! ## A function of the uniform table -/

/-- The sum of two tables, word by word. -/
def addTables {N : Nat} (a b : Vector K N) : Vector K N := Vector.zipWith (· + ·) a b

theorem getD_addTables {N : Nat} (a b : Vector K N) (j : Nat) (hj : j < N) :
    (addTables a b).toArray.getD j 0 = a.toArray.getD j 0 + b.toArray.getD j 0 := by
  simp [addTables, Array.getD_eq_getD_getElem?, hj]

/-- A table added twice is gone (characteristic two). -/
theorem addTables_cancel {N : Nat} (a b : Vector K N) : addTables (addTables a b) b = a :=
  Vector.ext fun i hi ↦ by
    simp only [addTables, Vector.getElem_zipWith, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The words of a table at the positions `P`. -/
def readAt {N : Nat} (P : List Nat) (v : Vector K N) : List K := P.map (v.toArray.getD · 0)

theorem map_eq_iff {f : Nat → K} {P : List Nat} {a : List K} (h : a.length = P.length) :
    P.map f = a ↔ ∀ i (hi : i < P.length), f P[i] = a.getD i 0 := by
  constructor
  · rintro rfl i hi
    simp [hi]
  · intro hf
    refine List.ext_getElem (by simp [h]) fun i h1 h2 ↦ ?_
    have hi : i < P.length := by simpa using h1
    simp only [List.getElem_map, hf i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      Option.getD_some]

/-- **A shift of the table moves the words at distinct positions to any value**: their every value has the same
probability. -/
theorem pr_readAt_eq {n : Nat} {P : List Nat} (hP : P.Nodup) (hlt : ∀ j ∈ P, j < 2 ^ n) {a : List K}
    (ha : a.length = P.length) :
    Rpm.Pr (uniformTable n) (fun v ↦ readAt P v = a) =
      Rpm.Pr (uniformTable n) (fun v ↦ readAt P v = P.map fun _ ↦ 0) := by
  classical
  let δ : Vector K (2 ^ n) := Vector.ofFn fun j ↦ if j.val ∈ P then a.getD (P.idxOf j.val) 0 else 0
  have hδ : ∀ i (hi : i < P.length), δ.toArray.getD P[i] 0 = a.getD i 0 := fun i hi ↦ by
    have hl := hlt _ (List.getElem_mem hi)
    simp [δ, Array.getD_eq_getD_getElem?, hl, List.getElem_mem hi, hP.idxOf_getElem i hi]
  have hU := Zk.uniformTable_zUniformOn n
  have hinj : Set.InjOn (fun v ↦ addTables v δ) Set.univ := fun x _ y _ h ↦ by
    simpa only [addTables_cancel] using congrArg (addTables · δ) h
  have hshift := Rpm.zUniformOn_map_self hU (Set.mapsTo_univ _ _) hinj
  rw [Rpm.Coins.ZSameLaw.of_uniformOn hU hshift, Rpm.Pr_mapZ]
  refine Rpm.Pr_congrZ _ fun v ↦ ?_
  simp only [readAt]
  rw [map_eq_iff ha, map_eq_iff (by simp)]
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  rw [getD_addTables _ _ _ (hlt _ (List.getElem_mem hi)), hδ i hi]
  simp [hi]

/-- **A function of the uniform table is uniform on `S`** if an encoding, injective on `S`, reads its value back as
the words at distinct positions `P`. -/
theorem read_zUniformOn {n : Nat} {β : Type} (Γ : Vector K (2 ^ n) → β) (enc : β → List K) {S : Set β}
    (hS : S.Finite) (hne : S.Nonempty) {P : List Nat} (hP : P.Nodup) (hlt : ∀ j ∈ P, j < 2 ^ n)
    (hΓ : ∀ v, Γ v ∈ S) (henc : ∀ v, enc (Γ v) = readAt P v) (hinj : Set.InjOn enc S)
    (hlen : ∀ b ∈ S, (enc b).length = P.length) :
    (Γ <$> uniformTable n).ZUniformOn S := by
  classical
  refine Rpm.Coins.ZUniformOn.of_constOn
    (q := Rpm.Pr (uniformTable n) fun v ↦ readAt P v = P.map fun _ ↦ 0) hS hne fun b ↦ ?_
  rw [Rpm.Pr_mapZ]
  split_ifs with hb
  · rw [← pr_readAt_eq hP hlt (hlen b hb)]
    exact Rpm.Pr_congrZ _ fun v ↦
      ⟨fun h ↦ by rw [← henc, h], fun h ↦ hinj (hΓ v) hb (by rw [henc, h])⟩
  · rw [Rpm.Pr_congrZ (q := fun _ ↦ False) _ fun v ↦ ⟨fun (h : Γ v = b) ↦ hb (h ▸ hΓ v), False.elim⟩,
      Rpm.Pr_falseZ]

/-- Mapping keeps the same law. -/
theorem zSameLaw_map {α β : Type} {c d : Rpm.Coins α} (h : c.ZSameLaw d) (f : α → β) :
    (f <$> c).ZSameLaw (f <$> d) := fun p ↦ by
  rw [Rpm.Pr_mapZ, Rpm.Pr_mapZ, h]

/-! ## Stored runs -/

theorem setAll_map {α : Type} (key : α → Nat) (g : α → List K) :
    ∀ (l : List α) (init : Array (Array K)),
      setAll key l (l.map g) init = l.foldl (fun r a ↦ r.set! (key a) (g a).toArray) init
  | [], _ => rfl
  | a :: l, init => by rw [List.map_cons, setAll_cons, setAll_map key g l, List.foldl_cons]

theorem getD_set!_ne (r : Array (Array K)) {i k : Nat} (x : Array K) (h : i ≠ k) :
    (r.set! i x).getD k #[] = r.getD k #[] := by
  simp [Array.getD_eq_getD_getElem?, h]

theorem getD_set!_self (r : Array (Array K)) {i : Nat} (x : Array K) (h : i < r.size) :
    (r.set! i x).getD i #[] = x := by
  simp [Array.getD_eq_getD_getElem?, h]

theorem foldl_set_getD_of_not_mem {α : Type} (key : α → Nat) (f : α → Array K) :
    ∀ (l : List α) (r : Array (Array K)) (k : Nat), k ∉ l.map key →
      (l.foldl (fun r a ↦ r.set! (key a) (f a)) r).getD k #[] = r.getD k #[]
  | [], _, _, _ => rfl
  | a :: l, r, k, h => by
    rw [List.foldl_cons, foldl_set_getD_of_not_mem key f l _ k fun h' ↦ h (List.mem_cons_of_mem _ h')]
    exact getD_set!_ne r _ fun h' ↦ h (h' ▸ List.mem_cons_self ..)

theorem foldl_set_getD {α : Type} (key : α → Nat) (f : α → Array K) :
    ∀ (l : List α) (r : Array (Array K)), (l.map key).Nodup → ∀ a ∈ l, key a < r.size →
      (l.foldl (fun r a ↦ r.set! (key a) (f a)) r).getD (key a) #[] = f a
  | [], _, _, _, h, _ => absurd h List.not_mem_nil
  | b :: l, r, hnd, a, ha, hlt => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rw [foldl_set_getD_of_not_mem key f l _ _ hnd.1, getD_set!_self r _ hlt]
    · exact foldl_set_getD key f l _ hnd.2 a ha' (by simpa using hlt)

/-- **The run stored at a key is the run drawn for it**, the keys distinct. -/
theorem getD_setAll_map {α : Type} (key : α → Nat) (g : α → List K) {l : List α} (init : Array (Array K))
    (hnd : (l.map key).Nodup) {a : α} (ha : a ∈ l) (hlt : key a < init.size) :
    (setAll key l (l.map g) init).getD (key a) #[] = (g a).toArray := by
  rw [setAll_map]
  exact foldl_set_getD key (fun a ↦ (g a).toArray) l init hnd a ha hlt

/-! ## Positions in blocks -/

/-- **Positions in distinct blocks are distinct**: block `blk e` of `B` words, `cnt e ≤ B` of them. -/
theorem nodup_blocks {β : Type} (L : List β) (blk cnt : β → Nat) (B : Nat) (hb : (L.map blk).Nodup)
    (hc : ∀ e ∈ L, cnt e ≤ B) :
    (L.flatMap fun e ↦ (List.range (cnt e)).map (blk e * B + ·)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun e _ ↦ List.nodup_range.map fun x y h ↦ by simpa using h, ?_⟩
  refine List.Pairwise.imp_of_mem (fun {e₁ e₂} h₁ h₂ hne p hp₁ hp₂ ↦ ?_) (List.pairwise_map.mp hb)
  simp only [List.mem_map, List.mem_range] at hp₁ hp₂
  obtain ⟨x, hx, rfl⟩ := hp₁
  obtain ⟨y, hy, hxy⟩ := hp₂
  have hB : 0 < B := lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) hx) (hc e₁ h₁)
  have hd : ∀ (b z : Nat), z < B → (b * B + z) / B = b := fun b z hz ↦ by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hz, Nat.zero_add]
  have := congrArg (· / B) hxy
  simp only [hd _ _ (lt_of_lt_of_le hy (hc e₂ h₂)), hd _ _ (lt_of_lt_of_le hx (hc e₁ h₁))] at this
  exact hne this.symm

/-- **Lists in distinct blocks have distinct entries**: every entry `p` of `f e` in block `p / B = blk e`. -/
theorem nodup_flatMap_div {β : Type} (L : List β) (blk : β → Nat) (f : β → List Nat) (B : Nat)
    (hb : (L.map blk).Nodup) (hf : ∀ e ∈ L, (f e).Nodup) (hdiv : ∀ e ∈ L, ∀ p ∈ f e, p / B = blk e) :
    (L.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, List.Pairwise.imp_of_mem (fun {e₁ e₂} h₁ h₂ hne p hp₁ hp₂ ↦ ?_) (List.pairwise_map.mp hb)⟩
  exact hne ((hdiv e₁ h₁ p hp₁).symm.trans (hdiv e₂ h₂ p hp₂))

/-- The positions in blocks lie below `nb · B` when the blocks do below `nb`. -/
theorem lt_of_mem_blocks {β : Type} {L : List β} {blk cnt : β → Nat} {B nb : Nat}
    (hb : ∀ e ∈ L, blk e < nb) (hc : ∀ e ∈ L, cnt e ≤ B) {p : Nat}
    (hp : p ∈ L.flatMap fun e ↦ (List.range (cnt e)).map (blk e * B + ·)) : p < nb * B := by
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
  obtain ⟨e, he, x, hx, rfl⟩ := hp
  have h1 := hb e he
  have h2 := lt_of_lt_of_le hx (hc e he)
  calc blk e * B + x < blk e * B + B := by omega
    _ = (blk e + 1) * B := by ring
    _ ≤ nb * B := Nat.mul_le_mul_right _ h1

end Membership.Zk.Compose

end
