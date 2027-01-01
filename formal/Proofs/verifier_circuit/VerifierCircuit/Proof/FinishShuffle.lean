module

public import VerifierCircuit.Proof.FinishBits
public import VerifierCircuit.Proof.Shuffle

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit Spec.Field

private def scatter {α β : Type} (f : α → β) (xs : List (α × Nat)) (a : Array β) :=
  xs.foldl (fun t r => t.setIfInBounds r.2 (f r.1)) a

private theorem scatter_size {α β : Type} (f : α → β) (xs : List (α × Nat)) (a : Array β) :
    (scatter f xs a).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons r xs ih => exact (ih _).trans Array.size_setIfInBounds

private theorem scatter_read {α β : Type} [Inhabited β] (f : α → β) (xs : List (α × Nat))
    (a : Array β) (j : Nat) (hj : j < a.size) :
    (j ∉ xs.map Prod.snd → (scatter f xs a)[j]! = a[j]!) ∧
    ((xs.map Prod.snd).Nodup → ∀ x, (x,j) ∈ xs → (scatter f xs a)[j]! = f x) := by
  induction xs generalizing a with
  | nil => simp [scatter]
  | cons r xs ih =>
    let b := a.setIfInBounds r.2 (f r.1)
    have hb : j < b.size := by simpa [b] using hj
    have getB : b[j]! = if r.2 = j then f r.1 else a[j]! := by
      simp only [getElem!_pos b j hb,getElem!_pos a j hj,b,Array.getElem_setIfInBounds hj]
    change (j ∉ r.2 :: xs.map Prod.snd → (scatter f xs b)[j]! = _) ∧ _
    constructor
    · intro h
      rw [(ih b hb).1 (fun e => h (.tail _ e)),getB,ite_eq_right
          (show r.2 ≠ j from fun e => h (List.mem_cons.mpr (.inl e.symm)))]
    · intro nd x hx
      rw [List.map_cons,List.nodup_cons] at nd
      rcases List.mem_cons.mp hx with hr | ht
      · subst r
        exact ((ih b hb).1 nd.1).trans (getB.trans (ite_eq_left rfl))
      · exact (ih b hb).2 nd.2 x ht

theorem shuffleHints_length (rows : List (Val × Val)) (dest : List Nat) (read : Word → UInt64) :
    (shuffleHints rows dest read).length = rows.length := by
  let xs := rows.zip dest
  let a := Array.replicate rows.length ((0:E),(0:E))
  let result := scatter (valPair read) xs a
  have eq : shuffleHints rows dest read = result.toList := by
    unfold shuffleHints
    change (Id.run (do
      let b ← forIn xs a (fun r b => pure (.yield (b.set! r.2 (valPair read r.1))))
      pure b.toList)) = _
    rw [List.forIn_pure_yield_eq_foldl]
    simp [result,scatter,Array.set!_eq_setIfInBounds]
  simp [eq,result,scatter_size,a]

/-- The recorder puts each source record at its advertised destination, even with repeated records. -/
theorem shuffleHints_spec (rows : List (Val × Val)) (dest : List Nat) (read : Word → UInt64)
    (perm : dest.Perm (List.range rows.length)) :
    let values := shuffleHints rows dest read
    values.length = rows.length ∧
    dest.map (fun i => values[i]!) = rows.map (valPair read) ∧
    values.Perm (rows.map (valPair read)) := by
  let xs := rows.zip dest
  let a := Array.replicate rows.length ((0:E),(0:E))
  let result := scatter (valPair read) xs a
  have eq : shuffleHints rows dest read = result.toList := by
    unfold shuffleHints
    change (Id.run (do
      let b ← forIn xs a (fun r b => pure (.yield (b.set! r.2 (valPair read r.1))))
      pure b.toList)) = _
    rw [List.forIn_pure_yield_eq_foldl]
    simp [result,scatter,Array.set!_eq_setIfInBounds]
  have ln : dest.length = rows.length := by simpa using perm.length_eq
  have sz : result.size = rows.length := by simp [result,scatter_size,a]
  have indices : xs.map Prod.snd = dest := List.map_snd_zip ln.le
  have nd : (xs.map Prod.snd).Nodup := indices ▸ perm.nodup_iff.mpr List.nodup_range
  have lookup : dest.map (fun j => result.toList[j]!) = rows.map (valPair read) := by
    apply List.ext_getElem (by simp [ln])
    intro k hk hk'
    simp only [List.length_map] at hk hk'
    have mem : (rows[k],dest[k]) ∈ xs := by
      have hx : k < xs.length := by simp [xs,ln,hk']
      simpa [xs,List.getElem_zip] using List.getElem_mem (l := xs) hx
    have bound : dest[k] < a.size := by
      simpa [a] using perm.mem_iff.mp (List.getElem_mem hk)
    have ha : dest[k] < result.size := by simpa [result,scatter_size] using bound
    simp only [List.getElem_map]
    have out : result[dest[k]]! = valPair read rows[k] :=
      (scatter_read (valPair read) xs a dest[k] bound).2 nd rows[k] mem
    rw [getElem!_pos result.toList dest[k] (show dest[k] < result.toList.length from ha)]
    rwa [getElem!_pos result dest[k] ha] at out
  have whole : (List.range rows.length).map (fun j => result.toList[j]!) = result.toList := by
    apply List.ext_getElem (by simp [sz])
    intro k hk hk'
    simp only [List.getElem_map,List.getElem_range]
    exact getElem!_pos result.toList k hk'
  rw [eq]
  exact ⟨sz,lookup,whole ▸ lookup ▸ (perm.map (fun j => result.toList[j]!)).symm⟩


private def extPair (x : Val × Val) : Build Record := do pure (← x.1.limbs, ← x.2.limbs)

private theorem extPair_reads (w : Word → UInt64) (base : Base w) (x : Val × Val) :
    Reads w (extPair x) (fun d => readPair w d = valPair w x) := by
  apply (limbs_reads w base.fields.1 x.1).bind (Q := fun a r => readPair w r = (readExt w a,eval w x.2))
  · intro a
    apply (limbs_reads w base.fields.1 x.2).bind (fun b => Reads.pure w _ (P := (· = (a,b))) rfl)
    rintro b _ hb rfl
    simp [readPair,hb]
  · intro a r ha hr
    change readPair w r = (eval w x.1,eval w x.2)
    simpa [ha] using hr

def PairBound (s : Builder) (x : Val × Val) : Prop := ValBound x.1 s ∧ ValBound x.2 s

private theorem pairs_replay {s : Builder} (hs : Allocated s) (xs : List (Val × Val))
    (bounded : ∀ x ∈ xs, PairBound s x) : Replay s (xs.mapM extPair) (fun _ _ => True) := by
  induction xs generalizing s with
  | nil => exact Replay.pure hs trivial
  | cons a xs ih =>
    rw [List.mapM_cons]
    have head : Replay s (extPair a) (fun _ _ => True) := by
      have ha := bounded a (by simp)
      apply (limbs_replay hs _ ha.1).bind
      intro l t ht st _
      apply (limbs_replay ht _ (ha.2.lift st)).bind
      intro r u hu _ _
      exact Replay.pure hu trivial
    apply head.bind
    intro x t ht st _
    apply (ih ht (fun y hy => ⟨((bounded _ (List.mem_cons_of_mem _ hy)).1.lift st),
      (bounded _ (List.mem_cons_of_mem _ hy)).2.lift st⟩)).bind
    intro ys u hu _ _
    exact Replay.pure hu trivial

theorem recordShuffle_replay {s : Builder} (hs : Allocated s) (xs ys : List (Val × Val))
    (bx : ∀ x ∈ xs, PairBound s x) (by' : ∀ y ∈ ys, PairBound s y)
    (perm : (xs.map (valPair (hints s))).Perm (ys.map (valPair (hints s)))) :
    Replay s (recordShuffle xs ys) (fun _ _ => True) := by
  obtain ⟨a,t,ra,ht,st,_⟩ := pairs_replay hs xs bx
  obtain ⟨b,u,rb,hu,tu,_⟩ := pairs_replay ht ys (fun y hy => ⟨(by' _ hy).1.lift st,(by' _ hy).2.lift st⟩)
  let v : Builder := {u with circuit.shuffles := u.circuit.shuffles.push ⟨a,b⟩}
  have agrees {w : Word → UInt64} (hw : Agrees w u) (rows : List (Val × Val)) (ok : ∀ x ∈ rows, PairBound s x) :
      rows.map (valPair w) = rows.map (valPair (hints s)) := by
    apply List.map_congr_left
    intro p hp
    exact Prod.ext (eval_agrees (ok p hp).1 (st.agrees (tu.agrees hw)))
      (eval_agrees (ok p hp).2 (st.agrees (tu.agrees hw)))
  refine ⟨(),v,?_,{hu with},⟨Nat.le_trans st.size tu.size,fun i hi =>
    (tu.values i (Nat.lt_of_lt_of_le hi st.size)).trans (st.values i hi),
    fun w => (tu.copies w).trans (st.copies w),?_⟩,trivial⟩
  · change (do let (a,t) ← (xs.mapM extPair).run s; let (b,u) ← (ys.mapM extPair).run t
               pure ((),{u with circuit.shuffles := u.circuit.shuffles.push ⟨a,b⟩})) = _
    simp [ra,rb,v]
  · intro w hw raw
    have rawu := tu.raw w hw (st.raw w (tu.agrees hw) raw)
    have base : Base w := base_reads hu hw
    have lists := Reads.mapList (valPair w) (readPair w) (extPair_reads w base)
    obtain ⟨rawt,db⟩ := (lists ys).read rb rawu
    obtain ⟨_,da⟩ := (lists xs).read ra rawt
    apply (emit_shuffle w a b (s := u) (t := v) rfl).mpr
    exact ⟨rawu,by rw [da,db,agrees hw xs bx,agrees hw ys by']; exact perm⟩

private def AssignedPair (p : E × E) (q : Val × Val) (s : Builder) : Prop :=
  PairBound s q ∧ ∀ w, Agrees w s → valPair w q = p

private theorem free_pair {s : Builder} (hs : Allocated s) (p : E × E) :
    Replay s (freeRecord p) (AssignedPair p) := by
  apply (val_free_replay hs p.1).bind
  intro a t ht _ ha
  apply (val_free_replay ht p.2).bind
  intro b u hu tu hb
  exact Replay.pure hu ⟨⟨ha.1.lift tu,hb.1⟩,fun w hw => Prod.ext (ha.2 w (tu.agrees hw)) (hb.2 w hw)⟩

/-- Honest allocation and satisfaction of the recorder for every destination permutation. -/
theorem shuffle_replay {s : Builder} (hs : Allocated s) (xs : List (Val × Val)) (dest : List Nat)
    (ok : ∀ x ∈ xs, PairBound s x) (perm : dest.Perm (List.range xs.length)) :
    Replay s (shuffle xs dest) (fun ys t => (∀ y ∈ ys, PairBound t y) ∧
      ∀ w, Agrees w t → dest.map (fun j => (ys.map (valPair w))[j]!) = xs.map (valPair w)) := by
  let values := shuffleHints xs dest (hints s)
  have ⟨_,lookup,multiset⟩ := shuffleHints_spec xs dest (hints s) perm
  have alloc := replay_list (p := AssignedPair) (fun p _ hs => free_pair hs p)
    (fun st h => ⟨⟨h.1.1.lift st,h.1.2.lift st⟩,fun w hw => h.2 w (st.agrees hw)⟩) values hs
  obtain ⟨ys,t,ra,ht,st,h⟩ := alloc
  have bys (y) (hy : y ∈ ys) : PairBound t y := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
    exact (h.get (h.length_eq.symm ▸ hj) hj).1
  have rows {w : Word → UInt64} (hw : Agrees w t) : ys.map (valPair w) = values := by
    apply List.ext_getElem (by simp [h.length_eq])
    intro j hj h'
    simp only [List.getElem_map]
    exact (h.get h' (by simpa using hj)).2 w hw
  have old {w : Word → UInt64} (hw : Agrees w t) : xs.map (valPair w) = xs.map (valPair (hints s)) := by
    apply List.map_congr_left
    intro x hx
    exact Prod.ext (eval_agrees (ok _ hx).1 (st.agrees hw)) (eval_agrees (ok _ hx).2 (st.agrees hw))
  have idt : Agrees (hints t) t := fun _ _ => rfl
  have perm' : (xs.map (valPair (hints t))).Perm (ys.map (valPair (hints t))) := by
    rw [rows idt,old idt]; exact multiset.symm
  obtain ⟨_,u,rec',hu,tu,_⟩ := recordShuffle_replay ht xs ys
    (fun x hx => ⟨(ok _ hx).1.lift st,(ok _ hx).2.lift st⟩) bys perm'
  refine ⟨ys,u,?_,hu,⟨Nat.le_trans st.size tu.size,fun i hi =>
    (tu.values i (Nat.lt_of_lt_of_le hi st.size)).trans (st.values i hi),
    fun w => (tu.copies w).trans (st.copies w),fun w hw raw => tu.raw w hw (st.raw w (tu.agrees hw) raw)⟩,
    fun y hy => ⟨(bys y hy).1.lift tu,(bys y hy).2.lift tu⟩,?_⟩
  · simp [shuffle,assignShuffle,show shuffleHints xs dest (hints s) = values from rfl,ra,rec']
  · intro w hw
    rw [rows (tu.agrees hw),old (tu.agrees hw)]
    exact lookup

end VerifierCircuit.Proof
