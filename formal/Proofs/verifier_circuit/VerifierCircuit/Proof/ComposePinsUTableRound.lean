module

public import VerifierCircuit.Proof.ComposePinsUCore
import LeanPcs.Field

/-! # The last round of the table sumcheck of a range

The masks of the heights give the selector of each round of the table sumcheck. Where the entries of each height after
the first have cells and differ, each mask entry is the constant one or has cells. Then the selector of a round that a
table of the range has is not the constant 0, so the claim of the switched sumcheck is alone and new.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

section
variable {s : Builder}

/-- The mask of a one-hot with bound and distinct entries has `low` plus one entry for each entry after the first, and
each is the constant one or has cells. -/
theorem OneHot.mask_cells {o : OneHot} {m : List Val} {t : Builder} (run : o.mask.run s = some (m,t))
    (st : PinState s) (hb : Marks Bound s o.entries) (hd : OneHot.Distinct o) :
    m.length = o.low + (o.entries.length - 1) ∧ ∀ x ∈ m, OneOr x := by
  unfold OneHot.mask at run
  obtain ⟨⟨above,last⟩,u,hf,run⟩ := build_bind run
  cases run
  have key : ∀ (xs : List Val) (mask : List Val) (a : Val) (u v : Builder) (r : List Val × Val),
      s.parent.size ≤ u.parent.size → PinState u → Marks Bound s xs → (∀ e ∈ xs, e.cells ≠ none) →
      (xs.map Val.cells).Nodup → (∀ x ∈ mask, x.cells ≠ none) →
      (a.cells = none ∨ ∃ c, a.cells = some c ∧ ∀ e ∈ xs, e.cells ≠ some c) →
      (xs.foldlM (fun (p : List Val × Val) entry => do
        let above ← p.2.add entry
        return (above :: p.1, above)) (mask,a)).run u = some (r,v) →
      r.1.length = mask.length + xs.length ∧ ∀ x ∈ r.1, x.cells ≠ none := by
    intro xs
    induction xs with
    | nil => intro mask a u v r _ _ _ _ _ hm _ run; cases run; exact ⟨rfl,hm⟩
    | cons e rest ih =>
      intro mask a u v r le st hb hc nd hm ha run
      rw [List.foldlM_cons] at run
      obtain ⟨p,w,h1,run⟩ := build_bind run
      obtain ⟨b,w',h2,h3⟩ := build_bind h1
      cases h3
      have q := Val.add_quiet _ _ h2 st.size
      obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp (hc e List.mem_cons_self)
      rw [List.map_cons,List.nodup_cons] at nd
      have hb' : b.cells ≠ none ∧ ∃ c, b.cells = some c ∧ ∀ e' ∈ rest, e'.cells ≠ some c := by
        rcases ha with hn | ⟨c,hcell,hne⟩
        · obtain ⟨rfl,-⟩ := add_none_left h2 hn
          exact ⟨by simp [hy],y,hy,fun e' m he' => nd.1 (List.mem_map.mpr ⟨e',m,he'.trans hy.symm⟩)⟩
        · rcases add_run h2 hcell hy with ⟨e1,-⟩ | ⟨-,d,hd,hbd⟩
          · exact absurd (hy.trans (congrArg some e1.symm)) (hne e List.mem_cons_self)
          · obtain ⟨-,-,lo,-⟩ := gate_cells hd st
            refine ⟨by simp [hbd],d,hbd,fun e' m he' => ?_⟩
            have := hb e' (List.mem_cons_of_mem _ m) d he' 0
            simp only [Fin.getElem_fin,Fin.val_zero] at this
            word_omega
      obtain ⟨l,hl⟩ := ih (b :: mask) b w v r (Nat.le_trans le q.size) (q.state st)
        (fun x m => hb x (List.mem_cons_of_mem _ m)) (fun x m => hc x (List.mem_cons_of_mem _ m)) nd.2
        (fun x m => (List.mem_cons.mp m).elim (fun h => h ▸ hb'.1) (hm x)) (.inr hb'.2) run
      exact ⟨by rw [l]; simp; omega,hl⟩
  obtain ⟨l,hl⟩ := key _ [] _ s _ _ (Nat.le_refl _) st
    (fun x m => hb x (List.mem_of_mem_drop (List.mem_reverse.mp m)))
    (fun x m => hd.1 x (List.mem_reverse.mp m)) (by rw [List.map_reverse]; exact List.nodup_reverse.mpr hd.2)
    (fun _ m => absurd m List.not_mem_nil) (.inl rfl) hf
  refine ⟨by simp [l],fun x m => ?_⟩
  rcases List.mem_append.mp m with m | m
  · exact .inl (List.eq_of_mem_replicate m)
  · exact .inr (hl x m)

/-- A run of `mapM` relates each input to the output at its index by each run of the step from a later builder. -/
theorem mapM_index {α β : Type} {f : α → Build β} {P : α → β → Prop} {xs : List α} {ys : List β} {t : Builder}
    (run : (xs.mapM f).run s = some (ys,t)) (q : ∀ x, Quietly (f x)) (st : PinState s)
    (h : ∀ x ∈ xs, ∀ u y w, s.parent.size ≤ u.parent.size → PinState u → (f x).run u = some (y,w) → P x y) :
    ys.length = xs.length ∧ ∀ i (hx : i < xs.length) (hy : i < ys.length), P xs[i] ys[i] := by
  induction xs generalizing s ys with
  | nil => cases run; exact ⟨rfl,fun i hx => absurd hx (Nat.not_lt_zero _)⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨y,u,h1,run⟩ := build_bind run
    obtain ⟨zs,w,h2,h3⟩ := build_bind run
    cases h3
    have qu := q x h1 st.size
    obtain ⟨l,hz⟩ := ih h2 (qu.state st) fun x' m u' y' w' le st' run' =>
      h x' (List.mem_cons_of_mem _ m) u' y' w' (Nat.le_trans qu.size le) st' run'
    refine ⟨by simp [l],fun i hx hy => ?_⟩
    cases i with
    | zero => exact h x List.mem_cons_self s y u (Nat.le_refl _) st h1
    | succ i => exact hz i (by simpa using hx) (by simpa using hy)

/-- A product of factors that are the constant one or have cells has cells where a factor has. -/
theorem product_cells {fs : List Val} {v : Val} {t : Builder} (run : (product fs).run s = some (v,t))
    (st : PinState s) (h1 : ∀ f ∈ fs, OneOr f) (h2 : ∃ f ∈ fs, f.cells ≠ none) : v.cells ≠ none := by
  unfold product at run
  have key : ∀ (fs : List Val) (a : Val) (u : Builder), PinState u → OneOr a → (∀ f ∈ fs, OneOr f) →
      (a.cells ≠ none ∨ ∃ f ∈ fs, f.cells ≠ none) → ∀ v t, (fs.foldlM Val.mul a).run u = some (v,t) →
      v.cells ≠ none := by
    intro fs
    induction fs with
    | nil => intro a u _ _ _ h v t run; cases run; simpa using h
    | cons f rest ih =>
      intro a u st ha hf h v t run
      rw [List.foldlM_cons] at run
      obtain ⟨b,w,hm,run⟩ := build_bind run
      have hb := mul_cells_or_one hm st ha (hf f List.mem_cons_self)
      refine ih b w ((Val.mul_quiet _ _ hm st.size).state st) hb.1 (fun x m => hf x (List.mem_cons_of_mem _ m)) ?_ v t
        run
      rcases h with c | ⟨g,mg,cg⟩
      · exact .inl (hb.2 (.inl c))
      · rcases List.mem_cons.mp mg with rfl | m
        · exact .inl (hb.2 (.inr cg))
        · exact .inr ⟨g,m,cg⟩
  exact key fs _ s st (.inl rfl) h1 (.inr h2) v t run

/-- A round selector of the table sumcheck is not the constant 0 where its inputs are the constant 0, the constant one
or have cells, and one of them is not the constant 0. -/
theorem roundSelector_ne {each : List Val} {v : Val} {t : Builder}
    (run : (if each.contains (.constant 1) = true then pure (Val.constant 1) else do
      let fs ← each.mapM (Val.constant 1).add
      let p ← product fs
      (Val.constant 1).add p : Build Val).run s = some (v,t)) (st : PinState s)
    (h1 : ∀ x ∈ each, x = .constant 0 ∨ x = .constant 1 ∨ x.cells ≠ none) (h2 : ∃ x ∈ each, x ≠ .constant 0) :
    v ≠ .constant 0 := by
  split at run
  · cases run; exact Ne.symm constant_one_ne_zero
  rename_i hc
  obtain ⟨fs,u,hfs,run⟩ := build_bind run
  obtain ⟨p,w,hp,ha⟩ := build_bind run
  have no1 : ∀ x ∈ each, x ≠ .constant 1 := fun x m e => hc (List.elem_iff.mpr (e ▸ m))
  obtain ⟨l,hf⟩ := mapM_index (P := fun x f => f.cells = x.cells ∧ (x = .constant 0 → f = .constant 1)) hfs
    (fun _ => Val.add_quiet _ _) st fun x _ u y w _ _ run => by
      obtain ⟨rfl,-⟩ := add_none_left run rfl
      exact ⟨rfl,fun e => by subst e; show Val.constant (1 + 0) = _; rw [add_zero]⟩
  have each_of (f : Val) (m : f ∈ fs) : ∃ x ∈ each, f.cells = x.cells ∧ (x = .constant 0 → f = .constant 1) := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    exact ⟨each[i],List.getElem_mem _,hf i (l ▸ hi) hi⟩
  have hpc : p.cells ≠ none := by
    refine product_cells hp (((Quietly.list _ fun _ => Val.add_quiet _ _) hfs st.size).state st)
      (fun f m => ?_) ?_
    · obtain ⟨x,mx,hcx,h0⟩ := each_of f m
      rcases h1 x mx with h | h | h
      · exact .inl (h0 h)
      · exact absurd h (no1 x mx)
      · exact .inr (hcx ▸ h)
    · obtain ⟨x,mx,nz⟩ := h2
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mx
      have hcx : each[i].cells ≠ none := (h1 _ mx).resolve_left nz |>.resolve_left (no1 _ mx)
      exact ⟨fs[i]'(l ▸ hi),List.getElem_mem _,(hf i hi (l ▸ hi)).1 ▸ hcx⟩
  obtain ⟨rfl,-⟩ := add_none_left ha rfl
  intro e
  exact hpc (congrArg Val.cells e)

/-- An entry of a list of lists with the default 0 is the constant 0 or an entry of one of the lists. -/
theorem getD_cases {ms : List (List Val)} (t k : Nat) :
    ms[t]!.getD k (.constant 0) = .constant 0 ∨ ∃ m ∈ ms, ms[t]!.getD k (.constant 0) ∈ m := by
  rw [List.getD_eq_getElem?_getD]
  cases e : (ms[t]!)[k]? with
  | none => exact .inl rfl
  | some x =>
    have hm := List.mem_of_getElem? e
    by_cases ht : t < ms.length
    · rw [getElem!_pos ms t ht] at hm; exact .inr ⟨_,List.getElem_mem ht,hm⟩
    · rw [getElem!_neg ms t ht] at hm; exact absurd hm List.not_mem_nil

/-- An entry of a list of marked lists with the default 0 is marked. -/
theorem Marks.getD {G : Builder → Ext → Prop} {ms : List (List Val)}
    (h : ∀ m ∈ ms, Marks G s m) (t k : Nat) : Marked G s (ms[t]!.getD k (.constant 0)) := by
  rcases getD_cases (ms := ms) t k with e | ⟨m,mm,mx⟩
  · rw [e]; exact Marked.constant 0
  · exact h m mm _ mx

/-- A positive maximum has a positive entry. -/
theorem foldl_max_pos {xs : List Nat} (h : 0 < xs.foldl max 0) : ∃ x ∈ xs, 0 < x := by
  have key : ∀ (ys : List Nat) (a : Nat), (∀ y ∈ ys, y = 0) → ys.foldl max a = a := by
    intro ys
    induction ys with
    | nil => intro a _; rfl
    | cons y ys ih =>
      intro a hy
      rw [List.foldl_cons,hy y List.mem_cons_self,Nat.max_zero]
      exact ih a fun z m => hy z (List.mem_cons_of_mem _ m)
  by_contra hn
  rw [key xs 0 fun x m => Nat.eq_zero_of_not_pos fun pos => hn ⟨x,m,pos⟩] at h
  exact Nat.lt_irrefl 0 h

end

end VerifierCircuit.Proof.Pins.Front
