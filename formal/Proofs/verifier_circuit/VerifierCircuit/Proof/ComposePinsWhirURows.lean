module

public import VerifierCircuit.Proof.ComposePinsWhirUSwitch
public import Spec.VerifierCircuit.Universal.Whir
import Batteries.Control.Lemmas

/-! # The WHIR frame of the rows of a universal level

`OpeningsPins` states the pin facts of the Merkle openings that the level loop reads. An opening joins only the words
of its query slots and new words, keeps the sponge and returns one fresh value for each slot, and `close` keeps the pin
separation. The rows of a level then keep the frame, and their values are new, alone or without cells, and share no
word.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open LeanVM.Parameters Spec.VerifierCircuit VerifierCircuit.Proof.Pins.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The pin facts of the Merkle openings that the level loop of WHIR reads. An opening joins only the words of its
query slots and new words, keeps the sponge and returns one fresh value for each slot. `close` keeps the pin
separation. -/
structure OpeningsPins (merkle : Universal.Whir.Openings) : Prop where
  «open» : ∀ (pool : merkle.Pool) (tree : Universal.Merkle.Tree) (queries : List Val) (rowWords : OneHot)
    (fold : List Word → Build Val) {s : Builder} {tr : Transcript}, PinState s →
    (∀ ws, Quietly (fold ws)) → (∀ v ∈ queries, ∀ w ∈ cellWords v, w < s.parent.size) →
    WEnds s tr (merkle.open pool tree queries rowWords fold) fun r u t =>
      Reach (queries.flatMap cellWords) s t ∧ u.sponge = tr.sponge ∧ OpenedValues s t r.1 ∧
        r.1.length = queries.length
  close : ∀ (pool : merkle.Pool) (sizes : Universal.Merkle.Sizes) {s t : Builder} {p : merkle.Pool},
    (merkle.close pool sizes).run s = some (p,t) → PinState s → PinState t

section
variable {s t : Builder} {a b v : Val}

/-- A selection between a value and zero by a selector that is not a constant has no cells or new alone cells. -/
theorem mux_zero_new {sel on : Val} (run : (mux sel on (.constant 0)).run s = some (v,t)) (st : PinState s)
    (one : sel ≠ .constant 1) (zero : sel ≠ .constant 0) (zon : on.offset = 0) :
    v.offset = 0 ∧ Quiet s t ∧ (v.cells = none ∨ AloneVal t v ∧ NewVal s.parent.size v) := by
  obtain ⟨-,z,q⟩ := mux_from run st zon rfl
  refine ⟨z,q,?_⟩
  unfold mux at run
  simp only [one,zero,↓reduceIte] at run
  obtain ⟨⟨d,s1⟩,hd,run1⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨p,s2⟩,hp,run2⟩ := Option.bind_eq_some_iff.mp run1
  obtain ⟨rfl,rfl⟩ := add_none_right hd rfl
  obtain ⟨rfl,rfl⟩ := add_none_right run2 rfl
  cases hsel : sel.cells with
  | some x =>
    cases hon : on.cells with
    | none =>
      rcases mul_none_right hp hon with ⟨h,-⟩ | ⟨x',hx,hs⟩
      · rw [hsel] at h; cases h
      · rcases scale_cells hs st with ⟨-,rfl,-⟩ | ⟨h1,-⟩ | ⟨-,al,nw⟩
        · exact .inl rfl
        · simp [zon,Val.constant] at h1
        · exact .inr ⟨al,nw⟩
    | some y => obtain ⟨al,nw,-⟩ := mul_cells hp st hsel hon; exact .inr ⟨al,nw⟩
  | none =>
    rcases mul_none_left hp hsel with ⟨-,rfl,-⟩ | ⟨y,hy,hs⟩
    · exact .inl rfl
    obtain ⟨c,k⟩ := sel
    cases hsel
    rcases scale_cells hs st with ⟨rfl,rfl,-⟩ | ⟨rfl,-⟩ | ⟨-,al,nw⟩
    · exact .inl rfl
    · exact absurd rfl one
    · exact .inr ⟨al,nw⟩

/-- A selection of a list and zeros by a selector that is not a constant gives values of offset zero without cells or
with new alone cells, one for each entry, and no two of them share a word. -/
theorem Mux.list_zero {sel : Val} {on keep vs : List Val} (run : (Mux.mux on sel keep).run s = some (vs,t))
    (st : PinState s) (one : sel ≠ .constant 1) (zero : sel ≠ .constant 0) (zon : ∀ a ∈ on, a.offset = 0)
    (zkeep : ∀ a ∈ keep, a = .constant 0) :
    Quiet s t ∧ vs.length = on.length ∧ (∀ v ∈ vs, v.offset = 0 ∧ Lone t v ∧ NewVal s.parent.size v) ∧
      vs.Pairwise Front.Apart := by
  change (do guard (on.length = keep.length); (on.zip keep).mapM fun (a, b) => Mux.mux a sel b : Build _).run s = _
    at run
  obtain ⟨⟨_,s1⟩,hg,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨len,e⟩ := (Ends.guard (s := s)).run hg
  subst s1
  suffices h : ∀ (ps : List (Val × Val)) (q : Builder) (vs : List Val) (t : Builder), (∀ p ∈ ps, p ∈ on.zip keep) →
      PinState q → (ps.mapM fun ((a, b) : Val × Val) => Mux.mux a sel b).run q = some (vs,t) →
      Quiet q t ∧ vs.length = ps.length ∧ (∀ v ∈ vs, v.offset = 0 ∧ Lone t v ∧ NewVal q.parent.size v) ∧
        vs.Pairwise Front.Apart by
    obtain ⟨q,l,h,p⟩ := h _ s vs t (fun _ m => m) st run
    exact ⟨q,by simp [l,len],h,p⟩
  intro ps
  induction ps with
  | nil => intro q vs t _ _ run; cases run; exact ⟨Quiet.refl _,rfl,by simp,.nil⟩
  | cons p ps ih =>
    intro q vs t hp sq run
    rw [List.mapM_cons] at run
    obtain ⟨⟨a,q1⟩,ha,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨as,q2⟩,has,run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    obtain ⟨m1,m2⟩ := List.of_mem_zip (hp p List.mem_cons_self)
    obtain ⟨x,y⟩ := p
    obtain rfl := zkeep y m2
    obtain ⟨za,qa,la⟩ := mux_zero_new ha sq one zero (zon x m1)
    obtain ⟨q12,l2,h2,p2⟩ := ih q1 as _ (fun p' m => hp p' (List.mem_cons_of_mem _ m)) (qa.state sq) has
    have ba : ∀ w ∈ cellWords a, w < q1.parent.size := by
      rcases la with n | ⟨al,-⟩
      · intro w m; simp [cellWords,n] at m
      · exact aloneVal_bounded al (qa.state sq)
    refine ⟨qa.trans q12,by simp [l2],fun v m => ?_,List.pairwise_cons.mpr ⟨fun v m => apart_of_lt ba (h2 v m).2.2,p2⟩⟩
    rcases List.mem_cons.mp m with rfl | m
    · refine ⟨za,Lone.quiet (la.imp_right (·.1)) q12,?_⟩
      rcases la with n | ⟨-,nw⟩
      · intro c hc; rw [n] at hc; cases hc
      · exact nw
    · exact ⟨(h2 v m).1,(h2 v m).2.1,(h2 v m).2.2.mono qa.size⟩

/-- The values of an opening have offset zero, are new and alone, and share no word. -/
theorem openedValues_rows {vs : List Val} (h : OpenedValues s t vs) :
    (∀ v ∈ vs, v.offset = 0 ∧ Lone t v ∧ NewVal s.parent.size v) ∧ vs.Pairwise Front.Apart := by
  obtain ⟨lo,m,hlo,rfl,hal⟩ := h
  refine ⟨fun v hv => ?_,List.pairwise_map.mpr ((List.pairwise_lt_range (n := m)).imp fun {a b} lt => ?_)⟩
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    have hk := List.mem_range.mp hk
    refine ⟨rfl,.inr (aloneVal_vec (hal k hk 0 (by decide)) (hal k hk 1 (by decide)) (hal k hk 2 (by decide))),
      fun x hx i => .inr ?_⟩
    simp only [slot,Val.fromLimbs,Option.some.injEq] at hx
    subst hx
    match i with
    | 0 | 1 | 2 => simp; omega
  · refine apart_iff.mpr fun w ma mb => ?_
    simp only [slot,cellWords,Val.fromLimbs,Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false] at ma mb
    word_omega

end

/-- The rows of a level keep the frame. Their values have offset zero, are new since the start of the rows, have no
cells or alone cells and share no word, and there is one value for each query slot. -/
theorem rows_frame {merkle : Universal.Whir.Openings} (hm : OpeningsPins merkle) {s₁ s : Builder} {tr : Transcript}
    {pool : merkle.Pool} {tree : Universal.Merkle.Tree} {positions : List Val} {rowWords : OneHot}
    {fold : List Word → Build Val} (r : Reach [] s₁ s) (g : Held s₁.parent.size tr) (hfold : ∀ ws, Quietly (fold ws))
    (hq : ∀ v ∈ positions, QueryVal s₁ s v) :
    WEnds s tr (Universal.Whir.rows merkle pool tree positions rowWords fold) fun p u t =>
      Frame s₁ s tr t u ∧ ((∀ v ∈ p.1, v.offset = 0 ∧ Lone t v ∧ NewVal s.parent.size v) ∧
        p.1.Pairwise Front.Apart ∧ p.1.length = positions.length) := by
  unfold Universal.Whir.rows
  refine switched_held (R := fun (p : List Val × merkle.Pool) t => (∀ v ∈ p.1, v.offset = 0 ∧ Lone t v ∧
      NewVal s.parent.size v) ∧ p.1.Pairwise Front.Apart ∧ p.1.length = positions.length)
    (fun q h => ⟨fun v m => ⟨(h.1 v m).1,(h.1 v m).2.1.quiet q,(h.1 v m).2.2⟩,h.2⟩) r g (fun _ => ⟨fun v m => ?_,
      List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => apart_none rfl),by simp⟩) (fun tr' e => ?_)
    (fun _ => Mux.prod_quiet (fun _ _ => Mux.list_quiet (fun _ _ => Mux.val_quiet _ _ _) _ _)
      (fun _ _ => Quietly.pure _) _ _) fun one zero y t rt le hy => ⟨fun {x t'} h => ?_⟩
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact ⟨rfl,.inl rfl,newVal_zero⟩
  · refine (hm.open pool tree positions rowWords fold r.state hfold fun v m w mw => ?_).imp
      fun p u t ⟨rt,eu,ov,len⟩ => ⟨⟨reach_chain r rt fun w m => ?_,rt.size,fun c hc => g c (e ▸ eu ▸ hc),
        fun h => eu ▸ e ▸ h⟩,(openedValues_rows ov).1,(openedValues_rows ov).2,len⟩
    · rcases (hq v m).2 w mw with rfl | ⟨_,hi⟩
      · exact Nat.lt_trans (by decide) r.state.base
      · exact hi
    · obtain ⟨v,hv,m⟩ := List.mem_flatMap.mp m
      rcases (hq v hv).2 w m with rfl | ⟨lo,_⟩
      · exact fine_grows.zero
      · exact fine_grows.new w lo
  · change (do return (← Mux.mux y.1 tree.active _,← Mux.mux y.2 tree.active _) : Build _).run t = _ at h
    obtain ⟨⟨a,t1⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨qa,la,ha',pa⟩ := Mux.list_zero ha rt.state one zero (fun v m => (hy.1 v m).1) fun v m => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; rfl
    exact ⟨fun v m => ⟨(ha' v m).1,(ha' v m).2.1,(ha' v m).2.2.mono le⟩,pa,la.trans hy.2.2⟩

end VerifierCircuit.Proof.Pins
