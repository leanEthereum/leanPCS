module

public import VerifierCircuit.Proof.ComposePinsUSizesLayOutSpans
public import VerifierCircuit.Proof.ComposePinsUSizesLayOutStack
import LeanPcs.Field
import Batteries.Control.Lemmas
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.SplitBy

/-! # One call of the layout

`layOut` from an order of `OrderOk` performs no join. The start of a group is a constant, a new gate output, or the
alone cells of a span, and each later block is a constant, the step, or a new gate output. Where the exponents of the
spans stay below the order of `x`, a start with the cells of a span is the only group after that span. So two starts
never share a span, and the runs before a run of one block lie apart from it.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

attribute [local instance] lexOrd

/-- The groups other than `g` with their spans and indices, as the fold of the start of `g` reads them. -/
private abbrev others (groups : List (Source × Nat)) (spans : List Val) (g : Nat) : List Other :=
  (groups.zip spans).zipIdx.filter fun y => y.2 ≠ g

private theorem mem_zipIdx_zip {groups : List (Source × Nat)} {spans : List Val} {y : Other} :
    y ∈ (groups.zip spans).zipIdx ↔ groups[y.2]? = some y.1.1 ∧ spans[y.2]? = some y.1.2 := by
  rw [List.mem_zipIdx_iff_getElem?,List.getElem?_zip_eq_some]

private theorem sum_sublist {L L' : List Nat} (h : L.Sublist L') : L.sum ≤ L'.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.sum_cons]; omega

private theorem forall₂_zip {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ {a b}, (a,b) ∈ l1.zip l2 → R a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons r rest, _, _, h => by
    simp only [List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | h
    · exact r
    · exact forall₂_zip rest h

private theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ {b}, b ∈ l2 → ∃ a ∈ l1, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons r rest, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_,List.mem_cons_self,r⟩
    · obtain ⟨a,m,ra⟩ := forall₂_mem_right rest h
      exact ⟨a,List.mem_cons_of_mem _ m,ra⟩

private theorem map_eq_of_forall₂ {α β γ : Type} {f : α → γ} {g : β → γ} {R : α → β → Prop}
    (h : ∀ a b, R a b → f a = g b) : ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → l1.map f = l2.map g
  | _, _, .nil => rfl
  | _, _, .cons r rest => by rw [List.map_cons,List.map_cons,h _ _ r,map_eq_of_forall₂ h rest]

private theorem stackOffsets_length (l : List Nat) : (LeanVM.Protocol.Verifier.stackOffsets l).1.length = l.length := by
  have fold : ∀ (f : Nat → Nat) (order : List Nat) (acc : List Nat × Nat),
      (order.foldl (fun acc i => (acc.1.set i acc.2,acc.2 + f i)) acc).1.length = acc.1.length := by
    intro f order
    induction order with
    | nil => intro; rfl
    | cons i rest ih => intro acc; rw [List.foldl_cons,ih]; simp
  unfold LeanVM.Protocol.Verifier.stackOffsets
  exact (fold _ _ _).trans (by simp)

private theorem Apart.none_left {v v' : Val} (h : v.cells = none) : Apart v v' :=
  fun x _ hx => by rw [h] at hx; cases hx

private theorem Apart.none_right {v v' : Val} (h : v'.cells = none) : Apart v v' :=
  fun _ y _ hy => by rw [h] at hy; cases hy

private theorem Apart.of_cells {v v' w w' : Val} (h : Apart w w') (e : v.cells = w.cells) (e' : v'.cells = w'.cells) :
    Apart v v' :=
  fun x y hx hy => h x y (e.symm.trans hx) (e'.symm.trans hy)

private theorem NewVal.of_cells {n : Nat} {v w : Val} (h : NewVal n w) (e : v.cells = w.cells) : NewVal n v :=
  fun x hx => h x (e.symm.trans hx)

private theorem Later.bound {s t : Builder} {n : Nat} {v : Val} (h : Later s n t v) (st : PinState t)
    (le : s.parent.size ≤ t.parent.size) : Marked Bound t v := by
  rcases h with ⟨c,rfl,_⟩ | ⟨_,b⟩ | g
  · exact Marked.constant c
  · exact b.bound_grow le
  · exact g.bound st

section
variable {T : Std.TreeMap Source Kappa compare} {O : Order} {a : Source} {g n : Nat} {t : Builder}
  {groups : List (Source × Nat)} {spans : List Val} {v : Val}

private theorem StartOk.bound (h : StartOk T O a g n t (others groups spans g) v) (st : PinState t)
    (hsp : ∀ y ∈ (groups.zip spans).zipIdx, Marked Bound t y.1.2) : Marked Bound t v := by
  rcases h with ⟨E,rfl,_⟩ | g | ⟨y,my,_,cy,_⟩
  · exact Marked.constant _
  · exact g.bound st
  · exact fun x hx => hsp y (List.mem_filter.mp my).1 x (cy.symm.trans hx)

/-- Under the bound on the exponents, a start of the form `StartOk` has no cells, is a new gate output, or has the
alone cells of the span of the only other group before it. -/
private theorem StartOk.only (h : StartOk T O a g n t (others groups spans g) v)
    (hb : ((groups.zip spans).zipIdx.map (weight T)).sum < 2 ^ 64 - 1)
    (pos : ∀ y ∈ (groups.zip spans).zipIdx, 0 < weight T y) :
    v.cells = none ∨ GateOut n t v ∨ ∃ y ∈ others groups spans g, AloneVal t v ∧ v.cells = y.1.2.cells ∧
      ∀ z ∈ others groups spans g, z.2 ≠ y.2 → beforeOf O a z.1.1.1 g z.2 = some (.constant 0) := by
  rcases h with ⟨E,rfl,_⟩ | gt | ⟨y,my,al,cy,_,E,e1,hc⟩
  · exact .inl rfl
  · exact .inr (.inl gt)
  refine .inr (.inr ⟨y,my,al,cy,fun z mz ne => ?_⟩)
  have sub : ((others groups spans g).filter fun z => z.2 ≠ y.2).Sublist (groups.zip spans).zipIdx :=
    List.filter_sublist.trans List.filter_sublist
  exact consts_zero hc e1 (Nat.lt_of_le_of_lt (sum_sublist (sub.map _)) hb) (fun z m => pos z (sub.subset m)) z
    (List.mem_filter.mpr ⟨mz,by simpa using ne⟩)

end

/-- The powers of group `h` after its steps are its start, of the form `StartOk` over all other groups, and later
blocks since `n`, with `m ≤ n`. -/
private def Head (T : Std.TreeMap Source Kappa compare) (O : Order) (s t : Builder) (m : Nat)
    (groups : List (Source × Nat)) (spans : List Val) (h : Nat) (P : List Val) : Prop :=
  ∃ x n, groups[h]? = some x ∧ m ≤ n ∧ ∃ v L, P = v :: L ∧ StartOk T O x.1 h n t (others groups spans h) v ∧
    ∀ w ∈ L, Later s n t w

private theorem Head.keep {T : Std.TreeMap Source Kappa compare} {O O' : Order} {s t t' : Builder} {m : Nat}
    {groups : List (Source × Nat)} {spans : List Val} {h : Nat} {P : List Val} (hd : Head T O s t m groups spans h P)
    (k : KeepsCompared O O') (q : Quiet t t') : Head T O' s t' m groups spans h P :=
  let ⟨x,n,gx,mn,v,L,e,hs,hl⟩ := hd
  ⟨x,n,gx,mn,v,L,e,hs.keep k q,fun w m => (hl w m).quiet q⟩

/-- Under the bound on the exponents, the powers of the groups before `g` lie apart from the start of `g`. A start with
the cells of a span is the only group after that span, so two starts never share one. -/
private theorem apart_single {T : Std.TreeMap Source Kappa compare} {O : Order} {s t w w₃ : Builder} {m n g : Nat}
    {groups : List (Source × Nat)} {spans : List Val} {Ps : List (List Val)} {x : Source × Nat} {v' : Val}
    (hb : ((groups.zip spans).zipIdx.map (weight T)).sum < 2 ^ 64 - 1)
    (pos : ∀ y ∈ (groups.zip spans).zipIdx, 0 < weight T y)
    (hsp : ∀ i j (hi : i < spans.length) (hj : j < spans.length), i ≠ j → Apart spans[i] spans[j])
    (hsn : ∀ v ∈ spans, Marked Bound w₃ v ∧ NewVal s.parent.size v) (hm : w₃.parent.size ≤ m)
    (lens : spans.length = groups.length)
    (heads : ∀ h (hh : h < Ps.length), Head T O s t m groups spans h Ps[h])
    (hbound : ∀ v ∈ Ps.flatten, Marked Bound w v) (hwn : w.parent.size ≤ n)
    (hx : groups[g]? = some x) (hlen : Ps.length = g) (hs : StartOk T O x.1 g n t (others groups spans g) v') :
    ∀ P ∈ Ps, ∀ v ∈ P, Apart v v' := by
  intro P mP v mv
  have spanOf : ∀ y ∈ (groups.zip spans).zipIdx, Marked Bound w₃ y.1.2 ∧ NewVal s.parent.size y.1.2 :=
    fun y my => hsn _ (List.mem_of_getElem? (mem_zipIdx_zip.mp my).2)
  rcases hs.only hb pos with none | gt | ⟨y,my,_,cy,zy⟩
  · exact Apart.none_right none
  · exact Apart.of_new (hbound v (List.mem_flatten.mpr ⟨P,mP,mv⟩)) (gt.new.mono hwn)
  obtain ⟨myz,yg⟩ := List.mem_filter.mp my
  have yg : y.2 ≠ g := by simpa using yg
  obtain ⟨bY,nY⟩ := spanOf y myz
  obtain ⟨h,hh,rfl⟩ := List.getElem_of_mem mP
  have ne : h ≠ g := by omega
  obtain ⟨xh,nh,gh,mh,vh,L,eP,sh,lh⟩ := heads h hh
  rw [eP] at mv
  refine Apart.of_cells ?_ rfl cy
  have newer {u : Val} (hu : NewVal nh u) : Apart u y.1.2 := (Apart.of_new bY (hu.mono (Nat.le_trans hm mh))).symm
  rcases List.mem_cons.mp mv with rfl | mL
  · rcases sh.only hb pos with none' | gt' | ⟨y',my',_,cy',zy'⟩
    · exact Apart.none_left none'
    · exact newer gt'.new
    obtain ⟨myz',yh⟩ := List.mem_filter.mp my'
    have yh : y'.2 ≠ h := by simpa using yh
    refine Apart.of_cells ?_ cy' rfl
    obtain ⟨hi',e'⟩ := List.getElem?_eq_some_iff.mp (mem_zipIdx_zip.mp myz').2
    obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp (mem_zipIdx_zip.mp myz).2
    by_cases same : y'.2 = y.2
    · exfalso
      have hg : g < groups.length := (List.getElem?_eq_some_iff.mp hx).1
      have hh' : h < groups.length := (List.getElem?_eq_some_iff.mp gh).1
      have zh : ((xh,spans[h]'(by omega)),h) ∈ others groups spans g :=
        List.mem_filter.mpr ⟨mem_zipIdx_zip.mpr ⟨gh,List.getElem?_eq_getElem _⟩,by simpa using ne⟩
      have zg : ((x,spans[g]'(by omega)),g) ∈ others groups spans h :=
        List.mem_filter.mpr ⟨mem_zipIdx_zip.mpr ⟨hx,List.getElem?_eq_getElem _⟩,by simpa using ne.symm⟩
      exact before_both_zero (Ne.symm ne) (zy _ zh (by simp only; omega)) (zy' _ zg (by simp only; omega))
    · rw [← e',← e]; exact hsp _ _ hi' hi same
  · rcases lh v mL with ⟨c,rfl,_⟩ | ⟨_,bs⟩ | gt'
    · exact Apart.none_left rfl
    · exact Apart.of_new bs nY
    · exact newer gt'.new

private theorem SSteps.of_state {σ α : Type} {old : List Word} {s₀ s : Builder} {p : σ} {f : StateT σ Build α}
    {R : Builder → α → σ → Prop} (h : PinState s → SSteps old s₀ s p f R) : SSteps old s₀ s p f R :=
  fun x t run r => h r.state x t run r

/-- The layout after its first `i` groups holds the order and the powers in one list for each group. Each list has its
head, lies below the builder, and lies apart toward runs of one block under the bound on the exponents. -/
private def Laid (T : Std.TreeMap Source Kappa compare) (s : Builder) (m : Nat) (groups : List (Source × Nat))
    (spans : List Val) (i : Nat) (t : Builder) (powers : Array Val) (O : Order) : Prop :=
  OrderOk t O ∧ O.kappas = T ∧ ∃ Ps : List (List Val), powers.toList = Ps.flatten ∧
    List.Forall₂ (fun x P => P.length = x.2) (groups.take i) Ps ∧ (∀ v ∈ Ps.flatten, Marked Bound t v) ∧
    (∀ h (hh : h < Ps.length), Head T O s t m groups spans h Ps[h]) ∧
    (((groups.zip spans).zipIdx.map (weight T)).sum < 2 ^ 64 - 1 →
      Ps.Pairwise fun P P' => P'.length = 1 → ∀ v ∈ P, ∀ v' ∈ P', Apart v v')

/-- One call of `layOut` gives `LayOutFacts`. -/
theorem layOut_ok : LayOutFacts := by
  intro kappas old s₀ s O ho hl
  apply SSteps.of_state
  intro st
  unfold Order.layOut
  apply SSteps.get
  dsimp only
  have look {α : Type} (x : Option α) : SSteps old s₀ s O (StateT.lift (StateT.lift x : Build α))
      fun t a p => t = s ∧ p = O ∧ x = some a := SSteps.option fun a e => ⟨rfl,rfl,e⟩
  refine SSteps.bind (look _) fun u1 sizes p1 _ ⟨e1,ep1,hsizes⟩ => ?_
  subst u1 p1
  refine SSteps.bind (look _) fun u2 groups p2 _ ⟨e2,ep2,hgroups⟩ => ?_
  subst u2 p2
  -- Each group is a run of the sources with its head and length.
  have hgr := mapM_some hgroups
  have group_of : ∀ x ∈ groups, ∃ run ∈ kappas.splitBy (· == ·), run.head? = some x.1 ∧ x.2 = run.length := by
    intro x mx
    obtain ⟨run,mr,hx⟩ := forall₂_mem_right hgr mx
    obtain ⟨k,hk,e⟩ := Option.bind_eq_some_iff.mp hx
    cases e
    exact ⟨run,mr,hk,rfl⟩
  have counts : ∀ x ∈ groups, 0 < x.2 ∧ x.2 < 2 ^ 64 - 1 := by
    intro x mx
    obtain ⟨run,mr,hh,e⟩ := group_of x mx
    have pos : 0 < run.length := List.length_pos_of_ne_nil fun h => by simp [h] at hh
    have le : run.length ≤ kappas.length := by
      have := le_sum_map (f := List.length) mr
      rwa [← List.length_flatten,List.flatten_splitBy] at this
    omega
  -- The spans.
  refine SSteps.bind (spans_ok O.kappas s.parent.size groups ho rfl (Nat.le_refl _) counts)
    fun u3 spans p3 _ ⟨e3,q3,hspan,hsn,hsp⟩ => ?_
  subst p3
  have lens : spans.length = groups.length := hspan.length_eq.symm
  have hsp' : ∀ i j (hi : i < spans.length) (hj : j < spans.length), i ≠ j → Apart spans[i] spans[j] := by
    intro i j hi hj ne
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · exact List.pairwise_iff_getElem.mp hsp i j hi hj lt
    · exact (List.pairwise_iff_getElem.mp hsp j i hj hi lt).symm
  have pos : ∀ y ∈ (groups.zip spans).zipIdx, 0 < weight O.kappas y := fun y my =>
    Nat.mul_pos (counts _ (List.mem_of_getElem? (mem_zipIdx_zip.mp my).1)).1 (Nat.two_pow_pos _)
  have spanOk : ∀ y ∈ (groups.zip spans).zipIdx, SpanOk O.kappas s.parent.size u3 y := fun y my =>
    forall₂_zip hspan (List.fst_mem_of_mem_zipIdx my)
  have spanBound : ∀ y ∈ (groups.zip spans).zipIdx, Marked Bound u3 y.1.2 ∧ NewVal s.parent.size y.1.2 :=
    fun y my => hsn _ (List.mem_of_getElem? (mem_zipIdx_zip.mp my).2)
  -- The groups one by one.
  refine SSteps.bind (SSteps.count (R := fun i t (powers : Array Val) O' => Quiet u3 t ∧
      Laid O.kappas s u3.parent.size groups spans i t powers O')
    ⟨Quiet.refl u3,ho.grow q3.size,rfl,[],by simp,by rw [List.take_zero]; exact .nil,by simp,
      fun _ hh => absurd hh (by simp),fun _ => .nil⟩ ?_)
    fun u6 powers O6 _ ⟨q6,ho6,hT6,Ps,hpow,hlen,hbd,hheads,hpair⟩ => ?_
  · intro i hi u4 powers O4 _ ⟨q4,ho4,hT4,Ps,hpow,hlen,hbd,hheads,hpair⟩
    have hi' : i < groups.length := by simpa using hi
    have ex : groups.zipIdx[i] = (groups[i],i) := by simp
    rw [ex]
    dsimp only
    have hPs : Ps.length = i := by have := hlen.length_eq; simp at this; omega
    have nd : (([] ++ others groups spans i).map fun y : Other => y.2).Nodup := by
      rw [List.nil_append]
      refine List.Nodup.sublist (List.filter_sublist.map _) ?_
      rw [List.zipIdx_map_snd]; exact List.nodup_range' ..
    refine SSteps.bind (start_fold O.kappas groups[i].1 i u4.parent.size s.parent.size (others groups spans i) []
      ho4 hT4 (Nat.le_refl _) (fun y m => (spanOk y (List.mem_filter.mp m).1).quiet q4) nd
      (.inl ⟨0,by simp [LeanVM.Protocol.Verifier.gpow],fun y m => absurd m List.not_mem_nil,rfl⟩))
      fun u5 start O5 _ ⟨q5,ho5,hT5,k5,hs5⟩ => ?_
    rw [List.nil_append] at hs5
    refine SSteps.bind (SSteps.option (R := fun t k p => t = u5 ∧ p = O5 ∧ O.kappas[groups[i].1]? = some k)
      fun k e => ⟨rfl,rfl,e⟩) fun u6 k O6 _ ⟨e6,eO6,ek⟩ => ?_
    subst u6 O6
    have hk := ho.kappas _ k ek
    have hst : (∃ c, start = .constant c ∧ c ≠ 0) ∨ start.cells ≠ none := by
      rcases hs5 with ⟨E,e,_⟩ | ⟨d,hd,_⟩ | ⟨_,_,⟨d,hd,_⟩,_⟩
      · exact .inl ⟨_,e,gpow_ne_zero E⟩
      · exact .inr (by rw [hd]; exact Option.some_ne_none d)
      · exact .inr (by rw [hd]; exact Option.some_ne_none d)
    refine SSteps.bind (steps_ok hk.step hst groups[i].2 q5.size) fun u7 q O7 _ ⟨e7,q7,L,hL,hLl,hLs⟩ => ?_
    subst O7
    have st7 : PinState u7 := (q3.trans (q4.trans (q5.trans q7))).state st
    obtain ⟨L',rfl,hL'⟩ : ∃ L', L = start :: L' ∧ ∀ w ∈ L', Later s u4.parent.size u7 w := by
      rcases hLs with rfl | h
      · have := (counts _ (List.getElem_mem hi')).1; simp at hLl; omega
      · exact h
    have hs7 := hs5.keep (KeepsCompared.refl _) q7
    refine SSteps.pure ⟨⟨_,rfl⟩,q4.trans (q5.trans q7),ho5.grow q7.size,hT5.trans hT4,Ps ++ [start :: L'],
      by simp only [ForInStep.value]; rw [hL,hpow]; simp,?_,?_,?_,?_⟩
    · rw [List.take_add_one,List.getElem?_eq_getElem hi']
      exact List.rel_append hlen (.cons hLl .nil)
    · intro v m
      simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append,
        List.mem_cons] at m
      rcases m with m | rfl | m
      · exact (hbd v m).bound_grow (q5.trans q7).size
      · exact hs7.bound st7 fun y my => (spanBound y my).1.bound_grow (q4.trans (q5.trans q7)).size
      · exact (hL' v m).bound st7 (Nat.le_trans q3.size (q4.trans (q5.trans q7)).size)
    · intro h hh
      by_cases lt : h < Ps.length
      · rw [List.getElem_append_left lt]
        exact (hheads h lt).keep k5 (q5.trans q7)
      · have e : h = i := by simp at hh; omega
        subst e
        rw [List.getElem_append_right (by omega)]
        simp only [hPs,Nat.sub_self,List.getElem_cons_zero]
        exact ⟨_,u4.parent.size,List.getElem?_eq_getElem hi',q4.size,start,L',rfl,hs7,hL'⟩
    · intro hB
      refine List.pairwise_append.mpr ⟨hpair hB,List.pairwise_singleton _ _,fun P mP P' mP' one v mv v' mv' => ?_⟩
      rw [List.mem_singleton.mp mP'] at one mv'
      obtain rfl : L' = [] := by simpa using one
      rw [List.mem_singleton.mp mv']
      exact apart_single hB pos hsp' hsn (Nat.le_refl _) lens
        (fun h hh => (hheads h hh).keep k5 (q5.trans q7)) hbd (Nat.le_refl _) (List.getElem?_eq_getElem hi') hPs
        hs7 P mP v mv
  -- The product of the spans and the blocks.
  refine SSteps.bind (SSteps.quiet (Q := fun _ _ => True) (product_quiet _) fun _ _ _ _ => trivial)
    fun u7 total O7 _ ⟨e7,q7,_⟩ => ?_
  subst O7
  -- The sizes, the weights of the spans and the number of the powers.
  have hlen' : List.Forall₂ (fun x P => P.length = x.2) groups Ps := by simpa using hlen
  have hsz := mapM_some hsizes
  have kappaOf : ∀ k ∈ sizes, k.low ≤ k.value := by
    intro k mk
    obtain ⟨a,_,ha⟩ := forall₂_mem_right hsz mk
    obtain ⟨K,eK,rfl⟩ := Option.map_eq_some_iff.mp ha
    exact (ho.kappas a K eK).low
  have lows : kappas.map (fun a => 2 ^ ((O.kappas[a]?).map (·.oneHot.low)).getD 0) = sizes.map fun k => 2 ^ k.low :=
    map_eq_of_forall₂ (fun a k ha => by obtain ⟨K,eK,rfl⟩ := Option.map_eq_some_iff.mp ha; simp [eK]) hsz
  have weights : ((groups.zip spans).zipIdx.map (weight O.kappas)).sum = (sizes.map fun k => 2 ^ k.low).sum := by
    have e1 : (groups.zip spans).zipIdx.map (weight O.kappas) =
        groups.map fun x => x.2 * 2 ^ ((O.kappas[x.1]?).map (·.oneHot.low)).getD 0 := by
      rw [show weight O.kappas = (fun x : Source × Nat => x.2 * 2 ^ ((O.kappas[x.1]?).map (·.oneHot.low)).getD 0) ∘
        Prod.fst ∘ Prod.fst from rfl,← List.map_map,← List.map_map,List.zipIdx_map_fst,List.map_fst_zip (by omega)]
    rw [e1,groups_sum_of_mapM (fun a => 2 ^ ((O.kappas[a]?).map (·.oneHot.low)).getD 0) hgroups,lows]
  have flat : Ps.flatten.length = kappas.length := by
    rw [List.length_flatten,← map_eq_of_forall₂ (f := fun x : Source × Nat => x.2) (g := List.length)
      (fun x P h => h.symm) hlen']
    simpa using groups_sum_of_mapM (fun _ => 1) hgroups
  have indices : kappas.length ≤ (LeanVM.Protocol.Verifier.stackOffsets (sizes.map fun x => x.value)).1.length := by
    rw [stackOffsets_length,List.length_map,← hsz.length_eq]
  refine SSteps.pure ⟨q3.trans (q6.trans q7),ho6.grow q7.size,hT6,
    sum_map_mono fun k m => Nat.pow_le_pow_right (by decide) (kappaOf k m),by simp [hpow,flat]; omega,?_,Ps,?_,?_,?_,
    fun hlow => hpair (by rw [weights]; exact hlow)⟩
  · intro b mb
    obtain ⟨⟨⟨kappa,power⟩,index⟩,m',rfl⟩ := List.mem_map.mp mb
    have mp : power ∈ Ps.flatten := by rw [← hpow]; exact (List.of_mem_zip (List.of_mem_zip m').1).2
    exact (hbd power mp).bound_grow q7.size
  · simp only
    rw [hpow]
    exact layOut_runs_of_mapM hgroups hlen' indices
  · intro P mP
    obtain ⟨x,mx,e⟩ := forall₂_mem_right hlen' mP
    obtain ⟨run,mr,_,ex⟩ := group_of x mx
    exact ⟨run,mr,e.trans ex⟩
  · intro v mv
    obtain ⟨h,hh,e⟩ := List.getElem_of_mem mv
    obtain ⟨x,n,gx,mn,vh,L,eP,sh,_⟩ := hheads h hh
    rw [e] at eP
    obtain ⟨rfl,rfl⟩ := List.cons.inj eP
    have sn : s.parent.size ≤ n := Nat.le_trans q3.size mn
    rcases sh with ⟨E,ev,_⟩ | g | ⟨y,my,al,cy,_⟩
    · exact .inl (by rw [ev]; rfl)
    · exact .inr ⟨g.alone.quiet q7,g.new.mono sn⟩
    · exact .inr ⟨al.quiet q7,NewVal.of_cells (spanBound y (List.mem_filter.mp my).1).2 cy⟩

/-- `Stacking.new` from separate one-hots gives the checked runs of one block constant or alone powers, apart from the
runs checked before them. -/
theorem stackingFresh : StackingFresh := stackingFresh_of_layOut layOut_ok

end VerifierCircuit.Proof.Pins.Front
