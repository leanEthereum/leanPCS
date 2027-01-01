module

public import VerifierCircuit.Proof.ComposePinsPoolQuiet
public import VerifierCircuit.Proof.ComposePinsUQuiet
public import VerifierCircuit.Proof.ComposePinsWhirBase

/-! # Pins of the Merkle pool

The lane guard of a leaf joins a new word with word 0, so `leaf` keeps each alone word alone. An opening joins only
the query words, the bits of its repeats and new words. It returns the value halves of the fresh records of its row
shuffle, and these stay alone. `Pool.close` joins each fresh record of its shuffle with one take record. A take record
that `close` makes holds new, cached or zero words, so only the words of the take records before `close` can lose
their aloneness. A take record can hold the words of a later fresh record, but each fresh record keeps a plain class
apart from the other fresh records until its own join (`Apart`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Pool

open Spec.Field Spec.VerifierCircuit Spec.VerifierCircuit.Universal.Merkle VerifierCircuit.Proof.Pins.Whir

private theorem hintOf_quiet (record : Val × Val) : Quietly (Hint.of record) :=
  Quietly.bind (Val.value_quiet _) fun _ => Quietly.bind (Val.value_quiet _) fun _ => Quietly.pure _

section
variable {α β : Type} {old : List Word} {s₀ s t : Builder}

private theorem reachBind {P : β → Builder → Prop} {f : Build α} {g : α → Build β} (q : Quietly f)
    (r : Reach old s₀ s) (k : ∀ x t, Reach old s₀ t → Ends t (g x) P) : Ends s (f >>= g) P :=
  Ends.bind (Ends.quiet q r.state.size fun _ _ h => reach_quiet r h) k

private theorem ends_mapM (xs : List α) {f : α → Build β} (I : List α → List β → Builder → Prop) (h0 : I [] [] s)
    (step : ∀ pre x rest ys q, xs = pre ++ x :: rest → I pre ys q →
      Ends q (f x) (fun y q' => I (pre ++ [x]) (ys ++ [y]) q')) :
    Ends s (xs.mapM f) (I xs) := by
  suffices h : ∀ zs pre ys q, xs = pre ++ zs → I pre ys q → Ends q (zs.mapM f) (fun bs t => I xs (ys ++ bs) t) by
    simpa using h xs [] [] s rfl h0
  intro zs
  induction zs with
  | nil => intro pre ys q e h; rw [List.append_nil] at e; subst e; exact Ends.pure (by simpa using h)
  | cons z zs ih =>
    intro pre ys q e h
    rw [List.mapM_cons]
    refine (step pre z zs ys q e h).bind fun y q1 h1 => ?_
    refine (ih (pre ++ [z]) (ys ++ [y]) q1 (by simp [e]) h1).bind fun bs q2 h2 => Ends.pure ?_
    simpa using h2

private theorem ends_fold (xs : List α) (a : β) {f : β → α → Build β} (I : β → Builder → Prop) (h0 : I a s)
    (step : ∀ b q x, I b q → Ends q (f b x) I) : Ends s (xs.foldlM f a) I := by
  induction xs generalizing a s with
  | nil => exact Ends.pure h0
  | cons x xs ih => rw [List.foldlM_cons]; exact (step a s x h0).bind fun b q h => ih b h

private theorem slot_zip {n N : Nat} {ys : List α} {pre rest : List ((Val × Val) × α)} {x : (Val × Val) × α}
    (h : ((List.range N).map (slot n)).zip ys = pre ++ x :: rest) :
    pre.length < N ∧ x.1 = slot n pre.length ∧ x.2 ∈ ys := by
  have e := congrArg (·[pre.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero,
    List.getElem?_zip_eq_some,List.getElem?_map] at e
  obtain ⟨ev,ey⟩ := e
  by_cases hk : pre.length < N
  · simp only [List.getElem?_range hk,Option.map_some,Option.some.injEq] at ev
    exact ⟨hk,ev.symm,List.mem_of_getElem? ey⟩
  · rw [List.getElem?_eq_none (l := List.range N) (by simpa using hk)] at ev; simp at ev

private theorem vector_run {n : Nat} {xs : Vector α n} {f : α → Build β} {d : Vector β n}
    (run : (xs.mapM f).run s = some (d,t)) : (xs.toList.mapM f).run s = some (d.toList,t) := by
  have eq : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  rw [← eq]; simp only [StateT.run_map,run]; rfl

end

section
variable {old : List Word} {s₀ s t : Builder}

/-- Each word of a row of a leaf is word 0 or new. -/
private theorem row_words (xs : List (K × Nat)) (k : Nat) {ws : List Word} (st : PinState s)
    (run : (xs.mapM fun x => if x.2 < k then Word.constant 0 else Word.free x.1.lane).run s = some (ws,t)) :
    Quiet s t ∧ ∀ w ∈ ws, w = 0 ∨ s.parent.size ≤ w := by
  induction xs generalizing s ws with
  | nil => cases run; exact ⟨Quiet.refl _,by simp⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨⟨w,u⟩,hw,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨ws',u'⟩,hws,run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    have q : Quiet s u ∧ (w = 0 ∨ s.parent.size ≤ w) := by
      split at hw
      · change (Word.constant 0).run s = _ at hw
        simp only [Word.constant,StateT.run_bind,StateT.run_get,pure_bind,st.zero,StateT.run_pure] at hw
        obtain ⟨rfl,rfl⟩ := hw
        exact ⟨Quiet.refl _,.inl rfl⟩
      · change (Word.free _).run s = _ at hw
        refine ⟨Word.free_quiet _ hw st.size,.inr ?_⟩
        simp [Word.free] at hw; obtain ⟨rfl,rfl⟩ := hw; rw [st.size]
    obtain ⟨q2,h2⟩ := ih (q.1.state st) hws
    refine ⟨q.1.trans q2,fun y m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact q.2
    · exact (h2 y m).imp_right (Nat.le_trans q.1.size)

/-- A guarded equality of an old word with zero keeps each alone word outside `old` alone. -/
private theorem assertEqIf_word {w : Word} (sel : Val) (hw : w ∈ old) :
    Guarded old (assertEqIf sel (.ofWord w) (.constant 0)) := by
  by_cases one : sel = .constant 1
  · subst one; rw [assertEqIf_one]
    refine fun run st => assertEq_reach run (Reach.refl st) (.inr (.inr (.inr ⟨.inr rfl,?_⟩))) (fun x hx u m => ?_)
      (touched_none rfl)
    · simp [Val.ofWord,Val.fromLimbs,Val.constant]
    · simp only [Val.ofWord,Val.fromLimbs,Option.some.injEq] at hx
      subst hx
      simp only [Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl
      exacts [.inr (.inl hw),.inl rfl,.inl rfl]
  · exact assertEqIf_guarded one _ _

end

/-- The lane guard of a leaf joins a new word with word 0, or a product with cell 0. -/
theorem leaf_guarded {old : List Word} (path : Spec.Verifier.Compile.Opening) (rowWords : OneHot) (leafWords : Nat) :
    Guarded old (leaf path rowWords leafWords) := by
  intro s row t run st
  unfold leaf at run
  obtain ⟨⟨_,s1⟩,h1,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨kept,s2⟩,h2,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨ws,s3⟩,h3,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_,s4⟩,h4,run⟩ := Option.bind_eq_some_iff.mp run
  change some _ = some _ at run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
  have q1 := Quietly.guard _ h1 st.size
  have q2 := q1.trans (OneHot.mask_quiet _ h2 (q1.values st.size))
  obtain ⟨q3,hws⟩ := row_words _ _ (q2.state st) h3
  refine reach_chain (Reach.of_quiet (q2.trans q3) st)
    (Guarded.loop (old := old ++ ws) _ _ (fun x m _ => ?_) h4 ((q2.trans q3).state st)) fun w m a => ?_
  · obtain ⟨word,j⟩ := x
    have hw : word ∈ old ++ ws := List.mem_append_right _ (List.fst_mem_of_mem_zipIdx (List.mem_of_mem_drop m))
    dsimp only
    split
    · apply Guarded.bind (Quietly.guarded (Val.add_quiet _ _))
      intro sel
      apply Guarded.bind (assertEqIf_word sel hw)
      intro _
      apply Guarded.pure
    · apply Quietly.guarded; apply Quietly.bind Quietly.fail; intro; apply Quietly.pure
  · rcases List.mem_append.mp m with m | m
    · exact m
    · rcases hws w m with rfl | big
      · exact absurd rfl a.ne_zero
      · exact absurd (Nat.lt_of_lt_of_le a.bound q2.size) (Nat.not_lt_of_le big)

/-- The values of an opening are the value halves of the first `m` fresh records from word `lo` on, and each of
their words is alone. -/
def OpenedValues (s t : Builder) (vs : List Val) : Prop :=
  ∃ lo m, s.parent.size ≤ lo ∧ vs = (List.range m).map (fun k => (slot lo k).2) ∧
    ∀ k < m, ∀ j : Nat, j < 3 → Alone t (lo + 6 * k + 3 + j)

/-- The words from `lo` to `hi` have plain classes, one class for each word. -/
private def Apart (b : Builder) (lo hi : Nat) : Prop :=
  ∀ w, lo ≤ w → w < hi → Plain b w ∧ ∀ u, lo ≤ u → u < hi → root b.parent u = root b.parent w → u = w

section
variable {s t : Builder} {lo hi : Nat}

private theorem apart_alone (h : ∀ w, lo ≤ w → w < hi → Alone s w) : Apart s lo hi :=
  fun w l r => ⟨(h w l r).plain,fun u _ _ e => (h w l r).only u e⟩

private theorem Apart.mono {lo' : Nat} (ap : Apart s lo hi) (le : lo ≤ lo') : Apart s lo' hi :=
  fun w l r => ⟨(ap w (Nat.le_trans le l) r).1,fun u lu ru => (ap w (Nat.le_trans le l) r).2 u (Nat.le_trans le lu) ru⟩

private theorem Apart.quiet (ap : Apart s lo hi) (le : hi ≤ s.parent.size) (st : PinState s) (q : Quiet s t) :
    Apart t lo hi := by
  intro w l r
  obtain ⟨pl,d⟩ := ap w l r
  refine ⟨pl.quiet (by word_omega) st q,fun u lu ru e => d u lu ru ?_⟩
  rwa [q.root_old (u := u) (by word_omega),q.root_old (u := w) (by word_omega)] at e

/-- After a join of the classes `X` and `Y`, two classes apart from `X` are one class only if they were one. -/
private theorem relink {X Y A B : Nat} (hA : A ≠ X) (hB : B ≠ X)
    (e : (if A = max X Y then min X Y else A) = (if B = max X Y then min X Y else B)) : A = B := by
  split at e <;> split at e <;> omega

/-- A join of the lowest word keeps the other words apart. -/
private theorem join_apart {x y : Word} (run : (join x y).run s = some ((),t)) (ap : Apart s x hi) :
    Apart t (x + 1) hi := by
  have r := root_join run
  have cs : t.constants = s.constants := by have h := run; change some _ = some _ at h; cases h; rfl
  intro p lp hp
  obtain ⟨plx,-⟩ := ap x (Nat.le_refl _) (by omega)
  obtain ⟨plp,dp⟩ := ap p (by omega) hp
  have px : root s.parent p ≠ root s.parent x := fun e => by have := dp x (Nat.le_refl _) (by omega) e.symm; omega
  refine ⟨fun k c hc e => ?_,fun u lu hu e => ?_⟩
  · rw [cs] at hc
    have cx := plx k c hc
    have cp := plp k c hc
    rw [r c,r p] at e
    exact cp (relink cx px e)
  · have ux : root s.parent u ≠ root s.parent x := fun e' => by
      have := (ap u (by omega) hu).2 x (Nat.le_refl _) (by omega) e'.symm; omega
    rw [r u,r p] at e
    exact dp u (by omega) hu (relink ux px e)

private theorem joinAll_apart {pairs : List (Word × Word)} (run : (joinAll pairs).run s = some ((),t))
    (firsts : pairs.map Prod.fst = List.range' lo pairs.length) (ap : Apart s lo hi) :
    Apart t (lo + pairs.length) hi := by
  induction pairs generalizing s lo with
  | nil => simp [joinAll] at run; cases run; simpa using ap
  | cons p rest ih =>
    obtain ⟨x,y⟩ := p
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at firsts
    obtain ⟨rfl,firsts⟩ := firsts
    let m := max (root s.parent x) (root s.parent y)
    let n := min (root s.parent x) (root s.parent y)
    let u : Builder := {s with parent := s.parent.set! m n}
    have he : (join x y).run s = some ((),u) := rfl
    have tail : (joinAll rest).run u = some ((),t) := by simpa [joinAll,List.forIn_cons,bind_assoc,he] using run
    have := ih tail firsts (join_apart he ap)
    rwa [List.length_cons,show x + (rest.length + 1) = x + 1 + rest.length by word_omega]

/-- An assertion of the three lowest words keeps the other words apart. -/
private theorem assertEq_apart {b : Val} (run : ((Val.fromLimbs #v[lo,lo + 1,lo + 2]).assertEq b).run s = some ((),t))
    (st : PinState s) (ap : Apart s lo hi) (le : hi ≤ s.parent.size) : Apart t (lo + 3) hi := by
  have firsts (r : Ext) : ((#v[lo,lo + 1,lo + 2] : Ext).toList.zip r.toList).map Prod.fst =
      List.range' lo ((#v[lo,lo + 1,lo + 2] : Ext).toList.zip r.toList).length := by
    rw [List.map_fst_zip (by simp)]; simp [List.range'_succ]
  obtain ⟨bc,l⟩ := b
  cases bc with
  | none =>
    change ((do let r ← (Val.constant (0 + l)).limbs; joinAll ((#v[lo,lo + 1,lo + 2] : Ext).toList.zip r.toList)) :
      Build Unit).run s = _ at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    simpa using joinAll_apart hj (firsts r) (ap.quiet le st (Val.limbs_quiet _ hl st.size))
  | some y =>
    change ((do let r ← (Val.mk (some y) (0 + l)).limbs; joinAll ((#v[lo,lo + 1,lo + 2] : Ext).toList.zip r.toList)) :
      Build Unit).run s = _ at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    simpa using joinAll_apart hj (firsts r) (ap.quiet le st (Val.limbs_quiet _ hl st.size))

private theorem apart_fresh (ap : Apart s lo hi) (h : lo + 3 ≤ hi) (le : hi ≤ s.parent.size) :
    FreshVal s (Val.fromLimbs #v[lo,lo + 1,lo + 2]) := by
  have e (j : Fin 3) : (#v[lo,lo + 1,lo + 2] : Ext)[j] = lo + j := by match j with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  refine ⟨_,rfl,fun i => ?_⟩
  have := i.isLt
  obtain ⟨pl,d⟩ := ap (#v[lo,lo + 1,lo + 2] : Ext)[i] (by rw [e]; word_omega) (by rw [e]; word_omega)
  refine ⟨by rw [e]; word_omega,.inr ⟨pl,fun j ne r => ne (Fin.ext ?_)⟩⟩
  · have := j.isLt
    have := d (#v[lo,lo + 1,lo + 2] : Ext)[j] (by rw [e]; word_omega) (by rw [e]; word_omega) r
    rw [e,e] at this; word_omega

/-- The words of a fresh record are fine. -/
private theorem fresh_fine {old : List Word} {s₀ : Builder} (new : s₀.parent.size ≤ lo) :
    Cells (Fine old s₀) (Val.fromLimbs #v[lo,lo + 1,lo + 2]) := by
  intro w m a
  exfalso
  simp only [cellWords,Val.fromLimbs,Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false] at m
  have := a.bound
  rcases m with rfl | rfl | rfl <;> word_omega

/-- An assertion of the lowest fresh record with fine words keeps the frame and the later fresh records apart. -/
private theorem pending_step {old : List Word} {s₀ : Builder} {b : Val}
    (run : ((Val.fromLimbs #v[lo,lo + 1,lo + 2]).assertEq b).run s = some ((),t)) (r : Reach old s₀ s)
    (ap : Apart s lo hi) (h3 : lo + 3 ≤ hi) (le : hi ≤ s.parent.size) (new : s₀.parent.size ≤ lo)
    (hb : Cells (Fine old s₀) b) : Reach old s₀ t ∧ Apart t (lo + 3) hi ∧ hi ≤ t.parent.size :=
  ⟨assertEq_frame run r (.inl (apart_fresh ap h3 le)) (fresh_fine new) hb,assertEq_apart run r.state ap le,
    Nat.le_trans le (assertEq_size run r.state)⟩

end

/-- An opening joins only the query words, the bits of its repeats and new words, and its values are fresh. The
query words are allocated before the opening, so its assertions leave the value halves of its fresh records alone. -/
theorem opening_frame {pool : Pool} {tree : Tree} {queries : List Val} {entries : List Entry} {rowWords : OneHot}
    {leafWords : Nat} {fold : List Word → Build Val} {s : Builder} (st : PinState s) (hfold : ∀ ws, Quietly (fold ws))
    (hq : ∀ v ∈ queries, ∀ w ∈ cellWords v, w < s.parent.size) :
    Ends s (opening pool tree queries entries rowWords leafWords fold) (fun r t =>
      Reach (queries.flatMap cellWords) s t ∧ OpenedValues s t r.1) := by
  unfold opening
  refine reachBind (Quietly.guard _) (Reach.refl (old := []) st) fun _ q1 r1 => ?_
  dsimp only
  refine reachBind (Quietly.option _) r1 fun levels q2 r2 => ?_
  refine reachBind (OneHot.select_quiet _ _) r2 fun sel q3 r3 => ?_
  refine reachBind (Val.mul_quiet _ _) r3 fun leafLevel q4 r4 => ?_
  refine Ends.bind (P := fun repeats q5 => Reach [] s q5 ∧ ∀ v ∈ repeats, v ≠ .constant 1) ⟨fun h => ?_⟩
    fun repeats q5 ⟨r5,hr⟩ => ?_
  · obtain ⟨rb,hb⟩ := booleans_reach h r4.state
    refine ⟨r4.trans rb,fun v m e => ?_⟩
    obtain ⟨w,rfl,-⟩ := hb v m
    simp [Val.ofWord,Val.fromLimbs,Val.constant] at e
  refine Ends.bind (P := fun _ q6 => Reach [] s q6) ⟨fun h => r5.trans (Guarded.fold _ _ (fun v x m => ?_) h r5.state)⟩
    fun x q6 r6 => ?_
  · obtain ⟨pool,before,rows,cells⟩ := v
    obtain ⟨sel,entry⟩ := x
    have one : sel ≠ .constant 1 := by
      rcases List.mem_cons.mp (List.of_mem_zip m).1 with e | m
      · rw [e]; exact constant_one_ne_zero
      · exact hr _ m
    dsimp only
    apply Guarded.bind (Quietly.guarded (Word.free_quiet _)); intro index
    apply Guarded.bind (leaf_guarded _ _ _); intro row
    apply Guarded.bind (assertEqIf_guarded one _ _); intro _
    exact Quietly.guarded (Quietly.bind (hfold _) fun _ => Quietly.bind (mux_quiet _ _ _) fun _ =>
      Quietly.bind (Merkle.hash_quiet _) fun _ => Quietly.bind (Val.add_quiet _ _) fun _ =>
        Quietly.bind (Val.mul_quiet _ _) fun _ => Quietly.bind (Pool.give_quiet _ _) fun _ => Quietly.pure _)
  obtain ⟨pool,-,rows,cells⟩ := x
  dsimp only
  refine reachBind (Quietly.option _) r6 fun top q7 r7 => ?_
  refine reachBind (Val.mul_quiet _ _) r7 fun level q8 r8 => ?_
  refine reachBind (Pool.take_quiet _ _) r8 fun pool' q9 r9 => ?_
  refine Ends.bind ⟨fun h => shuffle_fresh h r9.state⟩ fun moved q10 ⟨qq,hmoved,_,hal⟩ => ?_
  subst hmoved
  set n := q9.parent.size
  set N := rows.length
  have new : s.parent.size ≤ n := r9.size
  refine Ends.bind (ends_mapM _ (fun pre ys q => Reach (queries.flatMap cellWords) s q ∧
      ys = (List.range pre.length).map (fun k => (slot n k).2) ∧
      ∀ k : Nat, k < N → ∀ i : Nat, i < 6 → (pre.length ≤ k ∨ 3 ≤ i) → Alone q (n + 6 * k + i))
    ⟨(r9.trans (Reach.of_quiet qq r9.state)).weaken (by simp),rfl,fun k hk i hi _ => hal _ (by omega) (by omega)⟩ ?step)
    fun values t ⟨rt,hv,ht⟩ => Ends.pure ⟨rt,n,_,new,hv,fun k hk j hj => ?_⟩
  case step =>
    intro pre x rest ys q hxs ⟨rq,hys,hal'⟩
    obtain ⟨hk,hx1,hx2⟩ := slot_zip hxs
    obtain ⟨⟨index,value⟩,query⟩ := x
    simp only [slot,Prod.mk.injEq] at hx1 hx2
    obtain ⟨rfl,rfl⟩ := hx1
    dsimp only
    refine ⟨fun h => ?_⟩
    obtain ⟨⟨_,q1⟩,h1,h2⟩ := Option.bind_eq_some_iff.mp h
    change some _ = some _ at h2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h2)
    have al (i : Nat) (hi : i < 3) : Alone q (n + 6 * pre.length + i) := hal' _ hk i (by omega) (.inl (Nat.le_refl _))
    have ap : Apart q (n + 6 * pre.length) (n + 6 * pre.length + 3) := apart_alone fun w l r => by
      have := al (w - (n + 6 * pre.length)) (by omega)
      rwa [show n + 6 * pre.length + (w - (n + 6 * pre.length)) = w by omega] at this
    have le : n + 6 * pre.length + 3 ≤ q.parent.size := (al 2 (by omega)).bound
    refine ⟨assertEq_frame h1 rq (.inl (apart_fresh ap (Nat.le_refl _) le)) (fresh_fine (by omega))
      (fun w m _ => List.mem_flatMap.mpr ⟨query,hx2,m⟩),by simp [hys,List.range_succ,slot],fun j hj i hi hji => ?_⟩
    simp only [List.length_append,List.length_singleton] at hji
    refine assertEq_alone h1 rq.state (hal' j hj i hi (by omega)) (fun x hx m => ?_) fun y hy m => ?_
    · simp only [Val.fromLimbs,Option.some.injEq] at hx
      subst hx
      simp only [Word,Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false] at m
      omega
    · exact absurd (hq query hx2 _ (by simpa [cellWords,hy] using m))
        (Nat.not_lt_of_le (Nat.le_trans new (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  simp only [List.length_zip,List.length_map,List.length_range] at hk
  have := ht k (Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)) (3 + j) (by omega) (.inr (by omega))
  rwa [← Nat.add_assoc] at this

/-- The take records of a pool have fine words. -/
private def TakesFine (P : Word → Prop) (p : Pool) : Prop := ∀ r ∈ p.takes, Cells P r.1 ∧ Cells P r.2

section
variable {s t : Builder}

private theorem vector_frees_new {m : Nat} {vs : Vector UInt64 m} {d : Vector Word m}
    (run : (vs.mapM Word.free).run s = some (d,t)) (size : s.parent.size = s.values.size) :
    Quiet s t ∧ ∀ w ∈ d.toList, s.parent.size ≤ w := by
  refine ⟨Quietly.vector _ Word.free_quiet run size,fun w m => ?_⟩
  rw [(vector_frees run).1,List.mem_range'_1] at m
  rw [size]; exact m.1

private theorem children_new {n m : Nat} {vs : Vector (Vector UInt64 m) n} {d : Vector (Vector Word m) n}
    (run : (Vector.mapM (fun c : Vector UInt64 m => c.mapM Word.free) vs).run s = some (d,t))
    (size : s.parent.size = s.values.size) : ∀ c ∈ d.toList, ∀ w ∈ c.toList, s.parent.size ≤ w := by
  refine ((ends_mapM vs.toList (fun _ ys q => Quiet s q ∧ ∀ c ∈ ys, ∀ w ∈ c.toList, s.parent.size ≤ w)
    ⟨Quiet.refl s,by simp⟩ fun pre x rest ys q _ ⟨qq,h⟩ => ⟨fun hx => ?_⟩).run (vector_run run)).2
  obtain ⟨q',hw⟩ := vector_frees_new hx (qq.values size)
  refine ⟨qq.trans q',fun c m w mw => ?_⟩
  rcases List.mem_append.mp m with m | m
  · exact h c m w mw
  · rw [List.mem_singleton.mp m] at mw; exact Nat.le_trans qq.size (hw w mw)

end

section
variable {old : List Word} {s₀ s : Builder} {p : Pool}

private theorem free_fine {v : UInt64} (r : Reach old s₀ s) :
    Ends s (Word.free v) (fun w t => Reach old s₀ t ∧ Fine old s₀ w) := by
  refine ⟨fun h => ⟨reach_quiet r (Word.free_quiet _ h r.state.size),(reach_closed r).new _ ?_⟩⟩
  simp [Word.free] at h; rw [← h.1,r.state.size]

private theorem mul_fine {a b : Val} (r : Reach old s₀ s) (ha : Cells (Fine old s₀) a) (hb : Cells (Fine old s₀) b) :
    Ends s (a.mul b) (fun v t => Reach old s₀ t ∧ Cells (Fine old s₀) v) :=
  ⟨fun h => ⟨reach_quiet r (Val.mul_quiet _ _ h r.state.size),mul_cellsP h r.state (reach_closed r).grows ha hb⟩⟩

private theorem word_fine {v : Val} (r : Reach old s₀ s) (hv : Cells (Fine old s₀) v) :
    Ends s (do
      let limbs ← v.limbs
      let pad ← Word.constant 0
      guard (limbs[1] = pad ∧ limbs[2] = pad)
      pure limbs[0]) (fun w t => Reach old s₀ t ∧ Fine old s₀ w) :=
  Ends.bind (P := fun x t => Reach old s₀ t ∧ ∀ w ∈ x.toList, Fine old s₀ w)
    ⟨fun h => ⟨reach_quiet r (Val.limbs_quiet _ h r.state.size),limbs_cellsP h r.state (reach_closed r) hv⟩⟩
    fun _ _ ⟨r1,hx⟩ => reachBind (Word.constant_quiet 0) r1 fun _ _ r2 => reachBind (Quietly.guard _) r2
      fun _ _ r3 => Ends.pure ⟨r3,hx _ (by simp)⟩

private theorem take_fine {c : Claim} (r : Reach old s₀ s) (hp : TakesFine (Fine old s₀) p)
    (hd : ∀ w ∈ c.digest.toList, Fine old s₀ w) (hi : Cells (Fine old s₀) c.index) (hl : Cells (Fine old s₀) c.level) :
    Ends s (p.take c) (fun p' t => Reach old s₀ t ∧ TakesFine (Fine old s₀) p') := by
  unfold Pool.take Claim.record
  dsimp only
  refine Ends.bind (Ends.bind (word_fine r hi) fun i _ ⟨r1,pi⟩ => Ends.bind (word_fine r1 hl) fun l _ ⟨r2,pl⟩ =>
    Ends.pure (P := fun (x : Val × Val) t => Reach old s₀ t ∧ Cells (Fine old s₀) x.1 ∧ Cells (Fine old s₀) x.2)
      ⟨r2,?_,?_⟩)
    fun x _ ⟨r3,h1,h2⟩ => Ends.pure ⟨r3,fun y m => ?_⟩
  · refine (cells_some rfl).mpr ?_
    simp only [Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false]
    rintro w (rfl | rfl | rfl) <;> exact hd _ (by simp)
  · refine (cells_some rfl).mpr ?_
    simp only [Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false]
    rintro w (rfl | rfl | rfl)
    exacts [hd _ (by simp),pi,pl]
  · rcases Array.mem_push.mp m with m | rfl
    · exact hp y m
    · exact ⟨h1,h2⟩

private theorem give_fine {c : Claim} (r : Reach old s₀ s) (hp : TakesFine (Fine old s₀) p) :
    Ends s (p.give c) (fun p' t => Reach old s₀ t ∧ TakesFine (Fine old s₀) p') := by
  unfold Pool.give; exact reachBind (Claim.record_quiet _) r fun _ _ r1 => Ends.pure ⟨r1,hp⟩

private theorem unit_fine {node : Node} (r : Reach old s₀ s) (hp : TakesFine (Fine old s₀) p) :
    Ends s (p.unit node) (fun p' t => Reach old s₀ t ∧ TakesFine (Fine old s₀) p') := by
  unfold Pool.unit
  refine Ends.bind (P := fun cs q => Reach old s₀ q ∧ ∀ c ∈ cs.toList, ∀ w ∈ c.toList, Fine old s₀ w)
    ⟨fun h => ⟨reach_quiet r (Quietly.vector _ (fun _ => Quietly.vector _ Word.free_quiet) h r.state.size),
      fun c m w mw => (reach_closed r).new w (children_new h r.state.size c m w mw)⟩⟩ fun children _ ⟨r1,hc⟩ => ?_
  refine Ends.bind (free_fine r1) fun index _ ⟨r2,hi⟩ => Ends.bind (free_fine r2) fun level _ ⟨r3,hl⟩ => ?_
  dsimp only
  refine Ends.bind (mul_fine r3 (cells_ofWord.mpr ⟨hi,(reach_closed r3).zero⟩) (cells_none rfl))
    fun child _ ⟨r4,hch⟩ => ?_
  refine Ends.bind (mul_fine r4 (cells_ofWord.mpr ⟨hl,(reach_closed r4).zero⟩) (cells_none rfl))
    fun below _ ⟨r5,hb⟩ => ?_
  refine reachBind (Merkle.hash_quiet _) r5 fun _ _ r6 => Ends.bind (give_fine r6 hp) fun _ _ ⟨r7,h7⟩ => ?_
  refine Ends.bind (take_fine r7 h7 (hc _ (by simp)) hch hb) fun _ _ ⟨r8,h8⟩ => ?_
  refine Ends.bind (P := fun v t => Reach old s₀ t ∧ Cells (Fine old s₀) v)
    ⟨fun h => ⟨reach_quiet r8 (Val.add_quiet _ _ h r8.state.size),
      add_cellsP h r8.state (reach_closed r8).grows hch (cells_none rfl)⟩⟩ fun _ _ ⟨r9,h9⟩ => ?_
  exact Ends.bind (take_fine r9 h8 (hc _ (by simp)) h9 hb) fun _ _ h => Ends.pure h

private theorem free_pool_fine {hint : Hint} (r : Reach old s₀ s) (hp : TakesFine (Fine old s₀) p) :
    Ends s (p.free hint) (fun p' t => Reach old s₀ t ∧ TakesFine (Fine old s₀) p') := by
  unfold Pool.free
  exact reachBind (Quietly.vector _ Word.free_quiet) r fun _ _ r1 => reachBind (Word.free_quiet _) r1 fun _ _ r2 =>
    reachBind (Word.free_quiet _) r2 fun _ _ r3 => give_fine r3 hp

private theorem sink_fine {hint : Hint} (r : Reach old s₀ s) (hp : TakesFine (Fine old s₀) p) :
    Ends s (p.sink hint) (fun p' t => Reach old s₀ t ∧ TakesFine (Fine old s₀) p') := by
  unfold Pool.sink
  refine Ends.bind (P := fun d q => Reach old s₀ q ∧ ∀ w ∈ d.toList, Fine old s₀ w)
    ⟨fun h => ⟨reach_quiet r (vector_frees_new h r.state.size).1,
      fun w m => (reach_closed r).new w ((vector_frees_new h r.state.size).2 w m)⟩⟩ fun _ _ ⟨r1,hd⟩ => ?_
  exact Ends.bind (free_fine r1) fun _ _ ⟨r2,hi⟩ =>
    take_fine r2 hp hd (cells_ofWord.mpr ⟨hi,(reach_closed r2).zero⟩) (cells_none rfl)

end

/-- `Pool.close` joins each fresh record of its shuffle with one take record. A take record that it makes holds new,
cached or zero words, so only the words of the take records before `close` can lose their aloneness. -/
theorem close_frame {p : Pool} {sizes : Sizes} {s : Builder} (st : PinState s) :
    Ends s (p.close sizes) (fun _ t => Reach (p.takes.toList.flatMap fun r => cellWords r.1 ++ cellWords r.2) s t) := by
  have h0 : TakesFine (Fine (p.takes.toList.flatMap fun r => cellWords r.1 ++ cellWords r.2) s) p := fun r m =>
    ⟨fun w mw _ => List.mem_flatMap.mpr ⟨r,by simpa using m,List.mem_append_left _ mw⟩,
      fun w mw _ => List.mem_flatMap.mpr ⟨r,by simpa using m,List.mem_append_right _ mw⟩⟩
  generalize p.takes.toList.flatMap (fun r => cellWords r.1 ++ cellWords r.2) = old at h0 ⊢
  unfold Pool.close
  refine reachBind (Quietly.list _ hintOf_quiet) (Reach.refl (old := old) st) fun _ q1 r1 => ?_
  refine reachBind (Quietly.list _ hintOf_quiet) r1 fun _ q2 r2 => ?_
  refine reachBind (Quietly.option _) r2 fun x q3 r3 => ?_
  obtain ⟨units,frees,sinks⟩ := x
  dsimp only
  have fold {β : Type} (xs : List β) {f : Pool → β → Build Pool} {p₀ : Pool} {q₀ : Builder}
      (step : ∀ {b q x}, Reach old s q → TakesFine (Fine old s) b →
        Ends q (f b x) (fun b' t => Reach old s t ∧ TakesFine (Fine old s) b'))
      (r₀ : Reach old s q₀) (h₀ : TakesFine (Fine old s) p₀) :
      Ends q₀ (xs.foldlM f p₀) (fun b q => Reach old s q ∧ TakesFine (Fine old s) b) :=
    ends_fold xs p₀ _ ⟨r₀,h₀⟩ fun _ _ _ ⟨r,h⟩ => step r h
  refine Ends.bind (fold units unit_fine r3 h0) fun p4 q4 ⟨r4,h4⟩ => ?_
  refine Ends.bind (fold frees free_pool_fine r4 h4) fun p5 q5 ⟨r5,h5⟩ => ?_
  refine Ends.bind (fold sinks sink_fine r5 h5) fun p6 q6 ⟨r6,h6⟩ => ?_
  refine reachBind (Quietly.list _ hintOf_quiet) r6 fun _ q7 r7 => ?_
  refine reachBind (Quietly.list _ hintOf_quiet) r7 fun _ q8 r8 => ?_
  refine reachBind (Quietly.option _) r8 fun dest q9 r9 => ?_
  refine Ends.bind ⟨fun h => shuffle_fresh h r9.state⟩ fun out q10 ⟨qq,hout,size,hal⟩ => ?_
  subst hout
  set n := q9.parent.size
  set N := p6.gives.toList.length
  have new : s.parent.size ≤ n := r9.size
  refine Ends.bind (Ends.loop _ _ _ (fun pre _ q => Reach old s q ∧ Apart q (n + 6 * pre.length) (n + 6 * N) ∧
      n + 6 * N ≤ q.parent.size) ⟨reach_quiet r9 qq,(apart_alone hal).mono (by simp),size⟩ ?step)
    fun _ t h => Ends.pure h.1
  intro pre x rest _ q hxs ⟨rq,ap,le⟩
  obtain ⟨hk,hx1,hx2⟩ := slot_zip hxs
  obtain ⟨fresh,take⟩ := x
  simp only at hx1 hx2
  subst hx1
  dsimp only
  obtain ⟨f1,f2⟩ := h6 take (by simpa using hx2)
  refine Ends.bind ⟨fun h => pending_step h rq ap (by omega) le (by omega) f1⟩ fun _ q1 ⟨r1,a1,l1⟩ => ?_
  refine Ends.bind ⟨fun h => pending_step (lo := n + 6 * pre.length + 3) h r1 a1 (by omega) l1 (by omega) f2⟩
    fun _ q2 ⟨r2,a2,l2⟩ => Ends.pure ⟨_,rfl,r2,a2.mono (by simp; omega),l2⟩

/-- `open` reads the entries of a tree without a join and opens the tree from them. -/
theorem open_frame {pool : Pool} {tree : Tree} {queries : List Val} {rowWords : OneHot} {leafWords : Nat}
    {fold : List Word → Build Val} {s : Builder} {tr : Transcript} (st : PinState s)
    (hfold : ∀ ws, Quietly (fold ws)) (hq : ∀ v ∈ queries, ∀ w ∈ cellWords v, w < s.parent.size) :
    WEnds s tr («open» pool tree queries rowWords leafWords fold) (fun r _ t =>
      Reach (queries.flatMap cellWords) s t ∧ OpenedValues s t r.1) := by
  unfold «open»
  refine WEnds.bind (WEnds.quiet (entries_quiet _ _ _ _ _) st.size fun _ _ _ h => h) fun x u q qq => ?_
  obtain ⟨entries,pool⟩ := x
  dsimp only
  exact WEnds.lift ((opening_frame (qq.state st) hfold fun v m w mw => Nat.lt_of_lt_of_le (hq v m w mw) qq.size).imp
    fun _ t ⟨rt,lo,m,hlo,hv,hal⟩ => ⟨(Reach.of_quiet qq st).trans rt,lo,m,Nat.le_trans qq.size hlo,hv,hal⟩)

end VerifierCircuit.Proof.Pins.Pool
