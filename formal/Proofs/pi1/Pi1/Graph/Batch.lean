module

public import Pi1.Graph.Main
public import Pi1.Hazard.Defs
public import Pi1.Sound.Code.Pure

/-!
# The recorder's batch simulates the verifier's

`batch` reads the sumcheck's rounds and the stacks' values and computes each combined claim's weight (`weightAt`).
The weight's ring-switch term makes one node of its point and `1 + r` (`Channel.ringWeight`), which stands for the
verifier's value only when the two have one length: the point at least its column's variables long, and the batch
point too (`RingOk`). What the recorder's runs return, whatever the stream (`Post`), carries those lengths: the
sumcheck's point has the batch's variables, the eq cache keeps its point and `1 + r`, `weightAt`'s rows of the ring
twist are at most their point's and the batch point's length. With them, `sim_weightAt` and **`sim_batch`**.
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics

variable {env : Env}

/-! ## What a recorder's run returns -/

/-- **`P` holds of whatever `x` returns**, from every recorder. -/
def Post {α : Type} (x : RecordM α) (P : α → Prop) : Prop := ∀ r a, (runR x r).1 = .ok a → P a

theorem Post.true' {α : Type} (x : RecordM α) : Post x fun _ ↦ True := fun _ _ _ ↦ trivial

theorem Post.pure' {α : Type} {P : α → Prop} {a : α} (h : P a) : Post (pure a) P := by
  intro r a' ha
  have : a = a' := by simpa [runR_pure] using ha
  exact this ▸ h

theorem Post.mono {α : Type} {x : RecordM α} {P Q : α → Prop} (h : Post x P) (hPQ : ∀ a, P a → Q a) : Post x Q :=
  fun r a ha ↦ hPQ a (h r a ha)

theorem Post.bind {α β : Type} {x : RecordM α} {f : α → RecordM β} {P : α → Prop} {Q : β → Prop}
    (hx : Post x P) (hf : ∀ a, P a → Post (f a) Q) : Post (x >>= f) Q := by
  intro r b h
  rw [runR_bind] at h
  revert h
  rcases hxr : (runR x r).1 with e | a
  · intro h
    exact absurd h (by simp)
  · intro h
    exact hf a (hx r a hxr) _ _ h

/-- A step whose result does not matter, then the rest. -/
theorem Post.skip {α β : Type} {x : RecordM α} {f : α → RecordM β} {Q : β → Prop} (hf : ∀ a, Post (f a) Q) :
    Post (x >>= f) Q :=
  Post.bind (Post.true' x) fun a _ ↦ hf a

/-- A map, whatever the step returns. -/
theorem Post.map' {α β : Type} {x : RecordM α} {f : α → β} {Q : β → Prop} (h : ∀ a, Q (f a)) :
    Post (f <$> x) Q := by
  rw [map_eq_bind_pure_comp]
  exact Post.skip fun a ↦ Post.pure' (h a)

theorem Post.foldlM {ι σ : Type} {f : σ → ι → RecordM σ} (P : ι → Prop) {I : σ → Prop}
    (hf : ∀ a x, P x → I a → Post (f a x) I) :
    ∀ (xs : List ι) (a : σ), (∀ x ∈ xs, P x) → I a → Post (xs.foldlM f a) I
  | [], _, _, ha => by
    simp only [List.foldlM_nil]
    exact Post.pure' ha
  | x :: xs, a, hx, ha => by
    rw [List.foldlM_cons]
    exact Post.bind (hf a x (hx x (List.mem_cons_self ..)) ha) fun b hb ↦
      Post.foldlM P hf xs b (fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)) hb

/-- A fold whose steps each add `k` to `g`. -/
theorem Post.foldlM_count {ι σ : Type} {f : σ → ι → RecordM σ} (g : σ → Nat) (k : Nat)
    (hf : ∀ a x, Post (f a x) fun b ↦ g b = g a + k) :
    ∀ (xs : List ι) (a : σ), Post (xs.foldlM f a) fun b ↦ g b = g a + k * xs.length
  | [], a => by
    simp only [List.foldlM_nil]
    exact Post.pure' (by simp)
  | x :: xs, a => by
    rw [List.foldlM_cons]
    exact Post.bind (hf a x) fun b hb ↦ Post.mono (Post.foldlM_count g k hf xs b) fun c hc ↦ by
      rw [hc, hb, List.length_cons]
      ring

theorem Post.mapM_length {ι α : Type} (f : ι → RecordM α) :
    ∀ xs : List ι, Post (xs.mapM f) fun l ↦ l.length = xs.length
  | [] => by
    simp only [List.mapM_nil]
    exact Post.pure' rfl
  | x :: xs => by
    rw [List.mapM_cons]
    exact Post.skip fun _ ↦ Post.bind (Post.mapM_length f xs) fun l hl ↦ Post.pure' (by simp [hl])

/-- **`pfin t`**: steps whose results do not matter, through `let`s, conditionals and matches, down to each
`pure`, whose value `t` proves the property of. -/
macro "pfin " t:term : tactic => `(tactic| repeat' (first
  | (refine Post.pure' ?_; exact $t)
  | (refine Post.map' fun _ ↦ ?_; exact $t)
  | (simp only [pure_bind])
  | (refine Post.skip fun _ ↦ ?_)
  | dsimp only
  | split))

/-- **`pfinb b t`**: `pfin t`, a step that `b` describes kept (its result split). -/
macro "pfinb " b:term ", " t:term : tactic => `(tactic| repeat' (first
  | (refine Post.pure' ?_; exact $t)
  | (refine Post.map' fun _ ↦ ?_; exact $t)
  | (refine Post.bind $b fun res _ ↦ ?_; obtain ⟨_, _⟩ := res)
  | (simp only [pure_bind])
  | (refine Post.skip fun _ ↦ ?_)
  | dsimp only
  | split))

variable {α β γ δ : Type} [Rel α β] [Rel γ δ]

theorem SimAt.withPost {w : Val} {x : RecordM α} {y : ChannelM Id β} {P : α → Prop} (hx : SimAt env w x y)
    (hp : Post x P) : SimG env w x y (· = ·) fun _ a ↦ P a := by
  intro r hg hr
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6, -, h8⟩ := hx r hg hr
  exact ⟨a, b, h1, h2, h3, h4, h5, h6, hp r a h1, h8⟩

/-- **Sequencing** with what the step returns. -/
theorem SimAt.bindPost {w : Val} {x : RecordM α} {y : ChannelM Id β} {f : α → RecordM γ} {g : β → ChannelM Id δ}
    {P : α → Prop} (hx : SimAt env w x y) (hp : Post x P)
    (hf : ∀ w' a b, w.Le w' → Rel.R w' a b → P a → SimAt env w' (f a) (g b)) :
    SimAt env w (x >>= f) (y >>= g) :=
  SimG.bindQ (hx.withPost hp) hf

/-- **A fold** over items satisfying `P`, its accumulator keeping `I`. -/
theorem SimAt.foldlM_inv {w : Val} {ι ι' σ σ' : Type} [Rel ι ι'] [Rel σ σ'] {f : σ → ι → RecordM σ}
    {g : σ' → ι' → ChannelM Id σ'} (P : ι → Prop) (I : σ → Prop)
    (hf : ∀ w' a b x x', w.Le w' → Rel.R w' a b → Rel.R w' x x' → P x → I a → SimAt env w' (f a x) (g b x'))
    (hI : ∀ a x, P x → I a → Post (f a x) I) :
    ∀ {xs : List ι} {xs' : List ι'} {a : σ} {b : σ'}, Rel.R w xs xs' → Rel.R w a b → (∀ x ∈ xs, P x) → I a →
      SimAt env w (xs.foldlM f a) (xs'.foldlM g b)
  | [], [], _, _, _, hab, _, _ => SimAt.pure hab
  | x :: xs, x' :: xs', a, b, hxs, hab, hP, ha => by
    cases hxs with
    | cons hx hxs =>
      simp only [List.foldlM_cons]
      exact SimAt.bindPost (hf w a b x x' (Val.Le.refl w) hab hx (hP x (List.mem_cons_self ..)) ha)
        (hI a x (hP x (List.mem_cons_self ..)) ha) fun w' a' b' hw hab' ha' ↦
        SimAt.foldlM_inv P I (fun w'' a b x x' hw' ↦ hf w'' a b x x' (hw.trans hw')) hI (Rel.mono hw hxs) hab'
          (fun y hy ↦ hP y (List.mem_cons_of_mem _ hy)) ha'

theorem SimAt.foldlM_inv_arr {w : Val} {ι ι' σ σ' : Type} [Rel ι ι'] [Rel σ σ'] {f : σ → ι → RecordM σ}
    {g : σ' → ι' → ChannelM Id σ'} (P : ι → Prop) (I : σ → Prop)
    (hf : ∀ w' a b x x', w.Le w' → Rel.R w' a b → Rel.R w' x x' → P x → I a → SimAt env w' (f a x) (g b x'))
    (hI : ∀ a x, P x → I a → Post (f a x) I) {xs : Array ι} {xs' : Array ι'} {a : σ} {b : σ'}
    (hxs : Rel.R w xs xs') (hab : Rel.R w a b) (hP : ∀ x ∈ xs.toList, P x) (ha : I a) :
    SimAt env w (xs.foldlM f a) (xs'.foldlM g b) := by
  rw [← Array.foldlM_toList, ← Array.foldlM_toList]
  exact SimAt.foldlM_inv P I hf hI hxs hab hP ha

/-! ## The eq cache keeps its point and `1 + r` -/

/-- `c'` has `c`'s point and `1 + r`. -/
abbrev CacheFix (c c' : EqCache Nat) : Prop := c'.r = c.r ∧ c'.onePlusR = c.onePlusR

theorem cacheFix_len {c c' : EqCache Nat} {n : Nat} (h : CacheFix c c') (hc : c.onePlusR.length = n) :
    c'.onePlusR.length = n := by
  rw [h.2]
  exact hc

theorem post_cacheNew (r : List Nat) :
    Post (EqCache.new (M := RecordM) r) fun c ↦ c.onePlusR.length = r.length := by
  unfold EqCache.new
  exact Post.bind (Post.mapM_length _ r) fun l hl ↦ Post.pure' hl

theorem post_selector (offset : Nat) :
    ∀ (fuel : Nat) (c : EqCache Nat) (fr : Nat),
      Post (c.selector (M := RecordM) fr offset fuel) fun res ↦ CacheFix c res.2
  | 0, c, fr => by
    unfold EqCache.selector
    pfin ⟨rfl, rfl⟩
  | fuel + 1, c, fr => by
    unfold EqCache.selector
    pfinb (post_selector offset fuel c (fr + 1)), (by first | exact ⟨rfl, rfl⟩ | assumption)

theorem post_twistedPoint (id : Nat) (point : List Nat) :
    ∀ (twist : Nat) (c : EqCache Nat), Post (c.twistedPoint (M := RecordM) id point twist) fun res ↦ CacheFix c res.2
  | 0, c => by
    unfold EqCache.twistedPoint
    exact Post.pure' ⟨rfl, rfl⟩
  | twist + 1, c => by
    unfold EqCache.twistedPoint
    pfinb (post_twistedPoint id point twist c), (by first | exact ⟨rfl, rfl⟩ | assumption)

theorem post_row (c : EqCache Nat) (id : Nat) (point : List Nat) (len twist : Nat) :
    Post (c.row (M := RecordM) id point len twist) fun res ↦ CacheFix c res.2 := by
  unfold EqCache.row
  pfinb (post_twistedPoint id point twist c), (by first | exact ⟨rfl, rfl⟩ | assumption)

/-- A column's variables in a layout (`weightPart`'s). -/
def colVarsIn (layout : StackLayout) (col : Column) : Nat := ((layout.limbs col).head?.map (·.2.1)).getD 0

/-- The columns summed so far, each with its variables. -/
abbrev PartsOk (layout : StackLayout) (parts : List (Column × Nat × Nat)) : Prop :=
  ∀ e ∈ parts, e.2.1 = colVarsIn layout e.1

theorem post_weightPart (layout : StackLayout) (basis : List Nat) (parts : List (Column × Nat × Nat))
    (cache : EqCache Nat) (column : Column) (hp : PartsOk layout parts) :
    Post (weightPart (M := RecordM) layout basis parts cache column) fun res ↦
      res.1.1 = colVarsIn layout column ∧ PartsOk layout res.2.1 ∧ CacheFix cache res.2.2 := by
  unfold weightPart
  split
  next fst vars sum hf =>
    apply Post.pure'
    refine ⟨?_, hp, rfl, rfl⟩
    have h1 := List.find?_some hf
    have h2 := hp _ (List.mem_of_find?_eq_some hf)
    simp only [beq_iff_eq] at h1
    rw [← h1]
    exact h2
  next =>
    refine Post.skip fun z ↦ Post.bind (Post.foldlM (I := fun acc : Nat × EqCache Nat ↦ CacheFix cache acc.2)
      (fun _ ↦ True) (fun acc x _ hacc ↦ ?_) _ _ (fun _ _ ↦ trivial) (by exact ⟨rfl, rfl⟩)) fun res hres ↦ ?_
    · obtain ⟨sum, c⟩ := acc
      obtain ⟨limb, v, offset⟩ := x
      have hacc' : CacheFix cache c := hacc
      dsimp only
      refine Post.bind (post_selector offset 64 c _) fun s hs ↦ ?_
      obtain ⟨selector, c'⟩ := s
      have hs' : CacheFix cache c' := ⟨hs.1.trans hacc'.1, hs.2.trans hacc'.2⟩
      pfin hs'
    · obtain ⟨sum, c⟩ := res
      apply Post.pure'
      refine ⟨rfl, fun e he ↦ ?_, hres⟩
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hp e he
      · rfl

/-! ## The weight at the batch point -/

/-- **A ring-twist term's lengths**: its point (in the claim) and the batch point at least its column's variables
long. -/
abbrev RingOk (claim : Combined Nat) (layout : StackLayout) (n : Nat) (t : Column × Nat × Nat × Nat) : Prop :=
  t.2.2.1 = ringTwist → (∀ j, t.1 ≠ .qflockSlot j) →
    colVarsIn layout t.1 ≤ (claim.points.getD t.2.1 []).length ∧ colVarsIn layout t.1 ≤ n

/-- A row of `weightAt` of the ring twist is at most its point's and the batch point's length. -/
abbrev RowOk (claim : Combined Nat) (n : Nat) (e : (Nat × Nat × Nat) × Nat) : Prop :=
  e.1.2.2 = ringTwist → e.1.2.1 ≤ (claim.points.getD e.1.1 []).length ∧ e.1.2.1 ≤ n

theorem rowOk_set! {claim : Combined Nat} {n : Nat} {rows : Array ((Nat × Nat × Nat) × Nat)}
    (h : ∀ e ∈ rows.toList, RowOk claim n e) (i : Nat) {x : (Nat × Nat × Nat) × Nat} (hx : RowOk claim n x) :
    ∀ e ∈ (rows.set! i x).toList, RowOk claim n e := by
  intro e he
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at he
  rcases List.mem_or_eq_of_mem_set he with he | rfl
  · exact h e he
  · exact hx

theorem rowOk_push {claim : Combined Nat} {n : Nat} {rows : Array ((Nat × Nat × Nat) × Nat)}
    (h : ∀ e ∈ rows.toList, RowOk claim n e) {x : (Nat × Nat × Nat) × Nat} (hx : RowOk claim n x) :
    ∀ e ∈ (rows.push x).toList, RowOk claim n e := by
  intro e he
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
  rcases he with he | rfl
  · exact h e he
  · exact hx

/-- **What `weightAt`'s fold over the terms keeps**: its rows' lengths (`RowOk`), the columns summed with their
variables (`PartsOk`), and the eq cache's `1 + r` of the batch point's length `n`. -/
abbrev TermsInv (claim : Combined Nat) (layout : StackLayout) (n : Nat)
    (acc : Array ((Nat × Nat × Nat) × Nat) × Array (Nat × Nat) × List (Nat × Nat) × List (Column × Nat × Nat) ×
      EqCache Nat) : Prop :=
  (∀ e ∈ acc.1.toList, RowOk claim n e) ∧ PartsOk layout acc.2.2.2.1 ∧ acc.2.2.2.2.onePlusR.length = n

/-- **A term on a column keeps `TermsInv`** (`weightAt`'s fold, a term not on a `q_flock` slot): its row has its
column's variables, so its lengths when it is the ring twist's (`RingOk`). -/
theorem post_weightAt_column {claim : Combined Nat} {layout : StackLayout} {n : Nat} (basis : List Nat)
    {rows : Array ((Nat × Nat × Nat) × Nat)} {slots : Array (Nat × Nat)} {slotBitsOf : List (Nat × Nat)}
    {parts : List (Column × Nat × Nat)} {cache : EqCache Nat} {column : Column} {p twist coefficient : Nat}
    (hx : RingOk claim layout n (column, p, twist, coefficient)) (hcol : ∀ j, column ≠ .qflockSlot j)
    (ha : TermsInv claim layout n (rows, slots, slotBitsOf, parts, cache)) :
    Post (do
      let ((vars, sum), parts, cache) ← weightPart (M := RecordM) layout basis parts cache column
      let c ← Channel.mul coefficient sum
      let rows ← match rows.findIdx? (·.1 == (p, vars, twist)) with
        | some i => do pure (rows.set! i ((p, vars, twist), ← Channel.add rows[i]!.2 c))
        | none => pure (rows.push ((p, vars, twist), c))
      pure (rows, slots, slotBitsOf, parts, cache)) (TermsInv claim layout n) := by
  obtain ⟨hrows, hparts, hc1⟩ := ha
  have hrows' : ∀ e ∈ rows.toList, RowOk claim n e := hrows
  have hc1' : cache.onePlusR.length = n := hc1
  refine Post.bind (post_weightPart layout basis parts cache column hparts) fun res hres ↦ ?_
  obtain ⟨⟨vars, sum⟩, parts', cache'⟩ := res
  obtain ⟨hv, hparts', hfix⟩ := hres
  have hv' : vars = colVarsIn layout column := hv
  have hnew : ∀ s, RowOk claim n ((p, vars, twist), s) := fun s htw ↦ by
    rw [hv']
    exact hx htw hcol
  have hc' : cache'.onePlusR.length = n := by
    rw [show cache'.onePlusR = cache.onePlusR from hfix.2]
    exact hc1'
  have hpp : PartsOk layout parts' := hparts'
  pfin (by first
    | exact ⟨rowOk_set! hrows' _ (hnew _), hpp, hc'⟩
    | exact ⟨rowOk_push hrows' (hnew _), hpp, hc'⟩)

/-- **A row of the weight** (`weightAt`'s fold over the rows): the ring twist's by `ringWeight` on its lengths (at
most the point's and the batch point's, `RowOk`), the others by the eq cache's row. -/
theorem sim_weightAt_row {w : Val} {claim : Combined Nat} {claim' : Combined E}
    (hpts : Rel.R w claim.points claim'.points) {ringMap : List Nat} {ringMap' : List E}
    (hm : Rel.R w ringMap ringMap') (baseId p len twist : Nat) {total sum : Nat} {total' sum' : E}
    (htotal : Rel.R w total total') (hsum : Rel.R w sum sum') {c : EqCache Nat} {c' : EqCache E}
    (hcc : Rel.R w c c') {n : Nat} (hcn : c.onePlusR.length = n)
    (hrow : RowOk claim n ((p, len, twist), sum)) :
    SimAt env w
      (do
        let (row, cache) ← if twist = ringTwist then do
            pure (← Channel.ringWeight ((claim.points.getD p []).take len) (c.onePlusR.take len) ringMap, c)
          else c.row (M := RecordM) (baseId + p) (claim.points.getD p []) len twist
        pure (← Channel.add total (← Channel.mul row sum), cache))
      (do
        let (row, cache) ← if twist = ringTwist then do
            pure (← Channel.ringWeight ((claim'.points.getD p []).take len) (c'.onePlusR.take len) ringMap', c')
          else c'.row (M := ChannelM Id) (baseId + p) (claim'.points.getD p []) len twist
        pure (← Channel.add total' (← Channel.mul row sum'), cache)) := by
  have hp := rel_getD hpts p (d := []) (d' := []) List.Forall₂.nil
  refine SimAt.ite (twist = ringTwist) (fun h ↦ ?_) (fun _ ↦ ?_)
  · refine SimAt.bind (sim_ringWeight (rel_take _ hp) (rel_take _ hcc.2.1) hm ?_) fun w9 x x' hw9 hx ↦ ?_
    · obtain ⟨h1, h2⟩ := hrow h
      dsimp only at h1 h2
      simp only [List.length_take]
      omega
    · rel_up hw9
      sauto
  · sstep (sim_eqCacheRow hcc _ hp _ _)
    sauto

/-- **The weight at the batch point**, when the ring-twist terms' lengths allow the ring weight's node. The fold over
the terms keeps `TermsInv` (`post_weightAt_column`); the fold over the rows computes each row
(`sim_weightAt_row`); then the slots. -/
theorem sim_weightAt {w : Val} {claim : Combined Nat} {claim' : Combined E} (hc : Rel.R w claim claim')
    (layout : StackLayout) {r : List Nat} {r' : List E} (hr : Rel.R w r r') (baseId : Nat)
    {ringMap : List Nat} {ringMap' : List E} (hm : Rel.R w ringMap ringMap')
    (hring : ∀ t ∈ claim.terms, RingOk claim layout r.length t) :
    SimAt env w (weightAt (M := RecordM) claim layout r baseId ringMap)
      (weightAt (M := ChannelM Id) claim' layout r' baseId ringMap') := by
  have hl : ∀ p, (claim'.points.getD p []).length = (claim.points.getD p []).length := fun p ↦
    (rel_length' (rel_getD hc.1 p (List.Forall₂.nil))).symm
  have hpts : Rel.R w claim.points claim'.points := hc.1
  unfold weightAt
  simp only [hl]
  refine SimAt.bindPost (sim_eqCacheNew hr) (post_cacheNew r) fun w1 cache cache' hw1 hcache hcn ↦ ?_
  rel_up hw1
  refine SimAt.bind sim_limbBasis fun w2 basis basis' hw2 hbasis ↦ ?_
  rel_up hw2
  rel_split
  -- The terms: rows (the ring twist's at most its lengths), slots, the columns summed, the cache.
  refine SimAt.bindPost (SimAt.foldlM (fun w3 a b x x' hw3 hab hx ↦ ?_) (by srel) (by srel))
    (Post.foldlM (RingOk claim layout r.length) (I := TermsInv claim layout r.length) (fun a x hx ha ↦ ?_)
      claim.terms _ hring ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, hcn⟩) fun w4 acc acc' hw4 hacc hI ↦ ?_
  · rel_up hw3
    rel_split
    sauto
  · obtain ⟨rows, slots, slotBitsOf, parts, c⟩ := a
    obtain ⟨column, p, twist, coefficient⟩ := x
    dsimp only
    split
    · pfin ha
    · rename_i hcol
      exact post_weightAt_column basis hx (fun j h ↦ hcol j h) ha
  -- The rows: the ring twist's weight node of one length.
  rel_up hw4
  rel_split
  obtain ⟨hrows, -, hc1⟩ := hI
  refine SimAt.bind sim_zero fun w5 t0 t0' hw5 ht0 ↦ ?_
  rel_up hw5
  refine SimAt.bind (SimAt.foldlM_inv_arr (RowOk claim r.length) (fun acc ↦ acc.2.onePlusR.length = r.length)
    (fun w6 a b x x' hw6 hab hx hP ha ↦ ?_) (fun a x _ ha ↦ ?_) (by srel) (by srel) hrows hc1)
    fun w7 q q' hw7 hq ↦ ?_
  · obtain ⟨total, c⟩ := a
    obtain ⟨total', c'⟩ := b
    obtain ⟨⟨p, len, twist⟩, sum⟩ := x
    obtain ⟨⟨p', len', twist'⟩, sum'⟩ := x'
    obtain ⟨htotal, hcc⟩ := hab
    obtain ⟨⟨hp, hlen, htw⟩, hsum⟩ := hx
    cases Rel.Data.eq hp
    cases Rel.Data.eq hlen
    cases Rel.Data.eq htw
    rel_up hw6
    exact sim_weightAt_row hpts hm baseId p len twist htotal hsum hcc (n := r.length) ha hP
  · obtain ⟨total, c⟩ := a
    obtain ⟨⟨p, len, twist⟩, sum⟩ := x
    have ha' : c.onePlusR.length = r.length := ha
    dsimp only
    split
    · pfin ha'
    · pfinb (post_row c _ _ _ _), (cacheFix_len ‹_› ha')
  -- The slots.
  rel_up hw7
  rel_split
  sauto

/-! ## The batch -/

/-- The sumcheck's point has its variables. -/
theorem post_sumcheckDrawn (claim count : Nat) (equalities : List (Option Nat)) (narrowed : Bool) :
    Post (sumcheckDrawn (M := RecordM) claim count equalities narrowed) fun res ↦
      res.1.length = equalities.length := by
  unfold sumcheckDrawn
  refine Post.bind (Post.foldlM_count (fun acc : Array Nat × Nat ↦ acc.1.size) 1 (fun a x ↦ ?_) _ _)
    fun res hres ↦ ?_
  · obtain ⟨point, cl⟩ := a
    pfin (by simp)
  · obtain ⟨point, cl⟩ := res
    apply Post.pure'
    simpa using hres

theorem post_sumcheckPairsDrawn (claim degree vars : Nat) (narrowed : Bool) :
    Post (sumcheckPairsDrawn (M := RecordM) claim degree vars narrowed) fun res ↦ res.1.length = vars := by
  unfold sumcheckPairsDrawn
  refine Post.bind (Post.foldlM_count (fun acc : Array Nat × Array Nat × Nat ↦ acc.1.size) 2 (fun a x ↦ ?_) _ _)
    fun res hres ↦ ?_
  · obtain ⟨point, ch, cl⟩ := a
    pfin (by simp)
  · obtain ⟨point, ch, cl⟩ := res
    simp only [List.length_range, Array.size_empty, Nat.zero_add] at hres
    dsimp only
    split
    · refine Post.bind (post_sumcheckDrawn _ _ _ _) fun q hq ↦ ?_
      obtain ⟨last, cl'⟩ := q
      simp only [List.length_cons, List.length_nil] at hq
      apply Post.pure'
      show (point ++ last.toArray).toList.length = vars
      simp only [Array.length_toList, Array.size_append, List.size_toArray]
      omega
    · apply Post.pure'
      show point.toList.length = vars
      simp only [Array.length_toList]
      omega

/-- **`batch`**: the sumcheck, the stacks' values, each claim's weight, the terminal. -/
theorem sim_batch {w : Val} {combined : List (Commitment × Combined Nat)}
    {combined' : List (Commitment × Combined E)} (hc : Rel.R w combined combined')
    (layouts : List (Commitment × StackLayout)) {ringMap : List Nat} {ringMap' : List E}
    (hm : Rel.R w ringMap ringMap') {lambda : Nat} {lambda' : E} (hl : Rel.R w lambda lambda')
    (hring : ∀ cc ∈ combined, ∀ t ∈ cc.2.terms,
      RingOk cc.2 (Pi1.Hazard.layoutAt layouts cc.1) (Pi1.Sound.Code.batchVarsOf layouts) t) :
    SimAt env w (batch (M := RecordM) combined layouts ringMap lambda)
      (batch (M := ChannelM Id) combined' layouts ringMap' lambda') := by
  have hlen : combined'.length = combined.length := (rel_length' hc).symm
  unfold batch
  simp only [hlen]
  sop
  sop
  sop
  refine SimAt.bindPost (sim_sumcheckPairsDrawn (by srel) _ _ _) (post_sumcheckPairsDrawn _ _ _ _)
    fun w1 q q' hw1 hq hqlen ↦ ?_
  rel_up hw1
  obtain ⟨r, ch, last⟩ := q
  obtain ⟨r', ch', last'⟩ := q'
  obtain ⟨hr, hch, hlast⟩ := hq
  dsimp only at hqlen ⊢
  sop
  sop
  sop
  refine SimAt.bind (SimAt.foldlM_inv (fun x ↦ x.1.1 ∈ combined) (fun _ ↦ True)
    (fun w2 a b x x' hw2 hab hx hP _ ↦ ?_) (fun _ _ _ _ ↦ Post.mono (Post.true' _) fun _ _ ↦ trivial) (by srel)
    (by srel) (fun x hx ↦ (List.of_mem_zip (Base.mem_of_mem_zipIdx hx)).1) trivial) fun w3 q q' hw3 hq ↦ ?_
  · obtain ⟨sum, scale, openings⟩ := a
    obtain ⟨sum', scale', openings'⟩ := b
    obtain ⟨⟨⟨commitment, claim⟩, value⟩, k⟩ := x
    obtain ⟨⟨⟨commitment', claim'⟩, value'⟩, k'⟩ := x'
    obtain ⟨hsum, hscale, hopenings⟩ := hab
    obtain ⟨⟨⟨hcm, hclaim⟩, hvalue⟩, hk⟩ := hx
    cases Rel.Data.eq hcm
    cases Rel.Data.eq hk
    rel_up hw2
    dsimp only at hP ⊢
    refine SimAt.bind (sim_weightAt hclaim _ hr _ hm fun t ht htw hcol ↦ ?_) fun w4 x x' hw4 hx ↦ ?_
    · obtain ⟨h1, h2⟩ := hring _ hP t ht htw hcol
      refine ⟨h1, ?_⟩
      rw [hqlen]
      exact h2
    · rel_up hw4
      sauto
  · rel_up hw3
    rel_split
    sauto

end Pi1.Graph

end

/-- info: 'Pi1.Graph.sim_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Graph.sim_batch
