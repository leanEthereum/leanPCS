module

public import VerifierCircuit.Proof.FinishPoolPorts
public import VerifierCircuit.Proof.ComposePinsPoolQuiet
public import VerifierCircuit.Proof.ComposePinsUQuiet
public import VerifierCircuit.Proof.FinishShuffleClasses
public import VerifierCircuit.Proof.FinishBooleanClasses
public import VerifierCircuit.Proof.SwitchClasses
public import VerifierCircuit.Proof.ComposeSerializePool

/-! # Copy classes and address evidence of the Merkle pool

Each operation of the pool and of one opening keeps the descriptor classes of the words before it, and each word that
the serializer reads from the pool has evidence of a compact address (`Reached`). The children of a unit are inputs
of its hash, and the index and the level of a unit and the index of an entry are words of a source record of a
shuffle. A row word is a stored input that reaches the leaf hash. A `repeat` selector is a Boolean wire. The tree,
the one-hots and the query slots of an opening come from the walk, which gives their evidence. The joins of the pool
are the assertions against the fresh records of a shuffle, the guarded assertions and the Boolean checks.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit
open LeanPCS.Spec.VerifierCircuit.Universal.Merkle
attribute [local instance] growthInvariant

/-- A run from `s` extends the recording, keeps the older descriptor classes and ends in `P`. -/
structure Classes {α : Type} (s : Builder) (f : Build α) (P : α → Builder → Prop) : Prop where
  run {x t} : f.run s = some (x,t) → RecordingGrowth s t ∧ ClassesKept s t ∧ P x t

namespace Classes

variable {α β : Type} {s : Builder} {P Q : α → Builder → Prop}

theorem pure {x : α} (h : P x s) : Classes s (Pure.pure x) P := ⟨fun run => by
  cases run; exact ⟨growthInvariant.refl _,fun _ => id,h⟩⟩

theorem bind {R : β → Builder → Prop} {f : Build α} {g : α → Build β} (hs : ForestReady s)
    (first : Classes s f P)
    (next : ∀ x b, ForestReady b → RecordingGrowth s b → ClassesKept s b → P x b → Classes b (g x) R) :
    Classes s (f >>= g) R := by
  constructor; intro y u run
  rw [StateT.run_bind] at run
  obtain ⟨⟨x,b⟩,head,tail⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨g₁,k₁,hx⟩ := first.run head
  obtain ⟨g₂,k₂,hy⟩ := (next x b (g₁.forest hs) g₁ k₁ hx).run tail
  exact ⟨growthInvariant.trans g₁ g₂,fun j h => k₂ j (k₁ j h),hy⟩

theorem action {f : Build α} (hs : ForestReady s) (a : ClassAction f)
    (post : ∀ {x t}, f.run s = some (x,t) → P x t) : Classes s f P :=
  ⟨fun run => let ⟨g,k⟩ := a hs run; ⟨g,k,post run⟩⟩

theorem quiet {f : Build α} (hs : ForestReady s) (keep : KeepsPorts f) (q : Pins.Quietly f) :
    Classes s f (fun _ _ => True) :=
  action hs (ClassAction.quiet keep q) fun _ => trivial

theorem post {f : Build α} (h : Classes s f P) (k : ∀ x t, RecordingGrowth s t → ClassesKept s t → P x t → Q x t) :
    Classes s f Q := ⟨fun run => let ⟨g,kept,p⟩ := h.run run; ⟨g,kept,k _ _ g kept p⟩⟩

/-- A map keeps a property of each result that later steps keep. -/
theorem list {xs : List β} {f : β → Build α}
    (grow : ∀ {y b c}, ForestReady b → P y b → RecordingGrowth b c → ClassesKept b c → P y c) (hs : ForestReady s)
    (each : ∀ x ∈ xs, ∀ b, ForestReady b → RecordingGrowth s b → Classes b (f x) P) :
    Classes s (xs.mapM f) (fun ys b => ∀ y ∈ ys, P y b) := by
  induction xs generalizing s with
  | nil => exact pure (by simp)
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact bind hs (each x (by simp) s hs (growthInvariant.refl _)) fun y b hb g _ hy =>
      bind hb (ih hb fun z hz c hc gc => each z (.tail _ hz) c hc (growthInvariant.trans g gc))
        fun ys _ _ g' k hys => pure (List.forall_mem_cons.mpr ⟨grow hb hy g' k,hys⟩)

theorem vector {n : Nat} {xs : Vector β n} {f : β → Build α}
    (grow : ∀ {y b c}, ForestReady b → P y b → RecordingGrowth b c → ClassesKept b c → P y c) (hs : ForestReady s)
    (each : ∀ x ∈ xs.toList, ∀ b, ForestReady b → RecordingGrowth s b → Classes b (f x) P) :
    Classes s (xs.mapM f) (fun ys b => ∀ y ∈ ys.toList, P y b) := by
  have eq : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  constructor; intro ys t run
  exact (list (P := P) grow hs each).run (x := ys.toList) (by rw [← eq]; simp only [StateT.run_map,run]; rfl)

/-- A fold keeps an invariant of its accumulator. -/
theorem fold {xs : List β} {a : α} {f : α → β → Build α} (I : α → Builder → Prop) (hs : ForestReady s)
    (init : I a s) (step : ∀ x ∈ xs, ∀ v b, ForestReady b → I v b → Classes b (f v x) I) :
    Classes s (xs.foldlM f a) I := by
  induction xs generalizing a s with
  | nil => exact pure init
  | cons x xs ih =>
    rw [List.foldlM_cons]
    exact bind hs (step x (by simp) a s hs init) fun v b hb _ _ hv =>
      ih hb hv fun y hy => step y (.tail _ hy)

/-- A loop keeps the classes when each step does at each later builder. -/
theorem loop {xs : List β} {f : β → Unit → Build (ForInStep Unit)} (hs : ForestReady s)
    (step : ∀ x ∈ xs, ∀ b, ForestReady b → RecordingGrowth s b → Classes b (f x ()) fun _ _ => True) :
    Classes s (forIn xs () f) (fun _ _ => True) := by
  induction xs generalizing s with
  | nil => rw [List.forIn_nil]; exact pure trivial
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind hs (step x (by simp) s hs (growthInvariant.refl _)) ?_
    rintro (⟨⟩ | ⟨⟩) b hb g _ _
    · exact pure trivial
    · exact ih hb fun y hy c hc gc => step y (.tail _ hy) c hc (growthInvariant.trans g gc)

end Classes

/-- Evidence that a word keeps a compact address in the finished circuit. The word is allocated, and its class is
covered, or it is a Boolean wire, or it is a stored input in a descriptor class that reaches a covered word through the
gates. -/
def Reached (b : Builder) (j : Word) : Prop :=
  j < b.values.size ∧ (CoveredClass b j ∨ BooleanWire b j ∨ RawDependency b j ∧ DescriptorClass b j ∧ SourceWord b j)

theorem Reached.grow {s t : Builder} {j : Word} (h : Reached s j) (hs : ForestReady s) (g : RecordingGrowth s t)
    (k : ClassesKept s t) : Reached t j :=
  ⟨h.1.trans_le g.size,h.2.imp (·.grow hs g) (·.imp g.booleanWire fun ⟨d,c,src⟩ =>
    ⟨g.dependency d,k _ c,g.sourceWord src⟩)⟩

private theorem covered_reached {b : Builder} (hb : ForestReady b) {j : Word} (h : j < b.values.size)
    (c : CoveredWord b j) : Reached b j :=
  ⟨h,.inl ⟨hb.allocated.size ▸ h,j,hb.allocated.size ▸ h,c,rfl⟩⟩

private theorem zero_reached {b : Builder} (hb : ForestReady b) : Reached b 0 :=
  covered_reached hb (Nat.zero_lt_of_lt hb.allocated.base) (.inr ⟨0,hb.zero⟩)

/-- The `repeat` selector of an entry is the constant 0 or an allocated Boolean wire. -/
def RepeatWire (b : Builder) (r : Val) : Prop :=
  r = Val.constant 0 ∨ ∃ w, r = Val.ofWord w ∧ w < b.values.size ∧ BooleanWire b w

theorem RepeatWire.grow {s t : Builder} {r : Val} (h : RepeatWire s r) (g : RecordingGrowth s t) : RepeatWire t r :=
  h.imp_right fun ⟨w,eq,lt,wire⟩ => ⟨w,eq,lt.trans_le g.size,g.booleanWire wire⟩

private theorem RepeatWire.ne_one {b : Builder} {r : Val} (h : RepeatWire b r) : r ≠ Val.constant 1 := by
  rcases h with rfl | ⟨w,rfl,_⟩
  · intro eq; exact zero_ne_one (congrArg Val.offset eq)
  · intro eq; cases eq

private theorem RepeatWire.cells {b : Builder} {r : Val} (hb : ForestReady b) (h : RepeatWire b r) :
    ∀ c ∈ r.cells, ∀ i ∈ c.toList, Reached b i := by
  rcases h with rfl | ⟨w,rfl,lt,wire⟩
  · intro c hc; simp [Val.constant] at hc
  · intro c hc i hi
    simp only [Val.ofWord,Val.fromLimbs,Option.mem_def,Option.some.injEq] at hc
    subst hc
    simp only [Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨lt,.inr (.inl wire)⟩
    all_goals exact zero_reached hb

/-- The bounds that the levels of an opening check on its tree. The tree number is below `2^31` and each height of
its one-hot is below 64. -/
def TreeBounds (t : Tree) : Prop :=
  t.number < 2 ^ 31 ∧ ∀ h ∈ List.range' t.height.low t.height.entries.length, h < 64

section
variable {s t : Builder} (hs : ForestReady s) (g : RecordingGrowth s t) (k : ClassesKept s t)
include hs g k

theorem UnitWords.grow {u : UnitCells} (h : UnitWords u (Reached s)) : UnitWords u (Reached t) :=
  ⟨fun d hd i hi => (h.1 d hd i hi).grow hs g k,h.2.1.grow hs g k,h.2.2.grow hs g k⟩

end

/-- Each run of `f` returns a value with `P`. -/
private structure Shape {α : Type} (f : Build α) (P : α → Prop) : Prop where
  run {s x t} : f.run s = some (x,t) → P x

private theorem Shape.bind {α β : Type} {f : Build α} {g : α → Build β} {P : α → Prop} {Q : β → Prop}
    (first : Shape f P) (next : ∀ x, P x → Shape (g x) Q) : Shape (f >>= g) Q := by
  constructor; intro s y t run
  rw [StateT.run_bind] at run
  obtain ⟨⟨x,b⟩,head,tail⟩ := Option.bind_eq_some_iff.mp run
  exact (next x (first.run head)).run tail

private theorem Shape.any {α : Type} (f : Build α) : Shape f fun _ => True := ⟨fun _ => trivial⟩

private theorem Shape.pure {α : Type} {x : α} {P : α → Prop} (h : P x) : Shape (Pure.pure x) P :=
  ⟨fun run => by cases run; exact h⟩

/-- Each run of `f` keeps the units and the openings of `p` and each record that `p` gives. -/
private abbrev Fields (p : Pool) (f : Build Pool) : Prop :=
  Shape f fun q => q.units = p.units ∧ q.openings = p.openings ∧ ∀ r ∈ p.gives, r ∈ q.gives

private theorem give_fields (p : Pool) (c : Claim) : Fields p (p.give c) := by
  unfold Pool.give; exact (Shape.any _).bind fun _ _ => Shape.pure ⟨rfl,rfl,fun _ h => Array.mem_push.mpr (.inl h)⟩

private theorem take_fields (p : Pool) (c : Claim) :
    Shape (p.take c) fun q => q.units = p.units ∧ q.openings = p.openings ∧ q.gives = p.gives := by
  unfold Pool.take; exact (Shape.any _).bind fun _ _ => Shape.pure ⟨rfl,rfl,rfl⟩

private theorem ofWord_limbs (w : Word) : (Val.ofWord w).limbs = pure #v[w,0,0] := by
  simp [Val.limbs,Val.ofWord,Val.fromLimbs]

/-- The second half of the record of a claim at two words is the last digest word, then the two words. -/
private theorem give_place (p : Pool) (d : Digest) (index level : Word) :
    Shape (p.give ⟨d,.ofWord index,.ofWord level⟩) fun q => q.units = p.units ∧ q.openings = p.openings ∧
      (∀ r ∈ p.gives, r ∈ q.gives) ∧ Val.fromLimbs #v[d[3],index,level] ∈ q.gives.toList.map Prod.snd := by
  have word (w : Word) : Shape (do
      let limbs ← (Val.ofWord w).limbs
      let pad ← Word.constant 0
      guard (limbs[1] = pad ∧ limbs[2] = pad)
      return limbs[0] : Build Word) (· = w) := by
    rw [ofWord_limbs]
    exact (Shape.pure (P := (· = #v[w,0,0])) rfl).bind fun _ hl => (Shape.any _).bind fun _ _ =>
      (Shape.any _).bind fun _ _ => Shape.pure (by subst hl; rfl)
  unfold Pool.give Claim.record
  exact ((word index).bind fun a ha => (word level).bind fun c hc =>
    Shape.pure (P := fun r : Val × Val => r.2 = Val.fromLimbs #v[d[3],index,level]) (by subst ha hc; rfl)).bind
    fun r hr => Shape.pure ⟨rfl,rfl,fun _ h => Array.mem_push.mpr (.inl h),List.mem_map.mpr ⟨r,by simp,hr⟩⟩

private theorem free_bound {s : Builder} (hs : ForestReady s) (v : UInt64) :
    Classes s (Word.free v) (fun j b => j < b.values.size ∧ DescriptorClass b j ∧ SourceWord b j) :=
  Classes.action hs (ClassAction.quiet (KeepsPorts.free v) (Pins.Word.free_quiet v)) fun run =>
    ⟨(free_source_word hs run).bound,.inl (free_alone hs run),free_source_word hs run⟩

private theorem digest_bound {s : Builder} (hs : ForestReady s) (d : Digest256) :
    Classes s (d.mapM Word.free) (fun ws b => ∀ j ∈ ws.toList, j < b.values.size) :=
  Classes.action hs (ClassAction.quiet (keepPorts_vec _ KeepsPorts.free) (Pins.Quietly.vector _
    Pins.Word.free_quiet)) fun run => fun j hj => (free_vector_sources hs run j hj).bound

private theorem constant_cached {s t : Builder} {k : UInt64} {j : Word} (run : (Word.constant k).run s = some (j,t)) :
    t.constants[k]? = some j := by
  cases h : s.constants[k]? with
  | some i => simp [Word.constant,h] at run; obtain ⟨rfl,rfl⟩ := run; exact h
  | none => simp [Word.constant,h,Word.free] at run; obtain ⟨rfl,rfl⟩ := run; simp

private theorem constant_classes {s : Builder} (hs : ForestReady s) (k : UInt64) :
    Classes s (Word.constant k) (fun j b => j < b.values.size ∧ CoveredClass b j) :=
  Classes.action hs (ClassAction.quiet (KeepsPorts.constant k) (Pins.Word.constant_quiet k)) fun run => by
    have hb := (((show KeepsPorts _ from KeepsPorts.constant k).eq run).forest hs).allocated
    have cache := constant_cached run
    have bound := hb.size ▸ (hb.pin _ _ cache).1
    exact ⟨(hb.pin _ _ cache).1,bound,_,bound,.inr ⟨k,cache⟩,rfl⟩

private theorem children_words (cs : Vector (Vector Word 4) 2) :
    ∀ d ∈ cs.toList, ∀ i ∈ d.toList, i ∈ cs[0].toList ++ cs[1].toList := by
  intro d hd i hi
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hd
  have hk : k < 2 := by simpa using hk
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact List.mem_append_left _ (by simpa using hi)
  · exact List.mem_append_right _ (by simpa using hi)

/-- A unit of a pool before its shuffle. Its children have address evidence, and its index and its level are
allocated words of a record that the pool gives. -/
def PendingUnit (q : Pool) (b : Builder) (u : UnitCells) : Prop :=
  (∀ d ∈ u.children.toList, ∀ i ∈ d.toList, Reached b i) ∧ u.index < b.values.size ∧ u.level < b.values.size ∧
    ∃ d3, Val.fromLimbs #v[d3,u.index,u.level] ∈ q.gives.toList.map Prod.snd

theorem PendingUnit.grow {q q' : Pool} {s t : Builder} {u : UnitCells} (h : PendingUnit q s u) (hs : ForestReady s)
    (g : RecordingGrowth s t) (k : ClassesKept s t) (gives : ∀ r ∈ q.gives, r ∈ q'.gives) : PendingUnit q' t u := by
  obtain ⟨d,i,l,d3,m⟩ := h
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp m
  exact ⟨fun x hx j hj => (d x hx j hj).grow hs g k,i.trans_le g.size,l.trans_le g.size,d3,
    List.mem_map.mpr ⟨r,Array.mem_toList_iff.mpr (gives r (Array.mem_toList_iff.mp hr)),eq⟩⟩

/-- A unit hashes its children, which are covered inputs of the permutation, and gives the record of its index and its
level. -/
theorem Pool.unit_classes {p : Pool} {s : Builder} (hs : ForestReady s) (node : Node) :
    Classes s (p.unit node) (fun q t => ∃ u, q.units = p.units.push u ∧ q.openings = p.openings ∧
      (∀ r ∈ p.gives, r ∈ q.gives) ∧ PendingUnit q t u) := by
  unfold Pool.unit
  refine Classes.bind hs (Classes.vector (P := fun d b => ∀ j ∈ d.toList, j < b.values.size)
    (fun _ h g _ j hj => (h j hj).trans_le g.size) hs fun d _ b hb _ => digest_bound hb d)
    fun cs b₁ h₁ g₁ k₁ hc => ?_
  refine Classes.bind h₁ (free_bound h₁ _) fun index b₂ h₂ g₂ k₂ hi => ?_
  refine Classes.bind h₂ (free_bound h₂ _) fun level b₃ h₃ g₃ k₃ hl => ?_
  dsimp only
  refine Classes.bind h₃ (Classes.quiet h₃ (KeepsPorts.mul _ _) (Pins.Val.mul_quiet _ _)) fun _ b₄ h₄ g₄ k₄ _ => ?_
  refine Classes.bind h₄ (Classes.quiet h₄ (KeepsPorts.mul _ _) (Pins.Val.mul_quiet _ _)) fun _ b₅ h₅ g₅ k₅ _ => ?_
  refine Classes.bind h₅ (Classes.action h₅ (ClassAction.quiet (merkleHash_ports _) (Pins.Merkle.hash_quiet _))
    fun run => merkle_short_hash_covered (by simp) run) fun digest b₆ h₆ g₆ k₆ covered => ?_
  refine (Classes.action (P := fun q _ => q.units = p.units.push ⟨cs,index,level⟩ ∧ q.openings = p.openings ∧
      (∀ r ∈ p.gives, r ∈ q.gives) ∧ Val.fromLimbs #v[digest[3],index,level] ∈ q.gives.toList.map Prod.snd) h₆
    (ClassAction.quiet (show PortsKept (m := Build) _ by repeat first
      | with_reducible apply Pool.give_ports | with_reducible apply Pool.take_ports | port_step)
      (by repeat quiet_step)) ?_).post ?_
  · intro q t run
    refine (?_ : Shape _ fun q : Pool => q.units = p.units.push ⟨cs,index,level⟩ ∧ q.openings = p.openings ∧
      (∀ r ∈ p.gives, r ∈ q.gives) ∧ Val.fromLimbs #v[digest[3],index,level] ∈ q.gives.toList.map Prod.snd).run run
    refine (give_place _ _ _ _).bind fun _ h₁ => (take_fields _ _).bind fun _ h₂ => (Shape.any _).bind fun _ _ =>
      (take_fields _ _).bind fun _ h₃ => Shape.pure ?_
    obtain ⟨u₁,o₁,g₁',m₁⟩ := h₁; obtain ⟨u₂,o₂,e₂⟩ := h₂; obtain ⟨u₃,o₃,e₃⟩ := h₃
    exact ⟨by rw [u₃,u₂,u₁],by rw [o₃,o₂,o₁],fun r hr => by rw [e₃,e₂]; exact g₁' r hr,by rw [e₃,e₂]; exact m₁⟩
  intro q t g k ⟨units,openings,gives,member⟩
  have hb₆ := h₆
  refine ⟨⟨cs,index,level⟩,units,openings,gives,fun d hd j hj => ?_,
    (hi.1.trans_le (g₃.size.trans (g₄.size.trans (g₅.size.trans (g₆.size.trans g.size))))),
    (hl.1.trans_le (g₄.size.trans (g₅.size.trans (g₆.size.trans g.size)))),_,member⟩
  have word := children_words cs d hd j hj
  have hj₁ := hc d hd j hj
  have bound : j < t.values.size :=
    hj₁.trans_le (g₂.size.trans (g₃.size.trans (g₄.size.trans (g₅.size.trans (g₆.size.trans g.size)))))
  exact covered_reached (g.forest hb₆) bound (g.covered (covered j (List.mem_append_left _ word)))

/-- The row words of a leaf are fresh stored inputs or the cached zero, and its lane guard joins only a product with
cell 0. -/
theorem leaf_classes {s : Builder} (hs : ForestReady s) (path : Spec.Verifier.Compile.Opening) (rowWords : OneHot)
    (leafWords : Nat) : Classes s (leaf path rowWords leafWords) (fun row b => ∀ j ∈ row,
      j < b.values.size ∧ (CoveredClass b j ∨ DescriptorClass b j ∧ SourceWord b j)) := by
  unfold leaf
  refine Classes.bind hs (Classes.quiet hs (keepPorts_guard _) (Pins.Quietly.guard _)) fun _ b₁ h₁ _ _ _ => ?_
  refine Classes.bind h₁ (Classes.quiet h₁ (OneHot.mask_ports _) (Pins.OneHot.mask_quiet _)) fun kept b₂ h₂ _ _ _ => ?_
  refine Classes.bind h₂ (Classes.list (P := fun j b => j < b.values.size ∧
      (CoveredClass b j ∨ DescriptorClass b j ∧ SourceWord b j))
    (fun hb ⟨lt,h⟩ g k => ⟨lt.trans_le g.size,h.imp (·.grow hb g) fun ⟨d,src⟩ => ⟨k _ d,g.sourceWord src⟩⟩) h₂ ?_)
    fun row b₃ h₃ _ _ hrow => ?_
  · rintro ⟨w,j⟩ _ b hb _
    dsimp only
    split
    · exact (constant_classes hb 0).post fun _ _ _ _ ⟨lt,c⟩ => ⟨lt,.inl c⟩
    · exact (free_bound hb _).post fun _ _ _ _ ⟨lt,d,src⟩ => ⟨lt,.inr ⟨d,src⟩⟩
  refine Classes.bind h₃ (Classes.loop h₃ fun ⟨word,j⟩ _ b hb _ => Classes.action hb ?_ fun _ => trivial)
    fun _ _ _ g k _ => Classes.pure fun j hj => let ⟨lt,h⟩ := hrow j hj
      ⟨lt.trans_le g.size,h.imp (·.grow h₃ g) fun ⟨d,src⟩ => ⟨k _ d,g.sourceWord src⟩⟩
  dsimp only
  split
  · exact ClassAction.bind (ClassAction.quiet (KeepsPorts.add _ _) (Pins.Val.add_quiet _ _)) fun _ =>
      ClassAction.bind (assertEqIf_classes _ _ fun _ => rfl) fun _ => ClassAction.pure _
  · exact ClassAction.bind (ClassAction.quiet keepPorts_buildFailure Pins.Quietly.fail) fun _ => ClassAction.pure _

private theorem fromLimbs_limbs (x : Ext) : (Val.fromLimbs x).limbs = pure x := by simp [Val.limbs,Val.fromLimbs]

private theorem limbs_source {v w : Val} {s t : Builder} {c : Record}
    (run : (do pure (← v.limbs, ← w.limbs) : Build Record).run s = some (c,t)) {x : Ext} :
    (v = Val.fromLimbs x → c.1 = x) ∧ (w = Val.fromLimbs x → c.2 = x) := by
  rw [StateT.run_bind] at run
  obtain ⟨⟨a,b⟩,ha,tail⟩ := Option.bind_eq_some_iff.mp run
  rw [StateT.run_bind] at tail
  obtain ⟨⟨a',b'⟩,ha',last⟩ := Option.bind_eq_some_iff.mp tail
  change some ((a,a'),b') = some (c,t) at last
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
  constructor
  · rintro rfl; rw [fromLimbs_limbs] at ha; cases ha; rfl
  · rintro rfl; rw [fromLimbs_limbs] at ha'; cases ha'; rfl

private theorem mapM_sources {rows : List (Val × Val)} {s t : Builder} {srcs : List Record}
    (run : (rows.mapM fun (x : Val × Val) => do pure (← x.1.limbs, ← x.2.limbs)).run s = some (srcs,t)) :
    ∀ r ∈ rows, ∀ x : Ext, (r.1 = Val.fromLimbs x ∨ r.2 = Val.fromLimbs x) → ∃ c ∈ srcs, c.1 = x ∨ c.2 = x := by
  induction rows generalizing s srcs with
  | nil => simp
  | cons r rows ih =>
    rw [List.mapM_cons,StateT.run_bind] at run
    obtain ⟨⟨c,b⟩,head,tail⟩ := Option.bind_eq_some_iff.mp run
    rw [StateT.run_bind] at tail
    obtain ⟨⟨cs,b'⟩,rest,last⟩ := Option.bind_eq_some_iff.mp tail
    change some (c :: cs,b') = some (srcs,t) at last
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
    intro q hq x hx
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨c,.head _,hx.imp (limbs_source head).1 (limbs_source head).2⟩
    · obtain ⟨d,hd,e⟩ := ih rest q hq x hx
      exact ⟨d,.tail _ hd,e⟩

/-- Each cell of an unshifted source record of a shuffle is a covered word after the shuffle. -/
private theorem shuffle_sources {s t : Builder} {rows : List (Val × Val)} {dest : List Nat} {out}
    (run : (shuffle rows dest).run s = some (out,t)) {r : Val × Val} (hr : r ∈ rows) {x : Ext}
    (hx : r.1 = Val.fromLimbs x ∨ r.2 = Val.fromLimbs x) : ∀ j ∈ x.toList, CoveredWord t j := by
  let values := shuffleHints rows dest (s.values[·]!)
  change ((values.mapM freeRecord).run s).bind _ = _ at run
  obtain ⟨⟨dst,u⟩,_,tail⟩ := Option.bind_eq_some_iff.mp run
  simp only [recordShuffle,bind_assoc] at tail
  change ((rows.mapM fun (x : Val × Val) => do pure (← x.1.limbs, ← x.2.limbs)).run u).bind _ = _ at tail
  obtain ⟨⟨srcs,v⟩,sources,rest⟩ := Option.bind_eq_some_iff.mp tail
  change ((dst.mapM fun (x : Val × Val) => do pure (← x.1.limbs, ← x.2.limbs)).run v).bind _ = _ at rest
  obtain ⟨⟨dsts,w⟩,_,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  obtain ⟨c,hc,e⟩ := mapM_sources sources r hr x hx
  intro j hj
  left
  simp only [externalSlots,Circuit.slots,Array.toList_push,List.flatMap_append,List.flatMap_singleton,
    List.mem_append,List.mem_flatMap]
  refine .inl (.inr (.inr (.inl ⟨c,hc,?_⟩)))
  rcases e with rfl | rfl <;> simp [hj]

private theorem assert_classes {s : Builder} (hs : ForestReady s) {x : Ext} (v : Val)
    (hx : ∀ j ∈ x.toList, CoveredClass s j) : Classes s ((Val.fromLimbs x).assertEq v) (fun _ _ => True) :=
  ⟨fun run => ⟨(show KeepsPorts _ from KeepsPorts.assertEq _ _).eq run,covered_assertion_classes hs x v hx run,
    trivial⟩⟩

private theorem shuffle_classes {s : Builder} (hs : ForestReady s) (rows : List (Val × Val)) (dest : List Nat) :
    Classes s (shuffle rows dest) (fun out b => (∀ z ∈ out, ∃ a c : Ext, z = (Val.fromLimbs a,Val.fromLimbs c) ∧
      ∀ j ∈ a.toList ++ c.toList, CoveredClass b j) ∧ ∀ r ∈ rows, ∀ x : Ext,
      (r.1 = Val.fromLimbs x ∨ r.2 = Val.fromLimbs x) → ∀ j ∈ x.toList, CoveredWord b j) :=
  Classes.action hs (ClassAction.quiet (shuffle_ports _ _) (Pins.shuffle_quiet _ _))
    fun run => ⟨shuffled_values_covered hs run,fun _ hr _ hx => shuffle_sources run hr hx⟩

private theorem hints_classes {s : Builder} (hs : ForestReady s) (xs : List (Val × Val)) :
    Classes s (xs.mapM Hint.of) (fun _ _ => True) :=
  Classes.quiet hs (keepPorts_list _ Hint.of_ports) (Pins.Quietly.list _ fun _ => by unfold Hint.of; repeat quiet_step)

private theorem option_classes {α : Type} {s : Builder} (hs : ForestReady s) (x : Option α) :
    Classes s (liftM x : Build α) (fun y _ => x = some y) :=
  Classes.action hs (ClassAction.quiet (keepPorts_option x) (Pins.Quietly.option x)) fun run => by
    cases x <;> simp_all [liftM,monadLift,MonadLift.monadLift]

private theorem ofWord_inj {w w' : Word} (h : Val.ofWord w = Val.ofWord w') : w = w' := by
  simpa [Val.ofWord,Val.fromLimbs] using h

private theorem booleans_classes {s : Builder} (hs : ForestReady s) (bs : List Bool) :
    Classes s (booleans bs) (fun vs b => ∀ v ∈ vs, RepeatWire b v) :=
  ⟨fun {_ t} run => by
    obtain ⟨ids,t',spec,bounds,-⟩ := booleans_spec (show Allocated s from {hs.allocated with}) bs
    rw [run] at spec
    injection spec with spec; injection spec with hvs ht
    rw [← ht] at bounds
    subst hvs
    obtain ⟨ids',same,wires⟩ := booleans_wire_witnesses hs run
    have bound : ∀ w ∈ ids, w < t.values.size := by
      clear wires same run; induction bounds with
      | nil => simp
      | cons h _ ih => exact List.forall_mem_cons.mpr ⟨h.1,ih⟩
    refine ⟨(booleans_ports bs).eq run,boolean_classes bs hs run,fun v hv => .inr ?_⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w',hw',eq⟩ := List.mem_map.mp (same ▸ hv)
    exact ⟨w,rfl,bound w hw,ofWord_inj eq ▸ wires w' hw'⟩⟩

private theorem quiet_action {α : Type} {f : Build α} (keep : PortsKept (m := Build) f) (q : Pins.Quietly f) :
    ClassAction f := ClassAction.quiet keep q

private theorem level_bound {n d : Nat} {k : K} (h : level n d = some k) : n < 2 ^ 31 ∧ d < 64 := by
  simp only [level,guard] at h; split at h
  · assumption
  · cases h

private theorem levels_bound {n : Nat} {ds : List Nat} {xs : List Val}
    (h : (ds.mapM fun d => do return Val.constant (ofK (← level n d))) = some xs) : ∀ d ∈ ds, d < 64 := by
  induction ds generalizing xs with
  | nil => simp
  | cons d ds ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y,hy,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,-⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨ys,hys,-⟩ := Option.bind_eq_some_iff.mp rest
    exact List.forall_mem_cons.mpr ⟨(level_bound hk).2,ih hys⟩

/-- The facts of one entry of an opening in the fold. Its index is allocated, its row words have address evidence and
its selector is a `RepeatWire`. -/
private def EntryFold (b : Builder) (e : Word × List Word × Val) : Prop :=
  e.1 < b.values.size ∧ (∀ j ∈ e.2.1, Reached b j) ∧ RepeatWire b e.2.2

private theorem EntryFold.grow {s t : Builder} {e : Word × List Word × Val} (h : EntryFold s e) (hs : ForestReady s)
    (g : RecordingGrowth s t) (k : ClassesKept s t) : EntryFold t e :=
  ⟨h.1.trans_le g.size,fun j hj => (h.2.1 j hj).grow hs g k,h.2.2.grow g⟩

end VerifierCircuit.Proof
