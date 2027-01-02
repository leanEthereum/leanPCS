module

public import VerifierCircuit.Proof.FinishWhirUClassesLevelFrontSteps

/-! # Copy classes and front classes of the end of a WHIR level

After the rows of its tree, a level updates its claim, adds its residual and sums its opened values. `levelAfterRows`
is this end, the Spec text of `FoldState.level` from the coordinates of the slots on. It keeps the classes of the
input words and the front classes, and gives a claim and a residual of data values with no offset and opened values
of data values (`levelAfterRowsU_frontClasses`). `LevelCarried` holds the facts that a level carries from step to step.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (FoldState Openings Level)
attribute [local instance] growthInvariant

/-- The state after a level. The queue is ready with no retained challenge, the pool has its bound, the claim and the
residual are data values with no offset, the opened values are data values, and the front words keep their classes. -/
abbrev LevelFrontClasses {merkle : Openings} (bound : merkle.Pool → Builder → Prop) (r : FoldState × merkle.Pool)
    (u : Transcript) (b : Builder) : Prop :=
  QueueReady u.sponge ∧ u.sponge.ground = none ∧ bound r.2 b ∧ DataValue b r.1.claim ∧ r.1.claim.offset = 0 ∧
    (∀ v ∈ r.1.residual, DataValue b v ∧ v.offset = 0) ∧ (∀ v ∈ r.1.values, DataValue b v) ∧ FrontClasses b u

/-- The facts that a level carries from step to step. They are the bound of the pool, the walk evidence of the cell
words of `words`, the data values `plain`, the data values with no offset `data` and the front classes of `t`. -/
structure LevelCarried {merkle : Openings} (bound : merkle.Pool → Builder → Prop) (walk : Builder → Word → Prop)
    (t : Transcript) (pool : merkle.Pool) (words plain data : List Val) (b : Builder) : Prop where
  onPool : bound pool b
  onWords : ∀ v ∈ words, ∀ c ∈ v.cells, ∀ i ∈ c.toList, walk b i
  onPlain : ∀ v ∈ plain, DataValue b v
  onData : ∀ v ∈ data, DataValue b v ∧ v.offset = 0
  onFront : FrontClasses b t

namespace LevelCarried
variable {merkle : Openings} {bound : merkle.Pool → Builder → Prop} {walk : Builder → Word → Prop} {t : Transcript}
  {pool : merkle.Pool} {words plain data : List Val}

/-- A step that keeps the classes of the input words keeps the carried facts. -/
theorem grow (h : OpeningsClasses merkle bound walk) {a b : Builder}
    (c : LevelCarried bound walk t pool words plain data a) (ha : ForestReady a) (g : RecordingGrowth a b)
    (k : InputClassesKept a b) : LevelCarried bound walk t pool words plain data b :=
  ⟨h.grow c.onPool ha g k, fun v m x mx i mi => h.walkGrow (c.onWords v m x mx i mi) ha g k,
    fun v m => (c.onPlain v m).grow ha g, fun v m => ⟨(c.onData v m).1.grow ha g, (c.onData v m).2⟩,
    c.onFront.grow ha g k⟩

/-- A data value with no offset joins the carried facts. -/
theorem push {b : Builder} {x : Val} (c : LevelCarried bound walk t pool words plain data b)
    (hx : DataValue b x ∧ x.offset = 0) : LevelCarried bound walk t pool words plain (x :: data) b :=
  ⟨c.onPool, c.onWords, c.onPlain, List.forall_mem_cons.mpr ⟨hx, c.onData⟩, c.onFront⟩

/-- Data values with no offset join the carried facts. -/
theorem append {b : Builder} {xs : List Val} (c : LevelCarried bound walk t pool words plain data b)
    (hx : ∀ x ∈ xs, DataValue b x ∧ x.offset = 0) : LevelCarried bound walk t pool words plain (xs ++ data) b :=
  ⟨c.onPool, c.onWords, c.onPlain, fun v m => (List.mem_append.mp m).elim (hx v) (c.onData v), c.onFront⟩

/-- The carried facts hold for a pool with its bound and for part of the values. -/
theorem sub {b : Builder} {pool' : merkle.Pool} {plain' data' : List Val}
    (c : LevelCarried bound walk t pool words plain data b) (hp : bound pool' b) (sp : ∀ x ∈ plain', x ∈ plain)
    (sd : ∀ x ∈ data', x ∈ data) : LevelCarried bound walk t pool' words plain' data' b :=
  ⟨hp, c.onWords, fun v m => c.onPlain v (sp v m), fun v m => c.onData v (sd v m), c.onFront⟩

/-- The carried facts hold at a transcript with front classes. -/
theorem move {b : Builder} {u : Transcript} (c : LevelCarried bound walk t pool words plain data b)
    (f : FrontClasses b u) : LevelCarried bound walk u pool words plain data b :=
  ⟨c.onPool, c.onWords, c.onPlain, c.onData, f⟩

end LevelCarried

/-- The end of `FoldState.level` after the rows of its tree, as in the Spec text. -/
def levelAfterRows {merkle : Openings} (state : FoldState) (slot : Level) (logN : Nat) (claim : Val)
    (folds residual : List Val) (root : Digest) (ood : List Val) (value lambda : Val) (positions values : List Val)
    (pool : merkle.Pool) : Walk (FoldState × merkle.Pool) := do
  let mut claim := claim
  let normalized ← Spec.VerifierCircuit.Whir.coordinates (logN - folds.length) positions
  let mut glued := state.glued
  if lambda ≠ .constant 0 then
    let weights ← ((← Spec.VerifierCircuit.powers lambda positions.length).zip slot.queries).mapM
      fun (weight, mask) => weight.mul mask
    claim ← claim.add (← lambda.mul (← value.add (← lambda.mul (← Spec.VerifierCircuit.dot weights values))))
    glued := glued ++ [⟨folds.length, lambda, ood, normalized, weights⟩]
  let residual := (← (state.residual.zip residual).mapM fun (sum, r) => sum.add r) ++
    state.residual.drop residual.length
  let mut sums := #[]
  for ((sum, coords), j) in (state.values.zip state.normalized).zipIdx do
    let j := if j < values.length then j else 0
    let sum ← sum.add (← slot.last.mul (← liftM values[j]?))
    let xs ← liftM normalized[j]?
    let coords := (← (coords.zip xs).mapM fun (sum, x) => do sum.add (← slot.last.mul x)) ++ coords.drop xs.length
    sums := sums.push (sum, coords)
  return (⟨claim, root, folds, glued, residual, sums.toList.map (·.1), sums.toList.map (·.2)⟩, pool)

/-- The end of a level after its rows keeps the classes of the input words, the front classes and a ready queue with no
retained challenge, keeps the bound of the pool, and gives a claim and a residual of data values with no offset and
opened values of data values, for any selectors. The claim, the OOD value, the batching challenge, the residual of the
level, the opened rows and the residual of the fold state are data values with no offset, and the opened values of the
fold state are data values. -/
theorem levelAfterRowsU_frontClasses {merkle : Openings} {bound : merkle.Pool → Builder → Prop}
    {walk : Builder → Word → Prop} (h : OpeningsClasses merkle bound walk) (state : FoldState) (slot : Level)
    (logN : Nat) (claim : Val) (folds residual : List Val) (root : Digest) (ood : List Val) (value lambda : Val)
    (positions values : List Val) (pool : merkle.Pool) {s : Builder} {tr : Transcript} (hs : ForestReady s)
    (queue : QueueReady tr.sponge) (clear : tr.sponge.ground = none) (front : FrontClasses s tr) (hp : bound pool s)
    (data : ∀ v ∈ claim :: value :: lambda :: residual ++ values ++ state.residual, DataValue s v ∧ v.offset = 0)
    (plain : ∀ v ∈ state.values, DataValue s v) :
    InputWalk s tr (levelAfterRows state slot logN claim folds residual root ood value lambda positions values pool)
      (LevelFrontClasses bound) := by
  unfold levelAfterRows
  refine InputWalk.afterQuietWith (LevelCarried.grow h) hs
    (⟨hp, by simp, plain, data, front⟩ : LevelCarried bound walk tr pool [] state.values _ s)
    (coordinates_ports _ _) (Pins.Whir.coordinates_quiet _ _) fun normalized b₈ g₈ r _ => ?_
  have h₈ := g₈.forest hs
  extract_lets glued sums jp₂
  have hjp (c : Val) (gs : List Whir.Glued) {d : Builder} {words data : List Val} (hd : ForestReady d)
      (r : LevelCarried bound walk tr pool words state.values data d)
      (sd : ∀ x ∈ c :: (values ++ (residual ++ state.residual)), x ∈ data) :
      InputWalk d tr (jp₂ () c gs) (LevelFrontClasses bound) := by
    have r := r.sub r.onPool (fun _ => id) sd
    refine (InputWalk.mapM _ _ (fun v _ => tr = v) (fun y _ b => DataValue b y ∧ y.offset = 0) hd rfl
      fun x m v b hb gb e => ?_).bindWith (LevelCarried.grow h) hd r ?_
    · obtain ⟨sum, x⟩ := x
      subst e
      have ks := r.onData sum (by simp [(List.of_mem_zip m).1])
      have kx := r.onData x (by simp [(List.of_mem_zip m).2])
      exact InputWalk.quietLift hb (KeepsPorts.add _ _) (Pins.Val.add_quiet _ _) fun run =>
        ⟨rfl, ⟨computed_add (ks.1.grow hd gb) (kx.1.grow hd gb) run, (add_zero_offsets _ _ ks.2 kx.2).run run⟩,
          fun z hz => ⟨hz.1.grow hb ((KeepsPorts.add _ _).eq run), hz.2⟩⟩
    rintro sums₀ v b₉ g₉ r ⟨rfl, hsum, -⟩
    have h₉ := g₉.forest hd
    refine (InputWalk.loop _ _ _ (fun (sums : Array (Val × List Val)) v b => tr = v ∧
        LevelCarried bound walk tr pool words (sums.toList.map Prod.fst ++ state.values)
          (sums₀ ++ c :: (values ++ (residual ++ state.residual))) b) h₉
        ⟨rfl, (r.append hsum).sub r.onPool (fun x m => by simpa [sums] using m) fun _ => id⟩ ?_).bind ?_
    · rintro ⟨⟨sum, coords⟩, j⟩ mj sums v b hb ⟨rfl, r⟩
      have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mj)
      refine InputWalk.option fun x hx => ?_
      have kx := r.onData x (by simp [List.mem_of_getElem? hx])
      refine InputWalk.afterQuietWith (LevelCarried.grow h) hb r (KeepsPorts.mul _ _) (Pins.Val.mul_quiet _ _)
        fun m₁ b₁ g₁ r₁ run => ?_
      have km := computed_mul_right kx.2 kx.1 run
      have hb₁ := g₁.forest hb
      refine InputWalk.afterQuietWith (LevelCarried.grow h) hb₁ r₁ (KeepsPorts.add _ _) (Pins.Val.add_quiet _ _)
        fun sum' b₂ g₂ r₂ run => ?_
      have ks := computed_add (r₁.onPlain sum (by simp [(List.of_mem_zip mem).1])) km run
      have hb₂ := g₂.forest hb₁
      refine InputWalk.option fun xs _ => ?_
      refine (InputWalk.mapM _ _ (fun v' _ => tr = v') (fun _ _ _ => True) hb₂ rfl
        fun y _ v' b' hb' _ e => ?_).bindWith (LevelCarried.grow h) hb₂
          (⟨r₂.onPool, r₂.onWords, List.forall_mem_cons.mpr ⟨ks, r₂.onPlain⟩, r₂.onData, r₂.onFront⟩ :
            LevelCarried bound walk tr pool words (sum' :: (sums.toList.map Prod.fst ++ state.values)) _ b₂) ?_
      · obtain ⟨_, _⟩ := y
        subst e
        exact InputWalk.afterQuiet hb' (KeepsPorts.mul _ _) (Pins.Val.mul_quiet _ _) fun _ b'' g'' _ =>
          InputWalk.quietLift (g''.forest hb') (KeepsPorts.add _ _) (Pins.Val.add_quiet _ _) fun _ =>
            ⟨rfl, trivial, fun _ _ => trivial⟩
      rintro cs v' b₃ g₃ r₃ ⟨rfl, -, -⟩
      refine InputWalk.pure ⟨rfl, r₃.sub r₃.onPool (fun x m => ?_) fun _ => id⟩
      simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at m ⊢
      tauto
    rintro sums v b₄ - ⟨rfl, r⟩
    have kc := r.onData c (by simp)
    exact InputWalk.pure ⟨queue, clear, r.onPool, kc.1, kc.2, fun x m => (List.mem_append.mp m).elim
      (fun m => r.onData x (by simp [m])) (fun m => r.onData x (by simp [List.mem_of_mem_drop m])),
      fun x m => r.onPlain x (List.mem_append_left _ m), r.onFront⟩
  split
  · refine InputWalk.afterQuietWith (LevelCarried.grow h) h₈ r (powers_ports _ _) (Pins.powers_quiet _ _)
      fun pw b₉ g₉ r _ => ?_
    have h₉ := g₉.forest h₈
    refine (InputWalk.mapM _ _ (fun v _ => tr = v) (fun _ _ _ => True) h₉ rfl
      fun x _ v b hb _ e => ?_).bindWith (LevelCarried.grow h) h₉ r ?_
    · obtain ⟨_, _⟩ := x
      subst e
      exact InputWalk.quietLift hb (KeepsPorts.mul _ _) (Pins.Val.mul_quiet _ _) fun _ =>
        ⟨rfl, trivial, fun _ _ => trivial⟩
    rintro weights v b₁₀ g₁₀ r ⟨rfl, -, -⟩
    have h₁₀ := g₁₀.forest h₉
    refine InputWalk.afterQuietWith (LevelCarried.grow h) h₁₀ r (dot_ports _ _) (Pins.dot_quiet _ _)
      fun d₁ b₁₁ g₁₁ r₁₁ run => ?_
    have k₁ := computed_dot h₁₀ (fun x m => r.onData x (by simp [m])) run
    have h₁₁ := g₁₁.forest h₁₀
    refine InputWalk.afterQuietWith (LevelCarried.grow h) h₁₁ r₁₁ (KeepsPorts.mul _ _) (Pins.Val.mul_quiet _ _)
      fun d₂ b₁₂ g₁₂ r₁₂ run => ?_
    have k₂ := And.intro (computed_mul_right k₁.2 k₁.1 run) ((mul_offset_zero _ _ (.inr k₁.2)).run run)
    have h₁₂ := g₁₂.forest h₁₁
    refine InputWalk.afterQuietWith (LevelCarried.grow h) h₁₂ r₁₂ (KeepsPorts.add _ _) (Pins.Val.add_quiet _ _)
      fun d₃ b₁₃ g₁₃ r₁₃ run => ?_
    have kv := r₁₂.onData value (by simp)
    have k₃ := And.intro (computed_add kv.1 k₂.1 run) ((add_zero_offsets _ _ kv.2 k₂.2).run run)
    have h₁₃ := g₁₃.forest h₁₂
    refine InputWalk.afterQuietWith (LevelCarried.grow h) h₁₃ r₁₃ (KeepsPorts.mul _ _) (Pins.Val.mul_quiet _ _)
      fun d₄ b₁₄ g₁₄ r₁₄ run => ?_
    have k₄ := And.intro (computed_mul_right k₃.2 k₃.1 run) ((mul_offset_zero _ _ (.inr k₃.2)).run run)
    have h₁₄ := g₁₄.forest h₁₃
    refine InputWalk.afterQuietWith (LevelCarried.grow h) h₁₄ r₁₄ (KeepsPorts.add _ _) (Pins.Val.add_quiet _ _)
      fun c' b₁₅ g₁₅ r₁₅ run => ?_
    have kc := r₁₄.onData claim (by simp)
    refine hjp c' _ (g₁₅.forest h₁₄) (r₁₅.push ⟨computed_add kc.1 k₄.1 run, (add_zero_offsets _ _ kc.2 k₄.2).run run⟩)
      fun x m => ?_
    rcases List.mem_cons.mp m with rfl | m
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (by simp at m ⊢; tauto)
  · exact hjp _ _ h₈ r fun x m => by simp at m ⊢; tauto

end VerifierCircuit.Proof
