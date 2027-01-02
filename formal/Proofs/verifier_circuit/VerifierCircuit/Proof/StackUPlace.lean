module

public import VerifierCircuit.Proof.StackUReads
public import VerifierCircuit.Proof.SizesULog

/-! # Steps of the placements in the extract direction

A step of the placements is a `StateT Placements Build` program. Its extract reading is `Checked` of its run from the
placements before it (`Checked.stateLoop` for a loop over a list). `placeSlots_checked` reads the columns in the slots
of q_keccak: their places hold the group of q_keccak with the bits of the slot as the window, or the bits of their
constant indices.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Placement Layout gpow)

attribute [local instance] lexOrd

/-- A loop of a `StateT Placements Build` step over a list keeps an invariant of the processed prefix. -/
theorem Checked.stateLoop {α : Type} (xs : List α) {s : Builder} {P : Placements}
    (body : α → PUnit → StateT Placements Build (ForInStep PUnit)) (B : List α → Placements → Builder → Prop)
    (R : (Word → UInt64) → List α → Placements → Prop) (hs : Allocated s) (h0 : B [] P s)
    (r0 : ∀ w, BaseWords w → R w [] P)
    (step : ∀ pre x rest Q q, xs = pre ++ x :: rest → Allocated q → s.values.size ≤ q.values.size → B pre Q q →
      Checked q ((body x PUnit.unit).run Q) (fun r q' => r.1 = .yield PUnit.unit ∧ B (pre ++ [x]) r.2 q')
        (fun w r => R w pre Q → R w (pre ++ [x]) r.2)) :
    Checked s ((forIn xs PUnit.unit body).run P) (fun r t => B xs r.2 t) (fun w r => R w xs r.2) := by
  suffices h : ∀ (ys pre : List α) (Q : Placements) (q : Builder), xs = pre ++ ys → Allocated q →
      s.values.size ≤ q.values.size → B pre Q q →
      Checked q ((forIn ys PUnit.unit body).run Q) (fun r t => B (pre ++ ys) r.2 t)
        (fun w r => R w pre Q → R w (pre ++ ys) r.2) by
    exact (h xs [] P s rfl hs (Nat.le_refl _) h0).imp (fun _ _ _ _ h => h) fun w _ base h => h (r0 w base)
  intro ys
  induction ys with
  | nil =>
    intro pre Q q _ hq _ hb
    simpa using Checked.pure hq (B := fun (r : PUnit × Placements) t => B pre r.2 t)
      (P := fun w (r : PUnit × Placements) => R w pre Q → R w pre r.2) hb fun _ _ h => h
  | cons x ys ih =>
    intro pre Q q hxs hq sq hb
    rw [List.forIn_cons, StateT.run_bind]
    refine Checked.bind (Q := fun r w c => R w (pre ++ [x]) r.2 → R w (pre ++ x :: ys) c.2)
      (step pre x ys Q q hxs hq sq hb) (fun r c hc qc ⟨hr, hb'⟩ => ?_) (fun w r c _ p q h => q (p h))
    obtain ⟨u, Q'⟩ := r
    simp only at hr
    subst hr
    have k := ih (pre ++ [x]) Q' c (by simp [hxs]) hc (sq.trans qc) hb'
    simp only [List.append_assoc, List.cons_append, List.nil_append] at k
    exact k

/-- A place reads the same after groups are appended. -/
theorem PlaceReads.append {w : Word → UInt64} {value : Source → Nat} {groups : List Group} {place : Place}
    {p : Placement} (h : PlaceReads w value groups place p) (more : List Group) :
    PlaceReads w value (groups ++ more) place p := by
  cases place with
  | fixed bits kappa => exact h
  | grouped g kappa window carry =>
    obtain ⟨hk, group, c, U, W, hg, rest⟩ := h
    have lt : g < groups.length := (List.getElem?_eq_some_iff.mp hg).1
    exact ⟨hk, group, c, U, W, by rw [List.getElem?_append_left lt, hg], rest⟩

/-- The run of a first step that reads only is the run of the rest at its value. -/
theorem run_quiet_bind {α β : Type} {s : Builder} {P : Placements} {f : StateT Placements Build α}
    {g : α → StateT Placements Build β} {a : α} (quiet : (f.run P).run s = some ((a, P), s)) :
    (((f >>= g).run P).run s) = ((g a).run P).run s := by
  rw [StateT.run_bind]
  change ((f.run P).run s).bind _ = _
  rw [quiet]
  rfl

/-- A first step that reads only gives the reading of the rest at its value. -/
theorem Checked.quietState {α β : Type} {s : Builder} {P : Placements} {f : StateT Placements Build α}
    {g : α → StateT Placements Build β} {B : β × Placements → Builder → Prop}
    {R : (Word → UInt64) → β × Placements → Prop} {a : α} (quiet : (f.run P).run s = some ((a, P), s))
    (h : Checked s ((g a).run P) B R) : Checked s ((f >>= g).run P) B R :=
  ⟨fun run => h.check (by rwa [run_quiet_bind quiet] at run)⟩

/-- The test whether each power of the slots is a constant reads the builder only. -/
theorem allConstant_quiet (slots : List (Nat × Block)) (P : Placements) (s : Builder) :
    ∃ b, ((slots.allM (m := StateT Placements Build) fun x => match x with
      | (_, block) => do
        let value ← liftM block.power.value
        pure (decide (block.power = Val.constant value))).run P).run s = some ((b, P), s) := by
  induction slots with
  | nil => exact ⟨true, by rw [List.allM_nil]; rfl⟩
  | cons x slots ih =>
    obtain ⟨b, run⟩ := ih
    obtain ⟨_, block⟩ := x
    rw [List.allM_cons, run_quiet_bind rfl]
    split
    · exact ⟨b, run⟩
    · exact ⟨false, rfl⟩

/-- The stock placement `p` of a column in slot `slot` of q_keccak lies `slot 2^size` words after the placement `pq`
of q_keccak, whose size is larger by the slot bits. -/
def InSlot (pq p : Placement) (slot : Nat) : Prop :=
  p.index = pq.index + slot * 2 ^ p.variableCount ∧
    pq.variableCount = p.variableCount + LeanVM.Protocol.Verifier.qkeccakSlotBits ∧ slot < 2 ^
        LeanVM.Protocol.Verifier.qkeccakSlotBits

/-- A slot block reads as the stock placement of its column, which lies in a slot of q_keccak. -/
def SlotReads (w : Word → UInt64) (value : Source → Nat) (pq : Placement) (x : Nat × Block) (p : Placement) : Prop :=
  BlockReads w value x.2 p ∧ p.index < 2 ^ 32 ∧ ∃ slot, LeanVM.Protocol.Verifier.keccakSlot x.1 = some slot ∧ InSlot pq
      p slot

/-- Group `g` reads as the group of the stock placement `pq` of q_keccak: its candidate `U_0` reads as the index, and
the window of the group starts at the size of q_keccak. -/
def QkGroup (w : Word → UInt64) (value : Source → Nat) (groups : List Group) (g : Nat) (pq : Placement) : Prop :=
  ∃ group : Group, groups[g]? = some group ∧ group.high[0] ≠ [] ∧
    group.high[0].map (eval w) = LeanVM.Protocol.Verifier.selectorPoint pq.index group.high[0].length ∧
    value group.kappa + group.width = pq.variableCount ∧ 2 ^ pq.variableCount ∣ pq.index

/-- The place of a run of one block, an empty window and the constant carry zero, gives the group of the block. -/
theorem QkGroup.of_place {w : Word → UInt64} {value : Source → Nat} {groups : List Group} {g : Nat} {kappa : Source}
    {pq : Placement} (h : PlaceReads w value groups (.grouped g kappa [] (.constant 0)) pq) :
    QkGroup w value groups g pq := by
  obtain ⟨-, group, c, U, W, hg, hne, carry, high, -, hW, width, divides, index⟩ := h
  have c0 : c = 0 := by
    by_contra ne
    have one : c = 1 := by omega
    subst one
    simp only [eval_constant, ite_true] at carry
    exact zero_ne_one carry
  subst c0
  have W0 : W = 0 := by simpa using hW
  subst W0
  simp only [List.length_nil, Nat.add_zero, Nat.zero_mul] at width divides index
  subst index
  exact ⟨group, hg, hne, high, width, divides⟩

/-- A column in a slot of q_keccak reads through the group of q_keccak with the bits of the slot as its window. -/
theorem QkGroup.slot {w : Word → UInt64} {value : Source → Nat} {groups : List Group} {g : Nat}
    {pq p : Placement} {kappa : Source} {slot : Nat} (h : QkGroup w value groups g pq)
    (size : value kappa = p.variableCount) (inSlot : InSlot pq p slot) :
    PlaceReads w value groups (.grouped g kappa ((List.range LeanVM.Protocol.Verifier.qkeccakSlotBits).map fun m =>
      Val.constant (if slot.testBit m then 1 else 0)) (.constant 0)) p := by
  obtain ⟨group, hg, hne, high, width, divides⟩ := h
  obtain ⟨index, larger, fits⟩ := inSlot
  refine ⟨size, group, 0, pq.index, slot, hg, hne, by simp, high, ?_, by simpa using fits, ?_, ?_, ?_⟩
  · rw [selectorPoint_natBits, List.length_map, List.length_range, natBits, List.map_map]
    exact List.map_congr_left fun k _ => by simp
  · simp [width, larger]
  · simpa [← larger] using divides
  · exact index

theorem PlaceBound.grow {place : Place} {s t : Builder} (h : PlaceBound place s) (g : s.values.size ≤ t.values.size) :
    PlaceBound place t := by
  cases place with
  | fixed bits kappa => exact listBound_grow h g
  | grouped _ _ window carry => exact ⟨listBound_grow h.1 g, valBound_grow h.2 g⟩

theorem PlacementsBound.grow {P : Placements} {s t : Builder} (h : PlacementsBound P s)
    (g : s.values.size ≤ t.values.size) : PlacementsBound P t :=
  ⟨fun k x e => let ⟨a, b, c⟩ := h.kappas k x e; ⟨a.grow g, listBound_grow b g, valBound_grow c g⟩,
    fun k x e => listBound_grow (h.above k x e) g, fun gs m group n c => listBound_grow (h.groups gs m group n c) g,
    fun c m place n => (h.columns c m place n).grow g, fun v m ps n place o => (h.sides v m ps n place o).grow g,
    fun pt sels e => ⟨listBound_grow (h.pushed pt sels e).1 g, fun l m =>
      listBound_grow ((h.pushed pt sels e).2 l m) g⟩⟩

/-- A column set to a bounded place keeps the placements bounded. -/
theorem PlacementsBound.setColumn {P : Placements} {s : Builder} (h : PlacementsBound P s) (column : Nat)
    {place : Place} (hp : PlaceBound place s) :
    PlacementsBound { P with columns := P.columns.set column (some place) } s := by
  refine ⟨h.kappas, h.above, h.groups, fun c m q n => ?_, h.sides, h.pushed⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  rw [List.getElem_set] at n
  split at n
  · cases n; exact hp
  · exact h.columns _ (List.getElem_mem _) q n

/-- The frame of the placements that a step keeps: the kappas, the windows above, the sides and the push selectors. -/
def SameFrame (P Q : Placements) : Prop :=
  Q.kappas = P.kappas ∧ Q.aboveWindow = P.aboveWindow ∧ Q.sides = P.sides ∧ Q.pushed = P.pushed

/-- The groups `groups` extend the groups of cube `cube` of `Q` and keep the other cubes. -/
def GroupsExtend (Q : Placements) (cube : Fin 3) (groups : Vector (List Group) 3) : Prop :=
  (∃ more, groups[cube] = Q.groups[cube] ++ more) ∧ ∀ c : Fin 3, c ≠ cube → groups[c] = Q.groups[c]

/-- The extract reading of `Placements.place` at cube `cube`. The new placements keep all but the groups of the cube,
to which groups are appended. A block whose kappa no other block has gets a fixed place or the place of a run of one
block. A satisfying assignment reads each place as the stock placement of its block. At most `2^8` blocks keep each
group at most 8 bits wide. -/
def PlaceStep (cube : Fin 3) : Prop :=
  ∀ (blocks : List Block) (top : Nat) {q : Builder} {Q : Placements}, 1 ≤ top →
    top ≤ LeanVM.Parameters.Whir.maxLogStack → blocks.length ≤ 2 ^ 8 → Allocated q → PlacementsBound Q q →
    (∀ b ∈ blocks, ValBound b.power q) →
    (∀ (source : Source) (kappa : Kappa), Q.kappas[source]? = some kappa →
      kappa.oneHot.high ≤ LeanVM.Parameters.Whir.maxLogStack) →
    Checked q ((Placements.place cube blocks top).run Q)
      (fun r t => PlacementsBound r.2 t ∧ SameFrame Q r.2 ∧ r.2.columns = Q.columns ∧ GroupsExtend Q cube r.2.groups ∧
        r.1.length = blocks.length ∧ (∀ place ∈ r.1, PlaceBound place t) ∧
        ∀ (i : Nat) (b : Block), blocks[i]? = some b →
          (∀ (j : Nat) (b' : Block), blocks[j]? = some b' → b'.kappa = b.kappa → j = i) →
          ∀ place : Place, r.1[i]? = some place →
            (∃ bits kappa, place = .fixed bits kappa) ∨ ∃ g, place = .grouped g b.kappa [] (.constant 0))
      (fun w r => ∀ value ps, KappasRead w value Q → List.Forall₂ (BlockReads w value) blocks ps →
        (∀ p ∈ ps, p.index < 2 ^ 32) → List.Forall₂ (PlaceReads w value r.2.groups[cube]) r.1 ps)

/-- The extract reading of `Placements.group` for a run of one block in the stack: one group is appended, and the
place of the block reads as its stock placement. -/
def GroupOne : Prop :=
  ∀ (qk : Block) (top : Nat) {q : Builder} {Q : Placements}, 1 ≤ top → top ≤ LeanVM.Parameters.Whir.maxLogStack →
    Allocated q → PlacementsBound Q q → ValBound qk.power q →
    (∀ (source : Source) (kappa : Kappa), Q.kappas[source]? = some kappa →
      kappa.oneHot.high ≤ LeanVM.Parameters.Whir.maxLogStack) →
    Checked q ((Placements.group 0 [qk] top).run Q)
      (fun r t => PlacementsBound r.2 t ∧ SameFrame Q r.2 ∧ r.2.columns = Q.columns ∧
        (∃ group, r.2.groups = Q.groups.set 0 (Q.groups[0] ++ [group])) ∧
        r.1 = [.grouped Q.groups[0].length qk.kappa [] (.constant 0)])
      (fun w r => ∀ value pq, KappasRead w value Q → BlockReads w value qk pq → pq.index < 2 ^ 32 →
        PlaceReads w value r.2.groups[0] (.grouped Q.groups[0].length qk.kappa [] (.constant 0)) pq)

/-- A step that sets the columns of `slots` and keeps the rest of the placements but for groups appended to the stack.
-/
def SlotsSet (P : Placements) (slots : List (Nat × Block)) (Q : Placements) (t : Builder) : Prop :=
  PlacementsBound Q t ∧ SameFrame P Q ∧ (∃ more, Q.groups = P.groups.set 0 (P.groups[0] ++ more)) ∧
    Q.columns.length = P.columns.length ∧ ∀ c, c ∉ slots.map Prod.fst → Q.columns[c]? = P.columns[c]?

/-- The run of a lifted build step. -/
theorem run_liftM {α : Type} (f : Build α) (P : Placements) :
    (liftM f : StateT Placements Build α).run P = (do let a ← f; pure (a, P)) := rfl

/-- A step that reads an option fails at `none` and goes on with the value at `some`. -/
theorem Checked.liftOption {α β : Type} {s : Builder} {Q : Placements} {o : Option α}
    {g : α → StateT Placements Build β} {B : β × Placements → Builder → Prop}
    {R : (Word → UInt64) → β × Placements → Prop} (h : ∀ a, o = some a → Checked s ((g a).run Q) B R) :
    Checked s ((liftM o >>= g).run Q) B R := by
  cases o with
  | none => exact ⟨fun run => nomatch run⟩
  | some a => exact ⟨fun run => (h a rfl).check run⟩

/-- The slots whose powers are all constants: the place of each holds the constant bits of its index. -/
theorem constantSlots_checked {s : Builder} (hs : Allocated s) {P : Placements} (hP : PlacementsBound P s)
    (slots : List (Nat × Block)) (top : Nat) (htop : top ≤ 63) (hslots : ∀ x ∈ slots, ValBound x.2.power s)
    (nodup : (slots.map Prod.fst).Nodup) :
    Checked s ((forIn slots PUnit.unit fun x _ => do
        let bits ← liftM (exponentBits x.2.power x.2.index 0 top)
        modify fun placements =>
          { placements with columns := placements.columns.set x.1 (some (Place.fixed bits x.2.kappa)) }
        pure (ForInStep.yield PUnit.unit) : StateT Placements Build PUnit).run P)
      (fun r t => SlotsSet P slots r.2 t)
      (fun w r => ∀ value (stock : Nat → Placement),
        (∀ x ∈ slots, BlockReads w value x.2 (stock x.1) ∧ (stock x.1).index < 2 ^ 32) →
        ∀ x ∈ slots, x.1 < P.columns.length →
          ∃ place, r.2.columns[x.1]? = some (some place) ∧ PlaceReads w value r.2.groups[0] place (stock x.1)) := by
  refine (Checked.stateLoop slots _ (fun pre Q q => PlacementsBound Q q ∧ SameFrame P Q ∧ Q.groups = P.groups ∧
      Q.columns.length = P.columns.length ∧ ∀ c, c ∉ pre.map Prod.fst → Q.columns[c]? = P.columns[c]?)
    (fun w pre Q => ∀ value (stock : Nat → Placement),
      (∀ x ∈ slots, BlockReads w value x.2 (stock x.1) ∧ (stock x.1).index < 2 ^ 32) →
      ∀ x ∈ pre, x.1 < P.columns.length →
        ∃ place, Q.columns[x.1]? = some (some place) ∧ PlaceReads w value Q.groups[0] place (stock x.1))
    hs ⟨hP, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ _ => rfl⟩ (fun _ _ _ _ _ x hx => nomatch hx) ?_).imp
    (fun r t _ _ ⟨hb, frame, groups, length, others⟩ => ⟨hb, frame, ⟨[], by simp [groups]⟩, length, others⟩)
    (fun _ _ _ h => h)
  intro pre x rest Q q split hq sq ⟨hb, frame, groups, length, others⟩
  have fresh : x.1 ∉ pre.map Prod.fst := by
    rw [split, List.map_append, List.map_cons] at nodup
    exact fun m => (List.nodup_append.mp nodup).2.2 _ m _ List.mem_cons_self rfl
  rw [StateT.run_bind, run_liftM, bind_assoc]
  refine Checked.seq (exponentBits_checked hq (valBound_grow (hslots x (by simp [split])) sq) x.2.index 0 top
    (Nat.zero_le _) htop) fun bits u hu qu ⟨hbits, blength⟩ => ?_
  refine Checked.pure hu ⟨rfl, ?_⟩ fun w base read before value stock blocks y hy inside => ?_
  · refine ⟨(hb.grow qu).setColumn x.1 hbits, frame, groups, by simp [length], fun c hc => ?_⟩
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or] at hc
    simp only [List.getElem?_set_ne (Ne.symm hc.2), others c hc.1]
  · rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨place, at_, reads⟩ := before value stock blocks y hy inside
      have ne : x.1 ≠ y.1 := fun e => fresh (e ▸ List.mem_map_of_mem hy)
      exact ⟨place, by simp only [List.getElem?_set_ne ne, at_], reads⟩
    · have e := List.mem_singleton.mp hy
      subst e
      obtain ⟨⟨size, power⟩, small⟩ := blocks y (by simp [split])
      have fits : (stock y.1).index < 2 ^ 64 - 1 := lt_of_lt_of_le small (by decide : 2 ^ 32 ≤ 2 ^ 64 - 1)
      obtain ⟨-, bitsRead⟩ := read (stock y.1).index fits power
      refine ⟨.fixed bits y.2.kappa, by simp [length ▸ inside], size, ?_⟩
      show List.map (eval w) bits = LeanVM.Protocol.Verifier.selectorPoint (stock y.1).index bits.length
      rw [bitsRead, blength, selectorPoint_natBits]

/-- The slots that take the group `g` of q_keccak: the place of each holds the group with the bits of its slot as the
window. -/
theorem groupedSlots_checked {s : Builder} (hs : Allocated s) {P : Placements} (hP : PlacementsBound P s)
    (slots : List (Nat × Block)) (g : Nat) (nodup : (slots.map Prod.fst).Nodup) :
    Checked s ((forIn slots PUnit.unit fun x _ => do
        let slot ← liftM (LeanVM.Protocol.Verifier.keccakSlot x.1)
        modify fun placements =>
          { placements with columns := placements.columns.set x.1 (some (Place.grouped g x.2.kappa
            ((List.range LeanVM.Protocol.Verifier.qkeccakSlotBits).map fun m =>
              Val.constant (if slot.testBit m then 1 else 0)) (.constant 0))) }
        pure (ForInStep.yield PUnit.unit) : StateT Placements Build PUnit).run P)
      (fun r t => SlotsSet P slots r.2 t)
      (fun w r => ∀ value pq (stock : Nat → Placement), QkGroup w value P.groups[0] g pq →
        (∀ x ∈ slots, SlotReads w value pq x (stock x.1)) →
        ∀ x ∈ slots, x.1 < P.columns.length →
          ∃ place, r.2.columns[x.1]? = some (some place) ∧ PlaceReads w value r.2.groups[0] place (stock x.1)) := by
  refine (Checked.stateLoop slots _ (fun pre Q q => PlacementsBound Q q ∧ SameFrame P Q ∧ Q.groups = P.groups ∧
      Q.columns.length = P.columns.length ∧ ∀ c, c ∉ pre.map Prod.fst → Q.columns[c]? = P.columns[c]?)
    (fun w pre Q => ∀ value pq (stock : Nat → Placement), QkGroup w value P.groups[0] g pq →
      (∀ x ∈ slots, SlotReads w value pq x (stock x.1)) →
      ∀ x ∈ pre, x.1 < P.columns.length →
        ∃ place, Q.columns[x.1]? = some (some place) ∧ PlaceReads w value Q.groups[0] place (stock x.1))
    hs ⟨hP, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ _ => rfl⟩ (fun _ _ _ _ _ _ _ x hx => nomatch hx) ?_).imp
    (fun r t _ _ ⟨hb, frame, groups, length, others⟩ => ⟨hb, frame, ⟨[], by simp [groups]⟩, length, others⟩)
    (fun _ _ _ h => h)
  intro pre x rest Q q split hq sq ⟨hb, frame, groups, length, others⟩
  have fresh : x.1 ∉ pre.map Prod.fst := by
    rw [split, List.map_append, List.map_cons] at nodup
    exact fun m => (List.nodup_append.mp nodup).2.2 _ m _ List.mem_cons_self rfl
  refine Checked.liftOption fun slot hslot => ?_
  refine Checked.pure hq ⟨rfl, ?_⟩ fun w base before value pq stock group blocks y hy inside => ?_
  · refine ⟨hb.setColumn x.1 ⟨fun v hv => ?_, constant_bound _ q⟩, frame, groups, by simp [length],
      fun c hc => ?_⟩
    · obtain ⟨m, -, rfl⟩ := List.mem_map.mp hv
      exact constant_bound _ q
    · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton,
        not_or] at hc
      simp only [List.getElem?_set_ne (Ne.symm hc.2), others c hc.1]
  · rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨place, at_, reads⟩ := before value pq stock group blocks y hy inside
      have ne : x.1 ≠ y.1 := fun e => fresh (e ▸ List.mem_map_of_mem hy)
      exact ⟨place, by simp only [List.getElem?_set_ne ne, at_], reads⟩
    · have e := List.mem_singleton.mp hy
      subst e
      obtain ⟨⟨size, -⟩, -, slot', hslot', inSlot⟩ := blocks y (by simp [split])
      rw [hslot] at hslot'
      cases hslot'
      refine ⟨Place.grouped g y.2.kappa ((List.range LeanVM.Protocol.Verifier.qkeccakSlotBits).map fun m =>
        Val.constant (if slot.testBit m then 1 else 0)) (.constant 0), by simp [length ▸ inside], ?_⟩
      simpa [groups] using group.slot size inSlot

/-- A discarded first step. -/
theorem discard_bind {α β : Type} (f : StateT Placements Build α) (g : PUnit → StateT Placements Build β) :
    (discard f >>= g) = f >>= fun _ => g () := by
  rw [Functor.discard, LawfulFunctor.map_const]
  simp [map_eq_bind_pure_comp]

/-- The columns in the slots of q_keccak. Where each power of the slots is a constant, the place of each holds the
constant bits of its index. Else it holds the group of q_keccak with the bits of its slot as the window. The place of
q_keccak is fixed or the place of a run of one block. A fixed q_keccak gets a group of its own, the run of one block
of `Placements.group` (`GroupOne`). -/
theorem placeSlots_checked {s : Builder} (hs : Allocated s) {P : Placements} (hP : PlacementsBound P s)
    (slots : List (Nat × Block)) (qk : Block) (top : Nat)
    (hslots : ∀ x ∈ slots, ValBound x.2.power s) (nodup : (slots.map Prod.fst).Nodup)
    (shape : ∀ place, P.columns[LeanVM.Protocol.Verifier.qkeccak]? = some (some place) →
      (∃ bits kappa, place = .fixed bits kappa) ∨ ∃ g, place = .grouped g qk.kappa [] (.constant 0))
    (single : GroupOne) (one : 1 ≤ top) (topMax : top ≤ LeanVM.Parameters.Whir.maxLogStack)
    (hqk : ValBound qk.power s)
    (small : ∀ (source : Source) (kappa : Kappa), P.kappas[source]? = some kappa →
      kappa.oneHot.high ≤ LeanVM.Parameters.Whir.maxLogStack) :
    Checked s ((Placements.placeSlots slots qk LeanVM.Protocol.Verifier.qkeccakSlotBits top).run P)
      (fun r t => SlotsSet P slots r.2 t)
      (fun w r => ∀ value pq (stock : Nat → Placement), KappasRead w value P → BlockReads w value qk pq →
        pq.index < 2 ^ 32 →
        (∀ place, P.columns[LeanVM.Protocol.Verifier.qkeccak]? = some (some place) →
          PlaceReads w value P.groups[0] place pq) →
        (∀ x ∈ slots, SlotReads w value pq x (stock x.1)) →
        ∀ x ∈ slots, x.1 < P.columns.length →
          ∃ place, r.2.columns[x.1]? = some (some place) ∧ PlaceReads w value r.2.groups[0] place (stock x.1)) := by
  unfold Placements.placeSlots
  obtain ⟨b, quiet⟩ := allConstant_quiet slots P s
  refine Checked.quietState quiet ?_
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    refine Checked.quietState (a := P) rfl ?_
    refine Checked.liftOption fun place hplace => ?_
    have qkAt : P.columns[LeanVM.Protocol.Verifier.qkeccak]? = some (some place) := by
      cases e : P.columns[LeanVM.Protocol.Verifier.qkeccak]? with
      | none => rw [e] at hplace; cases hplace
      | some o => rw [e] at hplace; cases o <;> cases hplace; rfl
    cases place with
    | grouped g k window carry =>
      obtain ⟨_, _, e⟩ | ⟨g', e⟩ := shape _ qkAt
      · cases e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Place.grouped.inj e
      simp only [pure_bind]
      rw [StateT.run_bind]
      refine (groupedSlots_checked hs hP slots g nodup).bind (fun r t ht st h => Checked.pure ht h fun _ _ => rfl)
        fun w r r' base reads e value pq stock kappas block small qkReads blocks => ?_
      cases e
      exact reads value pq stock (QkGroup.of_place (qkReads _ qkAt)) blocks
    | fixed bits k =>
      simp only [pure_bind]
      rw [discard_bind, StateT.run_bind]
      refine Checked.seq (single qk top one topMax hs hP hqk small)
        fun r t ht st ⟨hb, frame, columns, ⟨group, hgroups⟩, _⟩ => ?_
      refine Checked.quietState (a := r.2) rfl ?_
      rw [StateT.run_bind]
      have index : r.2.groups[0].length - 1 = P.groups[0].length := by simp [hgroups]
      rw [index]
      refine (groupedSlots_checked ht hb slots _ nodup).bind (fun r' t' ht' st' h => ?_)
        (Q := fun r' w r'' => r'' = ((), r'.2)) ?_
      · obtain ⟨hb', frame', ⟨more, groups'⟩, length', others'⟩ := h
        refine Checked.pure ht' ⟨hb', ?_, ⟨group :: more, ?_⟩, ?_, fun c hc => ?_⟩ fun _ _ => rfl
        · exact ⟨frame'.1.trans frame.1, frame'.2.1.trans frame.2.1, frame'.2.2.1.trans frame.2.2.1,
            frame'.2.2.2.trans frame.2.2.2⟩
        · simp [groups', hgroups]
        · rw [length', columns]
        · rw [others' c hc, columns]
      · intro w r' r'' base reads later singleR value pq stock kappas block small qkReads blocks
        cases later
        have groupAt := QkGroup.of_place (singleR value pq kappas block small)
        simpa [columns] using reads value pq stock groupAt blocks
  · simp only [ite_true]
    rw [StateT.run_bind]
    refine (constantSlots_checked hs hP slots top (topMax.trans (by decide)) hslots nodup).bind
      (fun r t ht st h => Checked.pure ht h fun _ _ => rfl)
      fun w r r' base reads e value pq stock _ _ _ _ blocks => ?_
    cases e
    exact reads value stock fun x hx => ⟨(blocks x hx).1, (blocks x hx).2.1⟩

end VerifierCircuit.Proof
