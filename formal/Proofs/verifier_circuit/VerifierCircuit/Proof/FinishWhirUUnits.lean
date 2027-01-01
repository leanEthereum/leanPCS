module

public import VerifierCircuit.Proof.FinishWhirUClassesReach
import VerifierCircuit.Proof.WalkGateWires

/-! # Unit selectors that reach the circuit through gates

A switched step reads its selector in the selection of the sponge. Where its step renews lanes 18 and 21 of the state,
the selections of lanes 18 to 20 and of lanes 21 to 23 record gates whose first output limbs are the new lanes 18 and
21, and the selector is an operand of each chain. The next duplex takes both lanes as Keccak inputs. `UnitsReady` says
that each cell of each unit selector is read by two gates whose first output limbs reach held words (`ReadTwice`,
`Held`): covered words, cells of pending values or lanes 18 and 21. The lanes are no cached constants, so a duplex
records its permutation and renews them with fresh words (`keccak_fresh`), and so does the first output limb of a
gate (`gate_fresh`). `unitsInvariant` is the recording growth where no old word becomes a cached constant.
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- No cached constant is the word. -/
abbrev Uncached (b : Builder) (w : Word) : Prop := ∀ v : UInt64, b.constants[v]? ≠ some w

/-- The recording grows and no word of the start becomes a cached constant. -/
structure UnitsGrowth (s t : Builder) : Prop where
  growth : RecordingGrowth s t
  cached : ∀ (v : UInt64) (w : Word), t.constants[v]? = some w → w < s.values.size → s.constants[v]? = some w

/-- The invariant of `UnitsGrowth`. -/
@[instance_reducible] def unitsInvariant : BuilderInvariant where
  rel := UnitsGrowth
  refl s := ⟨growthInvariant.refl s, fun _ _ h _ => h⟩
  trans h k := ⟨growthInvariant.trans h.1 k.1, fun v w hw lt => h.2 v w (k.2 v w hw (lt.trans_le h.1.size)) lt⟩
  free run := ⟨growthInvariant.free run, by cases run; exact fun _ _ h _ => h⟩
  constant {s t v i} run := ⟨growthInvariant.constant run, by
    cases h : s.constants[v]? with
    | some j =>
      simp [Word.constant, h] at run
      obtain ⟨_, rfl⟩ := run
      exact fun _ _ h _ => h
    | none =>
      simp [Word.constant, Word.free, h] at run
      obtain ⟨rfl, rfl⟩ := run
      intro k w hw lt
      by_cases e : v = k
      · subst e
        simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at hw
        exact absurd lt (hw ▸ Nat.lt_irrefl _)
      · simpa [Std.TreeMap.getElem?_insert, e] using hw⟩
  join run := ⟨growthInvariant.join run, by cases run; exact fun _ _ h _ => h⟩
  gate g h bounded fresh := ⟨growthInvariant.gate g h.1 bounded fresh, h.2⟩

/-- A recorded permutation keeps `UnitsGrowth`. -/
instance : PermutationInvariant unitsInvariant where
  permutation s p bounded := ⟨PermutationInvariant.permutation (inv := growthInvariant) s p bounded, fun _ _ h _ => h⟩

/-- A recorded shuffle keeps `UnitsGrowth`. -/
instance : ShuffleInvariant unitsInvariant where
  shuffle s p bounded := ⟨ShuffleInvariant.shuffle (inv := growthInvariant) s p bounded, fun _ _ h _ => h⟩

/-- Lanes 18 and 21 of the state, the first words of the groups of lanes 18 to 20 and 21 to 23 in the selection of a
sponge. The next duplex takes both as Keccak inputs. -/
def unitLanes : List (Fin 25) := [18, 21]

/-- A lane of `unitLanes` is a lane that the duplex keeps and the first lane of a group of three. -/
theorem unitLanes_lane {n : Fin 25} (h : n ∈ unitLanes) : 16 ≤ n.val ∧ n.val % 3 = 0 := by
  simp only [unitLanes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide

/-- A word that a later step reads: a covered word, a cell of a pending value, or lane 18 or 21 of the state, which the
next duplex takes as a Keccak input. -/
def Held (b : Builder) (p : Sponge) (j : Word) : Prop := Backed b p j ∨ ∃ n ∈ unitLanes, j = p.state[n]

/-- A cell of the selector. -/
def SelectorCell (sel : Val) (j : Word) : Prop := ∃ c ∈ sel.cells, j ∈ c.toList

/-- Two gates read the word as an operand, the first output limb of the first is below that of the second, and the
first output limb of each reaches a held word through gates. -/
def ReadTwice (b : Builder) (p : Sponge) (j : Word) : Prop :=
  ∃ g ∈ b.circuit.gates, ∃ g' ∈ b.circuit.gates, g.d[0] < g'.d[0] ∧
    (j ∈ g.a.toList ∨ j ∈ g.b.toList ∨ j ∈ g.c.toList) ∧ (j ∈ g'.a.toList ∨ j ∈ g'.b.toList ∨ j ∈ g'.c.toList) ∧
    Reaches b (Held b p) g.d[0] ∧ Reaches b (Held b p) g'.d[0]

/-- Lanes 18 and 21 are allocated words and no cached constants. -/
def LanesAllocated (b : Builder) (p : Sponge) : Prop :=
  ∀ n ∈ unitLanes, p.state[n] < b.values.size ∧ Uncached b p.state[n]

/-- Lanes 18 and 21 are at least `m`. -/
def LanesAbove (m : Nat) (p : Sponge) : Prop := ∀ n ∈ unitLanes, m ≤ p.state[n]

/-- The queue is ready, its values are cells, lanes 18 and 21 are allocated words and no cached constants, and each
cell of each unit selector and each word of `W` is read twice (`ReadTwice`). -/
structure UnitsReady (W : Word → Prop) (b : Builder) (t : Transcript) : Prop where
  forest : AllocationForest b
  queue : QueueReady t.sponge
  pending : PendingCells b t.sponge.pending
  lanes : LanesAllocated b t.sponge
  units : ∀ x ∈ t.units, ∀ c ∈ x.2.2.cells, ∀ j ∈ c.toList, ReadTwice b t.sponge j
  words : ∀ j, W j → ReadTwice b t.sponge j

/-- `UnitsReady` where lanes 18 and 21 are at least `m`. A step that renews them after the builder reached the size
`m` gives it. -/
def UnitsAt (W : Word → Prop) (m : Nat) (b : Builder) (t : Transcript) : Prop :=
  UnitsReady W b t ∧ LanesAbove m t.sponge

/-- `UnitsAt` with no retained challenge, where a sample duplexes. -/
def UnitsCalm (W : Word → Prop) (m : Nat) (b : Builder) (t : Transcript) : Prop :=
  UnitsAt W m b t ∧ t.sponge.ground = none

/-- `UnitsCalm` holds for a transcript with the same sponge and units. -/
theorem UnitsCalm.congr {W : Word → Prop} {m : Nat} {s : Builder} {t t' : Transcript} (h : UnitsCalm W m s t)
    (sponge : t'.sponge = t.sponge) (units : t'.units = t.units) : UnitsCalm W m s t' := by
  obtain ⟨⟨⟨forest, queue, pending, lanes, cells, words⟩, above⟩, ground⟩ := h
  exact ⟨⟨⟨forest, sponge ▸ queue, sponge ▸ pending, sponge ▸ lanes, units ▸ sponge ▸ cells,
    sponge ▸ words⟩, sponge ▸ above⟩, sponge ▸ ground⟩

/-- `UnitsCalm` at a builder of at least the size `n`. -/
def UnitsSized (W : Word → Prop) (n : Nat) (b : Builder) (t : Transcript) : Prop :=
  UnitsCalm W 0 b t ∧ n ≤ b.values.size

/-- Each run from a builder of at least the size `n` ends with lanes 18 and 21 at least `n` or with another number of
pending values. -/
def Renews {α : Type} (W : Word → Prop) (f : Walk α) : Prop :=
  ∀ n k, WalkPost (fun b t => UnitsSized W n b t ∧ t.sponge.pending.length = k)
    (fun _ u => LanesAbove n u.sponge ∨ u.sponge.pending.length ≠ k) f

/-- `UnitsCalm` for fewer words. -/
theorem UnitsCalm.weaken {W V : Word → Prop} {m : Nat} {b : Builder} {t : Transcript} (h : UnitsCalm W m b t)
    (f : ∀ j, V j → W j) : UnitsCalm V m b t :=
  ⟨⟨{ h.1.1 with words := fun j hj => h.1.1.words j (f j hj) }, h.1.2⟩, h.2⟩

/-- `UnitsGrowth` is transitive. -/
theorem UnitsGrowth.trans {s t u : Builder} (h : UnitsGrowth s t) (k : UnitsGrowth t u) : UnitsGrowth s u :=
  unitsInvariant.trans h k

/-- A word of the start that is no cached constant stays so. -/
theorem Uncached.grow {s t : Builder} {w : Word} (h : Uncached s w) (g : UnitsGrowth s t)
    (lt : w < s.values.size) : Uncached t w :=
  fun v e => h v (g.2 v w e lt)

/-- Allocated lanes stay allocated and no cached constants where the recording grows. -/
theorem LanesAllocated.grow {s t : Builder} {p : Sponge} (h : LanesAllocated s p) (g : UnitsGrowth s t) :
    LanesAllocated t p :=
  fun n hn => ⟨(h n hn).1.trans_le g.1.size, (h n hn).2.grow g (h n hn).1⟩

/-- Lanes above `m` are above each smaller bound. -/
theorem LanesAbove.mono {m k : Nat} {p : Sponge} (h : LanesAbove m p) (le : k ≤ m) : LanesAbove k p :=
  fun n hn => le.trans (h n hn)

/-- A word at or past the size of an allocated builder is no cached constant. -/
theorem fresh_uncached {b : Builder} (forest : AllocationForest b) {w : Word} (h : b.values.size ≤ w) :
    Uncached b w :=
  fun v e => absurd (forest.allocated.pin v w e).1 (Nat.not_lt.mpr h)

/-- Each held word stays held where the recording grows and the sponge stays. -/
theorem Held.grow {s b : Builder} {p : Sponge} {j : Word} (h : Held s p j) (g : RecordingGrowth s b) : Held b p j :=
  h.imp_left (Or.imp_left g.covered)

/-- A word read twice stays so where the gates grow and each held word reaches a held word. -/
theorem ReadTwice.move {s b : Builder} {p q : Sponge} {j : Word} (h : ReadTwice s p j)
    (gates : ∀ g ∈ s.circuit.gates, g ∈ b.circuit.gates) (held : ∀ i, Held s p i → Reaches b (Held b q) i) :
    ReadTwice b q j :=
  let ⟨g, hg, g', hg', lt, r, r', o, o'⟩ := h
  ⟨g, gates g hg, g', gates g' hg', lt, r, r', o.move gates held, o'.move gates held⟩

/-- Each of lanes 18 and 21 of `u` is the one of `t`, or a fresh word of `b` past the size of `s` and no cached
constant. -/
def LaneKept (s b : Builder) (t u : Sponge) : Prop :=
  ∀ n ∈ unitLanes, u.state[n] = t.state[n] ∨ s.values.size ≤ u.state[n] ∧ u.state[n] < b.values.size ∧
    Uncached b u.state[n]

/-- Renewed lanes are kept lanes. -/
theorem LaneKept.fresh {s b : Builder} {t u : Sponge} (above : LanesAbove s.values.size u)
    (alloc : LanesAllocated b u) : LaneKept s b t u :=
  fun n hn => .inr ⟨above n hn, alloc n hn⟩

/-- A step that extends the recording, keeps or renews lanes 18 and 21, keeps the units and moves each held word to
one that reaches a held word keeps `UnitsAt`. -/
theorem UnitsAt.move {W : Word → Prop} {m : Nat} {s b : Builder} {t u : Transcript} (h : UnitsAt W m s t)
    (g : UnitsGrowth s b)
    (queue : QueueReady u.sponge) (pending : PendingCells b u.sponge.pending) (lane : LaneKept s b t.sponge u.sponge)
    (units : ∀ x ∈ u.units, x ∈ t.units) (held : ∀ j, Held s t.sponge j → Reaches b (Held b u.sponge) j) :
    UnitsAt W m b u := by
  have bound (n : Fin 25) (hn : n ∈ unitLanes) :
      (u.sponge.state[n] < b.values.size ∧ Uncached b u.sponge.state[n]) ∧ m ≤ u.sponge.state[n] := by
    rcases lane n hn with same | ⟨fresh, lt, un⟩
    · rw [same]; exact ⟨h.1.lanes.grow g n hn, h.2 n hn⟩
    · exact ⟨⟨lt, un⟩, (h.2 n hn).trans ((h.1.lanes n hn).1.le.trans fresh)⟩
  exact ⟨⟨g.1.allocationForest h.1.forest, queue, pending, fun n hn => (bound n hn).1,
    fun x hx c hc j hj => (h.1.units x (units x hx) c hc j hj).move g.1.gates held,
    fun j hj => (h.1.words j hj).move g.1.gates held⟩, fun n hn => (bound n hn).2⟩

/-- The bound of `UnitsAt` is at most the size of the builder. -/
theorem UnitsAt.bound {W : Word → Prop} {m : Nat} {b : Builder} {t : Transcript} (h : UnitsAt W m b t) :
    m ≤ b.values.size :=
  (h.2 18 (by decide)).trans (h.1.lanes 18 (by decide)).1.le

/-- A Build step keeps `UnitsAt` and `UnitsCalm`. -/
theorem units_liftBuild {α : Type} {W : Word → Prop} {m : Nat} {f : Build α} (h : @KeepsPorts unitsInvariant _ f) :
    WalkPost (UnitsAt W m) (UnitsAt W m) (liftM f : Walk α) ∧
      WalkPost (UnitsCalm W m) (UnitsCalm W m) (liftM f : Walk α) := by
  have step {s b : Builder} {t : Transcript} {a : α} (ht : UnitsAt W m s t) (run : f.run s = some (a, b)) :
      UnitsAt W m b t :=
    have g : UnitsGrowth _ _ := h.eq (inv := unitsInvariant) run
    ht.move g ht.1.queue (ht.1.pending.grow g.1.size) (fun _ _ => .inl rfl) (fun _ => id)
      fun _ hj => .here (hj.grow g.1)
  exact ⟨WalkPost.liftBuild step, WalkPost.liftBuild fun ht run => ⟨step ht.1 run, ht.2⟩⟩

private theorem free_list_constants (vs : List UInt64) {s t : Builder} {ws : List Word}
    (run : (vs.mapM Word.free).run s = some (ws, t)) : t.constants = s.constants := by
  induction vs generalizing s ws with
  | nil => cases run; rfl
  | cons v vs ih =>
    rw [List.mapM_cons] at run
    change ((vs.mapM Word.free).run
        {s with values := s.values.push v, parent := s.parent.push s.values.size}).bind _ = _ at run
    obtain ⟨⟨tail, b⟩, next, done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    have same := ih next
    exact same

private theorem free_vector_constants {n : Nat} {vs : Vector UInt64 n} {ws : Vector Word n} {s t : Builder}
    (run : (vs.mapM Word.free).run s = some (ws, t)) : t.constants = s.constants := by
  have eq : Array.toList <$> (Vector.toArray <$> vs.mapM Word.free) = vs.toList.mapM Word.free := by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl
  apply free_list_constants vs.toList (ws := ws.toList)
  rw [← eq]; simp only [StateT.run_map, run]; rfl

private theorem gate_parts {s t : Builder} {a b c d : Ext} (run : (gate a b c).run s = some (d, t)) :
    Bounded d t ∧ t.constants = s.constants := by
  simp only [gate, StateT.run_bind, StateT.run_get, pure_bind] at run
  split at run
  · cases run
    refine ⟨fun w m => ?_, rfl⟩
    simp at m
    rcases m with rfl | rfl | rfl <;> simp
  · obtain ⟨⟨out, c⟩, read, rest⟩ := Option.bind_eq_some_iff.mp run
    cases rest
    have same := free_vector_constants read
    exact ⟨fun w m => (free_vector_range read w m).2, same⟩

/-- The first output limb of a gate is a fresh word and no cached constant. -/
theorem gate_fresh {s t : Builder} {a b c d : Ext} (run : (gate a b c).run s = some (d, t))
    (forest : AllocationForest s) : s.values.size ≤ d[0] ∧ d[0] < t.values.size ∧ Uncached t d[0] := by
  obtain ⟨bound, same⟩ := gate_parts run
  have first : d[0] = s.values.size := gate_first run
  exact ⟨first.ge, bound _ (by simp), fun v e => fresh_uncached forest first.ge v (same ▸ e)⟩

/-- A permutation with an input word that is no cached constant records fresh output words. -/
theorem keccak_fresh {s t : Builder} {a o : Lanes} (run : (keccak_f a).run s = some (o, t))
    (forest : AllocationForest s) {i : Word} (hi : i ∈ a.toList) (un : Uncached s i) :
    ∀ j ∈ o.toList, s.values.size ≤ j ∧ j < t.values.size ∧ Uncached t j := by
  let v := LeanVM.Semantics.keccakF1600 (a.map (fun i => s.values[i]!))
  let push (out : Lanes) (u : Builder) : Builder :=
    {u with circuit.permutations := u.circuit.permutations.push ⟨a, out⟩}
  have form : (keccak_f a).run s = if a.toList.all (fun i => s.constants[s.values[i]!]? == some i) then
      (v.mapM Word.constant).run s else (do let (out, u) ← (v.mapM Word.free).run s; pure (out, push out u)) := by
    simp only [keccak_f, StateT.run_bind, StateT.run_get, pure_bind]; split <;> rfl
  rw [form] at run
  split at run
  next all => exact absurd (beq_iff_eq.mp (List.all_eq_true.mp all i hi)) (un _)
  next =>
    cases e : (v.mapM Word.free).run s with
    | none => simp [e] at run
    | some pair =>
      obtain ⟨lanes, u⟩ := pair
      simp [e] at run
      obtain ⟨rfl, rfl⟩ := run
      intro j hj
      obtain ⟨lo, hi'⟩ := free_vector_range e j hj
      refine ⟨lo, hi', fun k c => ?_⟩
      change u.constants[k]? = some j at c
      rw [free_vector_constants e] at c
      exact absurd (forest.allocated.pin k j c).1 (Nat.not_lt.mpr lo)

end VerifierCircuit.Proof
