module

public import VerifierCircuit.Proof.FinishWhirUHeightsLeaf
public import VerifierCircuit.Proof.FinishWhirUHeights
public import VerifierCircuit.Proof.FinishWhirUProduct
import VerifierCircuit.Proof.FinishWhirUHeightsOpening
import VerifierCircuit.Proof.FinishPoolReady
import all VerifierCircuit.Proof.FinishPathRead
import VerifierCircuit.Proof.PoolEmptyLevelPorts
import VerifierCircuit.Proof.FinishWhirUPortsLast
import Batteries.Control.Lemmas

/-! # The row entries of the pool openings of WHIR have two readers that reach a covered class

`RowsRead p b` states that each cell word of each entry after entry 0 of the row one-hot of each opening of the pool
`p` is allocated in `b` and has two gate readers whose outputs reach a covered class. Each read of a leaf gives such a
reader in its own window of new words (`leaf_reads`), so an opening of two entries or more gives two readers
(`opening_rows`). The row one-hot of each level after level 0 has one entry, and level 0 opens each of its query slots,
so `RowsRead` holds at the end of `verifyWhir` on the pool where level 0 has two query slots or more
(`verifyWhirU_rows`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open LeanPCS.Spec.VerifierCircuit.Universal.Merkle
open LeanPCS.Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)
open Pins.Front (build_bind walk_bind lift_run)
attribute [local instance] growthInvariant

/-- Each cell word of each entry after entry 0 of the row one-hot of each opening of the pool is allocated and has two
gate readers whose outputs reach a covered class. -/
def RowsRead (p : Pool) (b : Builder) : Prop :=
  ∀ o ∈ p.openings, ∀ v ∈ o.rowWords.entries.drop 1, ∀ c ∈ v.cells, ∀ j ∈ c.toList,
    j < b.values.size ∧ TwoReaders b j

theorem TwoReaders.grow {s t : Builder} {j : Word} (h : TwoReaders s j) (hs : ForestReady s)
    (g : RecordingGrowth s t) : TwoReaders t j :=
  let ⟨G, hG, G', hG', other, read, read', out, out'⟩ := h
  ⟨G, g.gates _ hG, G', g.gates _ hG', other, read, read', out.move g.gates fun _ c => .here (c.grow hs g),
    out'.move g.gates fun _ c => .here (c.grow hs g)⟩

theorem RowsRead.grow {p q : Pool} {s t : Builder} (h : RowsRead p s) (hs : ForestReady s) (g : RecordingGrowth s t)
    (openings : ∀ o ∈ q.openings, o ∈ p.openings) : RowsRead q t := fun o ho v hv c hc j hj =>
  let ⟨bound, two⟩ := h o (openings o ho) v hv c hc j hj
  ⟨bound.trans_le g.size, two.grow hs g⟩

theorem RowsRead.empty (b : Builder) : RowsRead {} b := fun _ h => by simp at h

/-- Reads in two windows of new words give two distinct readers. -/
private theorem ReadBetween.two {s₀ s u t : Builder} {j : Word} (hs : ForestReady s)
    (old : ReadBetween s₀ s (CoveredClass s) j) (g : RecordingGrowth s t) (new : ReadBetween u t (CoveredClass t) j)
    (le : s.values.size ≤ u.values.size) : TwoReaders t j := by
  obtain ⟨G, hG, read, -, high, r⟩ := old
  obtain ⟨G', hG', read', low', -, r'⟩ := new
  refine ⟨G, g.gates _ hG, G', hG', fun e => ?_, read, read', r.move g.gates fun _ c => .here (c.grow hs g), r'⟩
  subst e
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le high (le.trans low'))

/-- A fold whose steps over elements of `R` raise the count of `I` ends at the count plus the length of the list. -/
private theorem foldlM_count {α β : Type} {f : α → β → Build α} (I : Nat → α → Builder → Prop) (R : β → Prop)
    (step : ∀ n a x, R x → ∀ {s t b}, I n a s → (f a x).run s = some (b, t) → I (n + 1) b t) :
    ∀ (xs : List β) {n a s t b}, (∀ x ∈ xs, R x) → I n a s → (xs.foldlM f a).run s = some (b, t) →
      I (n + xs.length) b t
  | [], _, _, _, _, _, _, h, run => by
    simp only [List.foldlM_nil] at run
    cases run
    exact h
  | x :: xs, n, a, s, t, b, hx, h, run => by
    rw [List.foldlM_cons] at run
    obtain ⟨a', u, first, rest⟩ := build_bind run
    have := foldlM_count I R step xs (fun y hy => hx y (.tail _ hy)) (step n a x (hx x List.mem_cons_self) h first)
      rest
    rwa [List.length_cons, Nat.add_comm xs.length 1, ← Nat.add_assoc]

private theorem booleans_length {s t : Builder} {bs : List Bool} {vs : List Val}
    (run : (booleans bs).run s = some (vs, t)) : vs.length = bs.length := by
  unfold booleans at run
  obtain ⟨bits, s₁, hb, run⟩ := build_bind run
  obtain ⟨_, s₂, -, done⟩ := build_bind run
  cases done
  simpa using mapM_run_length _ _ hb

/-- One opening keeps `RowsRead` and adds its row one-hot, where its entries are allocated, a row one-hot of two
entries or more comes with two query slots or more, and each leaf has a word for each word of a row. -/
theorem opening_rows {s t : Builder} {pool : Pool} {tree : Tree} {queries : List Val} {entries : List Entry}
    {rowWords : OneHot} {leafWords : Nat} {fold : List Word → Build Val} {out : List Val × Pool}
    (hf : ∀ ws, KeepsPorts (fold ws)) (hs : ForestReady s) (bound : OneHotBound rowWords s)
    (two : 2 ≤ rowWords.entries.length → 2 ≤ queries.length) (long : ∀ e ∈ entries, leafWords ≤ e.path.leaf.length)
    (h : RowsRead pool s)
    (run : (opening pool tree queries entries rowWords leafWords fold).run s = some (out, t)) :
    RowsRead out.2 t := by
  dsimp only [opening] at run
  obtain ⟨_, s₁, g₀, r₁⟩ := build_bind run
  obtain ⟨⟨nonempty, len⟩, e₁⟩ := Pins.Front.guard_run g₀
  subst s₁
  obtain ⟨levels, s₂, hl, r₂⟩ := build_bind r₁
  obtain ⟨-, e₂⟩ := option_run hl
  subst s₂
  obtain ⟨S, s₃, -, G₃, r₃⟩ := grow_bind (OneHot.select_ports _ _) r₂
  obtain ⟨leafLevel, s₄, -, G₄, r₄⟩ := grow_bind (KeepsPorts.mul _ _) r₃
  obtain ⟨repeats, s₅, bools, G₅, r₅⟩ := grow_bind (booleans_ports _) r₄
  obtain ⟨⟨pool₁, before, rows, cells⟩, s₆, folded, r₆⟩ := build_bind r₅
  clear run r₁ r₂ r₃ r₄ r₅
  dsimp only at r₆
  have G₅' : RecordingGrowth s s₅ := growth G₃ (growth G₄ G₅)
  have h₅ : ForestReady s₅ := G₅'.forest hs
  have post := foldlM_count (n := 0)
    (fun n (a : Pool × (Val × Val) × List (Val × Val) × List (Word × List Word × Val)) b =>
      RecordingGrowth s₅ b ∧ a.1.openings = pool.openings ∧ ∀ v ∈ rowWords.entries.drop 1, ∀ c ∈ v.cells,
        ∀ j ∈ c.toList, (1 ≤ n → ReadBetween s₅ b (CoveredClass b) j) ∧ (2 ≤ n → TwoReaders b j))
    (fun x : Val × Entry => leafWords ≤ x.2.path.leaf.length) ?step _ ?long
    ⟨growthInvariant.refl _, rfl, fun _ _ _ _ _ _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
    folded
  case long => exact fun x hx => long x.2 (List.of_mem_zip hx).2
  case step =>
    intro n a x hx s' t' b' ⟨G, openings, reads⟩ step
    obtain ⟨index, a₁, -, G₁, step⟩ := grow_bind (KeepsPorts.free _) step
    obtain ⟨row, a₂, leafRun, G₂, step⟩ := grow_bind (leaf_ports _ _ _) step
    obtain ⟨_, a₃, -, G₃, step⟩ := grow_bind (assertEqIf_ports _ _ _) step
    obtain ⟨_, a₄, -, G₄, step⟩ := grow_bind (hf _) step
    obtain ⟨value, a₅, -, G₅, step⟩ := grow_bind (mux_ports _ _ _) step
    obtain ⟨digest, a₆, -, G₆, step⟩ := grow_bind (merkleHash_ports _) step
    obtain ⟨one, a₇, -, G₇, step⟩ := grow_bind (KeepsPorts.add _ _) step
    obtain ⟨lv, a₈, -, G₈, step⟩ := grow_bind (KeepsPorts.mul _ _) step
    obtain ⟨q, a₉, give, G₉, step⟩ := grow_bind (Pool.give_ports _ _) step
    cases step
    obtain ⟨⟨r, rfl⟩, -⟩ := Pool.give_reaches give
    have rest := growth G₃ (growth G₄ (growth G₅ (growth G₆ (growth G₇ (growth G₈ G₉)))))
    have hs' : ForestReady s' := G.forest h₅
    have h₁ : ForestReady a₁ := G₁.forest hs'
    have fresh := leaf_reads h₁ hx leafRun
    refine ⟨growth G (growth G₁ (growth G₂ rest)), openings, fun v hv c hc j hj => ?_⟩
    have new := (fresh v hv c hc j hj).move rest fun _ c' => .here (c'.grow (G₂.forest h₁) rest)
    refine ⟨fun _ => new.before (growth G G₁).size, fun more => ?_⟩
    exact ReadBetween.two hs' ((reads v hv c hc j hj).1 (by omega)) (growth G₁ (growth G₂ rest)) new G₁.size
  obtain ⟨G₆, openings₆, reads₆⟩ := post
  obtain ⟨top, b₁, -, H₁, r₇⟩ := grow_bind (keepPorts_option _) r₆
  obtain ⟨_, b₂, -, H₂, r₈⟩ := grow_bind (KeepsPorts.mul _ _) r₇
  obtain ⟨pool₂, b₃, take, H₃, r₉⟩ := grow_bind (Pool.take_ports _ _) r₈
  obtain ⟨moved, b₄, -, H₄, r₁₀⟩ := grow_bind (shuffle_ports _ _) r₉
  obtain ⟨values, b₅, -, H₅, done⟩ := grow_bind (keepPorts_list (m := Build) _ fun _ =>
    KeepsPorts.bind (KeepsPorts.assertEq _ _) fun _ => KeepsPorts.pure _) r₁₀
  cases done
  unfold Pool.take at take
  obtain ⟨_, _, -, done⟩ := build_bind take
  cases done
  have H : RecordingGrowth s₆ t := growth H₁ (growth H₂ (growth H₃ (growth H₄ H₅)))
  have G : RecordingGrowth s t := growth G₅' (growth G₆ H)
  intro o ho v hv c hc j hj
  rcases Array.mem_push.mp ho with ho | rfl
  · obtain ⟨bound', two'⟩ := h o (openings₆ ▸ ho) v hv c hc j hj
    exact ⟨bound'.trans_le G.size, two'.grow hs G⟩
  · have length : 2 ≤ ((Val.constant 0 :: repeats).zip entries).length := by
      have := booleans_length bools
      have := two (two_of_drop hv)
      simp only [List.length_zip, List.length_cons, List.length_map, List.length_drop, *]
      omega
    exact ⟨(bound v (List.mem_of_mem_drop hv) c hc j hj).trans_le G.size,
      ((reads₆ v hv c hc j hj).2 (by omega)).grow (G₆.forest h₅) H⟩

/-- The entries of an opening keep the builder and the sponge, and each of their leaves has at least `leafWords`
words. -/
private theorem entries_long (pool : Pool) (tree : Tree) (queries : List Val) (row leafWords : Nat) :
    Reading (entries pool tree queries row leafWords) fun x => ∀ e ∈ x.1, leafWords ≤ e.path.leaf.length := by
  have paths (sorted : List Nat) (height : Nat) :
      Reading (Spec.VerifierCircuit.Universal.Merkle.readPaths sorted height row leafWords)
        (fun ps => ∀ p ∈ ps, leafWords ≤ p.leaf.length) := by
    unfold Spec.VerifierCircuit.Universal.Merkle.readPaths
    refine Reading.bind (fun _ _ _ _ _ run => by cases run; exact ⟨rfl, rfl, trivial⟩) fun r _ => ?_
    split
    · exact Reading.pure fun p hp => by obtain ⟨_, -, rfl⟩ := List.mem_map.mp hp; simp
    · exact fun _ _ _ _ _ run => ⟨readPaths_builder run, (readPaths_transcript run).1.symm,
        fun p hp => by rw [((read_shape _ _ _ _).run run).2.2.2 p hp]; omega⟩
  unfold entries
  refine Reading.bind (Reading.mapList queries fun q => Reading.bind (P := fun _ => True) (fun _ _ _ _ _ run => by
    cases run; exact ⟨rfl, rfl, trivial⟩) fun _ _ => Reading.pure trivial) fun _ _ => ?_
  refine Reading.bind (paths _ _) fun ps long => ?_
  refine Reading.bind (P := fun _ => True) (fun _ _ _ _ _ run => ?_) fun _ _ => Reading.pure fun e he => ?_
  · cases e : pool.read tree.number ps <;> rw [e] at run <;> cases run
    exact ⟨rfl, rfl, trivial⟩
  · obtain ⟨⟨⟨_, slot⟩, r, path⟩, mem, rfl⟩ := List.mem_map.mp he
    exact long path (List.of_mem_zip (List.of_mem_zip mem).2).2

/-- An opening on the walk keeps `RowsRead` and adds its row one-hot, where its entries are allocated and a row one-hot
of two entries or more comes with two query slots or more. -/
theorem open_rows {s b : Builder} {t u : Transcript} {pool : Pool} {tree : Tree} {queries : List Val}
    {rowWords : OneHot} {leafWords : Nat} {fold : List Word → Build Val} {out : List Val × Pool}
    (hf : ∀ ws, KeepsPorts (fold ws)) (hs : ForestReady s) (bound : OneHotBound rowWords s)
    (two : 2 ≤ rowWords.entries.length → 2 ≤ queries.length) (h : RowsRead pool s)
    (run : ((«open» pool tree queries rowWords leafWords fold).run t).run s = some ((out, u), b)) :
    RowsRead out.2 b := by
  unfold «open» at run
  obtain ⟨⟨es, pool₁⟩, t₁, b₁, read, rest⟩ := walk_bind run
  obtain ⟨-, -, long⟩ := entries_long pool tree queries rowWords.value leafWords _ _ _ _ _ read
  obtain ⟨rfl, -, e⟩ := entries_run read
  obtain ⟨opened, -⟩ := lift_run rest
  have openings : pool₁.openings = pool.openings := (congrArg Pool.openings e).trans rfl
  exact opening_rows hf hs bound two long (fun o ho => h o (openings ▸ ho)) opened

/-- The rows of a level extend the recording and keep `RowsRead`, under the premises of `open_rows`. -/
theorem rows_rows {s b : Builder} {t u : Transcript} {pool : Pool} {tree : Tree} {positions : List Val}
    {rowWords : OneHot} {leafWords : Nat} {fold : List Word → Build Val} {out : List Val × Pool}
    (hf : ∀ ws, KeepsPorts (fold ws)) (hs : ForestReady s) (bound : OneHotBound rowWords s)
    (two : 2 ≤ rowWords.entries.length → 2 ≤ positions.length) (h : RowsRead pool s)
    (run : ((Universal.Whir.rows Universal.Merkle.openings pool tree positions rowWords leafWords fold).run t).run s =
      some ((out, u), b)) :
    RecordingGrowth s b ∧ RowsRead out.2 b := by
  unfold Universal.Whir.rows at run
  by_cases one : tree.active = .constant 1
  · rw [one, switched_one] at run
    exact ⟨(open_ports pool tree positions rowWords leafWords fold hf t).eq run, open_rows hf hs bound two h run⟩
  by_cases zero : tree.active = .constant 0
  · rw [zero, switched_zero] at run
    cases run
    exact ⟨growthInvariant.refl _, h⟩
  obtain ⟨y, v, c, sp, d, hr, hsp, ho, rfl⟩ := switched_run one zero run
  obtain ⟨_, _, step, -⟩ := readIf_step hr
  have Gc : RecordingGrowth s c := (open_ports pool tree positions rowWords leafWords fold hf _).eq step
  have Gd : RecordingGrowth c d := (Mux.sponge_ports _ _ _).eq hsp
  have Gb : RecordingGrowth d b := (show KeepsPorts _ from Mux.prod_ports
    (Mux.list_ports fun x y => Mux.val_ports x _ y) (fun x _ => PortActions.pure x) y _).eq ho
  rw [mux_pool ho]
  exact ⟨growth Gc (growth Gd Gb), (open_rows hf hs bound two h step).grow (Gc.forest hs) (growth Gd Gb)
    fun _ => id⟩

private theorem queries_length {first : Val} {slot : Level} {t u : Transcript} {s b : Builder}
    {positions : List Val} (run : ((Universal.Whir.queries first slot).run t).run s = some ((positions, u), b)) :
    slot.queries.length ≤ positions.length := by
  rw [queriesU_eq] at run
  obtain ⟨windows, t₁, b₁, -, rest⟩ := walk_bind run
  obtain ⟨slots, -⟩ := lift_run rest
  dsimp only [slotsOf] at slots
  obtain ⟨first', b₂, -, r⟩ := build_bind slots
  obtain ⟨others, b₃, hr, done⟩ := build_bind r
  cases done
  have := mapM_run_length _ _ hr
  simp only [List.length_cons, this, List.length_drop, List.length_zipIdx]
  omega

private theorem levelHead_positions {state : FoldState} {slot : Level} {count : Nat} {t u : Transcript}
    {s b : Builder} {hd : LevelHead} (run : ((levelHead state slot count).run t).run s = some ((hd, u), b)) :
    slot.queries.length ≤ hd.positions.length := by
  rw [levelHead_front] at run
  obtain ⟨f, t₁, b₁, -, r₁⟩ := walk_bind run
  obtain ⟨positions, t₂, b₂, qs, r₂⟩ := walk_bind r₁
  obtain ⟨eq, t₃, b₃, -, r₃⟩ := walk_bind r₂
  obtain ⟨lambda, t₄, b₄, -, done⟩ := walk_bind r₃
  cases done
  exact queries_length qs

/-- Level `k` of WHIR on the pool extends the recording and keeps `RowsRead`, where the entries of the level-0 row
one-hot are allocated and level 0 has two query slots or more. -/
theorem levelU_rows {s b : Builder} {t u : Transcript} {state : FoldState} {pool : Pool} {ladder : Ladder}
    {k : Nat} {out : FoldState × Pool} (hs : ForestReady s) (lanes : OneHotBound ladder.lanes s)
    (zero : ∀ slot, ladder.levels[0]? = some slot → 2 ≤ slot.queries.length) (h : RowsRead pool s)
    (run : ((state.level Universal.Merkle.openings pool ladder k).run t).run s = some ((out, u), b)) :
    RecordingGrowth s b ∧ RowsRead out.2 b := by
  cases htop : ladder.top with
  | none => unfold FoldState.level at run; rw [htop] at run; cases run
  | some top =>
  cases hslot : ladder.levels[k]? with
  | none => unfold FoldState.level at run; rw [htop, hslot] at run; cases run
  | some slot =>
  cases hcount : top.folds[k]? with
  | none =>
    unfold FoldState.level at run
    rw [htop, hslot, liftM_some, pure_bind, liftM_some, pure_bind, hcount] at run
    cases run
  | some count =>
  rw [level_eq htop hslot hcount, levelWalk_head] at run
  obtain ⟨hd, t₁, b₁, head, r₁⟩ := walk_bind run
  obtain ⟨opened, t₂, b₂, rows, rest⟩ := walk_bind r₁
  have G₁ : RecordingGrowth s b₁ := (levelHead_grows state slot count t).eq head
  have step := rows_rows (fun ws => rowFold_kept k hd.eq ws) (G₁.forest hs) ?bound ?two (h.grow hs G₁ fun _ => id)
    rows
  case bound =>
    split
    · exact oneHot_grow lanes G₁
    · exact fun x hx => (List.mem_singleton.mp hx) ▸ zero_bound 1 b₁
  case two =>
    split
    · rename_i hk
      subst hk
      exact fun _ => (zero slot hslot).trans (levelHead_positions head)
    · intro w
      simp at w
  obtain ⟨G₂, reach⟩ := step
  have G₃ : RecordingGrowth b₂ b := ((levelEnd_ports ..) t₂).eq rest
  rw [(levelEnd_pool ..).run rest]
  exact ⟨growth G₁ (growth G₂ G₃), reach.grow (G₂.forest (G₁.forest hs)) G₃ fun _ => id⟩

/-- At the end of `verifyWhir` on the pool, from a builder with a ready forest, the recording extends and `RowsRead`
holds, where the weight program extends the recording, the entries of the level-0 row one-hot are allocated and level 0
has two query slots or more. -/
theorem verifyWhirU_rows (opening : Universal.Opening) {s b : Builder} {t u : Transcript}
    {r : List Val × Universal.Merkle.Pool} (basis : ∀ p, KeepsPorts (opening.basis p)) (hs : ForestReady s)
    (lanes : OneHotBound opening.ladder.lanes s)
    (zero : ∀ slot, opening.ladder.levels[0]? = some slot → 2 ≤ slot.queries.length)
    (run : ((Universal.Whir.verifyWhir Universal.Merkle.openings opening).run t).run s = some ((r, u), b)) :
    RecordingGrowth s b ∧ RowsRead r.2 b := by
  dsimp only [Universal.Whir.verifyWhir] at run
  obtain ⟨_, t₁, b₁, g, r₁⟩ := walk_bind run
  cases walk_guard g
  obtain ⟨⟨state, pool⟩, t₂, b₂, levels, r₂⟩ := walk_bind r₁
  clear run r₁
  obtain ⟨⟨G₂, reach₂⟩, -, -⟩ := walk_foldlM
    (fun (y : FoldState × Pool) c => RecordingGrowth s c ∧ RowsRead y.2 c) (fun _ _ => True)
    (fun _ _ _ _ _ _ _ ⟨G, h⟩ step =>
      let ⟨G', h'⟩ := levelU_rows (G.forest hs) (oneHot_grow lanes G) zero h step
      ⟨⟨growth G G', h'⟩, trivial, fun _ _ => trivial⟩)
    _ ⟨growthInvariant.refl _, RowsRead.empty _⟩ levels
  obtain ⟨_, t₃, b₃, last, r₃⟩ := walk_bind r₂
  obtain ⟨_, t₄, b₄, hsizes, r₄⟩ := walk_bind r₃
  cases walk_option hsizes
  obtain ⟨closed, t₅, b₅, close, done⟩ := walk_bind r₄
  cases done
  have G₃ : RecordingGrowth b₂ b₃ := (lastU_effect state opening basis t₂).eq last
  obtain ⟨openings, -⟩ := Pool.close_covers (lift_run close).1
  have G₅ : RecordingGrowth b₃ b := (Pool.close_ports _ _).eq (lift_run close).1
  exact ⟨growth G₂ (growth G₃ G₅), reach₂.grow (G₂.forest hs) (growth G₃ G₅) fun o ho => openings ▸ ho⟩

end VerifierCircuit.Proof
