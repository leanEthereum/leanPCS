-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the deployed circuit's row count in the kernel, by a structural count of the builder's gadgets.
import Kc5Circuit.Padded

/-!
# The deployed circuit uses `3,878,615` rows (`usedR_eq_count`)

`usedR = S + 504`, `S` the builder's rows (`Kc3Closed.qr`). Here `S = 3,878,111` is proved in the kernel without
running the builder: a gadget's rows depend only on the **kinds** of the sources it reads (the constant zero, the
constant one, a row), so

* `Cost m k P`: from **every** builder, `m` appends exactly `k` rows and its result satisfies `P`; `Cost.bind`,
  `Cost.mapM` (costs summed) compose it;
* the gadgets' costs as functions of kinds (`cost_notG`, `cost_xorG`: `kxorC`, the Rust's constant folding);
* θ's cost and output kinds as functions of the input's kind map (`cost_theta`: `thetaCost p`, `pa p`); after θ of
  the first round every bit is a row, so χ is `1600` rows and ι one row a set bit of the round constant (`pop`);
* Keccak-256 of a block: `kCost (pst m)`, `m` the message's kinds (`cost_block`); a level (`cost_level`) and the
  membership rows (`cost_membershipBuild`).

The closed numbers (`thetaCost`, `pa` all rows after θ, `kCost`) are evaluated by `decide +kernel` on functions of
`ℕ` only (`1600` kinds a state, no builder). Result: `Kc3Closed.qr.2.rows.size = 3,878,111` (`qr_rows_size`),
`usedR = 3,878,615` (`usedR_eq_count`), the value `kc5-dump-circuit` prints.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Kc5Circuit.RowCount

open Kc3Circuit LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild

/-! ## Kinds and costs -/

/-- What a gadget's rows depend on: a source is the constant zero, the constant one, a row, or other. -/
inductive Kd where
  | z
  | o
  | r
  | x
  deriving DecidableEq

/-- A source's kind. -/
def kd : Src → Kd
  | .zero => .z
  | .one => .o
  | .row _ => .r
  | .three => .x
  | .free => .x

/-- `notG`'s result kind. -/
def knot : Kd → Kd
  | .z => .o
  | .o => .z
  | _ => .r

/-- `notG`'s rows. -/
def knotC : Kd → ℕ
  | .z => 0
  | .o => 0
  | _ => 1

/-- `xorG`'s result kind (its match arms, in order). -/
def kxor : Kd → Kd → Kd
  | .z, k => k
  | k, .z => k
  | .o, k => knot k
  | k, .o => knot k
  | _, _ => .r

/-- `xorG`'s rows. -/
def kxorC : Kd → Kd → ℕ
  | .z, _ => 0
  | _, .z => 0
  | .o, k => knotC k
  | k, .o => knotC k
  | _, _ => 1

/-- From every builder, `m` appends exactly `k` rows and its result satisfies `P`. -/
def Cost {α : Type} (m : BuildM α) (k : ℕ) (P : α → Prop) : Prop :=
  ∀ b : Builder, (runB m b).2.rows.size = b.rows.size + k ∧ P (runB m b).1

theorem Cost.pure {α : Type} {a : α} {P : α → Prop} (h : P a) : Cost (Pure.pure a : BuildM α) 0 P :=
  fun b => ⟨by rw [runB_pure]; rfl, by rw [runB_pure]; exact h⟩

theorem Cost.bind {α β : Type} {m : BuildM α} {f : α → BuildM β} {k k' : ℕ} {P : α → Prop} {Q : β → Prop}
    (hm : Cost m k P) (hf : ∀ a, P a → Cost (f a) k' Q) : Cost (m >>= f) (k + k') Q := fun b => by
  rw [runB_bind]
  obtain ⟨h1, h2⟩ := hm b
  obtain ⟨h3, h4⟩ := hf _ h2 (runB m b).2
  exact ⟨by omega, h4⟩

theorem Cost.congr {α : Type} {m : BuildM α} {k k' : ℕ} {P Q : α → Prop} (hm : Cost m k P) (hk : k = k')
    (h : ∀ a, P a → Q a) : Cost m k' Q :=
  fun b => ⟨by rw [← hk]; exact (hm b).1, h _ (hm b).2⟩

theorem forall₂_getElem {α β : Type} {P : α → β → Prop} : ∀ {l : List α} {as : List β}, List.Forall₂ P l as →
    ∀ {k : ℕ} (h1 : k < l.length) (h2 : k < as.length), P l[k] as[k]
  | _, _, .nil, _, h1, _ => absurd h1 (by simp)
  | _, _, .cons hab _, 0, _, _ => hab
  | _, _, .cons _ h, k + 1, h1, h2 => forall₂_getElem h (k := k) (by simpa using h1) (by simpa using h2)

theorem range_length {α : Type} {P : ℕ → α → Prop} {n : ℕ} {as : List α}
    (h : List.Forall₂ P (List.range n) as) : as.length = n := by
  rw [← h.length_eq, List.length_range]

theorem range_getD {α : Type} {P : ℕ → α → Prop} {n : ℕ} {as : List α}
    (h : List.Forall₂ P (List.range n) as) (d : α) {k : ℕ} (hk : k < n) : P k (as.toArray.getD k d) := by
  have hl := range_length h
  have := forall₂_getElem h (k := k) (by simpa using hk) (by omega)
  rw [List.getElem_range] at this
  rwa [toArray_getD_of_lt _ _ _ (by omega)]

/-- **A loop of gadgets**: the costs add up. -/
theorem Cost.mapM {α β : Type} (f : β → BuildM α) (c : β → ℕ) (P : β → α → Prop) :
    ∀ l : List β, (∀ x ∈ l, Cost (f x) (c x) (P x)) →
      Cost (l.mapM f) (l.map c).sum (fun as => List.Forall₂ P l as)
  | [], _ => Cost.pure List.Forall₂.nil
  | x :: l, h => by
    rw [List.mapM_cons]
    refine Cost.congr (k := c x + ((l.map c).sum + 0)) ?_ (by simp) (fun _ h => h)
    exact (h x (by simp)).bind fun a ha =>
      (Cost.mapM f c P l (fun y hy => h y (List.mem_cons_of_mem _ hy))).bind fun as has =>
        Cost.pure (List.Forall₂.cons ha has)

/-! ## The gadgets -/

theorem cost_row (x y c : Src) : Cost (Builder.row x y c) 1 (fun s => kd s = .r) := fun b => by
  rw [runB_row]
  exact ⟨by simp, rfl⟩

theorem cost_input : Cost Builder.input 1 (fun s => kd s = .r) := fun b => by
  rw [runB_input]
  exact ⟨addInput_size b, rfl⟩

theorem cost_notG (a : Src) : Cost (Builder.notG a) (knotC (kd a)) (fun s => kd s = knot (kd a)) := by
  cases a with
  | zero => exact Cost.pure rfl
  | one => exact Cost.pure rfl
  | three => exact cost_row _ _ _
  | row r => exact cost_row _ _ _
  | free => exact cost_row _ _ _

theorem cost_xorG (a b : Src) :
    Cost (Builder.xorG a b) (kxorC (kd a) (kd b)) (fun s => kd s = kxor (kd a) (kd b)) := by
  cases a <;> cases b <;> first | exact Cost.pure rfl | exact cost_row _ _ _

theorem row_of_kd {s : Src} (h : kd s = .r) : ∃ r, s = .row r := by
  cases s with
  | row r => exact ⟨r, rfl⟩
  | _ => cases h

theorem cost_chiG_r {a b c : Src} (ha : kd a = .r) (hb : kd b = .r) (hc : kd c = .r) :
    Cost (Builder.chiG a b c) 1 (fun s => kd s = .r) := by
  obtain ⟨i, rfl⟩ := row_of_kd ha
  obtain ⟨j, rfl⟩ := row_of_kd hb
  obtain ⟨l, rfl⟩ := row_of_kd hc
  exact cost_row _ _ _

/-! ## θ by kinds -/

/-- The kind a chain of XORs ends with. -/
def fK (q : ℕ → Kd) : List ℕ → Kd → Kd
  | [], k => k
  | y :: l, k => fK q l (kxor k (q y))

/-- The rows a chain of XORs makes. -/
def fC (q : ℕ → Kd) : List ℕ → Kd → ℕ
  | [], _ => 0
  | y :: l, k => kxorC k (q y) + fC q l (kxor k (q y))

theorem cost_chain (g : ℕ → Src) (q : ℕ → Kd) : ∀ (l : List ℕ), (∀ y ∈ l, kd (g y) = q y) → ∀ s : Src,
    Cost (l.foldlM (fun acc y => Builder.xorG acc (g y)) s) (fC q l (kd s)) (fun s' => kd s' = fK q l (kd s))
  | [], _, _ => Cost.pure rfl
  | y :: l, h, s => by
    rw [List.foldlM_cons]
    have hy := h y (by simp)
    refine ((cost_xorG s (g y)).bind (k' := fC q l (kxor (kd s) (kd (g y))))
      (Q := fun s' => kd s' = fK q l (kxor (kd s) (kd (g y)))) fun a ha => ?_).congr ?_ ?_
    · have := cost_chain g q l (fun y' hy' => h y' (List.mem_cons_of_mem _ hy')) a
      rw [ha] at this
      exact this
    · simp only [fC, hy]
    · intro s' hs'
      simp only [fK]
      rw [← hy]
      exact hs'

/-- A column parity's `y`-th lane bit kind. -/
def colQ (p : ℕ → Kd) (k y : ℕ) : Kd := p (64 * (k / 64 + 5 * y) + k % 64)

/-- θ's column parity `k`: kind and rows. -/
def pc (p : ℕ → Kd) (k : ℕ) : Kd := fK (colQ p k) [1, 2, 3, 4] (p (64 * (k / 64) + k % 64))
def pcC (p : ℕ → Kd) (k : ℕ) : ℕ := fC (colQ p k) [1, 2, 3, 4] (p (64 * (k / 64) + k % 64))

/-- θ's mix `k`: kind and rows. -/
def pd (p : ℕ → Kd) (k : ℕ) : Kd :=
  kxor (pc p (64 * ((k / 64 + 4) % 5) + k % 64)) (pc p (64 * ((k / 64 + 1) % 5) + (k % 64 + 63) % 64))
def pdC (p : ℕ → Kd) (k : ℕ) : ℕ :=
  kxorC (pc p (64 * ((k / 64 + 4) % 5) + k % 64)) (pc p (64 * ((k / 64 + 1) % 5) + (k % 64 + 63) % 64))

/-- θ's output bit `k`: kind and rows. -/
def pa (p : ℕ → Kd) (k : ℕ) : Kd := kxor (p (64 * (k / 64) + k % 64)) (pd p (64 * (k / 64 % 5) + k % 64))
def paC (p : ℕ → Kd) (k : ℕ) : ℕ := kxorC (p (64 * (k / 64) + k % 64)) (pd p (64 * (k / 64 % 5) + k % 64))

/-- θ's rows on a state of kinds `p`. -/
def thetaCost (p : ℕ → Kd) : ℕ :=
  ((List.range 320).map (pcC p)).sum + ((List.range 320).map (pdC p)).sum + ((List.range 1600).map (paC p)).sum

/-- **θ**: `thetaCost p` rows, its output of kinds `pa p`. -/
theorem cost_theta (a : Builder.State) (p : ℕ → Kd) (hp : ∀ k < 1600, kd (a.getD k .zero) = p k) :
    Cost (Builder.theta a) (thetaCost p) (fun a' => ∀ k < 1600, kd (a'.getD k .zero) = pa p k) := by
  unfold Builder.theta
  refine Cost.congr (k := ((List.range 320).map (pcC p)).sum + (((List.range 320).map (pdC p)).sum +
    (((List.range 1600).map (paC p)).sum + 0))) ?_ (by unfold thetaCost; omega) (fun _ h => h)
  refine Cost.bind (Cost.mapM _ (pcC p) (fun k s => kd s = pc p k) (List.range 320) fun k hk => ?_)
    fun cs hcs => ?_
  · have hk := List.mem_range.1 hk
    have h := cost_chain (fun y => Builder.State.get a (k / 64 + 5 * y) (k % 64)) (colQ p k) [1, 2, 3, 4]
      (fun y hy => hp _ (by simp at hy; omega)) (Builder.State.get a (k / 64) (k % 64))
    rw [show kd (Builder.State.get a (k / 64) (k % 64)) = p (64 * (k / 64) + k % 64) from hp _ (by omega)] at h
    exact h
  have hc : ∀ i z, 64 * i + z < 320 → kd (Builder.State.get cs.toArray i z) = pc p (64 * i + z) :=
    fun i z h => range_getD hcs .zero h
  refine Cost.bind (Cost.mapM _ (pdC p) (fun k s => kd s = pd p k) (List.range 320) fun k _ => ?_)
    fun ds hds => ?_
  · have h := cost_xorG (Builder.State.get cs.toArray ((k / 64 + 4) % 5) (k % 64))
      (Builder.State.get cs.toArray ((k / 64 + 1) % 5) ((k % 64 + 63) % 64))
    rw [hc ((k / 64 + 4) % 5) (k % 64) (by omega), hc ((k / 64 + 1) % 5) ((k % 64 + 63) % 64) (by omega)] at h
    exact h
  have hd : ∀ i z, 64 * i + z < 320 → kd (Builder.State.get ds.toArray i z) = pd p (64 * i + z) :=
    fun i z h => range_getD hds .zero h
  refine Cost.bind (Cost.mapM _ (paC p) (fun k s => kd s = pa p k) (List.range 1600) fun k hk => ?_)
    fun as has => ?_
  · have hk := List.mem_range.1 hk
    have h := cost_xorG (Builder.State.get a (k / 64) (k % 64)) (Builder.State.get ds.toArray (k / 64 % 5) (k % 64))
    rw [hd (k / 64 % 5) (k % 64) (by omega),
      show kd (Builder.State.get a (k / 64) (k % 64)) = p (64 * (k / 64) + k % 64) from hp _ (by omega)] at h
    exact h
  exact Cost.pure fun k hk => range_getD has .zero hk

/-! ## χ, ρπ, ι on rows -/

theorem sum_const_range (n c : ℕ) : ((List.range n).map fun _ => c).sum = n * c := by
  simp

/-- Every bit of the state a row. -/
def AllR (a : Builder.State) : Prop := ∀ k < 1600, kd (a.getD k .zero) = .r

theorem cost_chiStep {b : Builder.State} (hb : AllR b) : Cost (Builder.chiStep b) 1600 AllR := by
  unfold Builder.chiStep
  refine Cost.congr (k := ((List.range 1600).map fun _ => 1).sum + 0) ?_
    (by rw [sum_const_range]) (fun _ h => h)
  refine Cost.bind (Cost.mapM _ (fun _ => 1) (fun _ s => kd s = .r) (List.range 1600) fun k hk => ?_)
    fun as has => Cost.pure fun j hj => range_getD has .zero hj
  have hk := List.mem_range.1 hk
  exact cost_chiG_r (hb _ (by omega)) (hb _ (by omega)) (hb _ (by omega))

theorem piInv_lt : ∀ j < 25, PcsCircuit.Builder.piInv j < 25 := by decide

theorem rhoPi_allR {a : Builder.State} (ha : AllR a) : AllR (Builder.rhoPi a) := by
  intro k hk
  unfold Builder.rhoPi
  rw [map_range_getD _ _ _ _ hk]
  have h1 := piInv_lt (k / 64) (by omega)
  exact ha _ (by omega)

/-- The set bits of a round constant. -/
def pop (rc : UInt64) : ℕ := ((List.range 64).map fun z => if rc.toNat.testBit z then 1 else 0).sum

theorem cost_iotaBit {s : Src} (hs : kd s = .r) (b : Bool) :
    Cost (if b then Builder.notG s else Pure.pure s) (if b then 1 else 0) (fun s' => kd s' = .r) := by
  cases b
  · exact Cost.pure hs
  · have := cost_notG s
    rw [hs] at this
    exact this

theorem cost_iota {a : Builder.State} (ha : AllR a) (rc : UInt64) : Cost (Builder.iota a rc) (pop rc) AllR := by
  unfold Builder.iota pop
  refine Cost.congr (k := ((List.range 64).map fun z => if rc.toNat.testBit z then 1 else 0).sum + 0) ?_
    (Nat.add_zero _) (fun _ h => h)
  refine Cost.bind (Cost.mapM _ _ (fun _ s => kd s = .r) (List.range 64) fun z hz => ?_) fun lane hl => ?_
  · have hz := List.mem_range.1 hz
    exact cost_iotaBit (ha _ (by omega)) _
  refine Cost.pure fun k hk => ?_
  rw [map_range_getD _ _ _ _ hk]
  split
  · exact range_getD hl .zero (by assumption)
  · exact ha k hk

/-! ## Rounds and Keccak-f -/

/-- **A round** from a state of kinds `p` whose θ makes every bit a row. -/
theorem cost_round (a : Builder.State) (p : ℕ → Kd) (hp : ∀ k < 1600, kd (a.getD k .zero) = p k)
    (hpa : ∀ k < 1600, pa p k = .r) (rc : UInt64) :
    Cost (Builder.round a rc) (thetaCost p + (1600 + pop rc)) AllR := by
  unfold Builder.round
  refine Cost.bind (cost_theta a p hp) fun a1 h1 => ?_
  have hr : AllR (Builder.rhoPi a1) := rhoPi_allR fun k hk => (h1 k hk).trans (hpa k hk)
  exact Cost.bind (cost_chiStep hr) fun a2 h2 => cost_iota h2 rc

theorem thetaCost_r : thetaCost (fun _ => .r) = 3200 := by decide +kernel

/-- A round's rows on rows. -/
def rCost (rc : UInt64) : ℕ := 3200 + (1600 + pop rc)

theorem cost_round_r {a : Builder.State} (ha : AllR a) (rc : UInt64) :
    Cost (Builder.round a rc) (rCost rc) AllR :=
  (cost_round a (fun _ => .r) ha (fun _ _ => rfl) rc).congr (by rw [thetaCost_r]; rfl) (fun _ h => h)

theorem cost_rounds : ∀ (rcs : List UInt64) (a : Builder.State), AllR a →
    Cost (rcs.foldlM Builder.round a) (rcs.map rCost).sum AllR
  | [], _, ha => Cost.pure ha
  | rc :: rest, a, ha => by
    rw [List.foldlM_cons]
    refine Cost.congr (k := rCost rc + (rest.map rCost).sum) ?_ (by simp) (fun _ h => h)
    exact Cost.bind (cost_round_r ha rc) fun a1 h1 => cost_rounds rest a1 h1

/-- Keccak-f[1600]'s rows from a state of kinds `p`. -/
def kCost (p : ℕ → Kd) : ℕ :=
  thetaCost p + (1600 + pop (keccakRC.headD 0)) + (keccakRC.tail.map rCost).sum

theorem cost_keccakF {a : Builder.State} {p : ℕ → Kd} (hp : ∀ k < 1600, kd (a.getD k .zero) = p k)
    (hpa : ∀ k < 1600, pa p k = .r) : Cost (Builder.keccakF a) (kCost p) AllR := by
  obtain ⟨rc, rest, hK⟩ : ∃ rc rest, keccakRC = rc :: rest := ⟨_, _, rfl⟩
  unfold Builder.keccakF kCost
  rw [hK, List.foldlM_cons, List.headD_cons, List.tail_cons]
  exact Cost.bind (cost_round a p hp hpa rc) fun a1 h1 => cost_rounds rest a1 h1

/-- The kinds of Keccak's initial state, the message's being `m`. -/
def pst (m : ℕ → Kd) (k : ℕ) : Kd :=
  if k < 512 then m k else if k = 64 * 8 then .o else if k = 64 * 16 + 63 then .o else .z

/-- **Keccak-256 of a block** whose message has kinds `m`. -/
theorem cost_block {msg : Array Src} {m : ℕ → Kd} (hm : ∀ k < 512, kd (msg.getD k .zero) = m k)
    (hpa : ∀ k < 1600, pa (pst m) k = .r) :
    Cost (Builder.keccak256Block msg) (kCost (pst m)) (fun out => ∀ k < 256, kd (out.getD k .zero) = .r) := by
  unfold Builder.keccak256Block
  refine Cost.congr (k := kCost (pst m) + 0) ?_ (Nat.add_zero _) (fun _ h => h)
  refine Cost.bind (cost_keccakF (p := pst m) (fun k hk => ?_) hpa) fun out ho => Cost.pure fun k hk => ?_
  · rw [map_range_getD _ _ _ _ hk]
    unfold pst
    split_ifs with h1
    · exact hm k h1
    all_goals rfl
  · rw [map_range_getD _ _ _ _ hk]
    exact ho k (by omega)

/-! ## A level and the membership rows -/

theorem cost_freeBits (n : ℕ) :
    Cost (Builder.freeBits n) n (fun xs => xs.size = n ∧ ∀ k < n, kd (xs.getD k .zero) = .r) := by
  unfold Builder.freeBits
  refine Cost.congr (k := ((List.range n).map fun _ => 1).sum + 0) ?_ (by simp) (fun _ h => h)
  exact Cost.bind (Cost.mapM _ (fun _ => 1) (fun _ s => kd s = .r) (List.range n) fun _ _ => cost_input)
    fun l hl => Cost.pure ⟨by simp [range_length hl], fun k hk => range_getD hl .zero hk⟩

/-- A level's rows: `257` inputs, the NOT, three a bit, the hash of a message of rows. -/
def levelCost : ℕ := 256 + (1 + (1 + (((List.range 256).map fun _ => 3).sum + kCost (pst fun _ => .r))))

theorem pa_level : ∀ k < 1600, pa (pst fun _ => .r) k = .r := by decide +kernel

theorem cost_level {node : Array Src} (hn : ∀ k < 256, kd (node.getD k .zero) = .r) :
    Cost (level node) levelCost (fun out => ∀ k < 256, kd (out.getD k .zero) = .r) := by
  unfold level levelCost
  refine Cost.bind (cost_freeBits 256) fun sib hsib => ?_
  refine Cost.bind cost_input fun d hd => ?_
  refine Cost.bind (P := fun s => kd s = .r) (k := 1) (by have := cost_notG d; rw [hd] at this; exact this)
    fun keep hkeep => ?_
  refine Cost.bind (Cost.mapM _ (fun _ => 3) (fun _ lr => kd lr.1 = .r ∧ kd lr.2 = .r) (List.range 256)
    fun i hi => ?_) fun lr hlr => ?_
  · have hi := List.mem_range.1 hi
    refine Cost.bind (P := fun s => kd s = .r) (k := 1) (k' := 2) ?_ fun df hdf => ?_
    · have := cost_xorG (node.getD i .zero) (sib.getD i .zero)
      rw [hn i hi, hsib.2 i hi] at this
      exact this
    refine Cost.bind (P := fun s => kd s = .r) (k := 1) (k' := 1) (cost_chiG_r (hn i hi) hkeep hdf)
      fun l hl => ?_
    refine Cost.bind (P := fun s => kd s = .r) (k := 1) (k' := 0) ?_ fun r hr => Cost.pure ⟨hl, hr⟩
    have := cost_xorG l df
    rw [hl, hdf] at this
    exact this
  · have hlen := range_length hlr
    refine cost_block (m := fun _ => .r) (fun k hk => ?_) pa_level
    rw [array_append_getD]
    simp only [List.size_toArray, List.length_map, hlen]
    split
    · rw [toArray_getD_of_lt _ _ _ (by simp [hlen]; omega), List.getElem_map]
      have := forall₂_getElem hlr (k := k) (by simp; omega) (by omega)
      exact this.1
    · rw [toArray_getD_of_lt _ _ _ (by simp [hlen]; omega), List.getElem_map]
      have := forall₂_getElem hlr (k := k - 256) (by simp; omega) (by omega)
      exact this.2

theorem cost_levels : ∀ (l : List ℕ) (node : Array Src), (∀ k < 256, kd (node.getD k .zero) = .r) →
    Cost (l.foldlM (fun node _ => level node) node) (l.length * levelCost)
      (fun out => ∀ k < 256, kd (out.getD k .zero) = .r)
  | [], _, h => (Cost.pure h).congr (by simp) (fun _ h => h)
  | _ :: l, node, h => by
    rw [List.foldlM_cons]
    refine Cost.congr (k := levelCost + l.length * levelCost) ?_
      (by rw [List.length_cons, Nat.succ_mul, Nat.add_comm]) (fun _ h => h)
    exact Cost.bind (cost_level h) fun n1 h1 => cost_levels l n1 h1

/-- The message kinds of `x ‖ byte^32`, `x` rows. -/
def mX (byte : ℕ) (k : ℕ) : Kd := if k < 256 then .r else if byte.testBit ((k - 256) % 8) then .o else .z

theorem msgX {x : Array Src} (hx : x.size = 256 ∧ ∀ k < 256, kd (x.getD k .zero) = .r) (byte : UInt8) :
    ∀ k < 512, kd ((x ++ constantBlock byte).getD k .zero) = mX byte.toNat k := by
  intro k hk
  rw [array_append_getD, hx.1]
  unfold mX
  split
  · exact hx.2 k (by assumption)
  · unfold constantBlock
    rw [map_range_getD _ _ _ _ (by omega)]
    split <;> rfl

theorem yPad_toNat : PcsCircuit.yPad.toNat = 17 := rfl
theorem leafPad_toNat : PcsCircuit.leafPad.toNat = 34 := rfl

theorem pa_y : ∀ k < 1600, pa (pst (mX PcsCircuit.yPad.toNat)) k = .r := by
  rw [yPad_toNat]; decide +kernel

theorem pa_leaf : ∀ k < 1600, pa (pst (mX PcsCircuit.leafPad.toNat)) k = .r := by
  rw [leafPad_toNat]; decide +kernel

/-- The membership rows' count. -/
def totalCost : ℕ :=
  256 + (kCost (pst (mX PcsCircuit.yPad.toNat)) + (kCost (pst (mX PcsCircuit.leafPad.toNat)) +
    (32 * levelCost + 0)))

theorem cost_membershipBuild : Cost membershipBuild totalCost (fun _ => True) := by
  unfold membershipBuild totalCost
  refine Cost.bind (cost_freeBits 256) fun x hx => ?_
  refine Cost.bind (cost_block (msgX hx PcsCircuit.yPad) pa_y) fun _ _ => ?_
  refine Cost.bind (cost_block (msgX hx PcsCircuit.leafPad) pa_leaf) fun leaf hleaf => ?_
  exact Cost.bind ((cost_levels (List.range PcsCircuit.depth) leaf hleaf).congr
    (by simp only [List.length_range, PcsCircuit.depth]) (fun _ _ => trivial)) fun _ _ => Cost.pure trivial

theorem totalCost_eq : totalCost = 3878100 := by
  unfold totalCost
  rw [yPad_toNat, leafPad_toNat]
  decide +kernel

/-! ## The deployed circuit -/

/-- **The builder's rows**: `11` anchor rows and `3,878,100` built. -/
theorem build_rows : (runB membershipBuild Builder.new).2.rows.size = 3878111 := by
  rw [(cost_membershipBuild Builder.new).1, totalCost_eq]
  simp [Builder.new, publicRows]

/-- **The Statement's builder makes `3,878,111` rows** (`S`). -/
theorem qr_rows_size : Kc3Closed.qr.2.rows.size = 3878111 := by
  have hs := Kc3Bridge.sim_membershipBuilder PcsQuotient.Builder.new
  rw [Kc3Bridge.bTr_new, ← Kc3Closed.qr_def] at hs
  have h2 : (runBuild membershipBuild Builder.new).2 = Kc3Bridge.bTr Kc3Closed.qr.2 := hs.2
  rw [← Kc3Closed.bTr_size, ← h2]
  exact build_rows

end RowCount

/-- **The deployed circuit's used rows**: `usedR = 3,878,615` (`kc5-dump-circuit`'s value), in the kernel. -/
theorem usedR_eq_count : usedR = 3878615 := by
  rw [usedR_eq, RowCount.qr_rows_size]

end Kc5Circuit

/-- info: 'Kc5Circuit.usedR_eq_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5Circuit.usedR_eq_count
