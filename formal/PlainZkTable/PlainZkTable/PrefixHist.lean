-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I; `docs/ZK_PLAIN_WHIR.md` §3, "(V5)"). WP-H's history sets
-- (`MerkleHide.HistFamily`) from a prefix view, (V5) by WP-F's counting (`Layout.card_firstBlock`).
import PlainZkTable.PrefixDefs
import PlainZkTable.Theorems

/-!
# WP-H's history sets from a prefix view (`hist`)

`MerkleHide.HistFamily` asks for sets of masks, one for each data-oracle state, kept by refining by an answer, on
which revealed rows are constant and an unrevealed leaf's first block takes each value on at most a `pBlock` share.

* **`histOfClasses`** (generic, any `Setup`): the sets closed under a class map `κ ds` (the view at the coins read
  so far), at good states, are such a family as soon as the classes satisfy the **prefix congruence** (`cong`: the
  class after a step gives the class before it and the step's answer), the answers show the rows they reveal, and
  on each class at a good state the first block is unpredictable. A closed set is a union of classes; the bound
  is summed class by class.
* **`card_class_firstBlock`**: a class that is a union of the view's classes at coins with (V5) at leaf `π`
  (`BlockFree`) splits evenly over the `|K|^17` first blocks of `π` (WP-F's `card_firstBlock` view class by view
  class): the affine counting.
* **`PrefixView.histAt_freeze`**: for a table game with a prefix view, the **frozen** game (bad coins answered
  independently of the mask, `TGame.freeze`) has WP-H's history sets at `pBlock = 2^-1088`: `Game.HistAt`, the
  field `hist` of `Game.Sound`, and `revealed₀` (`PrefixView.revealed₀_freeze`).
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

noncomputable section

/-! ## Generic: history sets from classes -/

section Generic

variable {S Ω DS DQ DA Row Dg : Type} {N L : ℕ}
variable [DecidableEq DA] [DecidableEq DS] [DecidableEq S] [Fintype Ω] {V : Type} [DecidableEq V]

/-- A set closed under the classes `κ` is the union of the classes of its members: sums over it, class by
class. -/
theorem sum_closed_fiber (κ : Ω → V) (H : Finset Ω) (hH : ∀ ω ∈ H, ∀ ω', κ ω' = κ ω → ω' ∈ H)
    (P : Ω → Prop) [DecidablePred P] (f : Ω → ℝ≥0∞) :
    ∑ ω ∈ H with P ω, f ω = ∑ v ∈ H.image κ, ∑ ω with κ ω = v ∧ P ω, f ω := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := H.filter P) (t := H.image κ) (g := κ)
    (fun ω hω ↦ Finset.mem_image_of_mem κ (Finset.mem_filter.1 hω).1)]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  obtain ⟨ω₀, hω₀, rfl⟩ := Finset.mem_image.1 hv
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨_, hP⟩, hκ⟩
    exact ⟨hκ, hP⟩
  · rintro ⟨hκ, hP⟩
    exact ⟨⟨hH ω₀ hω₀ ω hκ, hP⟩, hκ⟩

variable (X : Setup S Ω DS DQ DA Row Dg N L) (κ : DS → Ω → V) (good : DS → Prop)

/-- **The history sets of a class structure**: at a good state, closed under the state's classes, the revealed
rows constant. -/
def ClassHist (H : Finset Ω) (ds : DS) : Prop :=
  good ds ∧ (∀ ω ∈ H, ∀ ω', κ ds ω' = κ ds ω → ω' ∈ H) ∧
    ∀ i ∈ X.data.revealed ds, ∀ ω ∈ H, ∀ ω' ∈ H, X.row ω i = X.row ω' i

/-- **WP-H's history sets from classes** (`HistFamily`), given the prefix congruence `cong`, the rows shown by the
answers that reveal them, and the first block's unpredictability on every class at a good state. -/
def histOfClasses (μ : Ω → ℝ≥0∞) (p : ℝ≥0∞)
    (good_step : ∀ ω ds d, good ds → good (X.data.step ω ds d).2)
    (cong : ∀ ω ω' ds d, κ (X.data.step ω ds d).2 ω' = κ (X.data.step ω ds d).2 ω →
      κ ds ω' = κ ds ω ∧ X.data.step ω' ds d = X.data.step ω ds d)
    (rows : ∀ ω ω' ds d, X.data.step ω' ds d = X.data.step ω ds d →
      ∀ i ∈ X.data.revealed (X.data.step ω ds d).2, i ∉ X.data.revealed ds → X.row ω' i = X.row ω i)
    (mono : ∀ ω ds d, X.data.revealed ds ⊆ X.data.revealed (X.data.step ω ds d).2)
    (unpred : ∀ ds, good ds → ∀ i ∉ X.data.revealed ds, ∀ ω₀ (x : S),
      ∑ ω with κ ds ω = κ ds ω₀ ∧ X.chain.start (X.row ω i) = x, μ ω ≤
        p * ∑ ω with κ ds ω = κ ds ω₀, μ ω) :
    HistFamily X μ p where
  Hist := ClassHist X κ good
  step := by
    rintro HΩ ds ⟨hg, hcl, hrw⟩ d ω hω
    refine ⟨good_step ω ds d hg, ?_, ?_⟩
    · intro ω₁ hω₁ ω₂ h₂
      rw [Finset.mem_filter] at hω₁ ⊢
      have e : (X.data.step ω ds d).2 = (X.data.step ω₁ ds d).2 := by rw [hω₁.2]
      rw [e] at h₂
      obtain ⟨hk, hs⟩ := cong ω₁ ω₂ ds d h₂
      exact ⟨hcl ω₁ hω₁.1 ω₂ hk, hs.trans hω₁.2⟩
    · intro i hi ω₁ hω₁ ω₂ hω₂
      rw [Finset.mem_filter] at hω₁ hω₂
      by_cases hi' : i ∈ X.data.revealed ds
      · exact hrw i hi' ω₁ hω₁.1 ω₂ hω₂.1
      · rw [rows ω ω₁ ds d hω₁.2 i hi hi', rows ω ω₂ ds d hω₂.2 i hi hi']
  rows := fun _ _ h ↦ h.2.2
  mono := mono
  unpred := by
    rintro HΩ ds ⟨hg, hcl, -⟩ i hi x
    rw [sum_closed_fiber (κ ds) HΩ hcl, Finset.sum_fiberwise_of_maps_to (g := κ ds) (t := HΩ.image (κ ds))
      (fun ω hω ↦ Finset.mem_image_of_mem (κ ds) hω) μ |>.symm, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    obtain ⟨ω₀, hω₀, rfl⟩ := Finset.mem_image.1 hv
    have hset : (HΩ.filter fun ω ↦ κ ds ω = κ ds ω₀) = Finset.univ.filter fun ω ↦ κ ds ω = κ ds ω₀ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcl ω₀ hω₀ ω h, h⟩⟩
    rw [hset]
    exact unpred ds hg i hi ω₀ x

theorem histOfClasses_univ (μ : Ω → ℝ≥0∞) (p : ℝ≥0∞) (good_step cong rows mono unpred) (d₀ : DS)
    (hg : good d₀) (h₀ : X.data.revealed d₀ = ∅) :
    (histOfClasses X κ good μ p good_step cong rows mono unpred).Hist Finset.univ d₀ :=
  ⟨hg, fun _ _ _ _ ↦ Finset.mem_univ _, fun i hi ↦ by simp [h₀] at hi⟩

end Generic

/-! ## (V5) on a class: the affine counting -/

variable {L : Layout}

open Classical in
/-- **A class that is a union of view classes splits evenly over the first blocks** of a leaf with (V5) at the
view's coins: `#{class ∧ block = β} · |K|^17 = #class`. -/
theorem card_class_firstBlock {m nq : ℕ} (c : OpenCoins L.n m nq) (p : Fin L.dv → E) (π : ℕ)
    (h : L.BlockFree c p π) (D : Fin L.dataDim → K) {V : Type} (κ : Table L.n → V)
    (hf : ∀ t t', view c (L.point p) t = view c (L.point p) t' → κ t = κ t') (v : V) (β : Fin 17 → K) :
    (Finset.univ.filter fun r ↦ κ (L.table D r) = v ∧ firstBlock (L.table D r) π = β).card *
        Fintype.card (Fin 17 → K) =
      (Finset.univ.filter fun r ↦ κ (L.table D r) = v).card := by
  set vw : (Fin L.maskDim → K) → View L.n m nq := fun r ↦ view c (L.point p) (L.table D r)
  set C := Finset.univ.filter fun r ↦ κ (L.table D r) = v
  have hcl : ∀ r ∈ C, ∀ r', vw r' = vw r → r' ∈ C := by
    intro r hr r' he
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [hf _ _ he, hr]
  have hC : C.card = ∑ x ∈ C.image vw, (Finset.univ.filter fun r ↦ vw r = x).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := vw) (t := C.image vw) fun r hr ↦ Finset.mem_image_of_mem vw hr]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.1 hx
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcl r₀ hr₀ r h, h⟩⟩
  have hCβ : (Finset.univ.filter fun r ↦ κ (L.table D r) = v ∧ firstBlock (L.table D r) π = β).card =
      ∑ x ∈ C.image vw, (V5z.Coupling.fiber vw (fun r ↦ firstBlock (L.table D r) π) x β).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := vw) (t := C.image vw) fun r hr ↦
      Finset.mem_image_of_mem vw (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hr).2.1⟩)]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.1 hx
    congr 1
    ext r
    simp only [V5z.Coupling.fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hb⟩, he⟩
      exact ⟨he, hb⟩
    · rintro ⟨he, hb⟩
      have := hcl r₀ hr₀ r he
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨⟨this, hb⟩, he⟩
  rw [hCβ, hC, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  convert L.card_firstBlock c p π h D x β using 2

set_option exponentiation.threshold 2000 in
/-- **The first block's unpredictability on a class**, under a uniform mask: at most `pBlock` of a class's weight
starts leaf `i`'s chain at any given state. -/
theorem sum_class_start_le [SampleableType (Fin L.maskDim → K)] {m nq : ℕ} (c : OpenCoins L.n m nq)
    (p : Fin L.dv → E) (i : Fin (nLeaves L)) (h : L.BlockFree c p i.val) (D : Fin L.dataDim → K) {V : Type}
    [DecidableEq V] (κ : Table L.n → V)
    (hf : ∀ t t', view c (L.point p) t = view c (L.point p) t' → κ t = κ t') (ω₀ : Fin L.maskDim → K)
    (x : KeccakState) [DecidableEq KeccakState] :
    ∑ ω with κ (L.table D ω) = κ (L.table D ω₀) ∧ keccakChain.start (rowOf L D ω i) = x,
        Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] ≤
      pBlock * ∑ ω with κ (L.table D ω) = κ (L.table D ω₀),
        Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] := by
  classical
  set u : ℝ≥0∞ := (Fintype.card (Fin L.maskDim → K) : ℝ≥0∞)⁻¹
  have hu : ∀ ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] = u := by
    intro ω
    rw [SampleableType.prEvent_uniformSample]
    have : (Finset.univ.filter fun w : Fin L.maskDim → K ↦ w = ω) = {ω} := by
      ext w; simp
    rw [this, Finset.card_singleton, Nat.cast_one, one_div]
  simp only [hu, Finset.sum_const, nsmul_eq_mul]
  by_cases hx : ∃ β, firstState β = x
  · obtain ⟨β, rfl⟩ := hx
    have hs : (Finset.univ.filter fun ω ↦ κ (L.table D ω) = κ (L.table D ω₀) ∧
        keccakChain.start (rowOf L D ω i) = firstState β) =
        Finset.univ.filter fun ω ↦ κ (L.table D ω) = κ (L.table D ω₀) ∧ firstBlock (L.table D ω) i.val = β := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, start_rowOf, firstState_injective.eq_iff]
    rw [hs]
    have key := card_class_firstBlock c p i.val h D κ hf (κ (L.table D ω₀)) β
    have key' : ((Finset.univ.filter fun ω ↦ κ (L.table D ω) = κ (L.table D ω₀) ∧
        firstBlock (L.table D ω) i.val = β).card : ℝ≥0∞) * 2 ^ 1088 =
        (Finset.univ.filter fun ω ↦ κ (L.table D ω) = κ (L.table D ω₀)).card := by
      rw [← card_block]
      norm_cast
      convert key using 3
      first | rfl | (ext; simp)
    rw [← key', pBlock]
    have h2 : (2 ^ 1088 : ℝ≥0∞) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2' : (2 ^ 1088 : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [show ∀ a : ℝ≥0∞, (2 ^ 1088 : ℝ≥0∞)⁻¹ * (a * 2 ^ 1088 * u) = a * u * ((2 ^ 1088)⁻¹ * 2 ^ 1088) by
      intro a; ring, ENNReal.inv_mul_cancel h2 h2', mul_one]
  · have : (Finset.univ.filter fun ω ↦ κ (L.table D ω) = κ (L.table D ω₀) ∧
        keccakChain.start (rowOf L D ω i) = x) = ∅ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro _ hω
      rw [start_rowOf] at hω
      exact hx ⟨_, hω⟩
    rw [this, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact zero_le

/-! ## The frozen game's history sets -/

namespace TGame

variable {Γ : TGame L} {p : Fin L.dv → E}

/-- The state whose classes a frozen state carries: itself before freezing, the state where it froze after. -/
def frozenAt (s : Γ.DS × Option Γ.DS) : Γ.DS :=
  match s.2 with
  | none => s.1
  | some df => df

namespace PrefixView

variable (P : Γ.PrefixView p)

/-- The frozen game's classes. -/
def κF (s : Γ.DS × Option Γ.DS) (t : Table L.n) : P.V := P.κ (frozenAt s) t

/-- The frozen game's good states. -/
def goodF (s : Γ.DS × Option Γ.DS) : Prop := P.good (frozenAt s)

/-- The frozen game. -/
abbrev Γf : TGame L := Γ.freeze fun _ ↦ P.bad

theorem freeze_step_none_bad (t : Table L.n) (ds : Γ.DS) (d : Γ.DQ) (hb : P.bad ds d) :
    P.Γf.step p t (ds, none) d = ((Γ.step p 0 ds d).1, ((Γ.step p 0 ds d).2, some ds)) := by
  simp [Γf, freeze, hb]

theorem freeze_step_none_good (t : Table L.n) (ds : Γ.DS) (d : Γ.DQ) (hb : ¬ P.bad ds d) :
    P.Γf.step p t (ds, none) d = ((Γ.step p t ds d).1, ((Γ.step p t ds d).2, none)) := by
  simp [Γf, freeze, hb]

theorem freeze_step_some (t : Table L.n) (ds df : Γ.DS) (d : Γ.DQ) :
    P.Γf.step p t (ds, some df) d = ((Γ.step p 0 ds d).1, ((Γ.step p 0 ds d).2, some df)) := by
  simp [Γf, freeze]

theorem freeze_revealed (s : Γ.DS × Option Γ.DS) : P.Γf.revealed p s = Γ.revealed p (frozenAt s) := by
  rcases s with ⟨ds, _ | df⟩ <;> rfl

theorem goodF_step (t : Table L.n) (s : Γ.DS × Option Γ.DS) (d : Γ.DQ) (hg : P.goodF s) :
    P.goodF (P.Γf.step p t s d).2 := by
  rcases s with ⟨ds, _ | df⟩
  · by_cases hb : P.bad ds d
    · rw [freeze_step_none_bad P t ds d hb]
      exact hg
    · rw [freeze_step_none_good P t ds d hb]
      exact P.good_step t ds d hg hb
  · rw [freeze_step_some]
    exact hg

/-- **The frozen game's prefix congruence.** -/
theorem congF (t t' : Table L.n) (s : Γ.DS × Option Γ.DS) (d : Γ.DQ)
    (h : P.κF (P.Γf.step p t s d).2 t' = P.κF (P.Γf.step p t s d).2 t) :
    P.κF s t' = P.κF s t ∧ P.Γf.step p t' s d = P.Γf.step p t s d := by
  rcases s with ⟨ds, _ | df⟩
  · by_cases hb : P.bad ds d
    · rw [freeze_step_none_bad P t ds d hb] at h
      rw [freeze_step_none_bad P t ds d hb, freeze_step_none_bad P t' ds d hb]
      exact ⟨h, rfl⟩
    · rw [freeze_step_none_good P t ds d hb] at h
      obtain ⟨h₁, h₂⟩ := P.cong t t' ds d h
      rw [freeze_step_none_good P t ds d hb, freeze_step_none_good P t' ds d hb, h₂]
      exact ⟨h₁, rfl⟩
  · rw [freeze_step_some] at h
    exact ⟨h, by simp⟩

/-- **The frozen game's answers show the rows they reveal** (a frozen step reveals nothing). -/
theorem rowsF (t t' : Table L.n) (s : Γ.DS × Option Γ.DS) (d : Γ.DQ)
    (h : P.Γf.step p t' s d = P.Γf.step p t s d) :
    ∀ i ∈ P.Γf.revealed p (P.Γf.step p t s d).2, i ∉ P.Γf.revealed p s → leaf t' i.val = leaf t i.val := by
  intro i hi hi'
  rw [freeze_revealed] at hi hi'
  rcases s with ⟨ds, _ | df⟩
  · by_cases hb : P.bad ds d
    · rw [freeze_step_none_bad P t ds d hb] at hi
      exact absurd hi hi'
    · rw [freeze_step_none_good P t ds d hb] at hi h
      rw [freeze_step_none_good P t' ds d hb] at h
      have h' : Γ.step p t' ds d = Γ.step p t ds d := by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.1
      exact P.rows t t' ds d h' i hi hi'
  · rw [freeze_step_some] at hi
    exact absurd hi hi'

theorem monoF (t : Table L.n) (s : Γ.DS × Option Γ.DS) (d : Γ.DQ) :
    P.Γf.revealed p s ⊆ P.Γf.revealed p (P.Γf.step p t s d).2 := by
  rw [freeze_revealed, freeze_revealed]
  rcases s with ⟨ds, _ | df⟩
  · by_cases hb : P.bad ds d
    · rw [freeze_step_none_bad P t ds d hb]
      exact le_rfl
    · rw [freeze_step_none_good P t ds d hb]
      exact P.mono t ds d
  · rw [freeze_step_some]
    exact le_rfl

/-- The frozen game reveals nothing at the start. -/
theorem revealed₀_freeze (D : Fin L.dataDim → K) :
    (P.Γf.toGame.data D p).revealed P.Γf.toGame.d₀ = ∅ :=
  P.revealed₀

/-- The frozen game's first blocks are unpredictable on its classes. -/
theorem unpredF [SampleableType (Fin L.maskDim → K)] (D : Fin L.dataDim → K) (s : Γ.DS × Option Γ.DS)
    (hg : P.goodF s) (i : Fin (nLeaves L)) (hi : i ∉ P.Γf.revealed p s) (ω₀ : Fin L.maskDim → K)
    (x : KeccakState) [DecidableEq KeccakState] [DecidableEq P.V] :
    ∑ ω with P.κF s (L.table D ω) = P.κF s (L.table D ω₀) ∧ keccakChain.start (rowOf L D ω i) = x,
        Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] ≤
      pBlock * ∑ ω with P.κF s (L.table D ω) = P.κF s (L.table D ω₀),
        Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] := by
  rw [freeze_revealed] at hi
  obtain ⟨q, m, nq, c, hB, hf⟩ := P.block (frozenAt s) hg i hi
  exact sum_class_start_le c q i hB D (P.κ (frozenAt s)) hf ω₀ x

/-- **`hist` for the frozen game**: WP-H's history sets at `pBlock = 2^-1088`, from the prefix view. -/
theorem histAt_freeze [SampleableType (Fin L.maskDim → K)] (D : Fin L.dataDim → K) :
    P.Γf.toGame.HistAt ($ᵗ (Fin L.maskDim → K)) pBlock D p := by
  classical
  let _ := P.Γf.toGame.decDS
  let _ := P.Γf.toGame.decDA
  refine ⟨histOfClasses (P.Γf.toGame.setup D p) (fun s ω ↦ P.κF s (L.table D ω)) P.goodF _ pBlock
    (fun ω s d hg ↦ P.goodF_step (L.table D ω) s d hg)
    (fun ω ω' s d h ↦ P.congF (L.table D ω) (L.table D ω') s d h)
    (fun ω ω' s d h i hi hi' ↦ by
      show rowOf L D ω' i = rowOf L D ω i
      simp only [rowOf]
      rw [P.rowsF (L.table D ω) (L.table D ω') s d h i hi hi'])
    (fun ω s d ↦ P.monoF (L.table D ω) s d)
    (fun s hg i hi ω₀ x ↦ ?_), ?_⟩
  · exact P.unpredF D s hg i hi ω₀ x
  · exact histOfClasses_univ _ _ _ _ _ _ _ _ _ _ _ P.good₀ P.revealed₀

end PrefixView

end TGame

end

end V5zCore.PlainZkTable
