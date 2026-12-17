-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I; `docs/ZK_PLAIN_WHIR.md` §3, "(V5)", §4). Games of WP-H's form
-- (`formal/MerkleHide`), run in leanerVM `mumbai`'s random-permutation model (6175f1a0, MIT OR Apache-2.0).
import PlainZkTable.LeafErr

/-!
# Games read off the table, prefix views, and the frozen data oracle

**A table game** (`TGame`) is a `Game` whose data oracle is a function of the table `L.table D r` (the honest
prover reads the table, not the mask): `step p t ds d`, the data oracle's step at claim point `p` on the table `t`.

**A prefix view** (`TGame.PrefixView`) of a table game at a point `p` describes what the data oracle's history says
of the table: a class `κ ds t` at each state (the view at the coins read so far), with

* `cong`, **the prefix congruence**: a step's answer and the class before it are functions of the class after it
  (each move of the prover a function of the view at the coins read so far);
* `rows`: a step that reveals a leaf (opens it) has the leaf's row in its answer;
* `good`, `bad`: an invariant of the states (the coins read so far admit good completions), kept by every step but
  the bad ones (reading bad coins); at a good state the classes are unions of the view's classes at a completion of
  the coins with (V5) at any unrevealed leaf (`block`).

**The frozen oracle** (`TGame.freeze`): the same oracle until its first bad step; from there it answers as on the
zero table (independently of the mask) and reveals nothing more, its classes those of the state where it froze.
**The flagged oracle** (`TGame.flag`): the oracle itself, the first bad step recorded. The real game with the flagged
oracle is the real game (`realRun_flag`), and identical to the frozen one until the flag (`Couple*.lean`).
-/

namespace V5zCore.PlainZkTable

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

noncomputable section

variable {L : Layout}

/-- **A game whose data oracle reads the table**: at the claim point `p`, the step `step p t` on the table `t`,
the leaves a state has revealed, the start state, and the game after level 0's leaf digests. -/
structure TGame (L : Layout) where
  DS : Type
  DQ : Type
  DA : Type
  decDS : DecidableEq DS
  decDA : DecidableEq DA
  step : (Fin L.dv → E) → Table L.n → DS → DQ → DA × DS
  revealed : (Fin L.dv → E) → DS → Finset (Fin (nLeaves L))
  d₀ : DS
  G : (Fin L.dv → E) → Layout.OpeningDistinguisher → (Fin (nLeaves L) → Digest) →
    OracleComp (GSpec KeccakState DQ DA) Bool

namespace TGame

variable (Γ : TGame L)

/-- The table game as a `Game`: the data oracle at data `D` reads the table `L.table D r`. -/
def toGame : Game L where
  DS := Γ.DS
  DQ := Γ.DQ
  DA := Γ.DA
  decDS := Γ.decDS
  decDA := Γ.decDA
  data D p := ⟨fun r ↦ Γ.step p (L.table D r), Γ.revealed p⟩
  d₀ := Γ.d₀
  G := Γ.G

@[simp] theorem toGame_step (D : Fin L.dataDim → K) (p : Fin L.dv → E) (r : Fin L.maskDim → K) :
    (Γ.toGame.data D p).step r = Γ.step p (L.table D r) := rfl

@[simp] theorem toGame_revealed (D : Fin L.dataDim → K) (p : Fin L.dv → E) :
    (Γ.toGame.data D p).revealed = Γ.revealed p := rfl

/-! ## The frozen and the flagged oracles -/

variable (bad : (Fin L.dv → E) → Γ.DS → Γ.DQ → Prop)

open Classical in
/-- **The frozen oracle**: `Γ`'s until the first bad step; then it answers as on the zero table and reveals what
it had revealed when it froze (the second component: the state where it froze). -/
abbrev freeze : TGame L where
  DS := Γ.DS × Option Γ.DS
  DQ := Γ.DQ
  DA := Γ.DA
  decDS := by letI := Γ.decDS; infer_instance
  decDA := Γ.decDA
  step p t s d := match s.2 with
    | none => if bad p s.1 d then ((Γ.step p 0 s.1 d).1, ((Γ.step p 0 s.1 d).2, some s.1))
        else ((Γ.step p t s.1 d).1, ((Γ.step p t s.1 d).2, none))
    | some df => ((Γ.step p 0 s.1 d).1, ((Γ.step p 0 s.1 d).2, some df))
  revealed p s := match s.2 with
    | none => Γ.revealed p s.1
    | some df => Γ.revealed p df
  d₀ := (Γ.d₀, none)
  G := Γ.G

open Classical in
/-- **The flagged oracle**: `Γ`'s, the state where the first bad step was taken recorded. -/
abbrev flag : TGame L where
  DS := Γ.DS × Option Γ.DS
  DQ := Γ.DQ
  DA := Γ.DA
  decDS := by letI := Γ.decDS; infer_instance
  decDA := Γ.decDA
  step p t s d := match s.2 with
    | none => ((Γ.step p t s.1 d).1, ((Γ.step p t s.1 d).2, if bad p s.1 d then some s.1 else none))
    | some df => ((Γ.step p t s.1 d).1, ((Γ.step p t s.1 d).2, some df))
  revealed p s := Γ.revealed p s.1
  d₀ := (Γ.d₀, none)
  G := Γ.G

/-! ## Prefix views -/

/-- **A prefix view** of the table game at the claim point `p`: classes of tables at each state, the prefix
congruence, the revealed rows in the answers, and an invariant of good states at which the classes are unions of
the view's classes at a completion of the coins with (V5) at every unrevealed leaf. -/
structure PrefixView (p : Fin L.dv → E) where
  /-- The classes' values (the view at the coins read so far). -/
  V : Type
  κ : Γ.DS → Table L.n → V
  good : Γ.DS → Prop
  bad : Γ.DS → Γ.DQ → Prop
  good₀ : good Γ.d₀
  good_step : ∀ t ds d, good ds → ¬ bad ds d → good (Γ.step p t ds d).2
  /-- **The prefix congruence**: the class after a step gives the class before it and the step's answer. -/
  cong : ∀ t t' ds d, κ (Γ.step p t ds d).2 t' = κ (Γ.step p t ds d).2 t →
    κ ds t' = κ ds t ∧ Γ.step p t' ds d = Γ.step p t ds d
  /-- A step's answer shows the rows it reveals. -/
  rows : ∀ t t' ds d, Γ.step p t' ds d = Γ.step p t ds d →
    ∀ i ∈ Γ.revealed p (Γ.step p t ds d).2, i ∉ Γ.revealed p ds → leaf t' i.val = leaf t i.val
  mono : ∀ t ds d, Γ.revealed p ds ⊆ Γ.revealed p (Γ.step p t ds d).2
  revealed₀ : Γ.revealed p Γ.d₀ = ∅
  /-- **(V5) at the good states**: for every unrevealed leaf, a completion of the coins and a claim point (`p`, or
  for an adaptive point, the one the state will choose) at which (V5) holds for the leaf and the class is a union of
  the view's classes. -/
  block : ∀ ds, good ds → ∀ i ∉ Γ.revealed p ds, ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq),
    L.BlockFree c q i.val ∧ ∀ t t', view c (L.point q) t = view c (L.point q) t' → κ ds t = κ ds t'

namespace PrefixView

variable {Γ} {p : Fin L.dv → E} (P : Γ.PrefixView p)

/-- **Lemma 2's shift at every good state**: data `D`, `D'` and, at each good state, a mask shift `ρ` carrying the
classes of `D`'s tables onto those of `D'`'s. -/
def Shifts (D D' : Fin L.dataDim → K) : Prop :=
  ∀ ds, P.good ds → ∃ ρ : Fin L.maskDim → K, ∀ r, P.κ ds (L.table D' (r + ρ)) = P.κ ds (L.table D r)

/-- **The shift from Lemma 3's construction**: at a good state, a completion of the coins with `Cancels` whose
view's classes refine the state's; data with equal claims. -/
theorem shift_of_cancels {D D' : Fin L.dataDim → K} {q : Fin L.dv → E}
    (hD : L.dataValue D q = L.dataValue D' q) {m nq : ℕ} (c : OpenCoins L.n m nq) (hc : L.Cancels c q) (ds : Γ.DS)
    (hf : ∀ t t', view c (L.point q) t = view c (L.point q) t' → P.κ ds t = P.κ ds t') :
    ∃ ρ : Fin L.maskDim → K, ∀ r, P.κ ds (L.table D' (r + ρ)) = P.κ ds (L.table D r) := by
  obtain ⟨ρ, hρ⟩ := hc (D' - D) (by rw [Layout.dataValue_sub, hD, sub_self])
  refine ⟨ρ, fun r ↦ hf _ _ ?_⟩
  have e : L.table D' (r + ρ) = L.table D r + (L.dataOf (D' - D) + L.maskOf ρ) := by
    simp only [Layout.table, map_add, map_sub]
    abel
  rw [e, PlainView.view_add, hρ, add_zero]

/-- **The shifts from Lemma 3's construction** at a fixed claim point: at each good state, a completion of the
coins with `Cancels` whose view's classes refine the state's; data with equal claims. -/
theorem shifts_of_cancels {D D' : Fin L.dataDim → K} (hD : L.dataValue D p = L.dataValue D' p)
    (h : ∀ ds, P.good ds → ∃ (m nq : ℕ) (c : OpenCoins L.n m nq), L.Cancels c p ∧
      ∀ t t', view c (L.point p) t = view c (L.point p) t' → P.κ ds t = P.κ ds t') :
    P.Shifts D D' := by
  intro ds hds
  obtain ⟨m, nq, c, hc, hf⟩ := h ds hds
  exact P.shift_of_cancels hD c hc ds hf

/-- **The shift when the class is onto** (the out-of-domain answers before the claim point, `ZK_PLAIN_WHIR.md` §4:
`R ↦ R(z)` is onto on the masks): if the class is a function of an additive map `ℓ` that the masks cover, any two
data have a shift. -/
theorem shift_of_onto {W : Type} [AddCommGroup W] (ℓ : Table L.n →+ W) (hℓ : ∀ w, ∃ ρ, ℓ (L.maskOf ρ) = w)
    (D D' : Fin L.dataDim → K) (ds : Γ.DS)
    (hf : ∀ t t', ℓ t = ℓ t' → P.κ ds t = P.κ ds t') :
    ∃ ρ : Fin L.maskDim → K, ∀ r, P.κ ds (L.table D' (r + ρ)) = P.κ ds (L.table D r) := by
  obtain ⟨ρ, hρ⟩ := hℓ (- ℓ (L.dataOf (D' - D)))
  refine ⟨ρ, fun r ↦ hf _ _ ?_⟩
  have e : L.table D' (r + ρ) = L.table D r + (L.dataOf (D' - D) + L.maskOf ρ) := by
    simp only [Layout.table, map_add, map_sub]
    abel
  rw [e, map_add, map_add, hρ, add_neg_cancel, add_zero]

/-- **The shifts with an adaptive claim point** (`ZK_PLAIN_WHIR.md` §4): at each good state either the classes are
a function of an additive map the masks cover (before the point: the out-of-domain answers), or a point `q` chosen by
then, where the data agree, with a completion with `Cancels` at `q` refining the classes. -/
theorem shifts_adaptive {D D' : Fin L.dataDim → K}
    (h : ∀ ds, P.good ds →
      (∃ (W : Type) (_ : AddCommGroup W) (ℓ : Table L.n →+ W), (∀ w, ∃ ρ, ℓ (L.maskOf ρ) = w) ∧
        ∀ t t', ℓ t = ℓ t' → P.κ ds t = P.κ ds t') ∨
      ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq), L.dataValue D q = L.dataValue D' q ∧
        L.Cancels c q ∧ ∀ t t', view c (L.point q) t = view c (L.point q) t' → P.κ ds t = P.κ ds t') :
    P.Shifts D D' := by
  intro ds hds
  rcases h ds hds with ⟨W, _, ℓ, hℓ, hf⟩ | ⟨q, m, nq, c, hD, hc, hf⟩
  · exact P.shift_of_onto ℓ hℓ D D' ds hf
  · exact P.shift_of_cancels hD c hc ds hf

end PrefixView

end TGame

end

end V5zCore.PlainZkTable
