-- New here: two runs of one computation coupled step by step, in the statement's coins.
module

public import PcsUse.Basic
public import LeanVM.Pcs.Zk.Simulator

/-!
# Two runs coupled step by step

A computation asking queries run twice, each query answered by a handler on its own state (`h₁`, `h₂`), the two
states related (`Rel`): when each query's two answers are one draw's (`Coupled`: the same answer, the states
related again on every path) or the first run's state goes bad for good (`Bad`), an event of the first run, false on
bad states, is at most as likely as one of the second that it implies (`Pr_interp_le`).

* `Rpm.Free.AllLeaves`, `Rpm.Free.AllQueries`: every path ends in a value with a property, asks only queries with a
  property; `Pr_bind_le_of_allLeaves`, `Pr_eq_zero_of_allLeaves`;
* `Rpm.Coins.ofProbComp` keeps maps and VCVio's support (`allLeaves_ofProbComp`);
* `coinLog`: coins asked as the model's coin queries and recorded (`run_liftCoins_recorded`);
* `run_interp_compose`: a computation run by a handler into the model, recorded, then run by a handler of the model,
  is the computation run by one handler on the three states.
-/

@[expose] public section

set_option warningAsError false -- WIP

open OracleComp OracleSpec

namespace Rpm.Free

variable {Q : Type} {A : Q → Type} {α β : Type}

/-- **Every path of a computation ends in a value with `P`**, whatever the answers. -/
def AllLeaves : Free Q A α → (α → Prop) → Prop
  | .pure a, P => P a
  | .query _ k, P => ∀ r, AllLeaves (k r) P

/-- **A computation asks only queries with `Good`**, whatever the answers. -/
def AllQueries (Good : Q → Prop) : Free Q A α → Prop
  | .pure _ => True
  | .query q k => Good q ∧ ∀ r, AllQueries Good (k r)

theorem AllLeaves.mono {P P' : α → Prop} (h : ∀ a, P a → P' a) :
    ∀ {c : Free Q A α}, c.AllLeaves P → c.AllLeaves P'
  | .pure a, hc => h a hc
  | .query _ k, hc => fun r ↦ AllLeaves.mono h (c := k r) (hc r)

theorem allLeaves_pure {P : α → Prop} {a : α} (h : P a) : (pure a : Free Q A α).AllLeaves P := h

theorem allLeaves_bind {P : α → Prop} {P' : β → Prop} :
    ∀ {c : Free Q A α} {f : α → Free Q A β}, c.AllLeaves P → (∀ a, P a → (f a).AllLeaves P') →
      (c >>= f).AllLeaves P'
  | .pure a, _, h, hf => hf a h
  | .query _ k, _, h, hf => fun r ↦ allLeaves_bind (c := k r) (h r) hf

theorem allLeaves_map {P : β → Prop} {f : α → β} {c : Free Q A α} (h : c.AllLeaves fun a ↦ P (f a)) :
    (f <$> c).AllLeaves P := by
  rw [map_eq_bind_pure_comp]
  exact allLeaves_bind h fun _ ha ↦ ha

/-- No query of a computation within `0` costs anything. -/
theorem allQueries_of_cost_zero (cost : Q → Nat) :
    ∀ {c : Free Q A α}, c.QueryCostAtMost cost 0 → c.AllQueries fun q ↦ cost q = 0
  | .pure _, _ => trivial
  | .query _ k, h => ⟨Nat.le_zero.mp h.1, fun r ↦ allQueries_of_cost_zero cost (c := k r) (by
      simpa using h.2 r)⟩

end Rpm.Free

namespace PcsUse

open Rpm.Free (AllLeaves AllQueries)

/-! ## Probabilities along every path -/

/-- **Continuations compared on every path's value.** -/
theorem Pr_bind_le_of_allLeaves {α β γ : Type} {I : α → Prop} {c : Rpm.Coins α} (h : c.AllLeaves I)
    {f : α → Rpm.Coins β} {g : α → Rpm.Coins γ} {p : β → Prop} {q : γ → Prop}
    (hfg : ∀ a, I a → Rpm.Pr (f a) p ≤ Rpm.Pr (g a) q) : Rpm.Pr (c >>= f) p ≤ Rpm.Pr (c >>= g) q := by
  sorry

/-- **An event false on every path** has probability zero. -/
theorem Pr_eq_zero_of_allLeaves {α : Type} {c : Rpm.Coins α} {p : α → Prop} (h : c.AllLeaves fun a ↦ ¬ p a) :
    Rpm.Pr c p = 0 := by
  sorry

/-! ## VCVio's coins -/

theorem ofProbComp_map {α β : Type} (f : α → β) (oa : ProbComp α) :
    Rpm.Coins.ofProbComp (f <$> oa) = f <$> Rpm.Coins.ofProbComp oa := by
  sorry

/-- **Every path of VCVio's coins read as the statement's ends in its support.** -/
theorem allLeaves_ofProbComp {α : Type} {P : α → Prop} {oa : ProbComp α} (h : ∀ a ∈ support oa, P a) :
    (Rpm.Coins.ofProbComp oa).AllLeaves P := by
  sorry

/-! ## Recorded coins -/

/-- **Coins and their record**: each coin flipped, recorded as a coin query of the model. -/
def coinLog {α : Type} : Rpm.Coins α → Rpm.Coins (α × Rpm.Log)
  | .pure a => .pure (a, [])
  | .query n k => .query n fun i ↦ (fun z ↦ (z.1, ⟨.coin n, i⟩ :: z.2)) <$> coinLog (k i)

theorem fst_coinLog {α : Type} (c : Rpm.Coins α) : Prod.fst <$> coinLog c = c := by
  sorry

theorem coinLog_map {α β : Type} (f : α → β) (c : Rpm.Coins α) :
    coinLog (f <$> c) = (fun z ↦ (f z.1, z.2)) <$> coinLog c := by
  sorry

/-- A record of coins holds no call of `π`, `π⁻¹`. -/
theorem allLeaves_coinLog {α : Type} (c : Rpm.Coins α) :
    (coinLog c).AllLeaves fun z ↦ LeanPcs.commitQueries z.2 = [] := by
  sorry

/-- **Coins asked of the model, recorded, run by a handler that flips coins**: their record. -/
theorem run_liftCoins_recorded {σ α : Type} (h : (q : Rpm.Query) → StateT σ Rpm.Coins q.Answer)
    (hcoin : ∀ n s, (h (.coin n)).run s = (fun r ↦ (r, s)) <$> Rpm.coin n) (c : Rpm.Coins α) (L : Rpm.Log)
    (s : σ) :
    ((((Rpm.liftCoins c).interp Rpm.recordQuery).run L).interp h).run s =
      (fun z ↦ ((z.1, L ++ z.2), s)) <$> coinLog c := by
  sorry

/-! ## A handler into the model, recorded, then run -/

/-- **One handler for a computation's queries answered into the model, recorded, then run by a handler of the
model**, on the three states. -/
def composeAnswer {Q : Type} {A : Q → Type} {S W : Type} (ans : (q : Q) → StateT S Rpm.Comp (A q))
    (h : (q : Rpm.Query) → StateT W Rpm.Coins q.Answer) : (q : Q) → StateT (S × Rpm.Log × W) Rpm.Coins (A q) :=
  fun q t ↦ (fun z ↦ (z.1.1.1, (z.1.1.2, z.1.2, z.2))) <$>
    (((((ans q).run t.1).interp Rpm.recordQuery).run t.2.1).interp h).run t.2.2

/-- **A computation answered into the model, recorded, then run, is run by `composeAnswer`.** -/
theorem run_interp_compose {Q : Type} {A : Q → Type} {S W α : Type} (ans : (q : Q) → StateT S Rpm.Comp (A q))
    (h : (q : Rpm.Query) → StateT W Rpm.Coins q.Answer) :
    ∀ (c : Rpm.Free Q A α) (b : S) (L : Rpm.Log) (w : W),
      (((((c.interp ans).run b).interp Rpm.recordQuery).run L).interp h).run w =
        (fun z ↦ (((z.1, z.2.1), z.2.2.1), z.2.2.2)) <$> (c.interp (composeAnswer ans h)).run (b, L, w) := by
  sorry

/-! ## Two runs coupled -/

/-- **Two answers coupled**, at related states: one draw `d` gives both the same answer and related states on
every path; or the first answer leaves a bad state on every path. -/
def Coupled {σ₁ σ₂ β : Type} (Rel : σ₁ → σ₂ → Prop) (Bad : σ₁ → Prop) (x₁ : Rpm.Coins (β × σ₁))
    (x₂ : Rpm.Coins (β × σ₂)) : Prop :=
  (∃ (X : Type) (d : Rpm.Coins X) (g : X → β) (f₁ : X → σ₁) (f₂ : X → σ₂),
    x₁ = (fun x ↦ (g x, f₁ x)) <$> d ∧ x₂ = (fun x ↦ (g x, f₂ x)) <$> d ∧ d.AllLeaves fun x ↦ Rel (f₁ x) (f₂ x)) ∨
    x₁.AllLeaves fun r ↦ Bad r.2

/-- **Two runs coupled step by step**: if every allowed query's answers at related states are coupled, and a bad
state of the first run stays bad, then a computation of allowed queries run from related states (or a bad first
one), followed by continuations whose events compare at related states and whose first event is false at bad
states, gives the first event at most the second's probability. -/
theorem Pr_interp_le {Q : Type} {A : Q → Type} {σ₁ σ₂ α β₁ β₂ : Type}
    (h₁ : (q : Q) → StateT σ₁ Rpm.Coins (A q)) (h₂ : (q : Q) → StateT σ₂ Rpm.Coins (A q))
    (Good : Q → Prop) (Rel : σ₁ → σ₂ → Prop) (Bad : σ₁ → Prop)
    (hstep : ∀ q, Good q → ∀ s₁ s₂, Rel s₁ s₂ → Coupled Rel Bad ((h₁ q).run s₁) ((h₂ q).run s₂))
    (hbad : ∀ q s₁, Bad s₁ → ((h₁ q).run s₁).AllLeaves fun r ↦ Bad r.2)
    (k₁ : α × σ₁ → Rpm.Coins β₁) (k₂ : α × σ₂ → Rpm.Coins β₂) (p₁ : β₁ → Prop) (p₂ : β₂ → Prop)
    (hk : ∀ a s₁ s₂, Rel s₁ s₂ → Rpm.Pr (k₁ (a, s₁)) p₁ ≤ Rpm.Pr (k₂ (a, s₂)) p₂)
    (hkbad : ∀ a s₁, Bad s₁ → Rpm.Pr (k₁ (a, s₁)) p₁ = 0) :
    ∀ (c : Rpm.Free Q A α), c.AllQueries Good → ∀ s₁ s₂, Rel s₁ s₂ ∨ Bad s₁ →
      Rpm.Pr ((c.interp h₁).run s₁ >>= k₁) p₁ ≤ Rpm.Pr ((c.interp h₂).run s₂ >>= k₂) p₂ := by
  sorry

end PcsUse

end
