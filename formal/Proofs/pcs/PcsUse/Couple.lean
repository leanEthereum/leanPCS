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
  induction c with
  | pure a => exact hfg a h
  | query n k ih =>
    show Rpm.Pr (Rpm.Free.query n fun i ↦ k i >>= f) p ≤ Rpm.Pr (Rpm.Free.query n fun i ↦ k i >>= g) q
    rw [Rpm.Pr_query, Rpm.Pr_query, List.sum_ofFn, List.sum_ofFn]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ih i (h i)) (by positivity)

/-- **Continuations of probability zero on every path's value.** -/
theorem Pr_bind_eq_zero_of_allLeaves {α β : Type} {I : α → Prop} {c : Rpm.Coins α} (h : c.AllLeaves I)
    {f : α → Rpm.Coins β} {p : β → Prop} (hf : ∀ a, I a → Rpm.Pr (f a) p = 0) : Rpm.Pr (c >>= f) p = 0 := by
  induction c with
  | pure a => exact hf a h
  | query n k ih =>
    show Rpm.Pr (Rpm.Free.query n fun i ↦ k i >>= f) p = 0
    have h0 : ∀ i, Rpm.Pr ((k i).bind f) p = 0 := fun i ↦ ih i (h i)
    rw [Rpm.Pr_query]
    simp [h0]

/-- **An event false on every path** has probability zero. -/
theorem Pr_eq_zero_of_allLeaves {α : Type} {c : Rpm.Coins α} {p : α → Prop} (h : c.AllLeaves fun a ↦ ¬ p a) :
    Rpm.Pr c p = 0 := by
  classical
  have e := Pr_bind_eq_zero_of_allLeaves (f := pure) (p := p) h fun a ha ↦ by
    show Rpm.Pr (Rpm.Free.pure a) p = 0
    rw [Rpm.Pr_pure]
    simp [ha]
  rwa [bind_pure] at e

/-! ## VCVio's coins -/

theorem ofProbComp_map {α β : Type} (f : α → β) (oa : ProbComp α) :
    Rpm.Coins.ofProbComp (f <$> oa) = f <$> Rpm.Coins.ofProbComp oa := by
  induction oa with
  | pure a => rfl
  | liftBind n k ih =>
    show Rpm.Coins.ofProbComp (PFunctor.FreeM.liftBind n fun r ↦ f <$> k r) = _
    simp only [Rpm.Coins.ofProbComp, ih]
    rfl

/-- **Every path of VCVio's coins read as the statement's ends in its support.** -/
theorem allLeaves_ofProbComp {α : Type} {P : α → Prop} {oa : ProbComp α} (h : ∀ a ∈ support oa, P a) :
    (Rpm.Coins.ofProbComp oa).AllLeaves P := by
  induction oa with
  | pure a => exact h a (show a ∈ support (pure a : ProbComp α) by simp)
  | liftBind n k ih =>
    intro r
    refine ih r fun a ha ↦ h a ?_
    have e : (PFunctor.FreeM.liftBind n k : ProbComp α) = (liftM (unifSpec.query n) >>= k) := rfl
    rw [e, mem_support_bind_iff]
    exact ⟨r, by simp, ha⟩

/-! ## Recorded coins -/

/-- **Coins and their record**: each coin flipped, recorded as a coin query of the model. -/
def coinLog {α : Type} : Rpm.Coins α → Rpm.Coins (α × Rpm.Log)
  | .pure a => .pure (a, [])
  | .query n k => .query n fun i ↦ (fun z ↦ (z.1, ⟨.coin n, i⟩ :: z.2)) <$> coinLog (k i)

theorem fst_coinLog {α : Type} (c : Rpm.Coins α) : Prod.fst <$> coinLog c = c := by
  induction c with
  | pure a => rfl
  | query n k ih =>
    show Rpm.Free.query n (fun i ↦ Prod.fst <$> ((fun z ↦ (z.1, (⟨.coin n, i⟩ :: z.2 : Rpm.Log))) <$>
      coinLog (k i))) = Rpm.Free.query n k
    refine congrArg (Rpm.Free.query n) (funext fun i ↦ ?_)
    rw [Functor.map_map]
    exact ih i

theorem coinLog_map {α β : Type} (f : α → β) (c : Rpm.Coins α) :
    coinLog (f <$> c) = (fun z ↦ (f z.1, z.2)) <$> coinLog c := by
  induction c with
  | pure a => rfl
  | query n k ih =>
    show Rpm.Free.query n (fun i ↦ (fun z ↦ (z.1, (⟨.coin n, i⟩ :: z.2 : Rpm.Log))) <$> coinLog (f <$> k i)) =
      Rpm.Free.query n fun i ↦ (fun z ↦ (f z.1, z.2)) <$>
        ((fun z ↦ (z.1, (⟨.coin n, i⟩ :: z.2 : Rpm.Log))) <$> coinLog (k i))
    refine congrArg (Rpm.Free.query n) (funext fun i ↦ ?_)
    rw [ih i, Functor.map_map, Functor.map_map]

/-- A record of coins holds no call of `π`, `π⁻¹`. -/
theorem allLeaves_coinLog {α : Type} (c : Rpm.Coins α) :
    (coinLog c).AllLeaves fun z ↦ LeanPcs.commitQueries z.2 = [] := by
  induction c with
  | pure a => rfl
  | query n k ih =>
    intro i
    exact Rpm.Free.allLeaves_map ((ih i).mono fun z hz ↦ hz)

/-- **Coins asked of the model, recorded, run by a handler that flips coins**: their record. -/
theorem run_liftCoins_recorded {σ α : Type} (h : (q : Rpm.Query) → StateT σ Rpm.Coins q.Answer)
    (hcoin : ∀ n s, (h (.coin n)).run s = (fun r ↦ (r, s)) <$> Rpm.coin n) (c : Rpm.Coins α) (L : Rpm.Log)
    (s : σ) :
    ((((Rpm.liftCoins c).interp Rpm.recordQuery).run L).interp h).run s =
      (fun z ↦ ((z.1, L ++ z.2), s)) <$> coinLog c := by
  induction c generalizing L s with
  | pure a =>
    show (pure ((a, L), s) : Rpm.Coins _) = pure ((a, L ++ []), s)
    rw [List.append_nil]
  | query n k ih =>
    have e : ((((Rpm.liftCoins (Rpm.Free.query n k)).interp Rpm.recordQuery).run L).interp h).run s =
        (h (.coin n)).run s >>= fun p ↦
          ((((Rpm.liftCoins (k p.1)).interp Rpm.recordQuery).run (L ++ [⟨.coin n, p.1⟩])).interp h).run p.2 :=
      rfl
    rw [e, hcoin, bind_map_left]
    simp only [ih]
    show Rpm.Free.query n (fun i ↦ pure ((fun z ↦ ((z.1, (L ++ [⟨.coin n, i⟩]) ++ z.2), s)) <$> coinLog (k i)) >>= id)
      = Rpm.Free.query n fun i ↦ (fun z ↦ ((z.1, L ++ z.2), s)) <$>
        ((fun z ↦ (z.1, (⟨.coin n, i⟩ :: z.2 : Rpm.Log))) <$> coinLog (k i))
    refine congrArg (Rpm.Free.query n) (funext fun i ↦ ?_)
    rw [pure_bind, id, Functor.map_map]
    simp only [List.append_assoc, List.singleton_append]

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
  intro c
  induction c with
  | pure a => intro b L w; rfl
  | query q k ih =>
    intro b L w
    simp only [Rpm.Free.interp_query, StateT.run_bind, Rpm.Free.bind_def, Rpm.Free.interp_bind]
    show _ = (fun z ↦ (((z.1, z.2.1), z.2.2.1), z.2.2.2)) <$>
      (((fun z : ((A q × S) × Rpm.Log) × W ↦ (z.1.1.1, (z.1.1.2, z.1.2, z.2))) <$>
        (((((ans q).run b).interp Rpm.recordQuery).run L).interp h).run w) >>= fun p ↦
          ((k p.1).interp (composeAnswer ans h)).run p.2)
    rw [bind_map_left, map_bind]
    exact bind_congr fun z : ((A q × S) × Rpm.Log) × W ↦ ih z.1.1.1 z.1.1.2 z.1.2 z.2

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
  have split₁ : ∀ (q : Q) (k : A q → Rpm.Free Q A α) (s : σ₁),
      ((Rpm.Free.query q k).interp h₁).run s >>= k₁ = (h₁ q).run s >>= fun p ↦ ((k p.1).interp h₁).run p.2 >>= k₁ :=
    fun q k s ↦ by rw [Rpm.Free.interp_query, StateT.run_bind, bind_assoc]
  have split₂ : ∀ (q : Q) (k : A q → Rpm.Free Q A α) (s : σ₂),
      ((Rpm.Free.query q k).interp h₂).run s >>= k₂ = (h₂ q).run s >>= fun p ↦ ((k p.1).interp h₂).run p.2 >>= k₂ :=
    fun q k s ↦ by rw [Rpm.Free.interp_query, StateT.run_bind, bind_assoc]
  have hzero : ∀ (c : Rpm.Free Q A α) (s₁ : σ₁), Bad s₁ → Rpm.Pr ((c.interp h₁).run s₁ >>= k₁) p₁ = 0 := by
    intro c
    induction c with
    | pure a => exact fun s₁ hb ↦ hkbad a s₁ hb
    | query q k ih =>
      intro s₁ hb
      rw [split₁]
      exact Pr_bind_eq_zero_of_allLeaves (hbad q s₁ hb) fun p hp ↦ ih p.1 p.2 hp
  intro c
  induction c with
  | pure a =>
    intro _ s₁ s₂ hs
    rcases hs with hs | hs
    · exact hk a s₁ s₂ hs
    · exact (hkbad a s₁ hs).trans_le (Rpm.Pr_nonneg _ _)
  | query q k ih =>
    intro hc s₁ s₂ hs
    obtain ⟨hq, hk'⟩ := hc
    rcases hs with hs | hs
    · rcases hstep q hq s₁ s₂ hs with ⟨X, d, g, f₁, f₂, e₁, e₂, hd⟩ | hb
      · rw [split₁, split₂, e₁, e₂, bind_map_left, bind_map_left]
        exact Pr_bind_le_of_allLeaves hd fun x hx ↦ ih (g x) (hk' (g x)) (f₁ x) (f₂ x) (Or.inl hx)
      · rw [split₁, Pr_bind_eq_zero_of_allLeaves hb fun p hp ↦ hzero (k p.1) p.2 hp]
        exact Rpm.Pr_nonneg _ _
    · rw [hzero _ s₁ hs]
      exact Rpm.Pr_nonneg _ _

end PcsUse

/-- info: 'PcsUse.Pr_interp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.Pr_interp_le

/-- info: 'PcsUse.run_interp_compose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.run_interp_compose

end
