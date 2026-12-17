-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: the ideal run's coins).
import PlainZkTable.CoinsAltCore
import Zk5FS.OpeningAltStream

/-!
# The ideal run of `coinsC`

* **`countC_coinsC`**: at most `n + 7 + q0 n` coin queries on every path (the out-of-domain point's `n`, `λ`, the six
  lane challenges, at most `q0 n` query squeezes).
* **The coins on a stream**: run on a stream of states (`interpSt`), `coinsC`'s coins are `coinsOfStream` of the
  stream unless every proof-of-work trial fails, which has probability at most `(1 − 2^-17)^nonceFuel` (the trials
  are ideal: uniform states).
* **`ideal_coinsC`**: the ideal run's coins fall in any set with at most its share plus `(1 − 2^-17)^nonceFuel`
  (`streamC`, `prEvent_coinsOfStream`); **`fail_le`**: `(1 − 2^-17)^(2^25) ≤ 2^-256`.
-/

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open FProg CProg
open scoped ENNReal

set_option autoImplicit false

noncomputable section

variable {A α β : Type}

/-! ## At most `n + 7 + q0 n` coins -/

theorem CountC.bind' {P : CProg A α} {a b c : ℕ} (hP : CountC P a) {f : α → CProg A β} (hf : ∀ x, CountC (f x) b)
    (h : a + b ≤ c) : CountC (P.bind f) c :=
  (CountC.bind hP hf).mono h

theorem countC_ofF : ∀ (P : FProg A α) (n : ℕ), CountC (ofF P) n
  | .ret _, _ => trivial
  | .step _ k, n => fun b ↦ countC_ofF (k b) n
  | .q _ k, n => fun y ↦ countC_ofF (k y) n
  | .r k, n => fun e ↦ countC_ofF (k e) n

theorem countC_absorbC (sp : Sponge) (x : E) (tag n : ℕ) (k : Sponge → CProg A α) (hk : ∀ sp', CountC (k sp') n) :
    CountC (absorbC sp x tag k) n := by
  unfold absorbC
  split_ifs
  · exact fun st ↦ hk _
  · exact hk _

theorem countC_readsC : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)) (n : ℕ), CountC (readsC (A := A) k sp S) n
  | 0, _, _, _ => trivial
  | k + 1, _, _, n => countC_absorbC _ _ _ _ _ fun sp' ↦ countC_readsC k sp' _ n

theorem countC_sampleC (c : Bool) (sp : Sponge) (S : Option (Script Unit)) : CountC (sampleC (A := A) c sp S) 1 := by
  unfold sampleC qAt
  cases c
  · exact fun _ ↦ trivial
  · exact ⟨by omega, fun _ ↦ trivial⟩

theorem countC_laneRoundsC : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)),
    CountC (laneRoundsC (A := A) k sp S) k
  | 0, _, _ => trivial
  | k + 1, sp, S => by
    unfold laneRoundsC
    refine CountC.bind' (a := 1) (b := k) (countC_sampleC true sp S) (fun r ↦ ?_) (by omega)
    refine CountC.bind' (a := 0) (b := k) (countC_readsC 2 _ _ 0) (fun r' ↦ ?_) (by omega)
    exact CountC.bind' (a := k) (b := 0) (countC_laneRoundsC k _ _) (fun _ ↦ trivial) (by omega)

theorem countC_samplesC : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)) (n : ℕ),
    CountC (samplesC (A := A) k sp S) n
  | 0, _, _, _ => trivial
  | k + 1, sp, S, n => by
    unfold samplesC sampleC qAt
    exact fun st ↦ countC_samplesC k _ _ n

theorem countC_queriesC (depth : ℕ) : ∀ (fuel rem : ℕ) (sp : Sponge), CountC (queriesC (A := A) depth fuel rem sp) fuel
  | 0, _, _ => trivial
  | fuel + 1, rem, sp => by
    unfold queriesC
    split_ifs
    · trivial
    · exact ⟨by omega, fun st ↦ CountC.bind' (a := fuel) (b := 0) (countC_queriesC depth fuel _ _)
        (fun _ ↦ trivial) (by omega)⟩

theorem countC_oodC (n : ℕ) (r : Digest) : ∀ l : List ℕ, CountC (oodC (A := A) n r l) l.length
  | [] => trivial
  | j :: l => ⟨by simp, fun y ↦ CountC.bind' (a := l.length) (b := 0) (countC_oodC n r l) (fun _ ↦ trivial)
      (by simp)⟩

theorem countC_searchC (bits : ℕ) (sp : Sponge) (Kn : CProg A α) (Ks : E → KeccakState → CProg A α) (b : ℕ)
    (hn : CountC Kn b) (hs : ∀ nn y, CountC (Ks nn y) b) : ∀ c n, CountC (searchC bits sp Kn Ks n c) b
  | 0, _ => hn
  | c + 1, n => fun y ↦ by
    dsimp only
    split_ifs
    · exact hs _ _
    · exact countC_searchC bits sp Kn Ks b hn hs c (n + 1)

theorem countC_tailC (n : ℕ) (sp : Sponge) (S : Option (Script Unit)) (zo : List E) (lam : E) (α : List E) :
    CountC (tailC (A := A) n sp S zo lam α) (q0 n) := by
  unfold tailC
  refine CountC.bind' (a := 0) (countC_samplesC _ _ _ 0) (b := q0 n) (fun r4 ↦ ?_) (by omega)
  refine CountC.bind' (a := 0) (countC_readsC 3 _ _ 0) (b := q0 n) (fun r5 ↦ ?_) (by omega)
  split_ifs
  · refine countC_searchC _ _ _ _ _ ?_ ?_ _ _
    · trivial
    · intro _ _
      exact CountC.bind' (a := q0 n) (b := 0) (countC_queriesC _ _ _ _) (fun _ ↦ by trivial) (by omega)
  · exact fun _ ↦ trivial

theorem countC_coinPrefixC (n : ℕ) (t : Array K) (point : List E) (dg : Array Digest) :
    CountC (coinPrefixC (A := A) n t point dg) (n + 7 + q0 n) := by
  unfold coinPrefixC
  intro r0 yT
  refine CountC.bind' (a := (List.range n).length) (countC_oodC n _ (List.range n)) (b := 7 + q0 n) (fun zo ↦ ?_) (by simp; omega)
  refine CountC.bind' (a := 0) (countC_ofF _ 0) (b := 7 + q0 n) (fun sp ↦ ?_) (by omega)
  refine countC_absorbC _ _ _ _ _ fun sp ↦ countC_absorbC _ _ _ _ _ fun sp ↦ ?_
  refine CountC.bind' (a := 1) (countC_sampleC true _ _) (b := 6 + q0 n) (fun r1 ↦ ?_) (by omega)
  refine CountC.bind' (a := 0) (countC_readsC 2 _ _ 0) (b := 6 + q0 n) (fun r2 ↦ ?_) (by omega)
  refine CountC.bind' (a := 6) (countC_laneRoundsC 6 _ _) (b := q0 n) (fun r3 ↦ ?_) (by omega)
  intro leaves₁ r₁ y₁
  exact countC_absorbC _ _ _ _ _ fun sp ↦ countC_absorbC _ _ _ _ _ fun sp ↦ countC_tailC _ _ _ _ _ _

/-- **At most `n + 7 + q0 n` coin queries on every path.** -/
theorem countC_coinsC (L : Layout) (nq : ℕ) (p : Fin L.dv → E) (t : Table L.n) :
    CountC (coinsC (A := A) L nq p t) (L.n + 7 + q0 L.n) := by
  unfold coinsC CProg.map
  exact fun dg ↦ CountC.bind' (a := L.n + 7 + q0 L.n) (b := 0) (countC_coinPrefixC _ _ _ _) (fun _ ↦ trivial)
    (by omega)

/-! ## Programs on a stream -/

/-- **Exactly `n` coin queries on every path.** -/
def ExactC : CProg A α → ℕ → Prop
  | .ret _, n => n = 0
  | .step _ k, n => ∀ b, ExactC (k b) n
  | .qc _ k, n => ∃ n', n = n' + 1 ∧ ∀ y, ExactC (k y) n'
  | .qn _ k, n => ∀ y, ExactC (k y) n

theorem ExactC.bind {P : CProg A α} {a b : ℕ} (hP : ExactC P a) {f : α → CProg A β} (hf : ∀ x, ExactC (f x) b) :
    ExactC (P.bind f) (a + b) := by
  induction P generalizing a with
  | ret x => simp only [ExactC] at hP; subst hP; simpa [CProg.bind] using hf x
  | step m k ih => exact fun c ↦ ih c (hP c)
  | qc x k ih =>
    obtain ⟨n', rfl, hk⟩ := hP
    exact ⟨n' + b, by omega, fun y ↦ ih y (hk y)⟩
  | qn x k ih => exact fun y ↦ ih y (hP y)

theorem tail_drop' (ys : List KeccakState) (n : ℕ) : ys.tail.drop n = ys.drop (n + 1) := by
  cases ys <;> simp

/-- **A bind on a stream**: the first part reads exactly `n` elements, the rest the stream after them. -/
theorem interpSt_bind_exact : ∀ (P : CProg A α) (n : ℕ), ExactC P n → ∀ (f : α → CProg A β) (ys : List KeccakState),
    interpSt (P.bind f) ys = interpSt P ys >>= fun a ↦ interpSt (f a) (ys.drop n) := by
  intro P
  induction P with
  | ret a =>
    intro n hn f ys
    simp only [ExactC] at hn
    subst hn
    simp [CProg.bind, interpSt]
  | step m k ih =>
    intro n hn f ys
    simp only [CProg.bind, interpSt, ih _ n (hn _), LawfulMonad.bind_assoc]
  | qc x k ih =>
    intro n hn f ys
    obtain ⟨n', rfl, hk⟩ := hn
    simp only [CProg.bind, interpSt, ih _ n' (hk _), LawfulMonad.bind_assoc, tail_drop']
  | qn x k ih =>
    intro n hn f ys
    simp only [CProg.bind, interpSt, ih _ n (hn _), LawfulMonad.bind_assoc]

/-- **A map on a stream.** -/
theorem interpSt_map (f : α → β) : ∀ (P : CProg A α) (ys : List KeccakState),
    interpSt (P.bind fun a ↦ CProg.ret (f a)) ys = f <$> interpSt P ys := by
  intro P
  induction P with
  | ret a => intro ys; simp [CProg.bind, interpSt]
  | step m k ih => intro ys; simp only [CProg.bind, interpSt, ih, map_bind]
  | qc x k ih => intro ys; simp only [CProg.bind, interpSt, ih, map_bind]
  | qn x k ih => intro ys; simp only [CProg.bind, interpSt, ih, map_bind]

/-- Every output on the stream `ys`, from every state, satisfies `Q`. -/
def Sup (P : CProg A α) (ys : List KeccakState) (Q : α → Prop) : Prop :=
  ∀ s, ∀ r ∈ support ((interpSt P ys).run s), Q r.1

/-- The output fails `G` on the stream `ys`, from every state, with probability at most `c`. -/
def Bnd (P : CProg A α) (ys : List KeccakState) (G : α → Prop) (c : ℝ≥0∞) : Prop :=
  ∀ s, Pr{let r ← (interpSt P ys).run s}[¬ G r.1] ≤ c

section Combinators

variable {ys : List KeccakState}

theorem sup_ret {a : α} {Q : α → Prop} (h : Q a) : Sup (CProg.ret (A := A) a) ys Q := by
  intro s r hr
  simp only [interpSt, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
  subst hr; exact h

theorem sup_step {γ : Type} {m : StateT (Edges × A) ProbComp γ} {k : γ → CProg A α} {Q : α → Prop}
    (h : ∀ b, Sup (k b) ys Q) : Sup (CProg.step m k) ys Q := by
  intro s r hr
  simp only [interpSt, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨p, -, hr⟩ := hr
  exact h p.1 _ r hr

theorem sup_qn {x : KeccakState} {k : KeccakState → CProg A α} {Q : α → Prop} (h : ∀ y, Sup (k y) ys Q) :
    Sup (CProg.qn x k) ys Q := by
  intro s r hr
  simp only [interpSt, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨p, -, hr⟩ := hr
  exact h p.1 _ r hr

theorem sup_qc {x : KeccakState} {k : KeccakState → CProg A α} {Q : α → Prop}
    (h : Sup (k (ys.headD default)) ys.tail Q) : Sup (CProg.qc x k) ys Q := by
  intro s r hr
  simp only [interpSt, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨p, hp, hr⟩ := hr
  have hp' : p = (ys.headD default, ((x, ys.headD default) :: s.1, s.2)) := by
    simpa [CProg.recordAt, StateT.run] using hp
  subst hp'
  exact h _ r hr

theorem sup_bind {P : CProg A α} {n : ℕ} (hP : ExactC P n) {Q : α → Prop} (h : Sup P ys Q)
    {f : α → CProg A β} {R : β → Prop} (hf : ∀ a, Q a → Sup (f a) (ys.drop n) R) : Sup (P.bind f) ys R := by
  intro s r hr
  rw [interpSt_bind_exact P n hP, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨p, hp, hr⟩ := hr
  exact hf p.1 (h s p hp) _ r hr

theorem sup_map {P : CProg A α} {f : α → β} {Q : β → Prop} (h : Sup P ys fun a ↦ Q (f a)) :
    Sup (P.bind fun a ↦ CProg.ret (f a)) ys Q := by
  intro s r hr
  rw [interpSt_map, StateT.run_map, support_map] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  exact h s p hp

theorem sup_mono {P : CProg A α} {Q Q' : α → Prop} (h : Sup P ys Q) (hq : ∀ a, Q a → Q' a) : Sup P ys Q' :=
  fun s r hr ↦ hq _ (h s r hr)

theorem bnd_of_sup {P : CProg A α} {G : α → Prop} (h : Sup P ys G) : Bnd P ys G 0 := fun s ↦
  le_of_eq ((prEvent_eq_zero_iff _ _).2 fun r hr hn ↦ hn (h s r hr))

theorem bnd_mono {P : CProg A α} {G : α → Prop} {c c' : ℝ≥0∞} (h : Bnd P ys G c) (hc : c ≤ c') : Bnd P ys G c' :=
  fun s ↦ (h s).trans hc

theorem bnd_one {P : CProg A α} {G : α → Prop} : Bnd P ys G 1 := fun _ ↦ prEvent_le_one _

theorem bnd_step {γ : Type} {m : StateT (Edges × A) ProbComp γ} {k : γ → CProg A α} {G : α → Prop} {c : ℝ≥0∞}
    (h : ∀ b, Bnd (k b) ys G c) : Bnd (CProg.step m k) ys G c := by
  intro s
  simp only [interpSt, StateT.run_bind]
  rw [prEvent_bind_eq_tsum]
  exact wavg_le _ _ _ fun p _ ↦ h p.1 p.2

theorem bnd_qn {x : KeccakState} {k : KeccakState → CProg A α} {G : α → Prop} {c : ℝ≥0∞}
    (h : ∀ y, Bnd (k y) ys G c) : Bnd (CProg.qn x k) ys G c := by
  intro s
  simp only [interpSt, StateT.run_bind]
  rw [prEvent_bind_eq_tsum]
  exact wavg_le _ _ _ fun p _ ↦ h p.1 p.2

theorem bnd_bind {P : CProg A α} {n : ℕ} (hP : ExactC P n) {Q : α → Prop} (h : Sup P ys Q)
    {f : α → CProg A β} {G : β → Prop} {c : ℝ≥0∞} (hf : ∀ a, Q a → Bnd (f a) (ys.drop n) G c) :
    Bnd (P.bind f) ys G c := by
  intro s
  rw [interpSt_bind_exact P n hP, StateT.run_bind, prEvent_bind_eq_tsum]
  exact wavg_le _ _ _ fun p hp ↦ hf p.1 (h s p hp) p.2

theorem bnd_map {P : CProg A α} {f : α → β} {G : β → Prop} {c : ℝ≥0∞} (h : Bnd P ys (fun a ↦ G (f a)) c) :
    Bnd (P.bind fun a ↦ CProg.ret (f a)) ys G c := by
  intro s
  rw [interpSt_map, StateT.run_map, prEvent_map]
  exact h s

theorem bnd_absorbC {sp : Sponge} {x : E} {tag : ℕ} {k : Sponge → CProg A α} {G : α → Prop} {c : ℝ≥0∞}
    (h : ∀ sp', Bnd (k sp') ys G c) : Bnd (absorbC sp x tag k) ys G c := by
  unfold absorbC
  split_ifs
  · exact bnd_qn fun _ ↦ h _
  · exact h _

/-- **The proof-of-work search on a stream**: its trials are uniform states, so it fails (all `c` trials) with
probability at most `(1 − 2^-bits)^c`; on success the continuation's bound. -/
theorem bnd_searchC {bits : ℕ} (hb : bits ≠ 0) (hb' : bits ≤ 64) (sp : Sponge) (Kn : CProg A α)
    (Ks : E → KeccakState → CProg A α) {G : α → Prop} (hs : ∀ nn y, Bnd (Ks nn y) ys G 0) :
    ∀ c n, Bnd (searchC bits sp Kn Ks n c) ys G ((1 - qOk bits) ^ c)
  | 0, _ => by
    simp only [searchC, pow_zero]
    exact bnd_one
  | c + 1, n => by
    classical
    intro s
    simp only [searchC, interpSt, StateT.run_bind, idealPerm_run, bind_map_left]
    rw [prEvent_bind_eq_tsum]
    calc _ ≤ ∑' y, Pr{let z ← uState}[z = y] *
            ((if ¬ powOk bits (LeanVM.Prover.nonceOf n) (challengeOf y) = true then 1 else 0) *
              (1 - qOk bits) ^ c) := by
          refine ENNReal.tsum_le_tsum fun y ↦ ?_
          gcongr
          by_cases h1 : powOk bits (LeanVM.Prover.nonceOf n) (challengeOf y) = true
          · simp only [h1, ite_true, not_true_eq_false, ite_false, zero_mul]
            exact hs _ y _
          · simp only [h1, ite_false, not_false_eq_true, ite_true, one_mul, Bool.false_eq_true]
            exact bnd_searchC hb hb' sp Kn Ks hs c (n + 1) _
      _ = (1 - qOk bits) ^ (c + 1) := by
          simp only [← mul_assoc]
          rw [ENNReal.tsum_mul_right, tsum_ind, prEvent_not_ok hb hb', pow_succ, mul_comm]

end Combinators

/-! ## The pieces on a stream -/

section Pieces

variable {ys : List KeccakState}

theorem headD_eq (l : List KeccakState) : l.headD default = l.getD 0 default := by cases l <;> rfl

theorem getD_drop' (l : List KeccakState) (m i : ℕ) : (l.drop m).getD i default = l.getD (m + i) default := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_tail' (l : List KeccakState) (i : ℕ) : l.tail.getD i default = l.getD (i + 1) default := by
  cases l <;> simp

theorem sup_true {P : CProg A α} : Sup P ys fun _ ↦ True := fun _ _ _ ↦ trivial

theorem bnd_imp {P : CProg A α} {G G' : α → Prop} {c : ℝ≥0∞} (h : Bnd P ys G c) (hg : ∀ a, G a → G' a) :
    Bnd P ys G' c := fun s ↦ (prEvent_mono _ _ _ fun _ h' h'' ↦ h' (hg _ h'')).trans (h s)

theorem bnd_bind0 {P : CProg A α} (hP : ExactC P 0) {Q : α → Prop} (h : Sup P ys Q)
    {f : α → CProg A β} {G : β → Prop} {c : ℝ≥0∞} (hf : ∀ a, Q a → Bnd (f a) ys G c) : Bnd (P.bind f) ys G c :=
  bnd_bind hP h fun a ha ↦ by rw [List.drop_zero]; exact hf a ha

theorem sup_bind0 {P : CProg A α} (hP : ExactC P 0) {Q : α → Prop} (h : Sup P ys Q)
    {f : α → CProg A β} {R : β → Prop} (hf : ∀ a, Q a → Sup (f a) ys R) : Sup (P.bind f) ys R :=
  sup_bind hP h fun a ha ↦ by rw [List.drop_zero]; exact hf a ha

theorem exactC_ofF : ∀ P : FProg A α, ExactC (ofF P) 0
  | .ret _ => rfl
  | .step _ k => fun b ↦ exactC_ofF (k b)
  | .q _ k => fun y ↦ exactC_ofF (k y)
  | .r k => fun e ↦ exactC_ofF (k e)

theorem exactC_absorbC (sp : Sponge) (x : E) (tag n : ℕ) (k : Sponge → CProg A α) (hk : ∀ sp', ExactC (k sp') n) :
    ExactC (absorbC sp x tag k) n := by
  unfold absorbC
  split_ifs
  · exact fun st ↦ hk _
  · exact hk _

theorem absorbC_ne {sp : Sponge} {x : E} {tag : ℕ} {k : Sponge → CProg A α}
    (h : sp.pending.length ≠ rateScalars) :
    absorbC sp x tag k = k { sp with pending := sp.pending ++ [(x, tag)] } := by
  unfold absorbC; simp [h]

theorem exactC_readsC : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)), ExactC (readsC (A := A) k sp S) 0
  | 0, _, _ => rfl
  | k + 1, _, _ => exactC_absorbC _ _ _ _ _ fun sp' ↦ exactC_readsC k sp' _

theorem sup_readsC : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)), sp.pending.length + k ≤ rateScalars →
    Sup (readsC (A := A) k sp S) ys fun r ↦ r.1.pending.length = sp.pending.length + k
  | 0, _, _, _ => sup_ret rfl
  | k + 1, sp, S, h => by
    unfold readsC
    rw [absorbC_ne (by omega)]
    refine sup_mono (sup_readsC k _ _ (by simp; omega)) fun r hr ↦ ?_
    simp only [List.length_append, List.length_singleton] at hr
    omega

theorem exactC_map {P : CProg A α} {n : ℕ} (hP : ExactC P n) (f : α → β) :
    ExactC (P.bind fun a ↦ CProg.ret (f a)) n := by
  simpa using hP.bind (b := 0) (f := fun a ↦ CProg.ret (f a)) fun _ ↦ rfl

theorem exactC_sampleC_true (sp : Sponge) (S : Option (Script Unit)) : ExactC (sampleC (A := A) true sp S) 1 :=
  ⟨0, rfl, fun _ ↦ rfl⟩

theorem exactC_sampleC_false (sp : Sponge) (S : Option (Script Unit)) : ExactC (sampleC (A := A) false sp S) 0 :=
  fun _ ↦ rfl

theorem sup_sampleC_true (sp : Sponge) (S : Option (Script Unit)) :
    Sup (sampleC (A := A) true sp S) ys fun r ↦ r.1 = challengeOf (ys.getD 0 default) ∧ r.2.1.pending = [] := by
  unfold sampleC qAt
  simp only [ite_true]
  exact sup_qc (sup_ret ⟨by rw [headD_eq], rfl⟩)

theorem sup_sampleC_false (sp : Sponge) (S : Option (Script Unit)) :
    Sup (sampleC (A := A) false sp S) ys fun r ↦ r.2.1.pending = [] := by
  unfold sampleC qAt
  simp only [Bool.false_eq_true, ite_false]
  exact sup_qn fun _ ↦ sup_ret rfl

theorem exactC_laneRoundsC : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)),
    ExactC (laneRoundsC (A := A) k sp S) k
  | 0, _, _ => rfl
  | k + 1, sp, S => by
    unfold laneRoundsC
    rw [show k + 1 = 1 + (0 + k) by omega]
    exact (exactC_sampleC_true sp S).bind fun r ↦ (exactC_readsC 2 _ _).bind fun r' ↦
      exactC_map (exactC_laneRoundsC k _ _) _

theorem sup_laneRoundsC : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)) (ys : List KeccakState),
    Sup (laneRoundsC (A := A) k sp S) ys fun r ↦ r.1 = (List.range k).map fun i ↦ challengeOf (ys.getD i default)
  | 0, _, _, _ => sup_ret rfl
  | k + 1, sp, S, ys => by
    unfold laneRoundsC
    refine sup_bind (exactC_sampleC_true sp S) (sup_sampleC_true sp S) fun r hr ↦ ?_
    refine sup_bind0 (exactC_readsC 2 _ _) sup_true fun r' _ ↦ ?_
    refine sup_bind (exactC_laneRoundsC k _ _) (sup_laneRoundsC k _ _ _) fun r'' hr'' ↦ sup_ret ?_
    dsimp only
    rw [hr.1, hr'', List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, getD_drop']
    congr 2; omega

theorem exactC_samplesC : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)), ExactC (samplesC (A := A) k sp S) 0
  | 0, _, _ => rfl
  | k + 1, sp, S => by
    unfold samplesC
    simpa using (exactC_sampleC_false (A := A) sp S).bind (b := 0) fun r ↦ exactC_samplesC k r.2.1 r.2.2

theorem sup_samplesC : ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)), (sp.pending = [] ∨ 0 < k) →
    Sup (samplesC (A := A) k sp S) ys fun r ↦ r.1.pending = []
  | 0, sp, _, h => sup_ret (by simpa using h)
  | k + 1, sp, S, _ => by
    unfold samplesC
    exact sup_bind0 (exactC_sampleC_false sp S) (sup_sampleC_false sp S) fun r hr ↦ sup_samplesC k _ _ (Or.inl hr)

theorem exactC_oodC (n : ℕ) (r : Digest) : ∀ l : List ℕ, ExactC (oodC (A := A) n r l) l.length
  | [] => rfl
  | _ :: l => ⟨l.length, rfl, fun _ ↦ exactC_map (exactC_oodC n r l) _⟩

theorem sup_oodC (n : ℕ) (r : Digest) : ∀ (l : List ℕ) (ys : List KeccakState),
    Sup (oodC (A := A) n r l) ys fun zo ↦ zo = (List.range l.length).map fun i ↦
      elementOf ((digestBytes (PcsQuotient.EndToEnd.digestOf (ys.getD i default))).drop 8)
  | [], _ => sup_ret rfl
  | j :: l, ys => by
    unfold oodC
    refine sup_qc (sup_map (sup_mono (sup_oodC n r l ys.tail) fun zo hzo ↦ ?_))
    rw [hzo, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, headD_eq]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, getD_tail']

/-- **The query positions on a stream**: position `j` is chunk `j mod per` of the `⌊j / per⌋`-th element's
challenge. -/
theorem sup_queriesC (depth per : ℕ) (hp : 192 / depth = per) (hper : 0 < per) :
    ∀ (fuel rem : ℕ) (sp : Sponge) (zs : List KeccakState), rem ≤ fuel * per →
    Sup (queriesC (A := A) depth fuel rem sp) zs fun qs ↦ ∀ j < rem, qs.getD j 0 =
      chunk depth (j % per) (eToNat (challengeOf (zs.getD (j / per) default)))
  | 0, rem, _, _, h => sup_ret fun j hj ↦ by simp at h; omega
  | fuel + 1, rem, sp, zs, h => by
    unfold queriesC
    split_ifs with h0
    · exact sup_ret fun j hj ↦ by omega
    rw [hp]
    rw [Nat.add_mul, one_mul] at h
    refine sup_qc (sup_map (sup_mono (sup_queriesC depth per hp hper fuel (rem - min per rem) _ zs.tail (by
      rcases Nat.le_total per rem with hpr | hpr
      · rw [Nat.min_eq_left hpr]; omega
      · rw [Nat.min_eq_right hpr]; omega)) fun rest hrest ↦ ?_))
    intro j hj
    by_cases hjk : j < min per rem
    · rw [List.getD_append _ _ _ _ (by simpa using hjk), List.getD_eq_getElem?_getD]
      simp only [List.getElem?_map, List.getElem?_range hjk, Option.map_some, Option.getD_some]
      have hjp : j < per := lt_of_lt_of_le hjk (Nat.min_le_left _ _)
      rw [Nat.mod_eq_of_lt hjp, Nat.div_eq_of_lt hjp, headD_eq]
      rfl
    · have hk : min per rem = per := by
        rcases Nat.le_total per rem with hpr | hpr
        · exact Nat.min_eq_left hpr
        · rw [Nat.min_eq_right hpr] at hjk ⊢; omega
      rw [hk] at hjk
      push Not at hjk
      rw [List.getD_append_right _ _ _ _ (by simpa [hk] using hjk), List.length_map, List.length_range, hk,
        hrest (j - per) (by omega), getD_tail', ← Nat.mod_eq_sub_mod hjk, ← Nat.div_eq_sub_div hper hjk]

end Pieces

/-! ## The coins on a stream -/

section Stream

/-- The failure bound: every proof-of-work trial fails. -/
noncomputable def δfail : ℝ≥0∞ := (1 - qOk Whir.queryGrindingBits) ^ nonceFuel

theorem bnd_tailC (n : ℕ) (hn : 7 ≤ n) (per : ℕ) (hp : 192 / (n - 5) = per) (hper : 0 < per) (sp : Sponge)
    (S : Option (Script Unit)) (zo : List E) (lam : E) (α : List E) (zs : List KeccakState) :
    Bnd (tailC (A := A) n sp S zo lam α) zs (fun r ↦ r.1 = zo ∧ r.2.lam = lam ∧ r.2.α = α ∧ ∃ qs, r.2.qs = some qs ∧
      ∀ j < q0 n, qs.getD j 0 = chunk (n - 5) (j % per) (eToNat (challengeOf (zs.getD (j / per) default)))) δfail := by
  unfold tailC
  refine bnd_bind0 (exactC_samplesC _ _ _) (sup_samplesC (n - 6) sp S (Or.inr (by omega))) fun r4 hr4 ↦ ?_
  refine bnd_bind0 (exactC_readsC 3 _ _) (sup_readsC 3 _ _ (by rw [hr4]; decide)) fun r5 hr5 ↦ ?_
  have hne : r5.1.pending.length ≠ rateScalars := by rw [hr5, hr4]; decide
  simp only [ne_eq, hne, not_false_eq_true, ite_true]
  exact bnd_searchC (bits := Whir.queryGrindingBits) (by decide) (by decide) _ _ _ (fun nn y ↦ bnd_of_sup (sup_map (sup_mono
    (sup_queriesC (n - 5) per hp hper (q0 n) (q0 n) _ zs (Nat.le_mul_of_pos_right _ hper))
    fun qs hqs ↦ ⟨rfl, rfl, rfl, qs, rfl, hqs⟩))) nonceFuel 0

theorem bnd_coinPrefixC (n : ℕ) (hn : 7 ≤ n) (hper : 0 < 192 / (n - 5)) (t : Array K) (point : List E)
    (dg : Array Digest) (ys : List KeccakState) :
    Bnd (coinPrefixC (A := A) n t point dg) ys
      (fun r ↦ Coins.mkCoins n (q0 n) r.1 r.2 = coinsOfStream n (q0 n) (n - 5) ys) δfail := by
  unfold coinPrefixC
  refine bnd_step fun r0 ↦ bnd_qn fun yT ↦ ?_
  refine bnd_bind (exactC_oodC n _ (List.range n)) (sup_oodC n _ (List.range n) ys) fun zo hzo ↦ ?_
  refine bnd_bind0 (exactC_ofF _) sup_true fun sp _ ↦ ?_
  refine bnd_absorbC fun sp ↦ bnd_absorbC fun sp ↦ ?_
  refine bnd_bind (exactC_sampleC_true _ _) (sup_sampleC_true _ _) fun r1 hr1 ↦ ?_
  refine bnd_bind0 (exactC_readsC 2 _ _) sup_true fun r2 _ ↦ ?_
  refine bnd_bind (exactC_laneRoundsC 6 _ _) (sup_laneRoundsC 6 _ _ _) fun r3 hr3 ↦ ?_
  refine bnd_step fun _ ↦ bnd_step fun _ ↦ bnd_qn fun _ ↦ ?_
  refine bnd_absorbC fun sp ↦ bnd_absorbC fun sp ↦ ?_
  refine bnd_imp (bnd_tailC n hn _ rfl hper _ _ _ _ _ _) fun r hr ↦ ?_
  obtain ⟨h1, h2, h3, qs, h4, h5⟩ := hr
  rcases r with ⟨zo', ⟨lam', α', qs'⟩⟩
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  simp only [List.length_range] at hzo
  simp only [Coins.mkCoins, coinsOfStream, V5zCore.OpenCoins.mk.injEq]
  refine ⟨funext fun _ ↦ funext fun j ↦ ?_, ?_, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · rw [hzo, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt]
    simp only [Option.map_some, Option.getD_some, elementOf_eq]
  · rw [hr1.1, getD_drop', List.length_range, Nat.add_zero]
  · rw [hr3, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
    simp only [Option.map_some, Option.getD_some, getD_drop', List.length_range]
    rw [← Nat.add_assoc]
  · ext
    simp only [Option.getD_some]
    rw [h5 j.val j.isLt, getD_drop', getD_drop', getD_drop', List.length_range,
      show n + (1 + (6 + j.val / (192 / (n - 5)))) = n + 7 + j.val / (192 / (n - 5)) by omega]

/-- **`coinsC` on a stream**: its coins are the stream's unless every proof-of-work trial fails. -/
theorem bnd_coinsC (L : Layout) (hn : 7 ≤ L.n) (hper : 0 < 192 / (L.n - 5)) (p : Fin L.dv → E) (t : Table L.n)
    (ys : List KeccakState) :
    Bnd (coinsC (A := A) L (q0 L.n) p t) ys (· = coinsOfStream L.n (q0 L.n) (L.n - 5) ys) δfail := by
  unfold coinsC CProg.map
  exact bnd_step fun dg ↦ bnd_map (bnd_coinPrefixC L.n hn hper _ _ _ ys)

end Stream

/-! ## The ideal run's coins -/

open Classical in
/-- **The ideal run's coins are uniform but for a failed proof of work**: from any state, the coins of `coinsC` run
ideally (tracked answers uniform states) fall in any set `B` with at most its share plus `δfail`. -/
theorem ideal_coinsC (L : Layout) (hn : 7 ≤ L.n) (hper : 0 < 192 / (L.n - 5)) (p : Fin L.dv → E) (t : Table L.n)
    (s : Edges × A) (B : OpenCoins L.n 1 (q0 L.n) → Prop) :
    Pr{let r ← (interpI (coinsC (A := A) L (q0 L.n) p t).erase).run s}[B r.1] ≤
      (Finset.univ.filter B).card / Fintype.card (OpenCoins L.n 1 (q0 L.n)) + δfail := by
  rw [(streamC _ _ (countC_coinsC L _ p t) s).prEvent_eq, prEvent_bind_eq_tsum]
  calc _ ≤ ∑' ys, Pr{let z ← iidS (L.n + 7 + q0 L.n)}[z = ys] *
          ((if B (coinsOfStream L.n (q0 L.n) (L.n - 5) ys) then 1 else 0) + δfail) := by
        refine ENNReal.tsum_le_tsum fun ys ↦ ?_
        gcongr
        refine (prEvent_mono _ _ (fun r ↦ B (coinsOfStream L.n (q0 L.n) (L.n - 5) ys) ∨
          ¬ r.1 = coinsOfStream L.n (q0 L.n) (L.n - 5) ys) fun r hb ↦ ?_).trans
          ((prEvent_or_le _ _ _).trans (add_le_add ?_ (bnd_coinsC L hn hper p t ys s)))
        · by_cases h : r.1 = coinsOfStream L.n (q0 L.n) (L.n - 5) ys
          · exact Or.inl (h ▸ hb)
          · exact Or.inr h
        · split_ifs with hB
          · exact prEvent_le_one _
          · exact le_of_eq ((prEvent_eq_zero_iff _ _).2 fun _ _ h ↦ hB h)
    _ = Pr{let ys ← iidS (L.n + 7 + q0 L.n)}[B (coinsOfStream L.n (q0 L.n) (L.n - 5) ys)] + δfail := by
        rw [tsum_add_const, tsum_ind]
    _ = _ := by
        rw [prEvent_coinsOfStream L.n (q0 L.n) (L.n - 5) (q0 L.n) le_rfl hper (Nat.le_mul_of_pos_right _ hper)]

/-! ## The failure bound -/

/-- **Every one of the `2^25` proof-of-work trials fails with probability at most `2^-256`**:
`(1 − 2^-17)^(2^17) ≤ e^-1 < 1/2`. -/
theorem δfail_le : δfail ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have hq : Whir.queryGrindingBits = 17 := rfl
  set x : ℝ := 1 - 1 / (2 : ℝ) ^ 17 with hx
  have hx0 : 0 ≤ x := by rw [hx]; norm_num
  have h1 : (1 : ℝ≥0∞) - qOk Whir.queryGrindingBits = ENNReal.ofReal x := by
    rw [hx, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, one_div,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, qOk, hq]
  have h2 : x ^ (2 ^ 17) ≤ 1 / 2 := by
    have h := Real.one_sub_div_pow_le_exp_neg (n := 2 ^ 17) (t := 1) (by norm_num)
    have he := Real.exp_neg_one_lt_half
    rw [hx]
    push_cast at h
    linarith
  calc δfail = (ENNReal.ofReal (x ^ (2 ^ 17))) ^ (2 ^ 8) := by
        rw [δfail, h1, nonceFuel, show (2 : ℕ) ^ 25 = 2 ^ 17 * 2 ^ 8 by norm_num, pow_mul,
          ENNReal.ofReal_pow hx0]
    _ ≤ (ENNReal.ofReal (1 / 2)) ^ (2 ^ 8) := by gcongr; exact ENNReal.ofReal_le_ofReal h2
    _ = ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.inv_pow]
        norm_num

end

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.ideal_coinsC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ideal_coinsC

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.countC_coinsC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms countC_coinsC

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.δfail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms δfail_le

end V5zCore.PlainZkTable.CoinsAlt
