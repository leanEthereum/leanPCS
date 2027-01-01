module

public import VerifierCircuit.Proof.WhirLevelU

/-! # Stock runs over the active front words and the back bytes of the openings

`BackRunU` composes as `BackRun` does. A switched step runs its stock program where its selector reads one and
reads nothing where it reads zero (`switched_back`), and a present walk lemma of `CheckedAtU` gives the same form
(`CheckedAtU.checked`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Word
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

theorem BackRunU.pure {β : Type} (w : Word → UInt64) (t : Transcript) (roots : Roots) (b : β) :
    BackRunU w t t roots [] [] (Pure.pure b) b :=
  ⟨[], [], by simp, by simp, by simp, fun rest log => ⟨log, by simp [activeWords_nil, frontBytes]; rfl⟩⟩

theorem BackRunU.ofFront {β : Type} {w : Word → UInt64} {t u : Transcript} {p : VerifierProgram β} {b : β}
    (h : FrontRunU w t u p b) (roots : Roots) : BackRunU w t u roots [] [] p b := by
  obtain ⟨cells, units, _, hu, hus, rus, h⟩ := h
  exact ⟨cells, units, hu, hus, rus, fun rest log => ⟨_, by simpa using h rest roots log⟩⟩

theorem BackRunU.bind {α β : Type} {w : Word → UInt64} {t u v : Transcript} {roots a₁ a₂ : Roots}
    {back₁ back₂ : Bytes} {p : VerifierProgram α} {k : α → VerifierProgram β} {x : α} {y : β}
    (hp : BackRunU w t u roots a₁ back₁ p x) (hk : BackRunU w u v (roots ++ a₁) a₂ back₂ (k x) y) :
    BackRunU w t v roots (a₁ ++ a₂) (back₂ ++ back₁) (p >>= k) y := by
  obtain ⟨xs, us, hu, hus, rus, hp⟩ := hp
  obtain ⟨ys, vs, hv, hvs, rvs, hk⟩ := hk
  have su := front_size_append hu
  have sv := front_size_append hv
  refine ⟨xs ++ ys, us ++ vs, by simp [hv, hu], by simp [hvs, hus], fun x hx => ?_, fun rest log => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact ⟨(rus x hx).1, (rus x hx).2.trans (by omega)⟩
    · exact ⟨(by omega : t.front.size ≤ u.front.size).trans (rvs x hx).1, (rvs x hx).2⟩
  rw [activeWords_append w (fun x hx => su ▸ (rus x hx).2) (fun x hx => su ▸ (rvs x hx).1), ← su]
  obtain ⟨log₁, h₁⟩ := hp (frontBytes w (activeWords w vs u.front.size ys) ++ rest ++ back₂) log
  obtain ⟨log₂, h₂⟩ := hk rest log₁
  refine ⟨log₂, ?_⟩
  rw [stockRun_bind]
  simp only [frontBytes, List.flatMap_append, List.append_assoc] at h₁ h₂ ⊢
  rw [h₁, Option.bind_some]
  simpa only [List.append_assoc] using h₂

theorem BackRunU.front {α β : Type} {w : Word → UInt64} {t u v : Transcript} {roots added : Roots}
    {back : Bytes} {p : VerifierProgram α} {k : α → VerifierProgram β} {x : α} {y : β}
    (hp : FrontRunU w t u p x) (hk : BackRunU w u v roots added back (k x) y) :
    BackRunU w t v roots added back (p >>= k) y := by
  simpa using (BackRunU.ofFront hp roots).bind (by simpa using hk)

/-- A run with no back bytes and no root, then the rest. -/
theorem BackRunU.then {α β : Type} {w : Word → UInt64} {t u v : Transcript} {roots added : Roots}
    {back : Bytes} {p : VerifierProgram α} {k : α → VerifierProgram β} {x : α} {y : β}
    (hp : BackRunU w t u roots [] [] p x) (hk : BackRunU w u v roots added back (k x) y) :
    BackRunU w t v roots added back (p >>= k) y := by
  simpa using hp.bind (by simpa using hk)

/-- A run that reads nothing, then the rest. -/
theorem BackRunU.skip {β : Type} {w : Word → UInt64} {t u v : Transcript} {roots added : Roots}
    {back : Bytes} {p : VerifierProgram β} {y : β} (hp : BackRunU w t u roots [] [] (Pure.pure ()) ())
    (hk : BackRunU w u v roots added back p y) : BackRunU w t v roots added back p y :=
  hp.then (k := fun _ => p) hk

theorem BackRunU.require {β : Type} {w : Word → UInt64} {t u : Transcript} {roots added : Roots}
    {back : Bytes} {c : Prop} [Decidable c] (hc : c) {k : Unit → VerifierProgram β} {y : β}
    (hk : BackRunU w t u roots added back (k ()) y) :
    BackRunU w t u roots added back (VerifierProgram.require c >>= k) y := by
  rw [VerifierProgram.require, ite_eq_left hc]
  exact hk

/-- The opened leaves of commitment `i`. The end transcript has the front words of the start, a sponge that reads
as the start's, and units over no front word. -/
theorem BackRunU.query {w : Word → UInt64} {t u : Transcript} {roots : Roots} {i : Nat} {xs : List Nat}
    {root : Digest256} {h width : Nat} (hr : roots[i]? = some (root, h, width)) {back : Bytes}
    {leaves : List (List K)}
    (ho : ∀ rest, ∃ openings : List LeanVM.Protocol.Compile.Opening,
      Id.run (openWith (m := Id) keccakF1600 root h width xs
      (rest ++ back)) = some (openings, rest) ∧ openings.map (·.leaf) = leaves)
    (front : u.front = t.front)
    (units : ∃ us, u.units.toList = t.units.toList ++ us ∧ ∀ x ∈ us, t.front.size ≤ x.1 ∧ x.2.1 ≤ t.front.size)
    (sponge : readSponge w u.sponge = readSponge w t.sponge) :
    BackRunU w t u roots [] back (VerifierProgram.queryOpenings i xs) leaves := by
  obtain ⟨us, hus, rus⟩ := units
  refine ⟨[], us, by simp [front], hus, fun x hx => by rw [front]; exact rus x hx, fun rest log => ?_⟩
  obtain ⟨openings, hrun, rfl⟩ := ho rest
  refine ⟨{ log with openings := log.openings ++ [openings] }, ?_⟩
  simp only [stockRun, VerifierProgram.queryOpenings, LeanVM.Protocol.Compile.run, stockState, hr, activeWords,
    List.zipIdx_nil, List.filter_nil, List.map_nil, frontBytes, List.flatMap_nil, List.nil_append, List.append_nil,
    sponge]
  rw [show openWith (m := Id) keccakF1600 root h width xs (rest ++ back) = some (openings, rest) from hrun]
  rfl

/-- A unit whose selector reads one keeps a run, at an end transcript with the same front words and a sponge that
reads the same. -/
theorem BackRunU.unit_one {β : Type} {w : Word → UInt64} {t v u : Transcript} {roots added : Roots}
    {p : VerifierProgram β} {b : β} {sel : Val} (h : BackRunU w t v roots added [] p b) (one : eval w sel = 1)
    (front : u.front = v.front) (units : u.units = v.units.push (t.front.size, v.front.size, sel))
    (sponge : readSponge w u.sponge = readSponge w v.sponge) : BackRunU w t u roots added [] p b := by
  obtain ⟨cells, us, hv, hus, rus, run⟩ := h
  refine ⟨cells, us ++ [(t.front.size, v.front.size, sel)], front ▸ hv, by simp [units, hus], fun x hx => ?_,
    fun rest log => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact front ▸ rus x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact ⟨le_rfl, by rw [front]⟩
  · rw [activeWords_one w us _ one]
    obtain ⟨log', h⟩ := run rest log
    exact ⟨log', by simpa only [stockState, sponge] using h⟩

/-- A unit over all new front words whose selector does not read one leaves no proof word, at an end transcript whose
sponge reads as the start's. -/
theorem BackRunU.unit_off {β : Type} {w : Word → UInt64} {t v u : Transcript} {roots : Roots} {sel : Val} (c : β)
    {cells : List Word} {us : List (Nat × Nat × Val)} (hv : v.front.toList = t.front.toList ++ cells)
    (hus : v.units.toList = t.units.toList ++ us) (rus : ∀ x ∈ us, t.front.size ≤ x.1 ∧ x.2.1 ≤ v.front.size)
    (off : eval w sel ≠ 1) (front : u.front = v.front)
    (units : u.units = v.units.push (t.front.size, v.front.size, sel))
    (sponge : readSponge w u.sponge = readSponge w t.sponge) : BackRunU w t u roots [] [] (Pure.pure c) c := by
  have size := front_size_append hv
  refine ⟨cells, us ++ [(t.front.size, v.front.size, sel)], front ▸ hv, by simp [units, hus], fun x hx => ?_,
    fun rest log => ⟨log, ?_⟩⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact front ▸ rus x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact ⟨le_rfl, by rw [front]⟩
  · rw [size, activeWords_off w us _ cells sel off]
    simp only [frontBytes, List.flatMap_nil, List.nil_append, List.append_nil, stockState, sponge]
    rfl

/-- A switched step. Where the selector reads one, the output reads as the output of the step, and the step's stock
program runs with the roots that it adds, at each index `j` that `pre` admits, with the value `value j` of the
output. Where the selector reads zero, the output reads as `keep` and the stock reads nothing. The step reads as its
program from the transcript and from the transcript with the empty proof. -/
theorem switched_back {α β γ ι : Type} [Mux α] {Bound : α → Builder → Prop} {read : (Word → UInt64) → α → β}
    (mux : MuxChecked α Bound read) {s : Builder} {t : Transcript} {sel : Val} {keep : α} {step : Walk α}
    {value : ι → β → γ} {pre : (Word → UInt64) → ι → Prop} {post : (Word → UInt64) → ι → β → Prop}
    {p : (Word → UInt64) → ι → VerifierProgram γ} {added : (Word → UInt64) → ι → β → Roots} (hs : Allocated s)
    (ht : Ready t s) (hsel : ValBound sel s) (hkeep : Bound keep s) (appends : Appends step)
    (on : Checked s (step.run t) (fun r b => Bound r.1 b ∧ Ready r.2 b) (fun w r => eval w sel = 1 → ∀ j, pre w j →
      post w j (read w r.1) ∧
        ∀ roots, BackRunU w t r.2 roots (added w j (read w r.1)) [] (p w j) (value j (read w r.1))))
    (off : Checked s (step.run { t with cursor := { proof := [] }, reads := false })
      (fun r b => Bound r.1 b ∧ Ready r.2 b) (fun w r => eval w sel = 1 → ∀ j, pre w j →
      post w j (read w r.1) ∧
        ∀ roots, BackRunU w t r.2 roots (added w j (read w r.1)) [] (p w j) (value j (read w r.1)))) :
    Checked s ((Transcript.switched sel keep step).run t) (fun r b => Bound r.1 b ∧ Ready r.2 b)
      (fun w r => (eval w sel = 0 ∨ eval w sel = 1) → (eval w sel = 0 → read w r.1 = read w keep) ∧ ∀ j, pre w j →
        (eval w sel = 1 → post w j (read w r.1)) ∧
        ∀ roots, BackRunU w t r.2 roots (if eval w sel = 1 then added w j (read w r.1) else []) []
          (if eval w sel = 1 then p w j else Pure.pure (value j (read w keep))) (value j (read w r.1))) := by
  by_cases c1 : sel = .constant 1
  · subst c1
    rw [switched_one]
    refine on.imp (fun _ _ _ _ h => h) fun w r _ h _ => ?_
    simp only [eval_constant, ↓reduceIte, one_ne_zero, false_implies, true_and, forall_const] at h ⊢
    exact h
  by_cases c0 : sel = .constant 0
  · subst c0
    rw [switched_zero]
    refine Checked.pure hs ⟨hkeep, ht⟩ fun w _ _ => ?_
    simp only [eval_constant, zero_ne_one, ↓reduceIte, false_implies, true_and, forall_const]
    exact fun _ _ roots => BackRunU.pure w t roots _
  constructor
  intro ⟨x, u⟩ d run
  obtain ⟨y, v, c, sp, e, hr, hsp, hy, rfl⟩ := switched_run c1 c0 run
  obtain ⟨t', v', which, stepRun, sponge, front, units⟩ := readIf_cases hr
  obtain ⟨cells, us, hv, hus, rus⟩ := appends.run stepRun
  have same : t'.front = t.front ∧ t'.units = t.units := by rcases which with rfl | rfl <;> exact ⟨rfl, rfl⟩
  rw [same.1] at hv rus
  rw [same.2] at hus
  have facts : Allocated c ∧ s.values.size ≤ c.values.size ∧ (Bound y c ∧ Ready v' c) ∧
      ∀ w, BaseWords w → Holds w c → Holds w s ∧ (eval w sel = 1 → ∀ j, pre w j →
        post w j (read w y) ∧
          ∀ roots, BackRunU w t v' roots (added w j (read w y)) [] (p w j) (value j (read w y))) := by
    rcases which with rfl | rfl
    · exact on.check stepRun
    · exact off.check stepRun
  obtain ⟨hc, sc, ⟨hyc, hvc⟩, law⟩ := facts
  have hselc := valBound_grow hsel sc
  obtain ⟨he, ce, hspe, lawSponge⟩ := (MuxChecked.sponge.checked hc hselc (sponge ▸ hvc)
    (Ready.grow ht sc)).check hsp
  obtain ⟨hd, ed, hyd, lawOut⟩ := (mux.checked he (valBound_grow hselc ce) (mux.grow hyc ce)
    (mux.grow hkeep (sc.trans ce))).check hy
  refine ⟨hd, sc.trans (ce.trans ed), ⟨hyd, MuxChecked.sponge.grow hspe ed⟩, fun w base holds => ?_⟩
  obtain ⟨holdsE, outOne, outZero⟩ := lawOut w base holds
  obtain ⟨holdsC, spOne, spZero⟩ := lawSponge w base holdsE
  obtain ⟨holdsS, go⟩ := law w base holdsC
  refine ⟨holdsS, fun bool => ?_⟩
  rcases bool with zero | one
  · have ne : eval w sel ≠ 1 := by rw [zero]; exact zero_ne_one
    simp only [ne, ↓reduceIte, false_implies, true_and, outZero zero]
    exact ⟨fun _ => trivial, fun j _ roots => BackRunU.unit_off (u := { v with sponge := sp }) (value j (read w keep))
      hv hus rus ne front units (spZero zero)⟩
  · simp only [one, ↓reduceIte, outOne one, forall_const, one_ne_zero, false_implies, true_and]
    intro j hj
    obtain ⟨hp, run'⟩ := go one j hj
    exact ⟨hp, fun roots => (run' roots).unit_one (u := { v with sponge := sp }) one front units
      ((spOne one).trans (by rw [sponge]))⟩

/-- A present walk lemma of `CheckedWalk` of a walk with no switched step, as a run with no back bytes and no root. -/
theorem CheckedWalk.back {α β : Type} {s : Builder} {t : Transcript} {f : Walk α}
    {p : (Word → UInt64) → VerifierProgram β} {v : (Word → UInt64) → α → β} {B : α → Builder → Prop}
    (h : CheckedWalk s t f p v B) (keeps : KeepsUnits f) :
    Checked s (f.run t) (fun r b => B r.1 b ∧ Ready r.2 b)
      (fun w r => ∀ roots, BackRunU w t r.2 roots [] [] (p w) (v w r.1)) := by
  constructor
  intro ⟨a, u⟩ b run
  obtain ⟨hb, sb, hu, ha, law⟩ := h.check run
  exact ⟨hb, sb, ⟨ha, hu⟩, fun w base holds => (law w base holds).imp_right fun front roots =>
    BackRunU.ofFront (front.toU (keeps.run run).1) roots⟩

/-- `n` runs of `p`, their outputs in order. -/
def repeatProgram {β : Type} (p : VerifierProgram β) : Nat → VerifierProgram (List β)
  | 0 => Pure.pure []
  | n + 1 => do
    let x ← p
    let xs ← repeatProgram p n
    Pure.pure (x :: xs)

theorem ones_succ (n m : Nat) : ones (n + 1) m = (if 0 < m then 1 else 0) :: ones n (m - 1) := by
  simp only [ones, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 2
  funext j
  simp only [Function.comp_apply]
  congr 1
  exact propext (by omega)

/-- Steps switched by a mask that reads `m` ones, then zeros: the stock runs the step's program `m` times, and each
later output reads as `keep`. -/
theorem switchedMasks_back {α β : Type} [Mux α] {Bound : α → Builder → Prop} {read : (Word → UInt64) → α → β}
    (mux : MuxChecked α Bound read) {keep : α} {step : Walk α} {p : VerifierProgram β} (appends : Appends step)
    (hstep : ∀ {s : Builder} {t : Transcript}, Allocated s → Ready t s → Checked s (step.run t)
      (fun r b => Bound r.1 b ∧ Ready r.2 b) (fun w r => ∀ roots, BackRunU w t r.2 roots [] [] p (read w r.1))) :
    ∀ (sels : List Val) {s : Builder} {t : Transcript}, Allocated s → Ready t s → ListBound sels s → Bound keep s →
      Checked s ((sels.mapM fun sel => Transcript.switched sel keep step).run t)
        (fun r b => (r.1.length = sels.length ∧ ∀ x ∈ r.1, Bound x b) ∧ Ready r.2 b)
        (fun w r => ∀ m, m ≤ sels.length → sels.map (eval w) = ones sels.length m →
          (r.1.drop m).map (read w) = List.replicate (sels.length - m) (read w keep) ∧
          ∀ roots, BackRunU w t r.2 roots [] [] (repeatProgram p m) ((r.1.take m).map (read w)))
  | [], s, t, hs, ht, _, _ => by
    refine Checked.pure hs ⟨⟨rfl, by simp⟩, ht⟩ fun w _ m hm _ => ?_
    obtain rfl : m = 0 := by simpa using hm
    exact ⟨rfl, fun roots => BackRunU.pure w t roots _⟩
  | sel :: sels, s, t, hs, ht, hb, hkeep => by
    rw [List.mapM_cons, StateT.run_bind]
    refine Checked.seq (switched_back (ι := Unit) (value := fun _ => id) (pre := fun _ _ => True)
      (post := fun _ _ _ => True) (p := fun _ _ => p) (added := fun _ _ _ => [])
      mux hs ht (hb sel (by simp)) hkeep appends
      ((hstep hs ht).imp (fun _ _ _ _ h => h) fun _ _ _ h _ _ _ => ⟨trivial, h⟩)
      ((hstep (t := { t with cursor := { proof := [] }, reads := false }) hs ht).imp (fun _ _ _ _ h => h)
        fun _ _ _ h _ _ _ => ⟨trivial, h⟩)) fun ⟨x, u⟩ b hb' sb ⟨hx, hu⟩ => ?_
    rw [StateT.run_bind]
    refine Checked.seq (switchedMasks_back mux appends hstep sels hb' hu
      (fun y hy => valBound_grow (hb y (by simp [hy])) sb) (mux.grow hkeep sb))
      fun ⟨xs, v⟩ c hc bc ⟨⟨hl, hxs⟩, hv⟩ => ?_
    refine Checked.pure hc ⟨⟨by simp [hl], fun y hy => ?_⟩, hv⟩ fun w _ rest first m hm reads => ?_
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact mux.grow hx bc
      · exact hxs y hy
    rw [List.length_cons, ones_succ, List.map_cons, List.cons.injEq] at reads
    have bool : eval w sel = 0 ∨ eval w sel = 1 := by rw [reads.1]; split <;> simp
    obtain ⟨keepRead, firstRun⟩ := first bool
    obtain ⟨_, firstRun⟩ := firstRun () trivial
    cases m with
    | zero =>
      have zero : eval w sel = 0 := by simpa using reads.1
      obtain ⟨restDrop, restRun⟩ := rest 0 (Nat.zero_le _) (by simpa using reads.2)
      simp only [zero, zero_ne_one, ↓reduceIte] at firstRun
      refine ⟨?_, fun roots => ?_⟩
      · simp only [List.drop_zero, Nat.sub_zero] at restDrop
        simp [keepRead zero, restDrop, List.replicate_succ]
      exact (firstRun roots).then (k := fun _ => repeatProgram p 0) (restRun roots)
    | succ m =>
      have one : eval w sel = 1 := by simpa using reads.1
      obtain ⟨restDrop, restRun⟩ := rest m (by simpa using hm) (by simpa using reads.2)
      simp only [one, ↓reduceIte] at firstRun
      refine ⟨by simpa using restDrop, fun roots => ?_⟩
      rw [repeatProgram]
      exact (firstRun roots).then (k := fun a => do let ys ← repeatProgram p m; Pure.pure (a :: ys))
        ((restRun roots).then (k := fun ys => Pure.pure (read w x :: ys)) (BackRunU.pure w v roots _))

/-- A walk lemma of `CheckedAtU` at each assignment gives the checked form, with the stock program as a run with no
back bytes and no root. -/
theorem CheckedAtU.checked {α β : Type} {s : Builder} {t : Transcript} {f : Walk α}
    {p : (Word → UInt64) → VerifierProgram β} {v : (Word → UInt64) → α → β} {B : α → Builder → Prop}
    {pre : (Word → UInt64) → Prop} {post : (Word → UInt64) → α → Prop}
    (h : ∀ w, BaseWords w → CheckedAtU w s t f (p w) (v w) B (pre w) (post w)) :
    Checked s (f.run t) (fun r b => Ready r.2 b ∧ B r.1 b)
      (fun w r => pre w → post w r.1 ∧ ∀ roots, BackRunU w t r.2 roots [] [] (p w) (v w r.1)) := by
  have base : BaseWords (fun x : Word => if x = 1 then 1 else 0) := ⟨by simp, by simp⟩
  constructor
  intro ⟨a, u⟩ b run
  obtain ⟨hb, sb, hu, ha, -⟩ := (h _ base).check run
  refine ⟨hb, sb, ⟨hu, ha⟩, fun w hw holds => ?_⟩
  obtain ⟨-, -, -, -, law⟩ := (h w hw).check run
  exact (law holds).imp_right fun go ok => ⟨(go ok).1, BackRunU.ofFront (go ok).2⟩

end VerifierCircuit.Proof
