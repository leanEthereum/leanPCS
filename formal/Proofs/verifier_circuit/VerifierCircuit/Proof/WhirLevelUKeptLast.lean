module

public import VerifierCircuit.Proof.WhirLevelUKept
import VerifierCircuit.Proof.WhirLevelUKeptOpen
public import VerifierCircuit.Proof.WhirLevelULadder
public import VerifierCircuit.Proof.WhirLast
public import VerifierCircuit.Proof.WhirPad
import VerifierCircuit.Proof.BusGkrUStock
import LeanPcs.Field
import Mathlib.Tactic.Ring
import Batteries.Control.Lemmas

/-! # The part after the levels against the stock's last level after its openings -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanPcs.Field
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- One step of the fold of `Whir.novelEval`. Each pair `(a, b)` gives `a + r b`. -/
def halveAt (r : E) : List E → List E
  | a :: b :: rest => (a + r * b) :: halveAt r rest
  | _ => []

theorem length_halveAt (r : E) : ∀ xs : List E, (halveAt r xs).length = xs.length / 2
  | _ :: _ :: rest => by simp [halveAt, length_halveAt r rest]; omega
  | [] => rfl
  | [_] => by simp [halveAt]

/-- The novel basis of `what` with all `2 ^ |what|` products. -/
def fullBasis (what : List K) : List K := what.foldl (fun basis v => basis ++ basis.map (· * v)) [1]

theorem novelBasis_full (what : List K) : novelBasis what (2 ^ what.length) = fullBasis what := by
  have doubles : ∀ (U B : List K) (k : Nat), B.length = 2 ^ k → k + U.length ≤ what.length →
      U.foldl (fun basis value => if 2 ^ what.length ≤ basis.length then basis else basis ++ basis.map (· * value)) B =
        U.foldl (fun basis v => basis ++ basis.map (· * v)) B ∧
      (U.foldl (fun basis v => basis ++ basis.map (· * v)) B).length = 2 ^ (k + U.length) := by
    intro U
    induction U with
    | nil => intro B k h _; simpa using h
    | cons u U ih =>
      intro B k h hk
      simp only [List.length_cons] at hk
      have hlt : ¬ 2 ^ what.length ≤ B.length := by
        rw [h, not_le]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      have := ih (B ++ B.map (· * u)) (k + 1) (by simp [h, pow_succ, mul_two]) (by omega)
      simp only [List.foldl_cons, hlt, ↓reduceIte]
      exact ⟨this.1, by rw [this.2]; congr 1; simp; omega⟩
  obtain ⟨same, len⟩ := doubles what [1] 0 rfl (by simp)
  rw [novelBasis, same, fullBasis, List.take_of_length_le (by rw [len, zero_add])]

theorem length_fullBasis (what : List K) : (fullBasis what).length = 2 ^ what.length := by
  suffices h : ∀ B : List K, (what.foldl (fun basis v => basis ++ basis.map (· * v)) B).length =
      B.length * 2 ^ what.length by simpa [fullBasis] using h [1]
  induction what with
  | nil => intro; simp
  | cons u what ih => intro B; simp [ih, pow_succ]; ring

theorem fullBasis_cons (v : K) (what : List K) :
    fullBasis (v :: what) = (fullBasis what).flatMap fun e => [e, e * v] := by
  suffices h : ∀ B : List K, what.foldl (fun basis v => basis ++ basis.map (· * v)) (B.flatMap fun e => [e, e * v]) =
      (what.foldl (fun basis v => basis ++ basis.map (· * v)) B).flatMap fun e => [e, e * v] by
    simpa [fullBasis] using h [1]
  induction what with
  | nil => intro; rfl
  | cons u what ih =>
    intro B
    simp only [List.foldl_cons, ← ih]
    simp [List.map_flatMap, List.flatMap_map, List.flatMap_append, mul_right_comm]

theorem sum_flatMap (v : K) : ∀ (B : List K) (cs : List E), cs.length = 2 * B.length →
    (List.zipWith (fun p b => p * ofK b) cs (B.flatMap fun e => [e, e * v])).sum =
      (List.zipWith (fun p b => p * ofK b) (halveAt (ofK v) cs) B).sum
  | [], [], _ => rfl
  | e :: B, a :: b :: cs, h => by
    simp only [List.length_cons] at h
    simp [halveAt, sum_flatMap v B cs (by omega), ofK_mul]
    ring
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | _ :: _, [_], h => by simp at h; omega

/-- The stock `novelEval` of `2 ^ |what|` coefficients folds them pair by pair, the first coordinate first. -/
theorem novelEval_halveAt : ∀ (what : List K) (cs : List E), cs.length = 2 ^ what.length →
    novelEval cs what = ((what.map ofK).foldl (fun xs r => halveAt r xs) cs).headD 0
  | [], [a], _ => by simp [novelEval, novelBasis, sumE]
  | [], [], h | [], _ :: _ :: _, h => by simp at h
  | v :: what, cs, h => by
    have hl : (halveAt (ofK v) cs).length = 2 ^ what.length := by
      rw [length_halveAt, h, List.length_cons, pow_succ, Nat.mul_div_cancel _ two_pos]
    rw [List.map_cons, List.foldl_cons, ← novelEval_halveAt what _ hl, novelEval, novelEval, h, hl,
      novelBasis_full, novelBasis_full, fullBasis_cons, sumE, sumE, ← List.sum_eq_foldl, ← List.sum_eq_foldl,
      sum_flatMap v _ cs (by rw [h, length_fullBasis, List.length_cons, pow_succ, mul_comm])]

theorem halveAt_reads (w : Word → UInt64) (base : BaseWords w) (r : Val) : ∀ xs : List Val,
    Reads w (foldPairs (fun a b => do a.add (← r.mul b)) xs)
      (fun ys => ys.map (eval w) = halveAt (eval w r) (xs.map (eval w)))
  | [] => Reads.pure w [] rfl
  | [_] => ⟨fun h => by simp [Spec.VerifierCircuit.foldPairs, StateT.run_failure] at h⟩
  | a :: b :: rest => by
    apply ((mul_reads w base.oneExt base.zeroExt r b).bind (fun rb => Emits.reads (add_emits w base.oneExt a rb))
      (R := fun z => eval w z = eval w a + eval w r * eval w b) fun rb z hrb hz => by rw [hz, hrb]).bind
      (Q := fun v ys => ys.map (eval w) = eval w v :: halveAt (eval w r) (rest.map (eval w)))
    · intro v
      apply (halveAt_reads w base r rest).bind (fun ys => Reads.pure w _ (P := (· = v :: ys)) rfl)
      rintro ys _ hy rfl
      simp [hy]
    · intro v ys hv hy
      simpa [halveAt, hv] using hy

/-- `Whir.novelEval` reads as the stock `novelEval` at the coordinates that `what` reads as. -/
theorem novelEval_readsAt (w : Word → UInt64) (base : BaseWords w) (cs what : List Val) (W : List K)
    (hw : what.map (eval w) = W.map ofK) (hc : cs.length = 2 ^ W.length) :
    Reads w (Whir.novelEval cs what) (fun v => eval w v = novelEval (cs.map (eval w)) W) := by
  unfold Whir.novelEval
  apply (Reads.fold w _ (List.map (eval w)) (fun vs r => halveAt (eval w r) vs)
    (fun xs r => halveAt_reads w base r xs) what cs).bind (Q := fun ys v => ys.head? = some v)
  · intro ys
    constructor
    intro s v t h ht
    cases ys with
    | nil => contradiction
    | cons a ys =>
      change some (a, s) = some (v, t) at h
      cases h
      exact ⟨ht, rfl⟩
  · intro ys v hy hv
    cases ys with
    | nil => contradiction
    | cons a ys =>
      obtain rfl : a = v := by simpa using hv
      rw [novelEval_halveAt W _ (by simpa using hc), ← hw, List.foldl_map, ← hy]
      rfl



theorem mem_rotateLeft {α : Type} {l : List α} {n : Nat} {x : α} (h : x ∈ l.rotateLeft n) : x ∈ l := by
  unfold List.rotateLeft at h
  dsimp only at h
  split at h
  · exact h
  · rcases List.mem_append.mp h with h | h
    exacts [List.mem_of_mem_drop h, List.mem_of_mem_take h]

theorem rotateLeft_of_lt {α : Type} {l : List α} {n : Nat} (h : n < l.length) :
    l.rotateLeft n = l.drop n ++ l.take n := by
  unfold List.rotateLeft
  dsimp only
  split
  · obtain rfl : n = 0 := by omega
    simp
  · simp [Nat.mod_eq_of_lt h]

theorem stockRounds_ones {w : Word → UInt64} {rounds : List Val} {m : Nat}
    (h : rounds.map (eval w) = ones rounds.length m) (hm : m ≤ rounds.length) :
    stockRounds w (rounds.map fun sel => (sel, none)) =
      List.replicate m (true, none) ++ List.replicate (rounds.length - m) (false, none) := by
  have hb : stockRounds w (rounds.map fun sel => (sel, none)) =
      (rounds.map (eval w)).map fun e => (decide (e = 1), (none : Option E)) := by
    simp [stockRounds]
  rw [hb, h, ones]
  refine List.ext_getElem (by simp; omega) fun j h₁ h₂ => ?_
  simp only [List.length_map, List.length_range] at h₁
  by_cases hj : j < m
  · simp [hj, List.getElem_append_left (by simpa using hj : j < (List.replicate m (true, (none : Option E))).length)]
  · simp [hj, List.getElem_append_right (by simp; omega : (List.replicate m (true, (none : Option E))).length ≤ j)]

/-- A switched sumcheck whose first `m` rounds are on and whose other `n` rounds are off runs as the stock sumcheck of
`m` rounds, its point followed by `n` zeros. -/
private theorem BackRunU.window {w : Word → UInt64} {t u : Transcript} {roots : Roots} {claim y : E}
    {count m n : Nat} {point : List E}
    (h : BackRunU w t u roots [] [] (switchedStock claim count
      (List.replicate m (true, none) ++ List.replicate n (false, none))) (point, y)) :
    ∃ tail, tail.length = m ∧ point = tail ++ List.replicate n 0 ∧
      BackRunU w t u roots [] [] (LeanVM.Protocol.Verifier.sumcheck claim count (List.replicate m none)) (tail, y) := by
  have key : ∀ σ σ', stockRun (switchedStock claim count
      (List.replicate m (true, none) ++ List.replicate n (false, none))) σ = some ((point, y), σ') →
      (point.take m).length = m ∧ point = point.take m ++ List.replicate n 0 ∧
      stockRun (LeanVM.Protocol.Verifier.sumcheck claim count (List.replicate m none)) σ = some ((point.take m, y), σ')
          := by
    intro σ σ' run
    rw [switchedStock_spread] at run
    obtain ⟨⟨x, z⟩, σ₁, hx, he⟩ := stockRun_bind_some run
    have hrounds : ((List.replicate m (true, (none : Option E)) ++ List.replicate n (false, none)).filter
        (fun r : Bool × Option E => r.1)).map (fun r : Bool × Option E => r.2) = List.replicate m none := by
      simp [List.filter_append]
    rw [hrounds] at hx
    have hlen := stockSumcheck_length _ _ _ hx
    rw [List.length_replicate] at hlen
    have window : spread ((List.replicate m (true, (none : Option E)) ++ List.replicate n (false, none)).map
        (fun r : Bool × Option E => r.1)) x =
        x ++ List.replicate n 0 := by
      subst hlen
      simpa using spread_window 0 n x
    change some ((spread _ x, z), σ₁) = some _ at he
    rw [window] at he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
    have take : (x ++ List.replicate n 0).take m = x := by simp [← hlen]
    exact ⟨by rw [take, hlen], by rw [take], by rw [take]; exact hx⟩
  obtain ⟨cells, units, hf, hu, hin, run⟩ := h
  obtain ⟨_, hrun⟩ := run [] {}
  obtain ⟨hlen, hsplit, -⟩ := key _ _ hrun
  refine ⟨point.take m, hlen, hsplit, cells, units, hf, hu, hin, fun rest log => ?_⟩
  obtain ⟨log', hrun⟩ := run rest log
  exact ⟨log', (key _ _ hrun).2.2⟩

/-- The facts of the class `c` that the ladder reads as. -/
theorem LadderReads.facts {w : Word → UInt64} {ladder : Ladder} {c top : Config} (shape : LadderShape ladder)
    (htop : ladder.top = some top) (h : LadderReads w ladder c) :
    c.folds ≠ [] ∧ c.folds.sum + 2 ≤ c.logN ∧ c.logN ≤ top.logN ∧ top.logN = ladder.stack.high ∧
      c.logN - c.folds.sum ≤ ladder.rounds.length := by
  obtain ⟨r, -, hc⟩ := h.rate
  have member : c ∈ ladder.configs.flatten := by
    obtain ⟨row, hrow, hc⟩ := Option.bind_eq_some_iff.mp hc
    exact List.mem_flatten.mpr ⟨row, List.mem_of_getElem? hrow, List.mem_of_getElem? hc⟩
  obtain ⟨top', htop', hlen, hhigh, hsub, -⟩ := shape.top
  rw [htop] at htop'
  cases htop'
  have nonempty : c.folds ≠ [] := by
    obtain ⟨_, -, hl⟩ := shape.stock c member
    simpa [Config.folds] using (ladder_levels hl).1
  have hi : c.folds.length - 1 < ladder.levels.length := by
    have := (hsub c member).1.length_le
    have := List.length_pos_iff.mpr nonempty
    omega
  obtain ⟨slot, hslot⟩ : ∃ slot, ladder.levels[c.folds.length - 1]? = some slot :=
    ⟨_, List.getElem?_eq_getElem hi⟩
  have hmu := ((shape.levels _ slot hslot c member (by have := List.length_pos_iff.mpr nonempty; omega)).2.2.2.2.2.2
    (by have := List.length_pos_iff.mpr nonempty; omega)).1
  rw [classMu, Nat.sub_add_cancel (List.length_pos_iff.mpr nonempty), List.take_length] at hmu
  exact ⟨nonempty, by omega, (hsub c member).2, hhigh, shape.rounds c member⟩

/-- After the levels, the residual checks, the final sumcheck and the terminal check read as the stock's last level
after its openings, at each class `c` that the ladder reads and each `last` that the state reads as. -/
theorem last_keptU {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (opening : Universal.Opening)
    {top : Config} (htop : opening.ladder.top = some top) (shape : LadderShape opening.ladder)
    (cells : LadderCells opening.ladder s) {slots : Nat} (st : FoldState)
    (hb : FoldShapeBound top.logN opening.ladder.rounds.length slots st s)
    (hbasis : ∀ q pt, Allocated q → s.values.size ≤ q.values.size → ListBound pt q →
      Checked q (opening.basis pt) ValBound (fun _ _ => True)) :
    Checked s ((st.last opening).run t) (fun r b => Ready r.2 b)
      (fun w r => ∀ c last, LadderReads w opening.ladder c → LastMatchU w c st last →
        ∀ G, WeightReadsAtU w opening.ladder.stack.high c.logN opening.basis G → ∀ roots,
          BackRunU w t r.2 roots [] [] (stockLastTail c.logN c.folds[0]! (c.folds.length - 1) c.folds[c.folds.length - 1]! G last) ()) := by
  obtain ⟨hstack, hrate, -, -, hrounds⟩ := cells
  have hhigh : top.logN = opening.ladder.stack.high := by
    obtain ⟨top', htop', -, hhigh, -⟩ := shape.top
    rw [htop] at htop'
    cases htop'
    exact hhigh
  unfold FoldState.last
  change Walked s t _ _ _
  have hloop := Walked.lift t (Checked.loop (st.values.zip st.normalized) PUnit.unit
    (fun vc _ => do let y ← Whir.novelEval st.residual vc.2; y.assertEq vc.1; pure (ForInStep.yield PUnit.unit))
    (fun _ _ q => s.values.size ≤ q.values.size)
    (fun w pre _ => ∀ vc ∈ pre, ∃ y, (∀ Q, Reads w (Whir.novelEval st.residual vc.2) Q → Q y) ∧ eval w y = eval w vc.1)
    hs (Nat.le_refl _) (fun _ _ => by simp) ?step)
  case step =>
    intro pre vc rest _ q hxs hq sq
    have hm : vc ∈ st.values.zip st.normalized := by simp [hxs]
    obtain ⟨hmv, hmw⟩ := List.of_mem_zip hm
    refine (novelEval_checked hq st.residual vc.2 (listBound_grow hb.residual.1 sq)
      (listBound_grow (hb.normalized.1 _ hmw).1 sq)).reads.seq fun y q₁ hq₁ sq₁ hy => ?_
    refine (Checked.assertEq hq₁ hy (valBound_grow (hb.values.1 _ hmv) (by omega))).seq fun _ q₂ hq₂ sq₂ _ => ?_
    refine Checked.pure hq₂ ⟨_, rfl, by omega⟩ fun w _ he hy' hpre => ⟨_, rfl, fun vc' hvc => ?_⟩
    rcases List.mem_append.mp hvc with h | h
    · exact hpre vc' h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨y, hy'.2, he⟩
  simp only [lift_forIn, liftM_bind, liftM_pure] at hloop
  refine Walked.seq hloop fun _ u₁ b₁ hb₁ sb₁ ⟨rfl, hl₁⟩ => ?_
  have hrb : ∀ r ∈ opening.ladder.rounds.map fun sel => (sel, none), ValBound r.1 b₁ ∧ ∀ x ∈ r.2, ValBound x b₁ := by
    intro r hr
    obtain ⟨sel, hsel, rfl⟩ := List.mem_map.mp hr
    exact ⟨valBound_grow (hrounds sel hsel) hl₁, fun _ h => nomatch h⟩
  refine Walked.seq (Checked.withRun (CheckedAtU.checked fun w base =>
      switchedSumcheck_at hb₁ (ht.grow hl₁) base st.claim (valBound_grow hb.claim hl₁) 3 _ hrb)
    fun _ _ he => switchedSumcheck_length _ _ _ he) ?_
  rintro ⟨tail, claim⟩ u₂ b₂ hb₂ sb₂ ⟨⟨hr₂, htail₂, hclaim₂⟩, hlen₂⟩
  dsimp only at hlen₂ hr₂ htail₂ hclaim₂ ⊢
  have hcand : ∀ c ∈ opening.ladder.configs.flatten,
      ListBound (st.folds.take c.folds.sum ++ tail.take (c.logN - c.folds.sum)) b₂ := by
    intro c _ x hx
    rcases List.mem_append.mp hx with h | h
    · exact valBound_grow (hb.folds x (List.mem_of_mem_take h)) (by omega)
    · exact htail₂ x (List.mem_of_mem_take h)
  refine Walked.seq (Walked.lift _ (Ladder.select_checked hb₂ (hstack.grow (by omega)) (hrate.grow (by omega)) hcand))
    fun point u₃ b₃ hb₃ sb₃ ⟨rfl, hp₃, hpl₃⟩ => ?_
  refine Walked.seq (Walked.lift _ (Ladder.select_checked hb₃ (hstack.grow (by omega)) (hrate.grow (by omega))
    (candidate := fun c => (st.folds.take c.folds.sum ++ tail.take (c.logN - c.folds.sum)).rotateLeft c.folds[0]!)
    fun c hc x hx => valBound_grow (hcand c hc x (mem_rotateLeft hx)) sb₃))
    fun rotated u₄ b₄ hb₄ sb₄ ⟨rfl, hq₄, hql₄⟩ => ?_
  refine Walked.seq (Walked.lift _ (hbasis b₄ rotated hb₄ (by omega) hq₄).reads)
    fun basis u₅ b₅ hb₅ sb₅ ⟨rfl, hbv₅⟩ => ?_
  refine Walked.seq (Walked.lift _ (Checked.ofReplay (addEach_replay st.glued hb₅ (fun _ e => by cases e)
      fun g hg q hq sq => ?_)
      fun w base => addEach_reads w base (fun g => atPoint_raw w base g point) st.glued _).reads)
    fun sm u₆ b₆ hb₆ sb₆ ⟨rfl, hsm₆⟩ => ?_
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hb.glued g hg
    have sq' : s.values.size ≤ q.values.size := by omega
    exact atPoint_replay hq g _ (valBound_grow h₁ sq') (listBound_grow h₂ sq')
      (fun c hc => listBound_grow (h₃ c hc) sq') (listBound_grow h₄ sq')
      (listBound_grow hp₃ (by omega)) (by rw [List.length_drop, hpl₃, ← hhigh]; omega)
  refine Walked.seq (Walked.lift _ (Checked.ofReplay (add_replay hb₆ basis sm (valBound_grow hbv₅ (by omega)) hsm₆)
    fun w base => Emits.reads (add_emits w base.oneExt basis sm))) fun weight u₇ b₇ hb₇ sb₇ ⟨rfl, hwt₇⟩ => ?_
  refine Walked.seq (Walked.lift _ (Checked.ofReplay (multilinearEval_replay hb₇ st.residual tail
    (listBound_grow hb.residual.1 (by omega)) (listBound_grow htail₂ (by omega))
    (by rw [hb.residual.2, hlen₂, List.length_map]))
    fun w base => multilinearEval_reads w base.oneExt base.zeroExt st.residual tail))
    fun me u₈ b₈ hb₈ sb₈ ⟨rfl, hme₈⟩ => ?_
  refine Walked.seq (Walked.lift _ (Checked.ofReplay (mul_replay hb₈ weight me (valBound_grow hwt₇ (by omega)) hme₈)
    fun w base => mul_reads w base.oneExt base.zeroExt weight me)) fun pr u₉ b₉ hb₉ sb₉ ⟨rfl, hpr₉⟩ => ?_
  rw [← bind_pure (liftM (pr.assertEq claim) : Walk Unit)]
  refine Walked.seq (Walked.lift _ (Checked.assertEq hb₉ hpr₉ (valBound_grow hclaim₂ (by omega))))
    fun _ u₁₀ b₁₀ hb₁₀ sb₁₀ ⟨rfl, _⟩ => ?_
  refine Walked.pure hb₁₀ _ (hr₂.grow (by omega))
    fun w base hassert hpr hme hwt hglued hbasis' hrotated hpoint hsum hchecks c last hL hM G hG roots => ?_
  dsimp only at hpr hme hwt hglued hbasis' hrotated hpoint hsum ⊢
  obtain ⟨nonempty, hsum2, hlogN, -, hmu⟩ := LadderReads.facts shape htop hL
  obtain ⟨r, hr, hc⟩ := hL.rate
  have bits : ∀ x ∈ opening.ladder.rounds.map fun sel => (sel, (none : Option Val)),
      eval w x.1 = 0 ∨ eval w x.1 = 1 := by
    intro x hx
    obtain ⟨sel, hsel, rfl⟩ := List.mem_map.mp hx
    have hone : eval w sel ∈ ones opening.ladder.rounds.length (c.logN - c.folds.sum) :=
      hL.rounds ▸ List.mem_map_of_mem hsel
    obtain ⟨j, -, hj⟩ := List.mem_map.mp hone
    dsimp only
    rw [← hj]
    split <;> simp
  obtain ⟨-, hrun⟩ := hsum bits
  rw [stockRounds_ones hL.rounds hmu] at hrun
  obtain ⟨stail, hstl, htail, hsc⟩ := BackRunU.window (hrun roots)
  have halpha : last.state.alphas.length = c.folds.sum := by
    rw [hM.alphas, List.length_map, List.length_take, Nat.min_eq_left hM.length]
  unfold stockLastTail
  dsimp only
  rw [halpha]
  refine BackRunU.require ?_ ?_
  · rw [List.all_eq_true]
    rintro ⟨q, row⟩ hm
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨hq, hrow⟩ := List.getElem?_zip_eq_some.mp hj
    obtain ⟨v, cs, hv, hcs, hval, n, extra, hn, hcoords⟩ := hM.queries j q row hq hrow
    obtain ⟨y, hy, hyv⟩ := hchecks (v, cs) (List.mem_iff_getElem?.mpr ⟨j, List.getElem?_zip_eq_some.mpr ⟨hv, hcs⟩⟩)
    obtain ⟨k, hk⟩ := hM.residual
    have hW : ((subspaceAt n (K.ofBits q)).take (c.logN - c.folds.sum) ++ extra).length =
        opening.ladder.rounds.length := by
      rw [← (hb.normalized.1 cs (List.mem_of_getElem? hcs)).2, ← List.length_map (f := eval w), hcoords,
        List.length_map]
    have hnovel := hy _ (novelEval_readsAt w base st.residual cs _ hcoords (by rw [hW]; exact hb.residual.2))
    rw [hk, novelEval_pad hn _ _ k extra hM.folded] at hnovel
    have hidx : (c.folds.length - 1 = 0) = (c.folds.length = 1) :=
      propext (by have := List.length_pos_iff.mpr nonempty; omega)
    simp only [hidx, decide_eq_true_eq]
    rw [← hval, ← hyv, hnovel]
  · rw [hM.claim]
    refine BackRunU.then hsc ?_
    dsimp only
    rw [VerifierProgram.require, ite_eq_left ?_]
    · exact BackRunU.pure w _ roots ()
    have hylen : (last.state.alphas ++ stail).length = c.logN := by
      rw [List.length_append, halpha, hstl]
      omega
    have hf0 : c.folds[0]! < c.logN := by
      obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil nonempty
      have : c.folds[0]! ≤ c.folds.sum := by rw [hal]; simp
      omega
    have hcand : (st.folds.take c.folds.sum ++ tail.take (c.logN - c.folds.sum)).map (eval w) =
        last.state.alphas ++ stail := by
      rw [List.map_append, ← hM.alphas, List.map_take, htail, ← hstl, List.take_left]
    have hcandLen : (st.folds.take c.folds.sum ++ tail.take (c.logN - c.folds.sum)).length = c.logN := by
      rw [← List.length_map (f := eval w), hcand, hylen]
    have hP := hpoint c.logN r c hL.stack hr hc (by rw [hcandLen, ← hhigh]; exact hlogN)
    rw [hcand] at hP
    have hR := hrotated c.logN r c hL.stack hr hc
    rw [rotateLeft_of_lt (by rw [hcandLen]; exact hf0), List.map_append, List.map_drop, List.map_take, hcand] at hR
    have hRP := hR (by rw [List.length_append, List.length_drop, List.length_take, hcandLen, ← hhigh]; omega)
    have hbv := hbasis'.2 _
      (hG _ _ hRP (by rw [List.length_append, List.length_drop, List.length_take, hylen]; omega) hql₄)
    have hsv := hglued.2 _ (hM.glued point _ hP hylen)
    have hfold : ∀ (l : List GluedClaim) (a : E), l.foldl (fun acc g => acc + g.scalar *
        g.weightAt ((last.state.alphas ++ stail).drop g.foldStart)) a =
        a + (l.map fun g => g.scalar * g.weightAt ((last.state.alphas ++ stail).drop g.foldStart)).sum := by
      intro l
      induction l with
      | nil => intro; simp
      | cons g l ih => intro a; simp [ih, add_assoc]
    obtain ⟨k, hk⟩ := hM.residual
    have hk' : k = 2 ^ (stail.length + (opening.ladder.rounds.length - (c.logN - c.folds.sum))) -
        2 ^ stail.length := by
      have := congrArg List.length hk
      rw [List.length_map, hb.residual.2, List.length_append, hM.folded, List.length_replicate] at this
      rw [hstl, Nat.add_sub_cancel' hmu]
      omega
    rw [hfold, ← hbv, ← hsv, ← hwt, ← hassert, hpr, hme, hk, htail, hk',
      multilinearEval_append_zeros _ _ _ (by rw [hM.folded, hstl])]

end VerifierCircuit.Proof
