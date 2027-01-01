module

public import VerifierCircuit.Proof.WhirLevelUKept
public import VerifierCircuit.Proof.WhirLevelUStock
public import VerifierCircuit.Proof.RingSwitchWalk
import Mathlib.Tactic.Ring
import Batteries.Control.Lemmas

/-! # The switched steps of a level

The fold rounds of a level are a switched sumcheck with one selector (`foldRounds_eq`). The branch of the last level
reads the residual blocks under their mask, grinds and samples (`residualStep_kept`). The branch of another level reads
the next root, the OOD samples under their mask and the OOD value, grinds and samples (`nextStep_kept`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- The fold rounds of a level, a loop over the rounds with the claim and the folds, are the switched sumcheck. -/
theorem foldRounds_eq (sel claim : Val) (folds : List Val) (n : Nat) :
    (forIn [:n] (claim, folds) fun (_ : Nat) (s : Val × List Val) => do
        let x ← Transcript.switched sel (Val.constant 0, s.1) do
          let message ← Transcript.sumcheckRoundPoly 3 s.1 none
          let alpha ← Transcript.sample
          return (alpha, ← polyEval message alpha)
        pure (ForInStep.yield (x.2, s.2 ++ [x.1])) : Walk (Val × List Val)) =
      (do
        let r ← Universal.switchedSumcheck claim 3 (List.replicate n (sel, none))
        pure (r.2, folds ++ r.1)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  suffices h : ∀ (l : List Nat) (claim : Val) (folds : List Val),
      (forIn l (claim, folds) fun (_ : Nat) (s : Val × List Val) => do
        let x ← Transcript.switched sel (Val.constant 0, s.1) (sumcheckRound 3 s.1 none)
        pure (ForInStep.yield (x.2, s.2 ++ [x.1])) : Walk (Val × List Val)) =
      (do
        let r ← Universal.switchedSumcheck claim 3 (List.replicate l.length (sel, none))
        pure (r.2, folds ++ r.1)) by
    have range : List.range' [:n].start [:n].size [:n].step = List.range' 0 n := by simp
    have := h (List.range' 0 n) claim folds
    simp only [List.length_range'] at this
    rw [range]
    exact this
  intro l
  induction l with
  | nil => intro claim folds; simp [switchedSumcheck_nil]
  | cons a l ih =>
    intro claim folds
    simp only [List.forIn_cons, List.length_cons, List.replicate_succ, switchedSumcheck_cons, bind_assoc, pure_bind,
      ih, List.append_assoc, List.singleton_append]

/-- Stock sumcheck rounds that are all off pass the claim with zero challenges. -/
theorem switchedStock_allOff (claim : E) (count n : Nat) :
    switchedStock claim count (List.replicate n (false, none)) = Pure.pure (List.replicate n 0, claim) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, switchedStock, Bool.false_eq_true, ↓reduceIte]
    change (switchedStock claim count (List.replicate n (false, none)) >>= fun y =>
      Pure.pure ((0 : E) :: y.1, y.2)) = _
    rw [ih]
    rfl

/-- The fold rounds read as the stock sumcheck where the selector reads one, and as zero challenges with the claim
kept where it reads zero. -/
theorem foldRounds_kept {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (sel claim : Val)
    (folds : List Val) (n : Nat) (hsel : ValBound sel s) (hc : ValBound claim s) :
    Checked s ((do
        let r ← Universal.switchedSumcheck claim 3 (List.replicate n (sel, none))
        pure (r.2, folds ++ r.1) : Walk (Val × List Val)).run t)
      (fun r b => Ready r.2 b ∧ ValBound r.1.1 b ∧ ∃ pt, r.1.2 = folds ++ pt ∧ ListBound pt b ∧ pt.length = n)
      (fun w r => (eval w sel = 0 ∨ eval w sel = 1) → ∀ roots, BackRunU w t r.2 roots [] []
        (if eval w sel = 1 then LeanVM.Protocol.Verifier.sumcheck (eval w claim) 3 (List.replicate n none)
          else Pure.pure (List.replicate n 0, eval w claim))
        (((r.1.2.drop folds.length).map (eval w)), eval w r.1.1)) := by
  rw [StateT.run_bind]
  refine Checked.seq (Checked.withFact (CheckedAtU.checked fun w base => switchedSumcheck_at hs ht base claim hc 3
    (List.replicate n (sel, none)) fun r hr => by
      obtain rfl := List.eq_of_mem_replicate hr
      exact ⟨hsel, fun x hx => nomatch hx⟩) (F := fun r _ => r.1.1.length = n) fun {a _} run => by
        obtain ⟨⟨pt, y⟩, u⟩ := a
        simpa using switchedSumcheck_length _ _ _ run)
    fun ⟨⟨pt, y⟩, u⟩ b hb sb ⟨⟨hu, hpt, hy⟩, hlen⟩ => ?_
  refine Checked.pure hb ⟨hu, hy, pt, rfl, hpt, hlen⟩ fun w _ h bool roots => ?_
  obtain ⟨-, run⟩ := h fun r hr => by
    obtain rfl := List.eq_of_mem_replicate hr
    exact bool
  have rounds : stockRounds w (List.replicate n (sel, none)) =
      List.replicate n (decide (eval w sel = 1), none) := by
    simp [stockRounds, List.map_replicate]
  simp only [List.drop_left', rounds] at run ⊢
  rcases bool with zero | one
  · have ne : eval w sel ≠ 1 := by rw [zero]; exact zero_ne_one
    simp only [ne, decide_false, ↓reduceIte, switchedStock_allOff] at run ⊢
    exact run roots
  · have stock := switchedStock_ones (eval w claim) 3 (List.replicate n none)
    simp only [List.map_replicate] at stock
    simp only [one, decide_true, ↓reduceIte, stock] at run ⊢
    exact run roots

private theorem keepsUnits_grindCheckIf (sel : Val) (n : Nat) : KeepsUnits (Transcript.grindCheckIf sel n) := by
  unfold Transcript.grindCheckIf
  split
  · exact KeepsUnits.grindCheck n
  by_cases ok : n ≤ 64
  · simp only [ok, guard_true, pure_bind]
    refine KeepsUnits.next.bind fun nonce => ⟨fun {s b t u a} run => ?_⟩
    simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, StateT.run_set, pure_bind, bind_assoc] at run
    obtain ⟨⟨⟨x, sp⟩, c⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨bs, c'⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨⟨_, v⟩, c''⟩, loop, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    obtain ⟨units, reads, front⟩ := (KeepsUnits.forIn (fun _ _ => (KeepsUnits.lift _).bind fun _ =>
      KeepsUnits.pure _) _ _).run loop
    exact ⟨units, reads, front⟩
  · exact ⟨fun run => by simp [ok, Option.failure_eq_none] at run⟩

/-- `grindCheckIf` reads as the stock grind where its selector reads one. -/
theorem grindCheckIf_back {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {sel : Val}
    (hsel : ValBound sel s) (n : Nat) :
    Checked s ((Transcript.grindCheckIf sel n).run t) (fun r b => SpongeBound r.2.sponge b)
      (fun w r => eval w sel = 1 → ∀ roots, BackRunU w t r.2 roots [] [] (VerifierProgram.grindProofOfWork n) ()) := by
  constructor
  intro ⟨x, u⟩ b run
  obtain ⟨hb, sb, hp, law⟩ := (grindCheckIf_checked hs ht hsel n).check run
  exact ⟨hb, sb, hp, fun w base holds => (law w base holds).imp_right fun h one roots =>
    BackRunU.ofFront ((h one).toU ((keepsUnits_grindCheckIf sel n).run run).1) roots⟩

theorem sample_back {s : Builder} {t : Transcript} (hs : Allocated s) (ht : SpongeBound t.sponge s) :
    Checked s (Transcript.sample.run t) (fun r b => ValBound r.1 b ∧ Ready r.2 b)
      (fun w r => ∀ roots, BackRunU w t r.2 roots [] [] VerifierProgram.sampleChallenge (eval w r.1)) :=
  (CheckedWalk.ofStage (sample_stage hs ht) fun w h => sample_stock w h.zero h.one).back KeepsUnits.sample

theorem nextScalar_back {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) :
    Checked s (Transcript.nextScalar.run t) (fun r b => ValBound r.1 b ∧ Ready r.2 b)
      (fun w r => ∀ roots, BackRunU w t r.2 roots [] [] VerifierProgram.readScalar (eval w r.1)) :=
  (CheckedWalk.ofStage (nextScalar_stage hs ht) fun w h => nextScalar_stock w h.zero h.oneExt).back
    KeepsUnits.nextScalar

private theorem readScalars_add (a b : Nat) {β : Type} (k : List E → VerifierProgram β) :
    VerifierProgram.readScalars (a + b) >>= k =
      VerifierProgram.readScalars a >>= fun x => VerifierProgram.readScalars b >>= fun y => k (x ++ y) := by
  induction a generalizing k with
  | zero => simp only [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [VerifierProgram.readScalars, VerifierProgram.bind_assoc']
    congr 1
    funext x
    exact ih fun xs => k (x :: xs)

/-- `m` reads of four scalars are a read of `4 m` scalars. -/
theorem repeat_readScalars {β : Type} (m : Nat) (k : List E → VerifierProgram β) :
    (repeatProgram (VerifierProgram.readScalars 4) m >>= fun xss => k xss.flatten) =
      VerifierProgram.readScalars (4 * m) >>= k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 + 4 * m by ring, readScalars_add]
    simp only [repeatProgram, VerifierProgram.bind_assoc']
    congr 1
    funext x
    rw [← ih]
    rfl

theorem sampleChallenges_repeat (m : Nat) :
    VerifierProgram.sampleChallenges m = repeatProgram VerifierProgram.sampleChallenge m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [VerifierProgram.sampleChallenges, repeatProgram, ih]

/-- The reads of four scalars, with their count. -/
theorem nextScalars_four {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) :
    Checked s ((Transcript.nextScalars 4).run t) (fun r b => (r.1.length = 4 ∧ ∀ x ∈ r.1, ValBound x b) ∧ Ready r.2 b)
      (fun w r => ∀ roots, BackRunU w t r.2 roots [] [] (VerifierProgram.readScalars 4) (r.1.map (eval w))) :=
  (Checked.withFact ((CheckedWalk.ofStage (nextScalars_stage hs ht 4) fun w h => nextScalars_stock w h 4).back
    (KeepsUnits.nextScalars 4)) (F := fun r _ => r.1.length = 4) fun {a _} run => by
      obtain ⟨xs, u⟩ := a
      simpa using walkMapM_length _ _ _ _ run).imp
    (fun _ _ _ _ ⟨⟨h, r⟩, l⟩ => ⟨⟨l, h⟩, r⟩) fun _ _ _ h => h

/-- The step of the last level's branch: the residual blocks under their mask, the grind and the first query
sample. -/
def residualStep (sel : Val) (blocks : List Val) : Walk (List Val × Val) := do
  let residual ← blocks.mapM fun block =>
    Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)
  Transcript.grindCheckIf sel LeanVM.Parameters.Whir.queryGrindingBits
  let first ← Transcript.sample
  pure (residual.flatten, first)

/-- The stock read of the residual in `m` blocks of four, the grind and the first query sample. -/
def stockResidual (m : Nat) : VerifierProgram (List E × E) := do
  let folded ← VerifierProgram.readScalars (4 * m)
  VerifierProgram.grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits
  let first ← VerifierProgram.sampleChallenge
  Pure.pure (folded, first)

private theorem take_flatten {α : Type} (n : Nat) : ∀ (m : Nat) (xss : List (List α)),
    (∀ xs ∈ xss, xs.length = n) → xss.flatten.take (n * m) = (xss.take m).flatten
  | 0, _, _ => by simp
  | _ + 1, [], _ => by simp
  | m + 1, xs :: xss, h => by
    have hx : xs.length = n := h xs (by simp)
    rw [List.flatten_cons, List.take_succ_cons, List.flatten_cons, show n * (m + 1) = xs.length + n * m by
      rw [hx, Nat.mul_succ, Nat.add_comm], List.take_length_add_append,
      take_flatten n m xss fun ys hy => h ys (by simp [hy])]

theorem residualStep_kept {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {sel : Val}
    {blocks : List Val} (hsel : ValBound sel s) (hb : ListBound blocks s) :
    Checked s ((residualStep sel blocks).run t)
      (fun r b => ((r.1.1.length = 4 * blocks.length ∧ ∀ x ∈ r.1.1, ValBound x b) ∧ ValBound r.1.2 b) ∧ Ready r.2 b)
      (fun w r => eval w sel = 1 → ∀ m, m ≤ blocks.length ∧ blocks.map (eval w) = ones blocks.length m →
        (r.1.1.map (eval w)).drop (4 * m) = List.replicate (4 * (blocks.length - m)) 0 ∧
        ∀ roots, BackRunU w t r.2 roots [] [] (stockResidual m) ((r.1.1.map (eval w)).take (4 * m), eval w r.1.2)) := by
  unfold residualStep
  rw [StateT.run_bind]
  refine Checked.seq (switchedMasks_back (MuxChecked.list MuxChecked.val 4) (KeepsUnits.nextScalars 4).appends
    nextScalars_four blocks hs ht hb ⟨by simp, fun x hx => by
      obtain rfl := List.eq_of_mem_replicate hx
      exact constant_bound _ _⟩) fun ⟨res, u⟩ b hb' sb ⟨⟨hl, hres⟩, hu⟩ => ?_
  rw [StateT.run_bind]
  refine Checked.seq (grindCheckIf_back hb' hu (valBound_grow hsel sb) _) fun ⟨_, u₁⟩ c hc bc hsp => ?_
  rw [StateT.run_bind]
  refine Checked.seq (sample_back hc hsp) fun ⟨x, u₂⟩ d hd cd ⟨hx, hu₂⟩ => ?_
  have lengths : res.map List.length = List.replicate blocks.length 4 := by
    rw [List.map_congr_left (g := fun _ => 4) fun x hx => (hres x hx).1, List.map_const', hl]
  refine Checked.pure hd ⟨⟨⟨by simp [List.length_flatten, lengths, mul_comm], ?_⟩, hx⟩, hu₂⟩
    fun w _ hsample hgrind hmask one m ⟨hm, reads⟩ => ?_
  · intro y hy
    obtain ⟨xs, hxs, hy⟩ := List.mem_flatten.mp hy
    exact valBound_grow ((hres xs hxs).2 y hy) (bc.trans cd)
  obtain ⟨drop, run⟩ := hmask m hm reads
  have fours : ∀ xs ∈ res.map (List.map (eval w)), xs.length = 4 := by
    intro xs hxs
    obtain ⟨ys, hys, rfl⟩ := List.mem_map.mp hxs
    simpa using (hres ys hys).1
  have keep : (List.replicate 4 (Val.constant 0)).map (eval w) = List.replicate 4 0 := by simp
  rw [keep] at drop
  have split := List.take_append_drop m (res.map (List.map (eval w)))
  rw [← List.map_take, ← List.map_drop, drop] at split
  have flat : res.flatten.map (eval w) =
      ((res.take m).map (List.map (eval w))).flatten ++ List.replicate (4 * (blocks.length - m)) 0 := by
    rw [List.map_flatten, ← split, List.flatten_append, List.flatten_replicate_replicate, Nat.mul_comm]
  have front : (res.flatten.map (eval w)).take (4 * m) = ((res.take m).map (List.map (eval w))).flatten := by
    rw [List.map_flatten, take_flatten 4 m _ fours, List.map_take]
  have length : (((res.take m).map (List.map (eval w))).flatten).length = 4 * m := by
    rw [← front, List.length_take, List.length_map, List.length_flatten, lengths]
    simpa [Nat.mul_comm] using hm
  refine ⟨by rw [flat, List.drop_left' length], fun roots => ?_⟩
  rw [front, stockResidual, ← repeat_readScalars]
  refine (run roots).then ?_
  refine (hgrind one roots).then ?_
  refine (hsample roots).then ?_
  exact BackRunU.pure w u₂ roots _

/-- A digest read as a run that adds its root. -/
theorem nextDigest_back {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) :
    Checked s (Transcript.nextDigest.run t) (fun r b => Bounded r.1 b ∧ Ready r.2 b)
      (fun w r => ∀ roots height width, BackRunU w t r.2 roots [(r.1.map w, height, width)] []
        (VerifierProgram.readCommitment height width) ()) := by
  constructor
  intro ⟨d, u⟩ b run
  obtain ⟨hb, sb, ⟨hu, hd⟩, law⟩ := (nextDigest_checked hs ht).check run
  refine ⟨hb, sb, ⟨hd, hu⟩, fun w base holds => (law w base holds).imp_right fun ⟨front, stock⟩ roots h width row => ?_⟩
  refine ⟨d.toList, [], front, by simp [(KeepsUnits.nextDigest.run run).1], by simp, fun rest log => ?_⟩
  simpa [activeWords_nil] using stock h width row rest roots log

/-- The step of another level's branch: the next root, the OOD samples under their mask, the OOD value, the grind and
the first query sample. -/
def nextStep (sel : Val) (ood : List Val) : Walk ((Digest × List Val) × Val × Val) := do
  let root ← Transcript.nextDigest
  let ood ← ood.mapM fun sample => Transcript.switched sample (Val.constant 0) Transcript.sample
  let value ← Transcript.nextScalar
  Transcript.grindCheckIf sel LeanVM.Parameters.Whir.queryGrindingBits
  let first ← Transcript.sample
  pure ((root, ood), value, first)

/-- The stock read of the next commitment, `m` OOD samples, the OOD value, the grind and the first query
sample. -/
def stockNext (height width row m : Nat) : VerifierProgram (List E × E × E) := do
  VerifierProgram.readCommitment height width
  let ood ← VerifierProgram.sampleChallenges m
  let value ← VerifierProgram.readScalar
  VerifierProgram.grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits
  let first ← VerifierProgram.sampleChallenge
  Pure.pure (ood, value, first)

theorem nextStep_kept {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {sel : Val}
    {ood : List Val} (hsel : ValBound sel s) (hood : ListBound ood s) :
    Checked s ((nextStep sel ood).run t)
      (fun r b => ((Bounded r.1.1.1 b ∧ (r.1.1.2.length = ood.length ∧ ∀ x ∈ r.1.1.2, ValBound x b)) ∧
        (ValBound r.1.2.1 b ∧ ValBound r.1.2.2 b)) ∧ Ready r.2 b)
      (fun w r => eval w sel = 1 → ∀ j : Nat × Nat × Nat × Nat, j.1 ≤ ood.length ∧
        ood.map (eval w) = ones ood.length j.1 → (r.1.1.2.map (eval w)).drop j.1 = List.replicate (ood.length - j.1) 0 ∧
        ∀ roots, BackRunU w t r.2 roots [(r.1.1.1.map w, j.2.1, j.2.2.1, j.2.2.2)] []
          (stockNext j.2.1 j.2.2.1 j.2.2.2 j.1) ((r.1.1.2.map (eval w)).take j.1, eval w r.1.2.1, eval w r.1.2.2)) := by
  unfold nextStep
  rw [StateT.run_bind]
  refine Checked.seq (nextDigest_back hs ht) fun ⟨root, u₁⟩ b₁ hb₁ sb₁ ⟨hroot, hu₁⟩ => ?_
  rw [StateT.run_bind]
  refine Checked.seq (switchedMasks_back MuxChecked.val KeepsUnits.sample.appends
    (fun hs ht => sample_back hs ht.1) ood hb₁ hu₁ (fun x hx => valBound_grow (hood x hx) sb₁) (constant_bound _ _))
    fun ⟨oods, u₂⟩ b₂ hb₂ sb₂ ⟨⟨hl, hoods⟩, hu₂⟩ => ?_
  rw [StateT.run_bind]
  refine Checked.seq (nextScalar_back hb₂ hu₂) fun ⟨v, u₃⟩ b₃ hb₃ sb₃ ⟨hv, hu₃⟩ => ?_
  rw [StateT.run_bind]
  refine Checked.seq (grindCheckIf_back hb₃ hu₃ (valBound_grow hsel (sb₁.trans (sb₂.trans sb₃))) _)
    fun ⟨_, u₄⟩ b₄ hb₄ sb₄ hsp => ?_
  rw [StateT.run_bind]
  refine Checked.seq (sample_back hb₄ hsp) fun ⟨x, u₅⟩ b₅ hb₅ sb₅ ⟨hx, hu₅⟩ => ?_
  refine Checked.pure hb₅ ⟨⟨⟨fun i hi => Nat.lt_of_lt_of_le (hroot i hi) (by omega), hl,
      fun y hy => valBound_grow (hoods y hy) (by omega)⟩, valBound_grow hv (by omega), hx⟩, hu₅⟩
    fun w _ hsample hgrind hvalue hmask hdigest one j ⟨hm, reads⟩ => ?_
  obtain ⟨drop, run⟩ := hmask j.1 hm reads
  rw [eval_constant] at drop
  refine ⟨by rw [← List.map_drop, drop], fun roots => ?_⟩
  rw [stockNext, sampleChallenges_repeat, ← List.map_take]
  simpa using (hdigest roots j.2.1 j.2.2.1 j.2.2.2).bind (k := fun _ =>
      repeatProgram VerifierProgram.sampleChallenge j.1 >>= fun xs => VerifierProgram.readScalar >>= fun value =>
        VerifierProgram.grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits >>= fun _ =>
          VerifierProgram.sampleChallenge >>= fun first => Pure.pure (xs, value, first))
    ((run _).then ((hvalue _).then ((hgrind one _).then ((hsample _).then (BackRunU.pure w u₅ _ _)))))

theorem Appends.mapM {α β : Type} {f : α → Walk β} (h : ∀ a, Appends (f a)) :
    ∀ xs : List α, Appends (xs.mapM f)
  | [] => Appends.pure _
  | x :: xs => by
    rw [List.mapM_cons]
    exact (h x).bind fun _ => (Appends.mapM h xs).bind fun _ => Appends.pure _

theorem Appends.residualStep (sel : Val) (blocks : List Val) : Appends (residualStep sel blocks) :=
  (Appends.mapM (fun _ => (KeepsUnits.nextScalars 4).appends.switched _ _) blocks).bind fun _ =>
    (keepsUnits_grindCheckIf sel _).appends.bind fun _ => KeepsUnits.sample.appends.bind fun _ => Appends.pure _

theorem Appends.nextStep (sel : Val) (ood : List Val) : Appends (nextStep sel ood) :=
  KeepsUnits.nextDigest.appends.bind fun _ =>
    (Appends.mapM (fun _ => KeepsUnits.sample.appends.switched _ _) ood).bind fun _ =>
      KeepsUnits.nextScalar.appends.bind fun _ => (keepsUnits_grindCheckIf sel _).appends.bind fun _ =>
        KeepsUnits.sample.appends.bind fun _ => Appends.pure _

end VerifierCircuit.Proof
