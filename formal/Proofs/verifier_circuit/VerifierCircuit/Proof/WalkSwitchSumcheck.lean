module

public import VerifierCircuit.Proof.WalkSwitch
public import VerifierCircuit.Proof.WalkRoundAllocation
public import Spec.VerifierCircuit.Universal.Transcript

/-! # The switched sumcheck

`switchedStock` is the stock sumcheck over the rounds that are on, with the challenge zero at each round that is off
(`switchedStock_spread`). A satisfying assignment with boolean selectors reads `Universal.switchedSumcheck` as this
program (`switchedSumcheck_at`). It records from a sponge with no pending value (`switchedSumcheck_stage`), and its
point has one coordinate for each round (`switchedSumcheck_length`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- One round of the stock sumcheck. It gives the challenge and the next claim. -/
def roundStock (count : Nat) (claim : E) (eq : Option E) : VerifierProgram (E × E) := do
  let message ← LeanVM.Protocol.Verifier.sumcheckRoundPoly count claim eq
  let r ← VerifierProgram.sampleChallenge
  pure (r, LeanVM.Protocol.Verifier.polyEval message r)

/-- The stock sumcheck over the rounds that are on. A round that is off has the challenge zero and passes the
claim. -/
def switchedStock (claim : E) (count : Nat) : List (Bool × Option E) → VerifierProgram (List E × E)
  | [] => pure ([], claim)
  | (on, eq) :: rounds => do
    let (r, c) ← if on then roundStock count claim eq else pure (0, claim)
    let (pt, y) ← switchedStock c count rounds
    pure (r :: pt, y)

/-- The challenges of the rounds that are on, in order, and zero at each round that is off. -/
def spread : List Bool → List E → List E
  | [], _ => []
  | true :: ons, xs => xs.headD 0 :: spread ons xs.tail
  | false :: ons, xs => 0 :: spread ons xs

/-- The stock rounds of `Universal.switchedSumcheck` at an assignment. -/
def stockRounds (w : Word → UInt64) (rounds : List (Val × Option Val)) : List (Bool × Option E) :=
  rounds.map fun r => (decide (eval w r.1 = 1), r.2.map (eval w))

/-- One round of `Universal.switchedSumcheck` where its selector is one. -/
def sumcheckRound (count : Nat) (claim : Val) (eq : Option Val) : Walk (Val × Val) := do
  let cs ← Transcript.sumcheckRoundPoly count claim eq
  let r ← Transcript.sample
  return (r, ← polyEval cs r)

/-- The bind of verifier programs is associative. -/
theorem program_bind_assoc {α β γ : Type} (p : VerifierProgram α) (f : α → VerifierProgram β)
    (g : β → VerifierProgram γ) : (p >>= f) >>= g = p >>= fun x => f x >>= g := by
  change (p.bind f).bind g = p.bind _
  induction p <;> simp [VerifierProgram.bind, *]
  rfl

theorem switchedStock_spread (claim : E) (count : Nat) (rounds : List (Bool × Option E)) :
    switchedStock claim count rounds = (do
      let (pt, y) ← LeanVM.Protocol.Verifier.sumcheck claim count ((rounds.filter (·.1)).map (·.2))
      pure (spread (rounds.map (·.1)) pt, y)) := by
  induction rounds generalizing claim with
  | nil => rfl
  | cons round rounds ih =>
    obtain ⟨on, eq⟩ := round
    cases on with
    | true =>
      simp only [switchedStock, roundStock, ↓reduceIte, List.filter_cons_of_pos, List.map_cons,
        LeanVM.Protocol.Verifier.sumcheck, program_bind_assoc, ih]
      rfl
    | false =>
      simp only [switchedStock, Bool.false_eq_true, ↓reduceIte, List.filter_cons_of_neg, List.map_cons,
        program_bind_assoc, ih, not_false_eq_true]
      rfl

private theorem spread_off (a : Nat) (ons : List Bool) (xs : List E) :
    spread (List.replicate a false ++ ons) xs = List.replicate a 0 ++ spread ons xs := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.replicate_succ, spread, ih]

private theorem spread_on (pt rest : List E) (ons : List Bool) :
    spread (List.replicate pt.length true ++ ons) (pt ++ rest) = pt ++ spread ons rest := by
  induction pt with
  | nil => rfl
  | cons x pt ih => simp [List.replicate_succ, spread, ih]

/-- Rounds that are off, then on, then off give the challenges of the rounds that are on between zeros. -/
theorem spread_window (a b : Nat) (pt : List E) :
    spread (List.replicate a false ++ List.replicate pt.length true ++ List.replicate b false) pt =
      List.replicate a 0 ++ pt ++ List.replicate b 0 := by
  have on := spread_on pt [] (List.replicate b false)
  rw [List.append_nil] at on
  have off : spread (List.replicate b false) [] = List.replicate b (0 : E) := by
    simpa [spread] using spread_off b [] []
  rw [List.append_assoc, spread_off, on, off, List.append_assoc]

private def switchedRounds (count : Nat) : List (Val × Option Val) → Val → Walk (List Val × Val)
  | [], c => pure ([], c)
  | (sel, eq) :: rounds, c => do
    let (r, next) ← Transcript.switched sel (Val.constant 0, c) (sumcheckRound count c eq)
    let (pt, y) ← switchedRounds count rounds next
    pure (r :: pt, y)

private theorem switchedRounds_loop (count : Nat) (rounds : List (Val × Option Val)) (claim : Val)
    (point : Array Val) :
    (do
      let s ← forIn rounds (claim, point) fun (x : Val × Option Val) (s : Val × Array Val) =>
        match x with
        | (sel, eq) => do
          let y ← Transcript.switched sel (Val.constant 0, s.1) (sumcheckRound count s.1 eq)
          match y with
          | (challenge, next) => pure (ForInStep.yield (next, s.2.push challenge))
      pure (s.2.toList, s.1) : Walk _) =
      (do let (xs, v) ← switchedRounds count rounds claim; pure (point.toList ++ xs, v)) := by
  induction rounds generalizing claim point with
  | nil => simp [switchedRounds]
  | cons r rounds ih =>
    obtain ⟨sel, eq⟩ := r
    simp only [List.forIn_cons, switchedRounds, bind_assoc]
    congr 1
    funext y
    obtain ⟨c, n⟩ := y
    simp only [pure_bind]
    rw [ih]
    simp

theorem switchedSumcheck_cons (claim : Val) (count : Nat) (sel : Val) (eq : Option Val)
    (rounds : List (Val × Option Val)) :
    Universal.switchedSumcheck claim count ((sel, eq) :: rounds) = (do
      let (r, c) ← Transcript.switched sel (Val.constant 0, claim) (sumcheckRound count claim eq)
      let (pt, y) ← Universal.switchedSumcheck c count rounds
      pure (r :: pt, y)) := by
  have same (c : Val) (rs : List (Val × Option Val)) :
    Universal.switchedSumcheck c count rs = switchedRounds count rs c := by
    change (do
      let s ← forIn rs (c, #[]) fun (x : Val × Option Val) (s : Val × Array Val) =>
        match x with
        | (sel, eq) => do
          let y ← Transcript.switched sel (Val.constant 0, s.1) (sumcheckRound count s.1 eq)
          match y with
          | (challenge, next) => pure (ForInStep.yield (next, s.2.push challenge))
      pure (s.2.toList, s.1) : Walk _) = _
    rw [switchedRounds_loop]
    simp
  simp only [same, switchedRounds]

theorem KeepsUnits.sumcheckRound (count : Nat) (claim : Val) (eq : Option Val) :
    KeepsUnits (sumcheckRound count claim eq) :=
  (KeepsUnits.sumcheckRoundPoly _ _ _).bind fun _ => KeepsUnits.sample.bind fun _ =>
    (KeepsUnits.lift _).bind fun _ => KeepsUnits.pure _

private theorem sponge_sample_pending {p q : Spec.VerifierCircuit.Sponge} {s t : Builder} {v : Val}
    (ground : p.ground = none) (run : p.sample.run s = some ((v, q), t)) : q.pending = [] := by
  simp only [Spec.VerifierCircuit.Sponge.sample, ground] at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨d, s₁⟩, hd, run⟩ := Option.bind_eq_some_iff.mp run
  rw [StateT.run_bind] at run
  obtain ⟨⟨c, s₂⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  simp only [Spec.VerifierCircuit.Sponge.duplex, StateT.run_bind] at hd
  obtain ⟨_, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  cases hd
  rfl

/-- A sample from a sponge with no retained challenge leaves no pending value. -/
theorem sample_empty {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) :
    EmptyStage s t Transcript.sample ValBound := by
  obtain ⟨⟨v, p⟩, b, run, hb, e, hv, hp, hg⟩ := squeeze_replay hs ht.1
  refine ⟨(v, { t with sponge := p }), b, ?_, hb, e, ⟨hp, hg⟩, hv, sponge_sample_pending ht.2 run⟩
  simp only [Transcript.sample, StateT.run_bind, StateT.run_get, StateT.run_monadLift, StateT.run_set,
    StateT.run_pure, pure_bind, bind_assoc]
  change (t.sponge.sample.run s).bind _ = _
  rw [run]
  rfl

/-- A round records and ends with no pending value. -/
theorem sumcheckRound_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (count : Nat)
    (claim : Val) (hc : ValBound claim s) (eq : Option Val) (he : ∀ x ∈ eq, ValBound x s) :
    EmptyStage s t (sumcheckRound count claim eq) (fun r b => ValBound r.1 b ∧ ValBound r.2 b) := by
  unfold EmptyStage sumcheckRound
  rw [StateT.run_bind]
  refine Replay.bind (sumcheckRoundPoly_stage hs ht count claim hc eq he) fun ⟨cs, u⟩ b hb sb ⟨hu, hcs⟩ => ?_
  rw [StateT.run_bind]
  refine Replay.bind (sample_empty hb hu) fun ⟨r, v⟩ d hd bd ⟨hv, hr, drained⟩ => ?_
  rw [StateT.run_bind]
  obtain ⟨x, e, run, he, de, hx⟩ := polyEval_replay hd cs (listBound_grow hcs bd.size) r hr
  refine ⟨((r, x), v), e, ?_, he, de, hv.lift de, ⟨hr.lift de, hx⟩, drained⟩
  simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_pure]
  change (((polyEval cs r).run d).bind fun p => some ((p.1, v), p.2)).bind _ = _
  rw [run]
  rfl

/-- A round reads as a round of the stock sumcheck. -/
theorem sumcheckRound_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {w : Word → UInt64}
    (base : BaseWords w) (count : Nat) (claim : Val) (hc : ValBound claim s) (eq : Option Val)
    (he : ∀ x ∈ eq, ValBound x s) (pre : Prop) :
    CheckedAtU w s t (sumcheckRound count claim eq) (roundStock count (eval w claim) (eq.map (eval w)))
      (fun r => (eval w r.1, eval w r.2)) (fun r b => ValBound r.1 b ∧ ValBound r.2 b) pre (fun _ => True) := by
  refine (CheckedWalk.ofStage (sumcheckRound_stage hs ht count claim hc eq he).stage
    (p := fun w => roundStock count (eval w claim) (eq.map (eval w)))
    (v := fun w r => (eval w r.1, eval w r.2)) fun w h => ?_).atU (KeepsUnits.sumcheckRound _ _ _) w base pre
  refine (sumcheckRoundPoly_stock w h count claim eq).bind fun cs => (sample_stock w h.zero h.one).bind fun r => ?_
  exact WalkReads.letValue (fun x => pure (eval w r, x)) (polyEval_reads w h cs r) fun _ => WalkReads.ret rfl

/-- A satisfying assignment with boolean selectors reads the switched sumcheck as the stock sumcheck over the rounds
whose selector reads one, with the challenge zero at each other round. -/
theorem switchedSumcheck_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    {w : Word → UInt64} (base : BaseWords w) (claim : Val) (hc : ValBound claim s) (count : Nat)
    (rounds : List (Val × Option Val)) (bounds : ∀ r ∈ rounds, ValBound r.1 s ∧ ∀ x ∈ r.2, ValBound x s) :
    CheckedAtU w s t (Universal.switchedSumcheck claim count rounds)
      (switchedStock (eval w claim) count (stockRounds w rounds))
      (fun r => (r.1.map (eval w), eval w r.2)) (fun r b => ListBound r.1 b ∧ ValBound r.2 b)
      (∀ r ∈ rounds, eval w r.1 = 0 ∨ eval w r.1 = 1) (fun _ => True) := by
  induction rounds generalizing s t claim with
  | nil => exact CheckedAtU.pure hs ht ⟨(fun _ h => nomatch h), hc⟩ fun _ => ⟨trivial, rfl⟩
  | cons round rounds ih =>
    obtain ⟨sel, eq⟩ := round
    have ⟨hsel, he⟩ := bounds (sel, eq) (by simp)
    have program : switchedStock (eval w claim) count (stockRounds w ((sel, eq) :: rounds)) =
        (if eval w sel = 1 then roundStock count (eval w claim) (eq.map (eval w))
          else pure (eval w (Val.constant 0), eval w claim)) >>= fun (r, c) =>
            switchedStock c count (stockRounds w rounds) >>= fun (pt, y) => pure (r :: pt, y) := by
      simp only [stockRounds, List.map_cons, switchedStock, decide_eq_true_eq, eval_constant]
      split <;> rfl
    rw [switchedSumcheck_cons, program]
    have head := switched_at (MuxChecked.prod MuxChecked.val MuxChecked.val) base hs ht hsel
      (keep := (Val.constant 0, claim)) ⟨(fun _ h => nomatch h), hc⟩ (post := fun _ => True)
      (sumcheckRound_at hs ht base count claim hc eq he True)
      (sumcheckRound_at (t := { t with cursor := { proof := [] }, reads := false }) hs ht base count claim hc eq he
        True)
    refine (head.weaken fun ok => ⟨trivial, ok (sel, eq) (by simp)⟩).bind fun a u b hb sb hu ⟨ha₁, ha₂⟩ => ?_
    obtain ⟨r, c⟩ := a
    refine ((ih hb hu c ha₂ fun x hx => ?_).weaken fun ⟨ok, _⟩ x hx => ok x (by simp [hx])).plainBind
      fun ⟨pt, y⟩ v d hd bd hv ⟨hpt, hy⟩ => ?_
    · exact ⟨valBound_grow (bounds x (by simp [hx])).1 sb,
        fun z hz => valBound_grow ((bounds x (by simp [hx])).2 z hz) sb⟩
    · refine CheckedAtU.pure hd hv ⟨fun z hz => ?_, hy⟩ fun _ => ⟨trivial, rfl⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact valBound_grow ha₁ bd
      · exact hpt z hz

/-- The switched sumcheck records from a sponge with no pending value and ends with none. The selection of the sponge
of a round needs the same pending tags on both branches, and a round ends with a sample. -/
theorem switchedSumcheck_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (empty : t.sponge.pending = []) (claim : Val) (hc : ValBound claim s) (count : Nat)
    (rounds : List (Val × Option Val)) (bounds : ∀ r ∈ rounds, ValBound r.1 s ∧ ∀ x ∈ r.2, ValBound x s) :
    EmptyStage s t (Universal.switchedSumcheck claim count rounds) (fun r b => ListBound r.1 b ∧ ValBound r.2 b) := by
  induction rounds generalizing s t claim with
  | nil => exact Replay.pure hs ⟨ht, ⟨(fun _ h => nomatch h), hc⟩, empty⟩
  | cons round rounds ih =>
    obtain ⟨sel, eq⟩ := round
    have ⟨hsel, he⟩ := bounds (sel, eq) (by simp)
    have grow {x : Val × Val} {b c : Builder} (h : ValBound x.1 b ∧ ValBound x.2 b)
        (size : b.values.size ≤ c.values.size) : ValBound x.1 c ∧ ValBound x.2 c :=
      ⟨valBound_grow h.1 size, valBound_grow h.2 size⟩
    have head := switched_stage (Bound := fun p b =>
      ValBound p.1 b ∧ ValBound p.2 b) (MuxReplay.prod (A := ValBound) (B := ValBound)
      (fun h size => valBound_grow h size)
      (fun h size => valBound_grow h size) MuxReplay.val MuxReplay.val) grow (keep := (Val.constant 0, claim))
      hs ht empty hsel ⟨(fun _ h => nomatch h), hc⟩
      (sumcheckRound_stage hs ht count claim hc eq he)
      (sumcheckRound_stage (t := { t with cursor := { proof := [] }, reads := false }) hs ht count claim hc eq he)
    rw [switchedSumcheck_cons]
    unfold EmptyStage at head ⊢
    rw [StateT.run_bind]
    refine head.bind fun ⟨⟨r, c⟩, u⟩ b hb sb ⟨hu, ⟨hr, hc'⟩, drained⟩ => ?_
    rw [StateT.run_bind]
    refine (ih hb hu drained c hc' fun x hx => ⟨(bounds x (by simp [hx])).1.lift sb,
      fun z hz => ((bounds x (by simp [hx])).2 z hz).lift sb⟩).bind
        fun ⟨⟨pt, y⟩, v⟩ d hd bd ⟨hv, ⟨hpt, hy⟩, drained'⟩ => ?_
    refine Replay.pure hd ⟨hv, ⟨fun z hz => ?_, hy⟩, drained'⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hr.lift bd
    · exact hpt z hz

theorem switchedSumcheck_nil (claim : Val) (count : Nat) :
    Universal.switchedSumcheck claim count [] = pure ([], claim) := rfl

/-- The switched sumcheck over two lists of rounds runs the rounds of each list in turn. -/
theorem switchedSumcheck_append (claim : Val) (count : Nat) (rounds rounds' : List (Val × Option Val)) :
    Universal.switchedSumcheck claim count (rounds ++ rounds') = (do
      let (pt, y) ← Universal.switchedSumcheck claim count rounds
      let (pt', z) ← Universal.switchedSumcheck y count rounds'
      pure (pt ++ pt', z)) := by
  induction rounds generalizing claim with
  | nil => simp [switchedSumcheck_nil]
  | cons r rounds ih =>
    obtain ⟨sel, eq⟩ := r
    simp only [List.cons_append, switchedSumcheck_cons, ih, bind_assoc, pure_bind]

/-- The switched sumcheck appends front words and units over them. -/
theorem Appends.switchedSumcheck (claim : Val) (count : Nat) (rounds : List (Val × Option Val)) :
    Appends (Universal.switchedSumcheck claim count rounds) := by
  induction rounds generalizing claim with
  | nil => exact Appends.pure _
  | cons round rounds ih =>
    obtain ⟨sel, eq⟩ := round
    rw [switchedSumcheck_cons]
    exact ((KeepsUnits.sumcheckRound count claim eq).appends.switched sel _).bind fun ⟨_, c⟩ =>
      (ih c).bind fun _ => Appends.pure _

/-- At the selector one in each round the switched sumcheck is the present sumcheck. -/
theorem switchedSumcheck_ones (claim : Val) (count : Nat) (eqs : List (Option Val)) :
    Universal.switchedSumcheck claim count (eqs.map (Val.constant 1, ·)) = sumcheck claim count eqs := by
  induction eqs generalizing claim with
  | nil => rfl
  | cons eq eqs ih =>
    rw [List.map_cons, switchedSumcheck_cons, switched_one, sumcheck_cons]
    simp only [sumcheckRound, ih, bind_assoc, pure_bind]

/-- With each round on, the stock side is the present stock sumcheck. -/
theorem switchedStock_ones (claim : E) (count : Nat) (eqs : List (Option E)) :
    switchedStock claim count (eqs.map (true, ·)) = LeanVM.Protocol.Verifier.sumcheck claim count eqs := by
  induction eqs generalizing claim with
  | nil => rfl
  | cons eq eqs ih =>
    simp only [List.map_cons, switchedStock, ↓reduceIte, roundStock, LeanVM.Protocol.Verifier.sumcheck,
                program_bind_assoc, ih]
    rfl

/-- The point of the switched sumcheck has one coordinate for each round. -/
theorem switchedSumcheck_length {s b : Builder} {t u : Transcript} (claim : Val) (count : Nat)
    (rounds : List (Val × Option Val)) {pt : List Val} {y : Val}
    (run : ((Universal.switchedSumcheck claim count rounds).run t).run s = some (((pt, y), u), b)) :
    pt.length = rounds.length := by
  induction rounds generalizing claim s t pt y with
  | nil => cases run; rfl
  | cons round rounds ih =>
    obtain ⟨sel, eq⟩ := round
    rw [switchedSumcheck_cons] at run
    change ((((Transcript.switched sel (Val.constant 0, claim) (sumcheckRound count claim eq)).run t).run s).bind
      _) = _ at run
    obtain ⟨⟨⟨⟨r, c⟩, v⟩, d⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
    change ((((Universal.switchedSumcheck c count rounds).run v).run d).bind _) = _ at run
    obtain ⟨⟨⟨⟨pt', y'⟩, v'⟩, d'⟩, sub, last⟩ := Option.bind_eq_some_iff.mp run
    cases last
    exact congrArg Nat.succ (ih c sub)

end VerifierCircuit.Proof
