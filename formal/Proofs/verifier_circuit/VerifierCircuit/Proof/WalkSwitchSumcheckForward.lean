module

public import VerifierCircuit.Proof.WalkSwitchForward
public import VerifierCircuit.Proof.WalkSwitchSumcheck

/-! # The switched sumcheck from an accepting stock run

From a sponge with no pending value, `Universal.switchedSumcheck` replays the stock sumcheck over the rounds whose
selector has the hint one, with the challenge zero at each other round (`switchedSumcheck_forward`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A round replays a round of the stock sumcheck. -/
theorem sumcheckRound_forward {s : Builder} (t : Transcript) (count : Nat) {claim : Val} {x : E}
    (hc : ValBound claim s) (ec : NamedValue s eval claim x) (eq : Option Val) (he : ∀ y ∈ eq, ValBound y s) :
    ForwardU s t (sumcheckRound count claim eq) (roundStock count x (eq.map (eval (hints s))))
      (fun r b => ValBound r.1 b ∧ ValBound r.2 b) (fun w r y => (eval w r.1, eval w r.2) = y) := by
  refine Forward.toU ?_ (KeepsUnits.sumcheckRound count claim eq)
  apply (sumcheckRoundPoly_forward t count hc ec eq _ he fun w hw =>
    Option.map_congr fun y h => eval_agrees (he y h) hw).bind
  intro cs u b ys sb bc vc
  apply (sample_forward b u).bind
  intro r v d r' bd br vr
  have value : Forward d v (liftM (polyEval cs r)) (pure (LeanVM.Protocol.Verifier.polyEval ys r')) ValBound
      (fun w a z => eval w a = z) :=
    Forward.lift _ _ (fun hs => polyEval_replay hs cs (listBound_grow bc bd.size) r br)
      (fun w base hw => (polyEval_reads w base cs r).imp fun _ h =>
        h.trans (congrArg₂ _ (vc w (bd.agrees w hw)) (vr w hw)))
  apply value.recordValue
  intro a tr e de ba va
  exact Forward.pure (r, a) (r', _) ⟨valBound_grow br de.size, ba⟩ fun w hw => by
    rw [vr w (de.agrees w hw), va w hw]

private theorem stockRounds_agrees {s : Builder} {w : Word → UInt64} (hw : Agrees w s)
    {rounds : List (Val × Option Val)} (bounds : ∀ r ∈ rounds, ValBound r.1 s ∧ ∀ y ∈ r.2, ValBound y s) :
    stockRounds w rounds = stockRounds (hints s) rounds :=
  List.map_congr_left fun r hr => by
    simp only [eval_agrees (bounds r hr).1 hw, Option.map_congr fun y h => eval_agrees ((bounds r hr).2 y h) hw]

/-- From a sponge with no pending value, the switched sumcheck replays the stock sumcheck over the rounds whose
selector has the hint one, with the challenge zero at each other round. -/
theorem switchedSumcheck_forward {s : Builder} (t : Transcript) (empty : t.sponge.pending = []) (count : Nat)
    {claim : Val} {x : E} (hc : ValBound claim s) (ec : NamedValue s eval claim x)
    (rounds : List (Val × Option Val)) (bounds : ∀ r ∈ rounds, ValBound r.1 s ∧ ∀ y ∈ r.2, ValBound y s)
    (bools : ∀ r ∈ rounds, eval (hints s) r.1 = 0 ∨ eval (hints s) r.1 = 1) :
    ForwardU s t (Universal.switchedSumcheck claim count rounds)
      (switchedStock x count (stockRounds (hints s) rounds))
      (fun r b => ListBound r.1 b ∧ ValBound r.2 b) (fun w r stock => (r.1.map (eval w), eval w r.2) = stock) := by
  induction rounds generalizing s t claim x with
  | nil =>
    rw [switchedSumcheck_nil]
    exact ForwardU.pure ([], claim) ([], x) ⟨(fun _ h => nomatch h), hc⟩ fun w hw => by simp [ec w hw]
  | cons round rounds ih =>
    obtain ⟨sel, eq⟩ := round
    obtain ⟨hsel, he⟩ := bounds (sel, eq) (by simp)
    have tail (r : Val × Option Val) (hr : r ∈ rounds) := bounds r (by simp [hr])
    have program : switchedStock x count (stockRounds (hints s) ((sel, eq) :: rounds)) =
        (if eval (hints s) sel = 1 then roundStock count x (eq.map (eval (hints s))) else pure (0, x)) >>=
          fun (r, c) => switchedStock c count (stockRounds (hints s) rounds) >>= fun (pt, y) => pure (r :: pt, y) := by
      simp only [stockRounds, List.map_cons, switchedStock, decide_eq_true_eq]
      split <;> rfl
    rw [switchedSumcheck_cons, program]
    have replay : MuxReplay (Val × Val) (fun p b => ValBound p.1 b ∧ ValBound p.2 b) :=
      MuxReplay.prod (A := ValBound) (B := ValBound) (fun h size => valBound_grow h size)
        (fun h size => valBound_grow h size) MuxReplay.val MuxReplay.val
    have stage (hs : Allocated s) (ht : Ready t s) :=
      And.intro (sumcheckRound_stage hs ht count claim hc eq he)
        (sumcheckRound_stage (t := { t with cursor := { proof := [] }, reads := false }) hs ht count claim hc eq he)
    have hkeep : ValBound (Val.constant 0) s ∧ ValBound claim s := ⟨(fun _ h => nomatch h), hc⟩
    have head := switched_forwardU (MuxChecked.prod MuxChecked.val MuxChecked.val) replay
      (keep := (Val.constant 0, claim)) (y₀ := ((0 : E), x)) empty hsel hkeep (fun w hw => by simp [ec w hw])
      (bools (sel, eq) (by simp)) (fun _ => sumcheckRound_forward t count hc ec eq he) stage
      (KeepsUnits.sumcheckRound count claim eq).appends
    constructor
    intro q q' y sync run
    obtain ⟨⟨_, u₀⟩, b₀, run₀, -, -, -, -, drained⟩ := switched_stage replay (keep := (Val.constant 0, claim))
      (fun h size => ⟨valBound_grow h.1 size, valBound_grow h.2 size⟩) sync.allocated sync.ready empty hsel hkeep
      (stage sync.allocated sync.ready).1 (stage sync.allocated sync.ready).2
    refine (head.bindRun fun ⟨r, c⟩ u b ⟨r', c'⟩ first pre ⟨hr, hc'⟩ names => ?_).replay sync run
    have drained' : u.sponge.pending = [] := by
      rw [(Prod.mk.inj (Prod.mk.inj (Option.some.inj (first.symm.trans run₀))).1).2]
      exact drained
    have agrees : Agrees (hints b) s := pre.agrees _ fun _ _ => rfl
    rw [← stockRounds_agrees agrees tail]
    refine (ih u drained' hc' (fun w hw => (Prod.mk.inj (names w hw)).2)
      (fun r hr => ⟨valBound_grow (tail r hr).1 pre.size, fun z hz => valBound_grow ((tail r hr).2 z hz) pre.size⟩)
      (fun r hr => eval_agrees (tail r hr).1 agrees ▸ bools r (by simp [hr]))).bind
      fun ⟨pt, y⟩ v d ⟨pt', y'⟩ pre' ⟨hpt, hy⟩ vals => ?_
    refine ForwardU.pure _ _ ⟨fun z hz => ?_, hy⟩ fun w hw => ?_
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact valBound_grow hr pre'.size
      · exact hpt z hz
    · obtain ⟨points, value⟩ := Prod.mk.inj (vals w hw)
      simp [points, value, (Prod.mk.inj (names w (pre'.agrees w hw))).1]

end VerifierCircuit.Proof
