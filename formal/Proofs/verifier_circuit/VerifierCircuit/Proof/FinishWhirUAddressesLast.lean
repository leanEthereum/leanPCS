module

public import VerifierCircuit.Proof.FinishWhirUAddressesClasses
public import VerifierCircuit.Proof.FinishWhirUAddressesEmpty
public import VerifierCircuit.Proof.FinishWhirUClassesLast
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishWhirUAddressesFresh

/-! # The front classes after the WHIR levels

The checks after the levels read front words only in the rounds of the final sumcheck, and each round ends with a
sample. So each front word that they read is backed by the sponge after it (`NewBacked`), and at the end, where the
queue is empty, it is in the circuit. With the classes of the input words of `lastU_classes`, the checks keep
`FrontClasses` (`lastU_frontClasses`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (FoldState Config)
attribute [local instance] growthInvariant

/-- The queue is ready, and each front word outside `old` is allocated and backed by the sponge. -/
def NewBacked (old : Array Word) (b : Builder) (t : Transcript) : Prop :=
  QueueReady t.sponge ∧ ∀ i ∈ t.front, i ∈ old ∨ Backed b t.sponge i ∧ i < b.values.size

namespace NewBacked
variable (old : Array Word)

theorem lift {α : Type} {f : Build α} (keep : KeepsPorts f) :
    WalkPost (NewBacked old) (NewBacked old) (liftM f : Walk α) :=
  WalkPost.liftBuild fun ⟨queue, words⟩ run => ⟨queue, fun i hi => (words i hi).imp_right fun ⟨backed, lt⟩ =>
    ⟨backed.imp_left (keep.eq run).covered, lt.trans_le (keep.eq run).size⟩⟩

theorem scalar : WalkPost (NewBacked old) (NewBacked old) Transcript.nextScalar := by
  constructor; intro s b t u v ⟨queue, words⟩ run
  unfold Transcript.nextScalar at run
  obtain ⟨y, p, c, read, rest⟩ := seq_run run
  have g := (next_ports t).eq read
  have parts : y.cells.isSome ∧ p.sponge = t.sponge ∧ ∃ d : Ext, y = .fromLimbs d ∧
      p.front.toList = t.front.toList ++ d.toList ∧ ∀ i ∈ d.toList, i < c.values.size := by
    cases read
    refine ⟨rfl, rfl, _, rfl, by simp [List.append_assoc], ?_⟩
    simp +arith only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Array.size_push]
    and_intros <;> simp
  obtain ⟨-, sp, d, rfl, fr, bound⟩ := parts
  obtain ⟨⟨⟩, p', c', obs, done⟩ := seq_run rest
  cases done
  simp only [Transcript.observe, StateT.run_bind, StateT.run_get, StateT.run_monadLift, StateT.run_set, pure_bind,
    bind_assoc] at obs
  obtain ⟨⟨q, a⟩, absorb, h⟩ := Option.bind_eq_some_iff.mp obs
  cases h
  have g' := (absorb_ports _ _ 1).eq absorb
  obtain ⟨ready, back⟩ := absorb_backs (sp ▸ queue) absorb
  refine ⟨ready, fun i hi => ?_⟩
  have mem : i ∈ t.front.toList ++ d.toList := fr ▸ Array.mem_toList_iff.mpr hi
  rcases List.mem_append.mp mem with old' | new
  · exact (words i (Array.mem_toList_iff.mp old')).imp_right fun ⟨backed, lt⟩ =>
      ⟨back i (.inl (sp ▸ backed.imp_left g.covered)), lt.trans_le (growthInvariant.trans g g').size⟩
  · exact .inr ⟨back i (.inr new), (bound i new).trans_le g'.size⟩

theorem sample : WalkPost (NewBacked old) (NewBacked old) Transcript.sample := by
  constructor; intro s b t u v ⟨queue, words⟩ run
  have g := (sample_ports t).eq run
  simp only [Transcript.sample, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    StateT.run_monadLift, pure_bind, bind_assoc] at run
  obtain ⟨⟨⟨c, p⟩, a⟩, sample, done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  obtain ⟨empty, covered⟩ := sample_flushes queue sample
  exact ⟨⟨by simp [empty], fun _ => empty⟩, fun i hi => (words i hi).imp_right fun ⟨backed, lt⟩ =>
    ⟨.inl (covered i backed), lt.trans_le g.size⟩⟩

/-- A switched step whose step flushes the sponge keeps the new front words backed. -/
theorem switched {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α} (flush : Flushes step)
    (h : WalkPost (NewBacked old) (NewBacked old) step) (each : ∀ a, KeepsPorts (Mux.mux a sel keep)) :
    WalkPost (NewBacked old) (NewBacked old) (Transcript.switched sel keep step) := by
  constructor; intro s b tr u x hq run
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact h.run hq run
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact hq
  obtain ⟨y, v, c, sp, d, hr, hs, ho, rfl⟩ := switched_run one zero run
  obtain ⟨tr', v', r, sponge, front, sponge', front'⟩ := readIf_step hr
  have start : NewBacked old s tr' := ⟨by rw [sponge]; exact hq.1, fun i hi => by
    rw [sponge]; exact hq.2 i (front ▸ hi)⟩
  obtain ⟨-, words⟩ := h.run start r
  have done : v'.sponge.pending = [] := flush.run (sponge ▸ ⟨hq.1.rate, hq.1.ground⟩) r
  have empty : tr.sponge.pending = [] := by
    have tags := (Mux.sponge_run hs).1
    rw [sponge', done] at tags
    simpa using tags.symm
  have out : sp.pending = [] := (Mux.sponge_run hs).2.1 empty
  have g : RecordingGrowth c b :=
    growthInvariant.trans ((Mux.sponge_ports _ _ _).eq hs) ((each y).eq ho)
  refine ⟨⟨by simp [out], fun _ => out⟩, fun i hi => (words i (front' ▸ hi)).imp_right fun ⟨backed, lt⟩ => ?_⟩
  refine ⟨.inl (g.covered ?_), lt.trans_le g.size⟩
  rcases backed with cover | ⟨_, _, m, -⟩
  · exact cover
  · rw [done] at m; cases m

theorem round (claim : Val) (eq : Option Val) :
    WalkPost (NewBacked old) (NewBacked old) (do
      let cs ← Transcript.sumcheckRoundPoly 3 claim eq
      let r ← Transcript.sample
      return (r, ← polyEval cs r)) := by
  let _ : PortActions Walk := preserving (NewBacked old)
  change PortsKept (do
      let cs ← Transcript.sumcheckRoundPoly 3 claim eq
      let r ← Transcript.sample
      return (r, ← polyEval cs r))
  refine PortActions.bind ?_ fun _ => PortActions.bind (sample old) fun _ =>
    PortActions.bind (lift old (polyEval_ports _ _)) fun _ => PortActions.pure _
  unfold Transcript.sumcheckRoundPoly Transcript.nextScalars
  split
  · exact PortActions.bind (scalar old) fun _ => PortActions.bind (keepPorts_list _ fun _ => scalar old) fun _ =>
      PortActions.bind (lift old (keepPorts_fold _ _ fun _ _ => keepPorts_add _ _)) fun _ =>
        PortActions.bind (lift old (keepPorts_add _ _)) fun _ => PortActions.pure _
  · exact PortActions.bind (keepPorts_list _ fun _ => scalar old) fun _ =>
      PortActions.bind (lift old (keepPorts_fold _ _ fun _ _ => keepPorts_add _ _)) fun _ =>
        PortActions.bind (lift old (keepPorts_mul _ _)) fun _ =>
          PortActions.bind (lift old (keepPorts_add _ _)) fun _ => PortActions.pure _

/-- The checks after the levels keep the new front words backed. -/
theorem last (state : FoldState) (opening : Universal.Opening) (basis : ∀ p, KeepsPorts (opening.basis p)) :
    WalkPost (NewBacked old) (NewBacked old) (state.last opening) := by
  have select (candidate : Config → List Val) : KeepsPorts (opening.ladder.select candidate) :=
    keepPorts_list _ fun _ => Whir.Ladder.pick_ports _ _
  let _ : PortActions Walk := preserving (NewBacked old)
  change PortsKept (state.last opening)
  unfold FoldState.last Universal.switchedSumcheck
  dsimp only
  refine PortActions.bind (keepPorts_for _ _ fun _ _ => PortActions.bind (lift old (novelEval_ports _ _))
    fun _ => PortActions.bind (lift old (keepPorts_assert _ _)) fun _ => PortActions.pure _) fun _ => ?_
  refine PortActions.bind (PortActions.bind (keepPorts_for _ _ fun ⟨sel, eq⟩ acc => PortActions.bind
    (switched old sel _ (flushes_round 3 acc.1 eq) (round old acc.1 eq)
      fun a => Mux.prod_ports (fun a b => Mux.val_ports a sel b) (fun a b => Mux.val_ports a sel b) a _)
    fun ⟨_, _⟩ => PortActions.pure _) fun _ => PortActions.pure _) fun _ => ?_
  refine PortActions.bind (lift old (select _)) fun _ => PortActions.bind (lift old (select _)) fun _ =>
    PortActions.bind (lift old (basis _)) fun _ => PortActions.bind (lift old (gluedSum_ports _ _)) fun _ => ?_
  exact PortActions.bind (lift old (keepPorts_add _ _)) fun _ =>
    PortActions.bind (lift old (mle_ports _ _)) fun _ => PortActions.bind (lift old (keepPorts_mul _ _)) fun _ =>
      lift old (keepPorts_assert _ _)

end NewBacked

/-- The checks after the levels keep `FrontClasses`, from an empty queue and the hypotheses of `lastU_classes`. The
old front words keep their classes, and each front word of the final rounds is in the circuit at the end. -/
theorem lastU_frontClasses (state : FoldState) (opening : Universal.Opening) {s tr} (hs : ForestReady s)
    (empty : tr.sponge.pending = []) (basis : ∀ p, KeepsPorts (opening.basis p))
    (quiet : ∀ p, Pins.Quietly (opening.basis p)) (claim : DataValue s state.claim) (zero : state.claim.offset = 0)
    (residual : ∀ v ∈ state.residual, DataValue s v ∧ v.offset = 0) (values : ∀ v ∈ state.values, DataValue s v)
    (front : FrontClasses s tr) : InputWalk s tr (state.last opening) (fun _ u b => FrontClasses b u) := by
  have queue : QueueReady tr.sponge := ⟨by simp [empty], fun _ => empty⟩
  constructor; intro x u b run
  obtain ⟨g, k, -⟩ := (lastU_classes state opening hs queue basis quiet claim zero residual values).run run
  obtain ⟨-, words⟩ := (NewBacked.last tr.front state opening basis).run ⟨queue, fun i hi => .inl hi⟩ run
  have done : u.sponge.pending = [] := (lastU_empty state opening).run empty run
  have hb := g.forest hs
  refine ⟨g, k, front.keep hs g k fun j hj => (words j hj).imp_right fun ⟨backed, lt⟩ => .inl ?_⟩
  have bound : j < b.parent.size := hb.allocated.size ▸ lt
  refine ⟨bound, j, bound, ?_, rfl⟩
  rcases backed with cover | ⟨_, _, m, -⟩
  · exact cover
  · rw [done] at m; cases m

end VerifierCircuit.Proof
