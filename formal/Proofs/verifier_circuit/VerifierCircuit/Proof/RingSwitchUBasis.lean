module

public import VerifierCircuit.Proof.RingSwitchU
public import VerifierCircuit.Proof.ComposeBasis

/-! # The ring switch at a height that is data in the basis family

A weight read through the window keeps the basis law of the weight, since a run of the window has a length that
depends only on the length of the point (`window_returns`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (window)

private theorem select_entries (o : OneHot) (values : List Val) :
    BuildReturns (o.select values) (fun _ => o.entries ≠ []) := by
  constructor
  intro s t v run empty
  unfold OneHot.select at run
  rw [empty] at run
  cases values <;> simp [Option.failure_eq_none] at run

/-- A run of the window has a length that depends only on the length of the point, and it selects only from a
one-hot with an entry. -/
theorem window_returns (x : List Val) (height : OneHot) (slots : Nat) :
    BuildReturns (window x height slots) (fun y => y.length = min (height.low + (height.entries.length - 1)) x.length +
      slots ∧ (slots = 0 ∨ height.entries ≠ [])) := by
  have mapLength {α β : Type} (f : α → Build β) (xs : List α) : BuildReturns (xs.mapM f) (·.length = xs.length) :=
    ⟨fun run => buildMapM_length _ _ run⟩
  unfold window
  refine (mask_length height).bind fun m hm => (mapLength _ _).bind fun step hstep => ?_
  refine BuildReturns.bind (P := fun slot => slot.length = slots ∧ ∀ y ∈ slot, height.entries ≠ [])
    ⟨fun run => ⟨by simpa using (mapLength _ _).run run,
      (BuildReturns.mapList _ fun i _ => select_entries height _).run run⟩⟩ fun slot ⟨len, each⟩ => BuildReturns.pure ?_
  refine ⟨by simp [hstep, hm, len], ?_⟩
  rcases slot with _ | ⟨y, _⟩
  · exact .inl len.symm
  · exact .inr (each y List.mem_cons_self)

private theorem window_raw (w : Word → UInt64) (base : BaseWords w) (x : List Val) (height : OneHot) (slots : Nat) :
    RawAction w (window x height slots) := by
  unfold window
  exact (mask_reads w base height).raw.bind fun m => (RawAction.mapList _ (fun p : Val × Val =>
    (mul_reads w base.oneExt base.zeroExt p.1 p.2).raw) (m.zip x)).bind fun _ =>
      (RawAction.mapList _ (fun _ => (select_reads w base height _).raw) _).bind fun _ => Reads.pure w _ trivial

private theorem window_checked {s : Builder} (hs : Allocated s) (x : List Val) (height : OneHot) (slots : Nat)
    (hx : ListBound x s) (ho : ∀ e ∈ height.entries, ValBound e s) :
    Checked s (window x height slots) ListBound (fun _ _ => True) := by
  constructor
  intro y t run
  exact (Checked.ofReplay (window_replay hs x height slots hx ho ((window_returns x height slots).run run).2)
    fun w base => window_raw w base x height slots).check run

private theorem basis_window {b : Builder} {f : Weight} (law : BasisLaw f b) (height : OneHot) (slots : Nat)
    (ho : ∀ e ∈ height.entries, ValBound e b) : BasisLaw (fun x => do f (← window x height slots)) b := by
  have grow {r : Builder} (le : b.values.size ≤ r.values.size) : ∀ e ∈ height.entries, ValBound e r :=
    fun e he => valBound_grow (ho e he) le
  constructor
  · intro r x hr le hx
    exact (window_checked hr x height slots hx (grow le)).bind (fun y c hc rc hy => law.1 c y hc (le.trans rc) hy)
      fun _ _ _ _ _ _ => trivial
  · rintro r x hr le hx ⟨probe, s0, v0, t0, dim, run⟩
    change ((window probe height slots).run s0).bind _ = _ at run
    obtain ⟨⟨y0, b0⟩, probeWindow, probeWeight⟩ := Option.bind_eq_some_iff.mp run
    have probeReturns := (window_returns probe height slots).run probeWindow
    obtain ⟨y, c, xWindow, hc, rc, hy⟩ := window_replay hr x height slots hx (grow le) probeReturns.2
    have same : y0.length = y.length := by rw [probeReturns.1, ((window_returns x height slots).run xWindow).1, dim]
    obtain ⟨v, d, xWeight, hd, cd, hv⟩ := law.2 c y hc (le.trans rc.size) hy ⟨y0, b0, v0, t0, same, probeWeight⟩
    exact ⟨v, d, by change ((window x height slots).run r).bind _ = _; rw [xWindow]; exact xWeight, hd, rc.trans cd, hv⟩

/-- The walk allocates its target, and its weight keeps the basis law of the present weight. -/
theorem ringSwitchU_basis_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (pt xs : List Val) (height : OneHot) (hp : ListBound pt s) (hx : ListBound xs s)
    (ho : ∀ e ∈ height.entries, ValBound e s) :
    Stage s t (Universal.ringSwitch pt xs height) (fun q b => ValBound q.1 b ∧ BasisChecked q.2 b ∧
      ∀ r x, Allocated r → b.values.size ≤ r.values.size → ListBound x r → BasisRun q.2 x.length →
        Replay r (q.2 x) ValBound) := by
  rw [ringSwitchU_eq]
  exact (ring_basis_stage hs ht pt xs hp hx).bind fun _ _ _ hb sb hu h =>
    Stage.pure hb hu ⟨h.1, basis_window h.2 height _ fun e he => (ho e he).lift sb⟩

end VerifierCircuit.Proof
