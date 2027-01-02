module

public import VerifierCircuit.Proof.WhirFrontBasis
public import VerifierCircuit.Proof.RingSwitchUBasis

/-! # The weight of the ring switch at a height that is data replays in a later builder

The weight reads the q_keccak window of a stack point and gives it to the present ring weight. The window of a point
with at least `height.high` coordinates has the length of the Keccak point, so the ring weight replays there
(`ringWeightU_replay`, the form of `WeightReplay` in `WhirFrontBasis`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (window)

/-- The weight of the universal ring switch replays in each later allocated builder at each bounded point with at
least `height.high` coordinates. -/
theorem ringWeightU_replay {b : Builder} {point cs : List Val} {height : OneHot} (hp : ListBound point b)
    (hc : ListBound cs b) (ho : ∀ e ∈ height.entries, ValBound e b) (entries : height.entries ≠ [])
    (fit : height.high ≤ point.length) {q : Builder} {x : List Val} (hq : Allocated q)
    (le : b.values.size ≤ q.values.size) (hx : ListBound x q) (long : height.high ≤ x.length) :
    Replay q (do ringWeight point (← window x height (point.length - height.high)) cs) ValBound := by
  obtain ⟨y, r, run, hr, qr, hy⟩ :=
    window_replay hq x height _ hx (fun e he => valBound_grow (ho e he) le) (.inr entries)
  have len := ((window_returns x height (point.length - height.high)).run run).1
  have one : 0 < height.entries.length := List.length_pos_iff.mpr entries
  have high : height.high = height.low + (height.entries.length - 1) := by unfold OneHot.high; omega
  have dim : point.length = y.length := by rw [len]; omega
  have grow := le.trans qr.size
  obtain ⟨v, d, weight, hd, rd, hv⟩ :=
    ringWeight_replay hr point y cs (listBound_grow hp grow) hy (listBound_grow hc grow) dim
  exact ⟨v, d, by change ((window x height _).run q).bind _ = _; rw [run]; exact weight, hd, qr.trans rd, hv⟩

end VerifierCircuit.Proof
