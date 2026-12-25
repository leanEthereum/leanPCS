-- New here: the deployed prover's degenerate challenges of the chain and of the out-of-domain points as answers of
-- the transcript.
module

public import Membership.Zk.Compose.Real.Deployed
public import Membership.Completeness.Hits
public import Membership.Zk.Compose.Real.FixedBad

/-!
# The deployed prover's degenerate challenges in the transcript

The membership chain's challenges are SHAKE256-320 answers of the transcript (`PcsUse.ShakeChain.SRun`), the
out-of-domain points' coordinates Keccak-256 answers (`PcsUse.Chain.KRun`), each read by its `chalOf`. **`kRun_bad`**,
**`sRun_bad`**: such an answer whose challenge lies in `K` (Keccak-256) or in a fixed set `S` (SHAKE256-320) is a
capacity collision or a fresh answer in `fixedBad S` (`PcsUse.fresh_le` bounds those), at most
`(2^64 + |S|) · 2^128` digests (`card_fixedBad_le`). In a game, recorded:

* `always_recorded_oodBad`: a commitment's out-of-domain point with a coordinate in `K` is a Keccak-256 answer in `K`;
* `always_recorded_sampleWith'`: a chain's challenge is a SHAKE256-320 answer;
* `always_recorded_verifyWith_some`: the verifier's claims are `claimsAt` at its challenges, `s` and `t` such answers;
* `tData_none_mem`: `T`'s data is missing only at `α ∈ alphaBad` (given `wiringCheck`), whatever the columns
  (`TDataOnlyBad`, at an index).
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open LeanPcs
open Spec.LeanPcs hiding verifyWith
open Spec.Field Spec.LeanIsa LeanPcs.Protocol Spec Spec.Membership
open PcsUse (Always BadSet FreshBad answersOf)
open Security.Frame (recorded)
open LeanPcs (PermutationTranscript)
open Spec.LeanPcs (Digest320 inK)
open Membership.Soundness (pend)
open PcsUse.Chain (KRun)
open PcsUse.ShakeChain (SRun)

/-! ## A challenge in a fixed set -/

/-- **A Keccak-256 run whose challenge lies in `K`** is a capacity collision or a fresh answer in `fixedBad S`. -/
theorem kRun_bad (S : Finset E) {T : LeanPcs.PermutationTranscript} {x : Bytes} {d : Digest320} (hr : KRun T x d)
    (hS : inK (PcsUse.Chain.chalOf d) = true) : PcsUse.CapBad T ∨ FreshBad (fixedBad S) T := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hc, hf⟩ := hno
  obtain ⟨t, htr, he⟩ := hr
  have ha : answersOf T (x ++ [LeanPcs.keccakTag]) = some d := he ▸ PcsUse.answersOf_of_run hc hf htr
  obtain ⟨k, hk, h0, h1⟩ :=
    PcsUse.exists_birth_nil (by rw [ha]; simp : answersOf T (x ++ [LeanPcs.keccakTag]) ≠ none)
  obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.mp h1
  obtain rfl := Option.some.inj ((PcsUse.answersOf_take_end hf hd').symm.trans ha)
  exact hf ⟨k, hk, _, d', hd', Or.inl ⟨h0, Or.inl hS⟩⟩

/-- **A SHAKE256-320 run whose challenge lies in `S`** is a capacity collision or a fresh answer in `fixedBad S`. -/
theorem sRun_bad {S : Finset E} {T : LeanPcs.PermutationTranscript} {x : Bytes} {d : Digest320} (hr : SRun T x d)
    (hS : PcsUse.ShakeChain.chalOf d ∈ S) : PcsUse.CapBad T ∨ FreshBad (fixedBad S) T := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hc, hf⟩ := hno
  obtain ⟨t, htr, he⟩ := hr
  have ha : answersOf T (x ++ [LeanPcs.shakeTag]) = some d := he ▸ PcsUse.answersOf_of_run hc hf htr
  obtain ⟨k, hk, h0, h1⟩ :=
    PcsUse.exists_birth_nil (by rw [ha]; simp : answersOf T (x ++ [LeanPcs.shakeTag]) ≠ none)
  obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.mp h1
  obtain rfl := Option.some.inj ((PcsUse.answersOf_take_end hf hd').symm.trans ha)
  exact hf ⟨k, hk, _, d', hd', Or.inl ⟨h0, Or.inr hS⟩⟩

/-! ## Records -/

/-- **A list computed element by element**: each element a property of the transcript, kept by more queries. -/
theorem always_recorded_mapM {α β : Type} (R : β → LeanPcs.PermutationTranscript → Prop)
    (hR : ∀ b T T', (∀ e ∈ T, e ∈ T') → R b T → R b T') (f : α → Rpm.Comp β)
    (hf : ∀ a, Always (recorded (f a)) fun p ↦ R p.1 (LeanPcs.commitQueries p.2)) :
    ∀ l : List α, Always (recorded (l.mapM f)) fun p ↦ ∀ b ∈ p.1, R b (LeanPcs.commitQueries p.2)
  | [] => by
    rw [List.mapM_nil, PcsUse.recorded_pure]
    intro b hb
    cases hb
  | a :: l => by
    rw [List.mapM_cons]
    refine PcsUse.always_recorded_bind (hf a) fun p hp ↦ ?_
    refine PcsUse.always_recorded_bind (always_recorded_mapM R hR f hf l) fun p' hp' ↦ ?_
    rw [PcsUse.recorded_pure]
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hR _ _ _ (fun e he ↦ by rw [List.append_nil]; exact PcsUse.mem_commitQueries_append_left he) hp
    · exact hR _ _ _ (fun e he ↦ by rw [List.append_nil]; exact PcsUse.mem_commitQueries_append_right he) (hp' b hb)

/-- **The out-of-domain point computed in a game**: each coordinate the challenge of a Keccak-256 run. -/
theorem always_recorded_oodPointWith (shape : Spec.LeanPcs.Shape) (root : Digest320) :
    Always (recorded (Spec.LeanPcs.oodPointWith Rpm.queryPermutation shape root)) fun p ↦
      ∀ z ∈ p.1, ∃ x d, KRun (LeanPcs.commitQueries p.2) x d ∧ z = PcsUse.Chain.chalOf d := by
  unfold Spec.LeanPcs.oodPointWith
  refine always_recorded_mapM (fun z T ↦ ∃ x d, KRun T x d ∧ z = PcsUse.Chain.chalOf d)
    (fun _ _ _ h ⟨x, d, hr, he⟩ ↦ ⟨x, d, hr.mono h, he⟩) _ (fun b ↦ ?_) _
  refine PcsUse.always_recorded_bind (PcsUse.Chain.always_recorded_keccak _) fun p ⟨d, hd, he⟩ ↦ ?_
  rw [PcsUse.recorded_pure]
  refine ⟨_, d, hd.mono fun e he' ↦ by rw [List.append_nil]; exact he', ?_⟩
  rw [he]
  rfl

/-- **A commitment's out-of-domain point with a coordinate in `K`**, computed in a game: a Keccak-256 run whose
challenge is in `K`. -/
theorem always_recorded_oodBad {shape : Spec.LeanPcs.Shape} (c : Spec.LeanPcs.Prover.Committed shape) :
    Always (recorded (oodBad Rpm.queryPermutation c)) fun p ↦ p.1 = true →
      ∃ x d, KRun (LeanPcs.commitQueries p.2) x d ∧ inK (PcsUse.Chain.chalOf d) = true := by
  unfold oodBad
  refine PcsUse.always_recorded_bind (always_recorded_oodPointWith _ _) fun p hp ↦ ?_
  rw [PcsUse.recorded_pure]
  intro h
  have h1 : (p.1.all fun x ↦ !inK x) = false := by simpa using h
  obtain ⟨z, hz, hk⟩ := List.all_eq_false.mp h1
  have h' : ∃ z ∈ p.1, inK z = true := ⟨z, hz, by simpa using hk⟩
  obtain ⟨z, hz, hk⟩ := h'
  obtain ⟨x, d, hr, rfl⟩ := hp z hz
  exact ⟨x, d, hr.mono fun e he ↦ by rw [List.append_nil]; exact he, hk⟩

/-- **A chain's challenge computed in a game** is the challenge of a SHAKE256-320 run of its state and pending
scalars. -/
theorem always_recorded_sampleWith' (chain : Chain) :
    Always (recorded (chain.sampleWith Rpm.queryPermutation)) fun p ↦
      ∃ d, SRun (LeanPcs.commitQueries p.2) (chain.state ++ pend chain.pending) d ∧
        p.1 = (PcsUse.ShakeChain.chalOf d, ⟨PcsUse.ShakeChain.stateOf d, []⟩) := by
  rw [Completeness.sampleWith_eq, PcsUse.recorded_map]
  exact PcsUse.always_map ((Completeness.always_recorded_chainHash _).mono fun p ⟨d, hd, he⟩ ↦
    ⟨d, hd, by rw [he]; rfl⟩)

/-- **The verifier's claims computed in a game**, on a stream of eleven scalars: `claimsAt` at its challenges, `s`
and `t` the challenges of SHAKE256-320 runs of the transcript. -/
theorem always_recorded_verifyWith_some (index : Spec.LeanPcs.Commitment) (st : Statement)
    (w0 w1 wOod t0 t1 tOod x c sum nU nV : E) :
    Always (recorded (verifyWith Rpm.queryPermutation index st [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV]
        logRows)) fun p ↦ ∀ r, p.1 = some r → ∃ (α s t rr : E) (ys yt : Bytes) (ds dt : Digest320),
      claimsAt logRows st.words α s t rr x c sum nU nV = some r.2 ∧
        SRun (LeanPcs.commitQueries p.2) ys ds ∧ s = PcsUse.ShakeChain.chalOf ds ∧
        SRun (LeanPcs.commitQueries p.2) yt dt ∧ t = PcsUse.ShakeChain.chalOf dt := by
  unfold verifyWith
  by_cases hwf : st.wellFormed = true
  swap
  · simp only [hwf, Bool.not_false, ↓reduceIte, PcsUse.recorded_pure]
    intro r hr
    cases hr
  simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (!supported logRows || w0.c2 != 0 || t0.c2 != 0) = false
  swap
  · have e : reduceWith Rpm.queryPermutation index st [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV] logRows =
        pure none := by
      unfold reduceWith
      simp only [Bool.not_eq_false] at h3
      simp only [h3, ↓reduceIte]
    rw [e, pure_bind, PcsUse.recorded_pure]
    intro r hr
    cases hr
  rw [Completeness.reduceWith_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3, bind_map_left]
  refine PcsUse.always_recorded_bind (Completeness.always_recorded_chalsBody' _ _ _ _) fun p hp ↦ ?_
  obtain ⟨ch, hch, hb⟩ := hp
  obtain ⟨d0, dα, ds, dt, dr, -, -, hs, ht, -, rfl⟩ := hb
  rw [hch]
  simp only [Option.bind_some]
  rcases hcl : claimsAt logRows st.words (PcsUse.ShakeChain.chalOf dα) (PcsUse.ShakeChain.chalOf ds)
      (PcsUse.ShakeChain.chalOf dt) (PcsUse.ShakeChain.chalOf dr) x c sum nU nV with _ | cl
  · simp only [Option.map_none, PcsUse.recorded_pure]
    intro r hr
    cases hr
  · simp only [Option.map_some]
    split
    · split
      · rw [PcsUse.recorded_pure]
        intro r hr
        cases hr
        exact ⟨_, _, _, _, _, _, ds, dt, hcl, hs.mono fun e he ↦ by rw [List.append_nil]; exact he, rfl,
          ht.mono fun e he ↦ by rw [List.append_nil]; exact he, rfl⟩
      · rw [PcsUse.recorded_pure]
        intro r hr
        cases hr
    · rw [PcsUse.recorded_pure]
      intro r hr
      cases hr

/-! ## `T`'s data -/

/-- **`T`'s data is missing only at `α ∈ alphaBad`**, for any columns, given `wiringCheck`. -/
theorem tData_none_mem (hW : Completeness.wiringCheck = true) {st : Statement} {u v : Array K} {α : E}
    (h : Completeness.tData st u v α = none) : α ∈ Completeness.alphaBad := by
  by_contra hα
  have e := Completeness.Honest.tableData_eq (Completeness.Honest.qC st u v α) (Completeness.Honest.ddC st u v α)
    (Completeness.Honest.hC u v α) Completeness.sigmaTop (Completeness.Honest.den_ne_zero hW st u v hα)
  have := h.symm.trans e
  cases this

/-- **`T`'s data is missing only at `alphaBad`**: at the index and statement, the quotient's table data of any
columns at `α` exists unless `α ∈ Completeness.alphaBad`. -/
abbrev TDataOnlyBad (mv : Nat) (index : Index) (statement : Statement) : Prop :=
  ∀ (u v : Array K) (α : E),
    tableData (2 ^ (mv - 1))
      (quotientCoefficients index statement.words (coefficients (mv - 1) 0 u) (coefficients (mv - 1) 0 v)
        (hCoefficients index u v α) α).1
      (quotientCoefficients index statement.words (coefficients (mv - 1) 0 u) (coefficients (mv - 1) 0 v)
        (hCoefficients index u v α) α).2 (hCoefficients index u v α)
      (index.sigmaU.getD (2 ^ (mv - 1) - 1) 0 * index.sigmaV.getD (2 ^ (mv - 1) - 1) 0) = none →
    α ∈ Completeness.alphaBad

end Membership.Zk.Compose

end
