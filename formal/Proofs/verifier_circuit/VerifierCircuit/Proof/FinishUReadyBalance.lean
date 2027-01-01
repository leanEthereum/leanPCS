module

public import VerifierCircuit.Proof.FinishUReadyGkr
public import VerifierCircuit.Proof.FinishUReadyAt
public import VerifierCircuit.Proof.FinishUReadyChecked
public import VerifierCircuit.Proof.FinishBusFrontReady
public import VerifierCircuit.Proof.BusFormAllocation
public import VerifierCircuit.Proof.WalkStraight
public import VerifierCircuit.Proof.SizesUAnnounced
import Batteries.Control.Lemmas

/-! # Readiness of the bus balance of a range

The symbolic forms, the padding weight and the bus balance with its GKR at a depth that is data, its selectors from the
placements and its padding at heights that are data keep the builder ready for the finisher and bound the bus result
(`BusBound`), for any hints.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout)
open Spec.VerifierCircuit.Universal (Placements Counts)

/-- Adding bounded terms to a bounded form keeps it bounded. -/
theorem SymForm.addTerms_ready {s : Builder} {f : SymForm} (hf : FormBound f s) {terms : List (List Nat × Val)}
    (ht : ∀ p ∈ terms, ValBound p.2 s) {k : Val} (hk : ValBound k s) : ReadyStep s (f.addTerms terms k) FormBound :=
  StateStep.of_ready fun h =>
    CheckedReplay.step (checkedRules.addTerms h.allocated f hf terms ht k hk)

/-- A bounded form at bounded values is bounded. -/
theorem SymForm.evaluate_ready {s : Builder} {f : SymForm} (hf : FormBound f s) {xs : List Val}
    (hx : ListBound xs s) : ReadyStep s (f.evaluate xs) ValBound :=
  StateStep.of_ready fun h =>
    CheckedReplay.step (checkedRules.evaluate h.allocated f hf xs hx)

/-- The padding weight of a bounded point and bits is bounded. -/
theorem paddingWeight_ready {s : Builder} {point bs : List Val} (hp : ListBound point s) (hb : ListBound bs s) :
    ReadyStep s (paddingWeight point bs) ValBound := by
  unfold paddingWeight
  apply (guard_ready _ s).bind; intro _ _ _ z₀ _
  apply (StateStep.forList _ _ _ ValBound (constant_bound _ _) ?_).bind
  · intro pad b _ z hpad
    apply (readyAdd _ _ (constant_bound _ _) (valBound_grow (List.getLast!_eq_getElem! (l := bs) ▸ hb.get _)
      (z₀.trans z))).bind
    intro c _ _ z' hc
    exact readyMul _ _ hc (valBound_grow hpad z')
  rintro ⟨r, x⟩ m pad b z hpad
  have ⟨mr, mx⟩ := List.of_mem_zip m
  apply (readyAdd _ _ (constant_bound _ _) (valBound_grow (hb x mx) (by omega))).bind; intro y _ _ z₁ hy
  apply (readyMul _ _ hy (valBound_grow (hp r mr) (by omega))).bind; intro u _ _ z₂ hu
  apply (readyAdd _ _ (valBound_grow hy z₂) (valBound_grow (hp r mr) (by omega))).bind; intro v _ _ z₃ hv
  apply (readyMul _ _ hv (valBound_grow hpad (by omega))).bind; intro w _ _ z₄ hw
  apply (readyAdd _ _ (valBound_grow hu (by omega)) hw).bind; intro p _ _ _ hp
  exact .pure hp

/-- The bus balance at bounded counts, placements, row bits and input keeps the builder ready and bounds the bus
result. -/
theorem verifyBusBalanceU_ready (s : Builder) (t : Transcript) (l : Layout) {counts : Counts}
    {placements : Placements} {rows : List (List Val)} {input : Digest} (hc : CountsBound counts s)
    (hP : PlacementsBound placements s) (hr : ∀ r ∈ rows, ListBound r s) (hi : Bounded input s) :
    ReadyWalk s t (Universal.verifyBusBalance l counts placements rows input) BusBound := by
  obtain ⟨hmem, hheights, _, hst⟩ := hc
  unfold Universal.verifyBusBalance
  apply (samples_ready _ _ _).bind; intro slotPoint u₁ b₁ z₁ hsp
  apply (ReadyWalk.liftBuild (eqKernel_ready hsp)).bind; intro weights u₂ b₂ z₂ hw
  apply (sample_ready _ _).bind; intro beta u₃ b₃ z₃ hbeta
  apply (ReadyWalk.liftBuild (GkrSlots.new_ready (hst.2.2.1.grow (by omega)))).bind; intro slots u₄ b₄ z₄ hslots
  apply (verifyGkrGrandProductsU_ready _ _ hslots).bind
  rintro ⟨count, point, trees⟩ u₅ b₅ z₅ ⟨hcount, hpoint, htrees⟩
  dsimp only
  apply (ReadyWalk.liftBuild (assertNonzero_ready _ hcount)).bind; intro _ u₆ b₆ z₆ _
  apply (ReadyWalk.liftBuild (OneHot.mask_ready (hmem.grow (by omega)))).bind; intro mmask u₇ b₇ z₇ hmm
  apply (ReadyWalk.liftBuild (Bus.masked_ready (listBound_grow hpoint (by omega)) hmm)).bind
  intro m u₈ b₈ z₈ hm
  apply (nextScalars_ready _ _ 3).bind; intro memory u₉ b₉ z₉ hmemory
  apply (nextScalar_ready _ _).bind; intro mf u₁₀ b₁₀ z₁₀ hmf
  apply (nextScalar_ready _ _).bind; intro bf u₁₁ b₁₁ z₁₁ hbf
  have hb : ListBound (point.take l.logBytecode) b₁₁ :=
    fun v mv => valBound_grow (hpoint v (List.mem_of_mem_take mv)) (by omega)
  apply (ReadyWalk.liftBuild (indexMle_ready (listBound_grow hm (by omega)))).bind; intro mi u₁₂ b₁₂ z₁₂ hmi
  apply (ReadyWalk.liftBuild (indexMle_ready (listBound_grow hb z₁₂))).bind; intro bi u₁₃ b₁₃ z₁₃ hbi
  apply (nextScalar_ready _ _).bind; intro value u₁₄ b₁₄ z₁₄ hvalue
  have word (i : Nat) (lt : i < 4) : ValBound (input.map Val.ofWord)[i] b₁₄ := by
    have bound : input[i] < s.values.size := hi _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem ..))
    rw [Vector.getElem_map]
    rintro x hx
    simp only [Val.ofWord, Val.fromLimbs, Option.some.injEq] at hx
    subst hx
    intro j hj
    simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hj
    have hword := bound.trans_le (show s.values.size ≤ b₁₄.values.size by omega)
    rcases hj with rfl | rfl | rfl
    · exact hword
    all_goals exact Nat.zero_lt_of_lt hword
  apply (ReadyWalk.liftBuild (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z)
    fun x mx d zd => ?_)).bind
  rotate_left
  · obtain ⟨low, high⟩ := x
    have pair : ValBound low d ∧ ValBound high d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mx
      rcases mx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨valBound_grow (word 0 (by decide)) zd, valBound_grow (word 2 (by decide)) zd⟩
      · exact ⟨valBound_grow (word 1 (by decide)) zd, valBound_grow (word 3 (by decide)) zd⟩
    have hz : ValBound point[0]! d := valBound_grow (hpoint.get 0) (by omega)
    exact (readyAdd _ _ (constant_bound _ _) hz).bind fun a _ _ w₁ ha =>
      (readyMul _ _ ha (valBound_grow pair.1 w₁)).bind fun y _ _ w₂ hy =>
        (readyMul _ _ (valBound_grow hz (w₁.trans w₂)) (valBound_grow pair.2 (w₁.trans w₂))).bind
          fun u _ _ w₃ hu => readyAdd _ _ (valBound_grow hy w₃) hu
  intro inputs u₁₅ b₁₅ z₁₅ hinputs
  have hone : ListBound (point.take 1) b₁₅ :=
    fun v mv => valBound_grow (hpoint v (List.mem_of_mem_take mv)) (by omega)
  apply (ReadyWalk.liftBuild (indexMle_ready hone)).bind; intro ii u₁₆ b₁₆ z₁₆ hii
  have fingerprints (pc ic mc bc : Val) {u : Transcript} {d : Builder} (zd : b₁₆.values.size ≤ d.values.size)
      (hpc : ValBound pc d) (hic : ValBound ic d) (hmc : ValBound mc d) (hbc : ValBound bc d) :
      ReadyWalk d u (do
        let a ← liftM (dot (List.take 3 weights) [Val.constant LeanVM.Protocol.Verifier.sepState, pc, Val.constant 1])
        let i ← liftM (dot (List.take 5 weights) ([Val.constant LeanVM.Protocol.Verifier.sepMem, ii, ic] ++ inputs))
        let m ← liftM (dot (List.take 6 weights) ([Val.constant LeanVM.Protocol.Verifier.sepMem, mi, mc] ++ memory))
        let x ← liftM (dot (List.take 3 weights) [Val.constant LeanVM.Protocol.Verifier.sepBytecode, bi, bc])
        let b ← liftM (x.add value)
        pure [a, i, m, b] : Walk (List Val)) ListBound := by
    have take (k : Nat) {c : Builder} (zc : d.values.size ≤ c.values.size) : ListBound (weights.take k) c :=
      fun v mv => valBound_grow (hw v (List.mem_of_mem_take mv)) (by omega)
    apply (ReadyWalk.liftBuild (dot_ready (take 3 le_rfl) fun v mv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mv
      rcases mv with rfl | rfl | rfl
      · exact constant_bound _ _
      · exact hpc
      · exact constant_bound _ _)).bind
    intro a _ d₁ w₁ ha
    apply (ReadyWalk.liftBuild (dot_ready (take 5 w₁) fun v mv => by
      simp only [List.cons_append, List.mem_cons, List.nil_append] at mv
      rcases mv with rfl | rfl | rfl | mv
      · exact constant_bound _ _
      · exact valBound_grow hii (by omega)
      · exact valBound_grow hic w₁
      · exact valBound_grow (hinputs v mv) (by omega))).bind
    intro i _ d₂ w₂ hin
    apply (ReadyWalk.liftBuild (dot_ready (take 6 (w₁.trans w₂)) fun v mv => by
      simp only [List.cons_append, List.mem_cons, List.nil_append] at mv
      rcases mv with rfl | rfl | rfl | mv
      · exact constant_bound _ _
      · exact valBound_grow hmi (by omega)
      · exact valBound_grow hmc (w₁.trans w₂)
      · exact valBound_grow (hmemory v mv) (by omega))).bind
    intro mm _ d₃ w₃ hmm'
    apply (ReadyWalk.liftBuild (dot_ready (take 3 (w₁.trans (w₂.trans w₃))) fun v mv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mv
      rcases mv with rfl | rfl | rfl
      · exact constant_bound _ _
      · exact valBound_grow hbi (by omega)
      · exact valBound_grow hbc (by omega))).bind
    intro x _ d₄ w₄ hx
    apply (ReadyWalk.liftBuild (readyAdd _ _ hx (valBound_grow hvalue (by omega)))).bind; intro y _ d₅ w₅ hy
    refine .pure fun v mv => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mv
    rcases mv with rfl | rfl | rfl | rfl
    · exact valBound_grow ha (by omega)
    · exact valBound_grow hin (by omega)
    · exact valBound_grow hmm' (by omega)
    · exact hy
  apply (ReadyWalk.liftBuild (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z)
    fun x mx d zd => ?_)).bind
  rotate_left
  · obtain ⟨bs, h⟩ := x
    have ⟨mbs, mh⟩ := List.of_mem_zip mx
    exact (OneHot.mask_ready ((hheights h mh).grow (by omega))).bind fun mk d₁ _ w₁ hmk =>
      (Bus.masked_ready (listBound_grow hpoint (by omega)) hmk).bind fun pt d₂ _ w₂ hpt =>
        paddingWeight_ready hpt (listBound_grow (hr bs mbs) (by omega))
  intro pads u₁₇ b₁₇ z₁₇ hpads
  apply (fingerprints _ _ _ _ (by omega) (constant_bound _ _) (constant_bound _ _) (constant_bound _ _)
    (constant_bound _ _)).bind
  intro p u₁₈ b₁₈ z₁₈ hp
  apply (fingerprints _ _ _ _ (by omega) (constant_bound _ _) (constant_bound _ _) (valBound_grow hmf (by omega))
    (valBound_grow hbf (by omega))).bind
  intro q u₁₉ b₁₉ z₁₉ hq
  have grid0 : GridBound (Array.replicate LeanVM.Protocol.Verifier.tables.length (Array.replicate 3 (∅ : SymForm)))
      b₁₉ := by
    intro row mrow f mf p mp
    simp only [Array.toList_replicate, List.mem_replicate] at mrow
    obtain ⟨_, rfl⟩ := mrow
    simp only [Array.toList_replicate, List.mem_replicate] at mf
    obtain ⟨_, rfl⟩ := mf
    contradiction
  apply (ReadyWalk.forList _ _ _ (fun (st : Array Val × Array (Array SymForm) × Placements) d =>
    ListBound st.1.toList d ∧ GridBound st.2.1 d ∧ PlacementsBound st.2.2 d)
    ⟨by simp [ListBound], grid0, hP.grow (by omega)⟩ ?_).bind
  · rintro ⟨totals, forms, pl⟩ u₂₃ b₂₃ z₂₃ ⟨ht, hf, _⟩
    refine .pure ⟨fun c mc => ?_, fun v mv => (List.mem_append.mp mv).elim
      (fun mv => valBound_grow (hb v mv) (by omega)) (fun mv => valBound_grow (hsp v mv) (by omega)),
      valBound_grow hvalue (by omega), listBound_grow hpoint (by omega), hf, ht⟩
    rcases List.mem_append.mp mc with mc | mc
    · obtain ⟨⟨v, i⟩, mv, rfl⟩ := List.mem_map.mp mc
      exact ⟨listBound_grow hm (by omega), valBound_grow (hmemory v (List.fst_mem_of_mem_zipIdx mv)) (by omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mc
      rcases mc with rfl | rfl
      · exact ⟨listBound_grow hm (by omega), valBound_grow hmf (by omega)⟩
      · exact ⟨listBound_grow hb (by omega), valBound_grow hbf (by omega)⟩
  rintro ⟨⟨blocks, knownForms, ws, shift⟩, side⟩ msides ⟨totals, forms, pl⟩ c u z ⟨ht, hf, hpl⟩
  have hside : ListBound knownForms c ∧ ListBound ws c ∧ ValBound shift c := by
    have := List.fst_mem_of_mem_zipIdx msides
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
    rcases this with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨listBound_grow hp (by omega), listBound_grow hw (by omega), valBound_grow hbeta (by omega)⟩
    · exact ⟨listBound_grow hq (by omega), listBound_grow hw (by omega), valBound_grow hbeta (by omega)⟩
    · refine ⟨fun _ h => by simp at h, fun v h => ?_, constant_bound _ _⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h; exact constant_bound _ _
  obtain ⟨hknown, hws, hshift⟩ := hside
  apply (ReadyWalk.liftBuild (Placements.busSelectors_ready side hpl (listBound_grow hpoint (by omega)))).bind
  rintro ⟨selectors, next⟩ u₁ c₁ w₁ ⟨hnext, hsel⟩
  have hfs : ListBound selectors[0] c₁ := hsel _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem (by omega)))
  have hts : ListBound selectors[1] c₁ := hsel _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem (by omega)))
  apply (ReadyWalk.liftBuild (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun x mx d zd =>
    readyAdd _ _ (valBound_grow hshift (by omega)) (valBound_grow (hknown x mx) (by omega)))).bind
  intro ks u₂ c₂ w₂ hks
  apply (ReadyWalk.liftBuild (dot_ready (listBound_grow hfs w₂) hks)).bind; intro known u₃ c₃ w₃ hkn
  apply (ReadyWalk.forList _ _ _ (fun (st : Array (Array SymForm) × Val) d => GridBound st.1 d ∧ ValBound st.2 d)
    ⟨hf.grow (by omega), constant_bound _ _⟩ ?_).bind
  · rintro ⟨forms', pad⟩ u₄ c₄ w₄ ⟨hf', hpad⟩
    apply (ReadyWalk.liftBuild (sum_ready _ fun v mv => (List.mem_append.mp mv).elim
      (fun mv => valBound_grow (hfs v mv) (by omega)) (fun mv => valBound_grow (hts v mv) (by omega)))).bind
    intro sm u₅ c₅ w₅ hsm
    apply (ReadyWalk.liftBuild (readyAdd _ _ hsm (constant_bound _ _))).bind; intro ones u₆ c₆ w₆ hones
    apply (ReadyWalk.liftBuild (readyAdd _ _ (valBound_grow (htrees.get _) (by omega))
      (valBound_grow hkn (by omega)))).bind
    intro y₁ u₇ c₇ w₇ hy₁
    apply (ReadyWalk.liftBuild (readyAdd _ _ hy₁ (valBound_grow hones w₇))).bind; intro y₂ u₈ c₈ w₈ hy₂
    apply (ReadyWalk.liftBuild (readyAdd _ _ hy₂ (valBound_grow hpad (by omega)))).bind; intro y₃ u₉ c₉ w₉ hy₃
    refine .pure ⟨fun v mv => ?_, hf'.grow (by omega), hnext.grow (by omega)⟩
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at mv
    exact mv.elim (fun mv => valBound_grow (ht v mv) (by omega)) (· ▸ hy₃)
  rintro ⟨selector, block⟩ mb ⟨forms', pad⟩ d u' zd ⟨hf', hpad⟩
  have hselector : ValBound selector d := valBound_grow (hts selector (List.of_mem_zip mb).1) (by omega)
  apply (ReadyWalk.forList _ _ _ FormBound (insert_bound (by intro p hp; contradiction) [] _
    (valBound_grow hshift (by omega))) ?_).bind
  · intro form u₅ d₅ z₅ hform
    apply (ReadyWalk.liftBuild (SymForm.addTerms_ready ((defaultFormBound (gridBound_row hf' _) _).grow z₅)
      (fun p mp => hform p mp) (valBound_grow hselector z₅))).bind
    intro f u₆ d₆ z₆ hfb
    apply (ReadyWalk.liftBuild (readyMul _ _ (valBound_grow hselector (by omega))
      (valBound_grow (ListBound.get (xs := pads) hpads _) (by omega)))).bind
    intro selected u₇ d₇ z₇ hselected
    apply (ReadyWalk.liftBuild (SymForm.evaluate_ready (hform.grow (by omega)) fun v mv => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mv; exact constant_bound _ _)).bind
    intro ev u₈ d₈ z₈ hev
    apply (ReadyWalk.liftBuild (readyAdd _ _ hev (constant_bound _ _))).bind; intro e₁ u₉ d₉ z₉ he₁
    apply (ReadyWalk.liftBuild (readyMul _ _ (valBound_grow hselected (by omega)) he₁)).bind
    intro e₂ u₁₀ d₁₀ z₁₀ he₂
    apply (ReadyWalk.liftBuild (readyAdd _ _ (valBound_grow hpad (by omega)) he₂)).bind
    intro e₃ u₁₁ d₁₁ z₁₁ he₃
    exact .pure ⟨update_grid_bound (hf'.grow (by omega)) _ _ f (hfb.grow (by omega)), he₃⟩
  rintro ⟨coord, k⟩ _ form d' u'' zd' hform
  apply (ReadyWalk.liftBuild (SymForm.addTerms_ready hform (fun p mp => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mp; exact constant_bound _ _) (valBound_grow (hws.get k) (by omega)))).bind
  intro form' _ _ _ hform'
  exact .pure hform'

end VerifierCircuit.Proof
