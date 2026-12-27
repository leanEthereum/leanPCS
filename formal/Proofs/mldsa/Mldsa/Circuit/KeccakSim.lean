-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Circuit.Sim
public import Membership.F0.Chi.BridgeKeccak
public import Spec.Mldsa.Circuit.Keccak
import Base.Facts

@[expose] public section

/-!
# Keccak-f[1600] on wires: the Statement's gadgets and `Mldsa.Shake`'s build the same rows

`Spec.Mldsa.Circuit.Gb.round` (one `do` block of `for` loops, as membership's `Spec.Membership.Build.round` with the
gadgets' `xor`, `chi`, `not`) is cut into its loops (`QG.round`, equal by definition, `round_eq`), and each loop is
simulated by `Mldsa.Shake.Gb`'s `mapM` (`sim_theta`, `sim_rhoPi`, `sim_chiA`, `sim_iotaA`), so `sim_round`,
`sim_keccakF` and `sim_shake256`: for every message and output length, the Statement's SHAKE256 on wires
(`Spec.Mldsa.Circuit.Gb.shake256`) and `Mldsa.Shake.Gb.shake256` make the same rows, in the same order, and return
the same wires (read by `srcTr`). The proofs are membership's (`Membership.F0.ChiBridge`'s `BridgeKeccak.lean`) for
`GbM`; the lemmas that do not involve a monad are membership's.
-/

namespace Mldsa.Circuit

open Membership.F0
open Membership.F0.ChiBridge (srcTr Ow ow_init forIn_range getD_map_srcTr get_map mapM_range_320 mapM_range_1600
  mapM_range_1600' ow_end rhoPiWrites foldl_flatMap' size_foldl_set getD_foldl_set_of_mem rhoPiWrites_nodup
  rhoPiWrites_mem)
open Spec.Membership.Build (WireState)
open Spec.Mldsa.Circuit (GbM)

namespace QG

open Spec.Membership
open Spec.Mldsa.Circuit.Gb (xor chi not)

/-- θ's column parity of lane `x`, bit `z`: a chain of four XORs. -/
def thetaCBody (a : WireState) (x z : ℕ) (_ : Array Src) : GbM Src :=
  forIn [1:5] (a.at x z) fun y acc => do
    let acc ← xor acc (a.at (x + 5 * y) z)
    pure (ForInStep.yield acc)

/-- θ's column parities. -/
def thetaC (a : WireState) : GbM (Array Src) :=
  forIn [:5] (Array.replicate (5 * 64) Src.zero) fun x s => do
    let s ← forIn [:64] s fun z s => do
      let v ← thetaCBody a x z s
      pure (ForInStep.yield (s.set! (64 * x + z) v))
    pure (ForInStep.yield s)

/-- θ's mix of column `x`, bit `z`. -/
def thetaDBody (c : Array Src) (x z : ℕ) (_ : Array Src) : GbM Src :=
  xor (c.getD (64 * ((x + 4) % 5) + z) .zero) (c.getD (64 * ((x + 1) % 5) + (z + 63) % 64) .zero)

/-- θ's mixes. -/
def thetaD (c : Array Src) : GbM (Array Src) :=
  forIn [:5] (Array.replicate (5 * 64) Src.zero) fun x s => do
    let s ← forIn [:64] s fun z s => do
      let v ← thetaDBody c x z s
      pure (ForInStep.yield (s.set! (64 * x + z) v))
    pure (ForInStep.yield s)

/-- θ on lane `i`, bit `z`, reading the array so far. -/
def thetaABody (d : Array Src) (i z : ℕ) (s : WireState) : GbM Src :=
  xor (s.at i z) (d.getD (64 * (i % 5) + z) .zero)

/-- θ's last step: each lane XORed with its column's mix, in place. -/
def thetaA (a d : Array Src) : GbM (Array Src) :=
  forIn [:25] a fun i s => do
    let s ← forIn [:64] s fun z s => do
      let v ← thetaABody d i z s
      pure (ForInStep.yield (s.set! (64 * i + z) v))
    pure (ForInStep.yield s)

/-- ρ and π, the forward assignment. -/
def rhoPiB (a : WireState) : GbM WireState :=
  forIn [:25] (Array.replicate 1600 Src.zero) fun i b =>
    have r := Spec.Keccak.keccakRho.getD i 0
    do
    let b ← forIn [:64] b fun z b =>
      have b := Array.set! b (64 * Spec.Keccak.keccakPi i + (z + r) % 64) (a.at i z)
      pure (ForInStep.yield b)
    pure (ForInStep.yield b)

/-- χ of lane `x + 5 y`, bit `z`. -/
def chiBody (b : WireState) (y x z : ℕ) (_ : Array Src) : GbM Src :=
  chi (b.at (x + 5 * y) z) (b.at ((x + 1) % 5 + 5 * y) z) (b.at ((x + 2) % 5 + 5 * y) z)

/-- χ, one row a bit, written over the state. -/
def chiA (a b : WireState) : GbM WireState :=
  forIn [:5] a fun y s => do
    let s ← forIn [:5] s fun x s => do
      let s ← forIn [:64] s fun z s => do
        let v ← chiBody b y x z s
        pure (ForInStep.yield (s.set! (64 * (x + 5 * y) + z) v))
      pure (ForInStep.yield s)
    pure (ForInStep.yield s)

/-- ι. -/
def iotaA (a : WireState) (rc : UInt64) : GbM WireState :=
  forIn [:64] a fun z s =>
    if rc >>> z.toUInt64 &&& 1 = 1 then do
      let v ← not (s.at 0 z)
      pure (ForInStep.yield (Array.set! s z v))
    else pure (ForInStep.yield s)

/-- θ. -/
def theta (a : WireState) : GbM WireState := do
  let c ← thetaC a
  let d ← thetaD c
  thetaA a d

/-- The round, its loops named. -/
def round (a : WireState) (rc : UInt64) : GbM WireState := do
  let t ← theta a
  let b ← rhoPiB t
  let s ← chiA t b
  iotaA s rc

end QG

theorem round_eq (a : WireState) (rc : UInt64) : Spec.Mldsa.Circuit.Gb.round a rc = QG.round a rc := by
  simp only [Spec.Mldsa.Circuit.Gb.round, QG.round, QG.theta, QG.thetaC, QG.thetaCBody, QG.thetaD,
    QG.thetaDBody, QG.thetaA, QG.thetaABody, QG.rhoPiB, QG.chiA, QG.chiBody, QG.iotaA, bind_assoc, bind_pure]

/-! ## Reading wires -/

/-! ## θ -/

theorem forIn_range_1_5G {β : Type} (init : β) (f : ℕ → β → GbM (ForInStep β)) :
    forIn [1:5] init f = forIn [1, 2, 3, 4] init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

theorem sim_thetaC (a : WireState) :
    SimG (QG.thetaC a) ((List.range 320).mapM fun k =>
        [1, 2, 3, 4].foldlM
          (fun acc y =>
            Mldsa.Shake.Gb.xor acc (ChiCircuit.Builder.State.get (a.map srcTr) (k / 64 + 5 * y) (k % 64)))
          (ChiCircuit.Builder.State.get (a.map srcTr) (k / 64) (k % 64)))
      (fun c cs => cs.toArray = c.map srcTr ∧ c.size = 320) := by
  rw [mapM_range_320]
  refine SimG.pure_map List.flatten (simG_fill2 5 (Array.replicate (5 * 64) .zero) 0 (by simp)
    (fun x z => 64 * x + z) (fun x z => by omega) (QG.thetaCBody a) _ ?_ [] rfl _ (ow_init _))
    fun c vss h => ?_
  · intro x hx z hz acc s _ _
    have e1 : (64 * x + z) / 64 = x := by omega
    have e2 : (64 * x + z) % 64 = z := by omega
    simp only [e1, e2]
    unfold QG.thetaCBody
    rw [forIn_range_1_5G]
    refine simG_forIn_foldlM [1, 2, 3, 4] _ _ (fun s t => t = srcTr s) _ _ (get_map a x z)
      fun y _ s t hst => ?_
    subst hst
    rw [get_map]
    exact (sim_xor _ _).bind_left fun v c hvc => SimG.pure ⟨v, rfl, hvc⟩
  · obtain ⟨h1, h2⟩ := ow_end h.1 (by simpa using h.2)
    exact ⟨h1.symm, by simpa using h2⟩

theorem sim_thetaD (c : Array Spec.Membership.Src) :
    SimG (QG.thetaD c) ((List.range 320).mapM fun k =>
        Mldsa.Shake.Gb.xor (ChiCircuit.Builder.State.get (c.map srcTr) ((k / 64 + 4) % 5) (k % 64))
          (ChiCircuit.Builder.State.get (c.map srcTr) ((k / 64 + 1) % 5) ((k % 64 + 63) % 64)))
      (fun d ds => ds.toArray = d.map srcTr ∧ d.size = 320) := by
  rw [mapM_range_320]
  refine SimG.pure_map List.flatten (simG_fill2 5 (Array.replicate (5 * 64) .zero) 0 (by simp)
    (fun x z => 64 * x + z) (fun x z => by omega) (QG.thetaDBody c) _ ?_ [] rfl _ (ow_init _))
    fun d vss h => ?_
  · intro x hx z hz acc s _ _
    have e1 : (64 * x + z) / 64 = x := by omega
    have e2 : (64 * x + z) % 64 = z := by omega
    simp only [e1, e2]
    unfold QG.thetaDBody
    rw [ChiCircuit.Builder.State.get, ChiCircuit.Builder.State.get, getD_map_srcTr, getD_map_srcTr]
    exact sim_xor _ _
  · obtain ⟨h1, h2⟩ := ow_end h.1 (by simpa using h.2)
    exact ⟨h1.symm, by simpa using h2⟩

theorem sim_thetaA (a d : Array Spec.Membership.Src) (ha : a.size = 1600) :
    SimG (QG.thetaA a d) ((List.range 1600).mapM fun k =>
        Mldsa.Shake.Gb.xor (ChiCircuit.Builder.State.get (a.map srcTr) (k / 64) (k % 64))
          (ChiCircuit.Builder.State.get (d.map srcTr) (k / 64 % 5) (k % 64)))
      (fun t ts => ts.toArray = t.map srcTr ∧ t.size = 1600) := by
  rw [mapM_range_1600]
  refine SimG.pure_map List.flatten (simG_fill2 25 a 0 (by omega)
    (fun x z => 64 * x + z) (fun x z => by omega) (QG.thetaABody d) _ ?_ [] rfl _ (ow_init _))
    fun t vss h => ?_
  · intro i hi z hz acc s hlen hs
    have e1 : (64 * i + z) / 64 = i := by omega
    have e2 : (64 * i + z) % 64 = z := by omega
    simp only [e1, e2]
    unfold QG.thetaABody
    have hsa : Spec.Membership.Build.WireState.at s i z = Spec.Membership.Build.WireState.at a i z :=
      hs.getD (by omega)
    rw [hsa, get_map, ChiCircuit.Builder.State.get, getD_map_srcTr]
    exact sim_xor _ _
  · obtain ⟨h1, h2⟩ := ow_end h.1 (by simpa [ha] using h.2)
    exact ⟨h1.symm, by simpa [ha] using h2⟩

theorem sim_theta (a : WireState) (ha : a.size = 1600) :
    SimG (QG.theta a) (Mldsa.Shake.Gb.theta (a.map srcTr))
      (fun t t' => t' = t.map srcTr ∧ t.size = 1600) := by
  unfold QG.theta Mldsa.Shake.Gb.theta
  refine (sim_thetaC a).bind fun c cs hc => ?_
  simp only [hc.1]
  refine (sim_thetaD c).bind fun d ds hd => ?_
  simp only [hd.1]
  rw [← bind_pure (QG.thetaA a d)]
  exact (sim_thetaA a d ha).bind fun t ts ht => SimG.pure ⟨ht.1, ht.2⟩

/-! ## ρ and π -/

theorem rhoPiB_eq (a : WireState) :
    QG.rhoPiB a = pure ((rhoPiWrites a).foldl (fun b p => b.set! p.1 p.2)
      (Array.replicate 1600 Spec.Membership.Src.zero)) := by
  unfold QG.rhoPiB rhoPiWrites
  simp only [forIn_range, List.forIn_pure_yield_eq_foldl, pure_bind]
  rw [foldl_flatMap']
  simp only [List.foldl_map]

theorem sim_rhoPi (a : WireState) :
    SimG (QG.rhoPiB a) (pure (ChiCircuit.Builder.rhoPi (a.map srcTr)))
      (fun b b' => b' = b.map srcTr ∧ b.size = 1600) := by
  rw [rhoPiB_eq]
  refine SimG.pure ⟨?_, by rw [size_foldl_set]; simp⟩
  apply Array.ext
  · simp only [Array.size_map, size_foldl_set]
    simp [ChiCircuit.Builder.rhoPi]
  · intro k h1 h2
    simp only [ChiCircuit.Builder.rhoPi, List.getElem_toArray, List.getElem_map, List.getElem_range,
      Array.getElem_map]
    simp only [ChiCircuit.Builder.rhoPi, List.size_toArray, List.length_map, List.length_range] at h1
    rw [get_map]
    have hsz : k < ((rhoPiWrites a).foldl (fun b p => b.set! p.1 p.2)
        (Array.replicate 1600 Spec.Membership.Src.zero)).size := by
      rw [size_foldl_set]; simpa using h1
    have := getD_foldl_set_of_mem k _ Spec.Membership.Src.zero (rhoPiWrites a)
      (Array.replicate 1600 Spec.Membership.Src.zero) (rhoPiWrites_nodup a) (rhoPiWrites_mem a k h1)
      (by simpa using h1)
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some] at this
    rw [this]

/-! ## χ -/

theorem sim_chiA (t b : WireState) (ht : t.size = 1600) :
    SimG (QG.chiA t b) ((List.range 1600).mapM fun k =>
        Mldsa.Shake.Gb.chi (ChiCircuit.Builder.State.get (b.map srcTr) (k / 64) (k % 64))
          (ChiCircuit.Builder.State.get (b.map srcTr) ((k / 64 % 5 + 1) % 5 + 5 * (k / 64 / 5)) (k % 64))
          (ChiCircuit.Builder.State.get (b.map srcTr) ((k / 64 % 5 + 2) % 5 + 5 * (k / 64 / 5)) (k % 64)))
      (fun s ss => ss.toArray = s.map srcTr ∧ s.size = 1600) := by
  rw [mapM_range_1600']
  simp only [mapM_range_320]
  unfold QG.chiA
  rw [forIn_range]
  refine SimG.pure_map List.flatten (simG_forIn (List.range 5) _ _
    (fun yss s => Ow t yss.flatten s ∧ yss.flatten.length = 320 * yss.length) [] t
    ⟨ow_init t, by simp⟩ fun i hi acc s hlen hs => ?_) fun s yss h => ?_
  · simp only [List.length_range] at hi
    simp only [List.length_nil, Nat.zero_add] at hlen
    simp only [List.getElem_range]
    rw [map_eq_pure_bind]
    refine (simG_fill2 5 t (320 * i) (by omega) (fun x z => 64 * (x + 5 * i) + z)
      (fun x z => by ring) (QG.chiBody b i) _ ?_ acc.flatten (by rw [hs.2, hlen]) s hs.1).bind
      fun s' vss h => SimG.pure ⟨s', rfl, ?_, ?_⟩
    · intro x hx z hz acc' s'' _ _
      have e1 : (320 * i + (64 * x + z)) / 64 = x + 5 * i := by omega
      have e2 : (320 * i + (64 * x + z)) % 64 = z := by omega
      have e3 : (x + 5 * i) % 5 = x := by omega
      have e4 : (x + 5 * i) / 5 = i := by omega
      simp only [e1, e2, e3, e4]
      unfold QG.chiBody
      rw [get_map, get_map, get_map]
      exact sim_chi _ _ _
    · simpa using h.1
    · simp [hs.2, h.2, hlen]
      ring
  · simp only [List.nil_append, List.length_range] at h
    have hl : yss.flatten.length = t.size := by rw [h.1.2, h.2, ht]
    obtain ⟨h1, h2⟩ := ow_end h.1.1 hl
    exact ⟨h1.symm, by rw [h2, ht]⟩

/-! ## ι -/

theorem sim_iotaA (a : WireState) (ha : a.size = 1600) (rc : UInt64) :
    SimG (QG.iotaA a rc) (Mldsa.Shake.Gb.iota (a.map srcTr) rc)
      (fun s s' => s' = s.map srcTr ∧ s.size = 1600) := by
  unfold QG.iotaA Mldsa.Shake.Gb.iota
  rw [forIn_range, ← bind_pure (forIn (List.range 64) a _)]
  refine (simG_forIn (List.range 64) _ _ (Ow a) [] a (ow_init a)
    fun i hi acc s hlen hs => ?_).bind fun s lane h => SimG.pure ?_
  · simp only [List.length_range] at hi
    simp only [List.length_nil, Nat.zero_add] at hlen
    simp only [List.getElem_range]
    have hsa : Spec.Membership.Build.WireState.at s 0 i = Spec.Membership.Build.WireState.at a 0 i :=
      hs.getD (by omega)
    by_cases hb : rc.toNat.testBit i = true
    · rw [ite_eq_left ((Base.testBit_lane rc i hi).mpr hb), ite_eq_left hb, hsa, get_map]
      refine (sim_not _).bind_left fun v c hvc => SimG.pure ⟨_, rfl, ?_⟩
      subst hvc
      rw [← hlen]
      exact hs.set (by omega) v
    · rw [ite_eq_right (fun h => hb ((Base.testBit_lane rc i hi).mp h)), ite_eq_right hb, get_map]
      refine SimG.pure ⟨s, rfl, ?_⟩
      have := hs.keep (by omega)
      rw [hlen, show Spec.Membership.Build.WireState.at a 0 i = a.getD i .zero by
        simp [Spec.Membership.Build.WireState.at]] at *
      assumption
  · simp only [List.nil_append, List.length_range] at h
    obtain ⟨hs, hl⟩ := h
    have hsz := hs.size (by omega)
    refine ⟨?_, by rw [hsz, ha]⟩
    unfold Ow at hs
    apply Array.toList_inj.mp
    rw [Array.toList_map, hs]
    apply List.ext_getElem (by simp [hl, ha])
    intro k h1 h2
    have hk : k < 1600 := by simp at h1 h2; omega
    simp only [List.getElem_map, List.getElem_range]
    by_cases hk64 : k < 64
    · rw [ite_eq_left hk64, List.getElem_append_left (by omega)]
      simp [Array.getD_eq_getD_getElem?, hl, hk64]
    · rw [ite_eq_right hk64, List.getElem_append_right (by omega), List.getElem_map, List.getElem_drop,
        getD_map_srcTr, Array.getElem_toList]
      congr 1
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      congr 1
      omega

/-! ## A round, Keccak-f[1600], SHAKE256-320 of a block -/

theorem sim_round (a : WireState) (ha : a.size = 1600) (rc : UInt64) :
    SimG (Spec.Mldsa.Circuit.Gb.round a rc) (Mldsa.Shake.Gb.round (a.map srcTr) rc)
      (fun s s' => s' = s.map srcTr ∧ s.size = 1600) := by
  rw [round_eq]
  unfold QG.round Mldsa.Shake.Gb.round
  refine (sim_theta a ha).bind fun t t' ht => ?_
  obtain ⟨rfl, hts⟩ := ht
  refine (sim_rhoPi t).bind_pure_left fun b hb => ?_
  simp only [hb.1, Mldsa.Shake.Gb.chiStep, bind_assoc, pure_bind]
  exact (sim_chiA t b hts).bind fun s ss hs => by
    rw [hs.1]
    exact sim_iotaA s hs.2 rc

theorem sim_keccakF (a : WireState) (ha : a.size = 1600) :
    SimG (Spec.Mldsa.Circuit.Gb.keccakF a) (Mldsa.Shake.Gb.keccakF (a.map srcTr))
      (fun s s' => s' = s.map srcTr ∧ s.size = 1600) := by
  unfold Spec.Mldsa.Circuit.Gb.keccakF Mldsa.Shake.Gb.keccakF
  refine simG_foldlM _ _ _ (fun s s' => s' = s.map srcTr ∧ s.size = 1600) a _ ⟨rfl, ha⟩
    fun rc _ s t hst => ?_
  obtain ⟨rfl, hs⟩ := hst
  exact sim_round s hs rc

end Mldsa.Circuit

end
