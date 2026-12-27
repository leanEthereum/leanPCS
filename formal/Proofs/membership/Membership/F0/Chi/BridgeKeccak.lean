-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Chi.BridgeLoops
public import Membership.F0.Circ.Wiring
import Base.Facts

@[expose] public section

/-!
# Keccak-f[1600] on wires: the two transcriptions build the same rows

A statement builder's round (`Spec.Membership.Gates.round`, one `do` block of `for` loops, filling arrays by `set!`;
ρ and π by the forward assignment) is cut into its loops (`Q.round`, equal by definition, `round_eq`), and each loop
is simulated by `ChiCircuit`'s `mapM` on the matching XOR (`sim_theta`, `sim_rhoPi`, `sim_chiA`, `sim_iotaA`), so
`sim_round` and `GatesSim.keccakF`: for every builder whose gadgets simulate F0b's (`GatesSim`: membership's, ML-DSA's
`Gb`), Keccak-f[1600] on wires makes the same rows, in the same order, and returns the same wires (read by `srcTr`).
For membership: `sim_keccakF` and `sim_shake`, SHAKE256 of a one-block message.
-/

namespace Membership.F0.ChiBridge

open Spec.Membership.Build (WireState)

/-! ## A statement builder's round, cut into its loops -/

namespace Q

open Spec.Membership

variable {σ : Type} (G : Gates (StateM σ))

/-- θ's column parity of lane `x`, bit `z`: a chain of four XORs. -/
def thetaCBody (a : WireState) (x z : ℕ) (_ : Array Src) : StateM σ Src :=
  forIn [1:5] (a.at x z) fun y acc => do
    let acc ← G.xor acc (a.at (x + 5 * y) z)
    pure (ForInStep.yield acc)

/-- θ's column parities. -/
def thetaC (a : WireState) : StateM σ (Array Src) :=
  forIn [:5] (Array.replicate (5 * 64) Src.zero) fun x s => do
    let s ← forIn [:64] s fun z s => do
      let v ← thetaCBody G a x z s
      pure (ForInStep.yield (s.set! (64 * x + z) v))
    pure (ForInStep.yield s)

/-- θ's mix of column `x`, bit `z`. -/
def thetaDBody (c : Array Src) (x z : ℕ) (_ : Array Src) : StateM σ Src :=
  G.xor (c.getD (64 * ((x + 4) % 5) + z) .zero) (c.getD (64 * ((x + 1) % 5) + (z + 63) % 64) .zero)

/-- θ's mixes. -/
def thetaD (c : Array Src) : StateM σ (Array Src) :=
  forIn [:5] (Array.replicate (5 * 64) Src.zero) fun x s => do
    let s ← forIn [:64] s fun z s => do
      let v ← thetaDBody G c x z s
      pure (ForInStep.yield (s.set! (64 * x + z) v))
    pure (ForInStep.yield s)

/-- θ on lane `i`, bit `z`, reading the array so far. -/
def thetaABody (d : Array Src) (i z : ℕ) (s : WireState) : StateM σ Src :=
  G.xor (s.at i z) (d.getD (64 * (i % 5) + z) .zero)

/-- θ's last step: each lane XORed with its column's mix, in place. -/
def thetaA (a d : Array Src) : StateM σ (Array Src) :=
  forIn [:25] a fun i s => do
    let s ← forIn [:64] s fun z s => do
      let v ← thetaABody G d i z s
      pure (ForInStep.yield (s.set! (64 * i + z) v))
    pure (ForInStep.yield s)

/-- ρ and π, the forward assignment. -/
def rhoPiB (a : WireState) : StateM σ WireState :=
  forIn [:25] (Array.replicate 1600 Src.zero) fun i b =>
    have r := Spec.Keccak.keccakRho.getD i 0
    do
    let b ← forIn [:64] b fun z b =>
      have b := Array.set! b (64 * Spec.Keccak.keccakPi i + (z + r) % 64) (a.at i z)
      pure (ForInStep.yield b)
    pure (ForInStep.yield b)

/-- χ of lane `x + 5 y`, bit `z`. -/
def chiBody (b : WireState) (y x z : ℕ) (_ : Array Src) : StateM σ Src :=
  G.chi (b.at (x + 5 * y) z) (b.at ((x + 1) % 5 + 5 * y) z) (b.at ((x + 2) % 5 + 5 * y) z)

/-- χ, one row a bit, written over the state. -/
def chiA (a b : WireState) : StateM σ WireState :=
  forIn [:5] a fun y s => do
    let s ← forIn [:5] s fun x s => do
      let s ← forIn [:64] s fun z s => do
        let v ← chiBody G b y x z s
        pure (ForInStep.yield (s.set! (64 * (x + 5 * y) + z) v))
      pure (ForInStep.yield s)
    pure (ForInStep.yield s)

/-- ι. -/
def iotaA (a : WireState) (rc : UInt64) : StateM σ WireState :=
  forIn [:64] a fun z s =>
    if rc >>> z.toUInt64 &&& 1 = 1 then do
      let v ← G.not (s.at 0 z)
      pure (ForInStep.yield (Array.set! s z v))
    else pure (ForInStep.yield s)

/-- θ. -/
def theta (a : WireState) : StateM σ WireState := do
  let c ← thetaC G a
  let d ← thetaD G c
  thetaA G a d

/-- The round, its loops named. -/
def round (a : WireState) (rc : UInt64) : StateM σ WireState := do
  let t ← theta G a
  let b ← rhoPiB t
  let s ← chiA G t b
  iotaA G s rc

end Q

/-- A statement builder's round is its loops in order. -/
theorem round_eq {σ : Type} (G : Spec.Membership.Gates (StateM σ)) (a : WireState) (rc : UInt64) :
    G.round a rc = Q.round G a rc := by
  simp only [Spec.Membership.Gates.round, Q.round, Q.theta, Q.thetaC, Q.thetaCBody, Q.thetaD,
    Q.thetaDBody, Q.thetaA, Q.thetaABody, Q.rhoPiB, Q.chiA, Q.chiBody, Q.iotaA, bind_assoc, bind_pure]

/-! ## Reading wires -/

theorem getD_map_srcTr (a : Array Spec.Membership.Src) (k : ℕ) :
    (a.map srcTr).getD k .zero = srcTr (a.getD k .zero) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[k]? <;> rfl

theorem get_map (a : WireState) (i z : ℕ) :
    ChiCircuit.Builder.State.get (a.map srcTr) i z = srcTr (a.at i z) :=
  getD_map_srcTr a _

theorem mapM_range_320 {α : Type} (g : ℕ → ChiCircuit.BuildM α) :
    (List.range 320).mapM g =
      List.flatten <$> (List.range 5).mapM fun x => (List.range 64).mapM fun z => g (64 * x + z) :=
  mapM_range_mul 64 g 5

theorem mapM_range_1600 {α : Type} (g : ℕ → ChiCircuit.BuildM α) :
    (List.range 1600).mapM g =
      List.flatten <$> (List.range 25).mapM fun x => (List.range 64).mapM fun z => g (64 * x + z) :=
  mapM_range_mul 64 g 25

theorem mapM_range_1600' {α : Type} (g : ℕ → ChiCircuit.BuildM α) :
    (List.range 1600).mapM g =
      List.flatten <$> (List.range 5).mapM fun y => (List.range 320).mapM fun w => g (320 * y + w) :=
  mapM_range_mul 320 g 5

/-- The end of a fill: the whole array overwritten. -/
theorem ow_end {c₀ s : Array Spec.Membership.Src} {acc : List ChiCircuit.Src} (h : Ow c₀ acc s)
    (hl : acc.length = c₀.size) : s.map srcTr = acc.toArray ∧ s.size = c₀.size :=
  ⟨h.full hl, h.size hl.le⟩

/-! ## Loops and the forward assignment -/

/-- A `for` loop over `[1:5]` is one over `[1, 2, 3, 4]`, in any monad. -/
theorem forIn_range_1_5 {m : Type → Type} [Monad m] {β : Type} (init : β) (f : ℕ → β → m (ForInStep β)) :
    forIn [1:5] init f = forIn [1, 2, 3, 4] init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

/-- The forward assignment as one fold over the writes. -/
def rhoPiWrites (a : WireState) : List (ℕ × Spec.Membership.Src) :=
  (List.range 25).flatMap fun i => (List.range 64).map fun z =>
    (64 * Spec.Keccak.keccakPi i + (z + Spec.Keccak.keccakRho.getD i 0) % 64, a.at i z)

theorem foldl_flatMap' {α β γ : Type} (f : α → List β) (g : γ → β → γ) :
    ∀ (l : List α) (init : γ),
      (l.flatMap f).foldl g init = l.foldl (fun acc x => (f x).foldl g acc) init
  | [], _ => rfl
  | x :: l, init => by rw [List.flatMap_cons, List.foldl_append, List.foldl_cons, foldl_flatMap']

section

variable {σ : Type} {tr : σ → ChiCircuit.Builder} {G : Spec.Membership.Gates (StateM σ)}
  {xor : ChiCircuit.Src → ChiCircuit.Src → ChiCircuit.BuildM ChiCircuit.Src}

/-! ## θ -/

theorem sim_thetaC (hG : GatesSim tr G xor) (a : WireState) :
    Sim tr (Q.thetaC G a) ((List.range 320).mapM fun k =>
        [1, 2, 3, 4].foldlM
          (fun acc y =>
            xor acc (ChiCircuit.Builder.State.get (a.map srcTr) (k / 64 + 5 * y) (k % 64)))
          (ChiCircuit.Builder.State.get (a.map srcTr) (k / 64) (k % 64)))
      (fun c cs => cs.toArray = c.map srcTr ∧ c.size = 320) := by
  rw [mapM_range_320]
  refine Sim.pure_map List.flatten (sim_fill2 5 (Array.replicate (5 * 64) .zero) 0 (by simp)
    (fun x z => 64 * x + z) (fun x z => by omega) (Q.thetaCBody G a) _ ?_ [] rfl _ (ow_init _))
    fun c vss h => ?_
  · intro x hx z hz acc s _ _
    have e1 : (64 * x + z) / 64 = x := by omega
    have e2 : (64 * x + z) % 64 = z := by omega
    simp only [e1, e2]
    unfold Q.thetaCBody
    rw [forIn_range_1_5]
    refine sim_forIn_foldlM [1, 2, 3, 4] _ _ (fun s t => t = srcTr s) _ _ (get_map a x z)
      fun y _ s t hst => ?_
    subst hst
    rw [get_map]
    exact (hG.xor _ _).bind_left fun v c hvc => Sim.pure ⟨v, rfl, hvc⟩
  · obtain ⟨h1, h2⟩ := ow_end h.1 (by simpa using h.2)
    exact ⟨h1.symm, by simpa using h2⟩

theorem sim_thetaD (hG : GatesSim tr G xor) (c : Array Spec.Membership.Src) :
    Sim tr (Q.thetaD G c) ((List.range 320).mapM fun k =>
        xor (ChiCircuit.Builder.State.get (c.map srcTr) ((k / 64 + 4) % 5) (k % 64))
          (ChiCircuit.Builder.State.get (c.map srcTr) ((k / 64 + 1) % 5) ((k % 64 + 63) % 64)))
      (fun d ds => ds.toArray = d.map srcTr ∧ d.size = 320) := by
  rw [mapM_range_320]
  refine Sim.pure_map List.flatten (sim_fill2 5 (Array.replicate (5 * 64) .zero) 0 (by simp)
    (fun x z => 64 * x + z) (fun x z => by omega) (Q.thetaDBody G c) _ ?_ [] rfl _ (ow_init _))
    fun d vss h => ?_
  · intro x hx z hz acc s _ _
    have e1 : (64 * x + z) / 64 = x := by omega
    have e2 : (64 * x + z) % 64 = z := by omega
    simp only [e1, e2]
    unfold Q.thetaDBody
    rw [ChiCircuit.Builder.State.get, ChiCircuit.Builder.State.get, getD_map_srcTr, getD_map_srcTr]
    exact hG.xor _ _
  · obtain ⟨h1, h2⟩ := ow_end h.1 (by simpa using h.2)
    exact ⟨h1.symm, by simpa using h2⟩

theorem sim_thetaA (hG : GatesSim tr G xor) (a d : Array Spec.Membership.Src) (ha : a.size = 1600) :
    Sim tr (Q.thetaA G a d) ((List.range 1600).mapM fun k =>
        xor (ChiCircuit.Builder.State.get (a.map srcTr) (k / 64) (k % 64))
          (ChiCircuit.Builder.State.get (d.map srcTr) (k / 64 % 5) (k % 64)))
      (fun t ts => ts.toArray = t.map srcTr ∧ t.size = 1600) := by
  rw [mapM_range_1600]
  refine Sim.pure_map List.flatten (sim_fill2 25 a 0 (by omega)
    (fun x z => 64 * x + z) (fun x z => by omega) (Q.thetaABody G d) _ ?_ [] rfl _ (ow_init _))
    fun t vss h => ?_
  · intro i hi z hz acc s hlen hs
    have e1 : (64 * i + z) / 64 = i := by omega
    have e2 : (64 * i + z) % 64 = z := by omega
    simp only [e1, e2]
    unfold Q.thetaABody
    have hsa : Spec.Membership.Build.WireState.at s i z = Spec.Membership.Build.WireState.at a i z :=
      hs.getD (by omega)
    rw [hsa, get_map, ChiCircuit.Builder.State.get, getD_map_srcTr]
    exact hG.xor _ _
  · obtain ⟨h1, h2⟩ := ow_end h.1 (by simpa [ha] using h.2)
    exact ⟨h1.symm, by simpa [ha] using h2⟩

theorem sim_theta (hG : GatesSim tr G xor) (a : WireState) (ha : a.size = 1600) :
    Sim tr (Q.theta G a) (ChiCircuit.Builder.thetaOf xor (a.map srcTr))
      (fun t t' => t' = t.map srcTr ∧ t.size = 1600) := by
  unfold Q.theta ChiCircuit.Builder.thetaOf
  refine (sim_thetaC hG a).bind fun c cs hc => ?_
  simp only [hc.1]
  refine (sim_thetaD hG c).bind fun d ds hd => ?_
  simp only [hd.1]
  rw [← bind_pure (Q.thetaA G a d)]
  exact (sim_thetaA hG a d ha).bind fun t ts ht => Sim.pure ⟨ht.1, ht.2⟩

/-! ## ρ and π -/

theorem rhoPiB_eq (a : WireState) :
    (Q.rhoPiB a : StateM σ WireState) = pure ((rhoPiWrites a).foldl (fun b p => b.set! p.1 p.2)
      (Array.replicate 1600 Spec.Membership.Src.zero)) := by
  unfold Q.rhoPiB rhoPiWrites
  simp only [forIn_range, List.forIn_pure_yield_eq_foldl, pure_bind]
  rw [foldl_flatMap']
  simp only [List.foldl_map]

theorem size_foldl_set {α : Type} : ∀ (ps : List (ℕ × α)) (b : Array α),
    (ps.foldl (fun b p => b.set! p.1 p.2) b).size = b.size
  | [], _ => rfl
  | p :: ps, b => by rw [List.foldl_cons, size_foldl_set ps, Base.size_set!]

theorem getD_foldl_set_of_not_mem {α : Type} (k : ℕ) (d : α) : ∀ (ps : List (ℕ × α)) (b : Array α),
    k ∉ ps.map Prod.fst → (ps.foldl (fun b p => b.set! p.1 p.2) b).getD k d = b.getD k d
  | [], _, _ => rfl
  | p :: ps, b, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, getD_foldl_set_of_not_mem k d ps _ h.2, Base.getD_set!_ne _ _ _
      (Ne.symm h.1)]

theorem getD_foldl_set_of_mem {α : Type} (k : ℕ) (v d : α) : ∀ (ps : List (ℕ × α)) (b : Array α),
    (ps.map Prod.fst).Nodup → (k, v) ∈ ps → k < b.size →
      (ps.foldl (fun b p => b.set! p.1 p.2) b).getD k d = v
  | [], _, _, h, _ => absurd h (List.not_mem_nil)
  | p :: ps, b, hn, hm, hk => by
    rw [List.foldl_cons]
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [getD_foldl_set_of_not_mem k d ps _ hn.1, Base.getD_set!_eq _ _ _ hk]
    · exact getD_foldl_set_of_mem k v d ps _ hn.2 hm (by rw [Base.size_set!]; exact hk)

theorem rho_lt : ∀ i < 25, Base.Keccak.rho i < 64 := by decide

theorem rhoPiWrites_nodup (a : WireState) : ((rhoPiWrites a).map Prod.fst).Nodup := by
  simp only [rhoPiWrites, List.map_flatMap, List.map_map]
  rw [List.nodup_flatMap]
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [List.nodup_map_iff_inj_on (List.nodup_range)]
    intro z hz z' hz' h
    simp only [List.mem_range, Function.comp] at hz hz' h
    omega
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range)
    intro i j hi hj hij
    simp only [List.mem_range] at hi hj
    show List.Disjoint _ _
    rw [List.disjoint_left]
    intro k hk hk'
    simp only [List.mem_map, List.mem_range, Function.comp] at hk hk'
    obtain ⟨z, hz, rfl⟩ := hk
    obtain ⟨z', hz', he⟩ := hk'
    have h1 : Spec.Keccak.keccakPi i = Spec.Keccak.keccakPi j := by
      have := Nat.mod_lt (z + Spec.Keccak.keccakRho.getD i 0) (by norm_num : 0 < 64)
      have := Nat.mod_lt (z' + Spec.Keccak.keccakRho.getD j 0) (by norm_num : 0 < 64)
      omega
    apply hij
    rw [← Base.Keccak.piInv_keccakPi i hi, ← Base.Keccak.piInv_keccakPi j hj, h1]

theorem rhoPiWrites_mem (a : WireState) (k : ℕ) (hk : k < 1600) :
    (k, a.at (Base.Keccak.piInv (k / 64)) ((k % 64 + 64 - Base.Keccak.rho (Base.Keccak.piInv (k / 64))) % 64))
      ∈ rhoPiWrites a := by
  have hk64 : k / 64 < 25 := by omega
  have hi := Base.Keccak.piInv_lt (k / 64) hk64
  have hr := rho_lt _ hi
  simp only [rhoPiWrites, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨Base.Keccak.piInv (k / 64), hi,
    (k % 64 + 64 - Base.Keccak.rho (Base.Keccak.piInv (k / 64))) % 64,
    Nat.mod_lt _ (by norm_num), ?_⟩
  rw [Base.Keccak.rho_eq _ hi, Base.Keccak.keccakPi_piInv _ hk64]
  refine Prod.ext ?_ rfl
  simp only
  omega

theorem sim_rhoPi (a : WireState) :
    Sim tr (Q.rhoPiB a) (pure (ChiCircuit.Builder.rhoPi (a.map srcTr)))
      (fun b b' => b' = b.map srcTr ∧ b.size = 1600) := by
  rw [rhoPiB_eq]
  refine Sim.pure ⟨?_, by rw [size_foldl_set]; simp⟩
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

theorem sim_chiA (hG : GatesSim tr G xor) (t b : WireState) (ht : t.size = 1600) :
    Sim tr (Q.chiA G t b) ((List.range 1600).mapM fun k =>
        ChiCircuit.Builder.chiOf xor (ChiCircuit.Builder.State.get (b.map srcTr) (k / 64) (k % 64))
          (ChiCircuit.Builder.State.get (b.map srcTr) ((k / 64 % 5 + 1) % 5 + 5 * (k / 64 / 5)) (k % 64))
          (ChiCircuit.Builder.State.get (b.map srcTr) ((k / 64 % 5 + 2) % 5 + 5 * (k / 64 / 5)) (k % 64)))
      (fun s ss => ss.toArray = s.map srcTr ∧ s.size = 1600) := by
  rw [mapM_range_1600']
  simp only [mapM_range_320]
  unfold Q.chiA
  rw [forIn_range]
  refine Sim.pure_map List.flatten (sim_forIn (List.range 5) _ _
    (fun yss s => Ow t yss.flatten s ∧ yss.flatten.length = 320 * yss.length) [] t
    ⟨ow_init t, by simp⟩ fun i hi acc s hlen hs => ?_) fun s yss h => ?_
  · simp only [List.length_range] at hi
    simp only [List.length_nil, Nat.zero_add] at hlen
    simp only [List.getElem_range]
    rw [map_eq_pure_bind]
    refine (sim_fill2 5 t (320 * i) (by omega) (fun x z => 64 * (x + 5 * i) + z)
      (fun x z => by ring) (Q.chiBody G b i) _ ?_ acc.flatten (by rw [hs.2, hlen]) s hs.1).bind
      fun s' vss h => Sim.pure ⟨s', rfl, ?_, ?_⟩
    · intro x hx z hz acc' s'' _ _
      have e1 : (320 * i + (64 * x + z)) / 64 = x + 5 * i := by omega
      have e2 : (320 * i + (64 * x + z)) % 64 = z := by omega
      have e3 : (x + 5 * i) % 5 = x := by omega
      have e4 : (x + 5 * i) / 5 = i := by omega
      simp only [e1, e2, e3, e4]
      unfold Q.chiBody
      rw [get_map, get_map, get_map]
      exact hG.chi _ _ _
    · simpa using h.1
    · simp [hs.2, h.2, hlen]
      ring
  · simp only [List.nil_append, List.length_range] at h
    have hl : yss.flatten.length = t.size := by rw [h.1.2, h.2, ht]
    obtain ⟨h1, h2⟩ := ow_end h.1.1 hl
    exact ⟨h1.symm, by rw [h2, ht]⟩

/-! ## ι -/

theorem sim_iotaA (hG : GatesSim tr G xor) (a : WireState) (ha : a.size = 1600) (rc : UInt64) :
    Sim tr (Q.iotaA G a rc) (ChiCircuit.Builder.iota (a.map srcTr) rc)
      (fun s s' => s' = s.map srcTr ∧ s.size = 1600) := by
  unfold Q.iotaA ChiCircuit.Builder.iota
  rw [forIn_range, ← bind_pure (forIn (List.range 64) a _)]
  refine (sim_forIn (List.range 64) _ _ (Ow a) [] a (ow_init a)
    fun i hi acc s hlen hs => ?_).bind fun s lane h => Sim.pure ?_
  · simp only [List.length_range] at hi
    simp only [List.length_nil, Nat.zero_add] at hlen
    simp only [List.getElem_range]
    have hsa : Spec.Membership.Build.WireState.at s 0 i = Spec.Membership.Build.WireState.at a 0 i :=
      hs.getD (by omega)
    by_cases hb : rc.toNat.testBit i = true
    · rw [ite_eq_left ((Base.testBit_lane rc i hi).mpr hb), ite_eq_left hb, hsa, get_map]
      refine (hG.not _).bind_left fun v c hvc => Sim.pure ⟨_, rfl, ?_⟩
      subst hvc
      rw [← hlen]
      exact hs.set (by omega) v
    · rw [ite_eq_right (fun h => hb ((Base.testBit_lane rc i hi).mp h)), ite_eq_right hb, get_map]
      refine Sim.pure ⟨s, rfl, ?_⟩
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

/-! ## A round and Keccak-f[1600] -/

theorem sim_round (hG : GatesSim tr G xor) (a : WireState) (ha : a.size = 1600) (rc : UInt64) :
    Sim tr (G.round a rc) (ChiCircuit.Builder.roundOf xor (a.map srcTr) rc)
      (fun s s' => s' = s.map srcTr ∧ s.size = 1600) := by
  rw [round_eq G]
  unfold Q.round ChiCircuit.Builder.roundOf
  refine (sim_theta hG a ha).bind fun t t' ht => ?_
  obtain ⟨rfl, hts⟩ := ht
  refine (sim_rhoPi t).bind_pure_left fun b hb => ?_
  simp only [hb.1, ChiCircuit.Builder.chiStepOf, bind_assoc, pure_bind]
  exact (sim_chiA hG t b hts).bind fun s ss hs => by
    rw [hs.1]
    exact sim_iotaA hG s hs.2 rc

/-- **Keccak-f[1600]**: a statement builder's and F0b's on `xor` make the same rows in the same order and return the
same wires. -/
theorem GatesSim.keccakF (hG : GatesSim tr G xor) (a : WireState) (ha : a.size = 1600) :
    Sim tr (G.keccakF a) (ChiCircuit.Builder.keccakFOf xor (a.map srcTr))
      (fun s s' => s' = s.map srcTr ∧ s.size = 1600) := by
  unfold Spec.Membership.Gates.keccakF ChiCircuit.Builder.keccakFOf
  refine sim_foldlM _ _ _ (fun s s' => s' = s.map srcTr ∧ s.size = 1600) a _ ⟨rfl, ha⟩
    fun rc _ s t hst => ?_
  obtain ⟨rfl, hs⟩ := hst
  exact sim_round hG s hs rc

end

/-! ## Membership's Keccak-f[1600] and SHAKE256 of a block -/

/-- Membership's Keccak-f[1600] on wires is F0b's. -/
theorem sim_keccakF (a : WireState) (ha : a.size = 1600) :
    SimR (Spec.Membership.Build.keccakF a) (ChiCircuit.Builder.keccakF (a.map srcTr))
      (fun s s' => s' = s.map srcTr ∧ s.size = 1600) :=
  gatesSim.keccakF a ha

/-- **SHAKE256 of a one-block message on wires**: the same rows, the same output wires. -/
theorem sim_shake (m : List Spec.Membership.Src) (out : ℕ) :
    SimR (Spec.Membership.Build.shake m out) (ChiCircuit.Builder.shakeBlock (m.map srcTr).toArray out)
      (fun o c => c = (o.map srcTr).toArray) := by
  unfold Spec.Membership.Build.shake ChiCircuit.Builder.shakeBlock
  have hst : (Array.ofFn (n := 1600) fun i : Fin 1600 =>
      if i.val < m.length then m.getD i.val Spec.Membership.Src.zero
      else if i.val < m.length + 5 then Spec.Membership.Src.one
      else if i.val = 64 * 16 + 63 then Spec.Membership.Src.one
      else Spec.Membership.Src.zero).map srcTr =
      ((List.range 1600).map fun k =>
        if k < (m.map srcTr).toArray.size then (m.map srcTr).toArray.getD k .zero
        else if k < (m.map srcTr).toArray.size + 5 then .one
        else if k = 64 * 16 + 63 then .one
        else .zero).toArray := by
    apply Array.ext (by simp)
    intro k h1 h2
    simp only [Array.size_map, Array.size_ofFn] at h1
    simp only [Array.getElem_map, Array.getElem_ofFn, List.getElem_toArray, List.getElem_map,
      List.getElem_range, List.size_toArray, List.length_map]
    by_cases hk : k < m.length
    · simp only [hk, ite_true]
      simp only [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        List.getElem?_map]
      cases m[k]? <;> rfl
    · simp only [hk, ite_false]
      by_cases h5 : k < m.length + 5
      · simp [h5]
      · by_cases h16 : k = 64 * 16 + 63
        · simp [h16]
        · simp [h5, h16]
  rw [← hst]
  refine (sim_keccakF _ (by simp)).bind fun out out' h => Sim.pure ?_
  rw [h.1]
  apply Array.ext (by simp)
  intro k h1 h2
  simp only [List.size_toArray, List.length_map, List.length_range] at h1
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, getD_map_srcTr]

end Membership.F0.ChiBridge

end
