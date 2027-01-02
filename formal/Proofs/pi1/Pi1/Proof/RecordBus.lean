module

public import Pi1.Proof.RecordScalar

/-!
# π1's bus simulates

`Spec.Pi1.bus`, `Bus.combine` and `Bus.weights` on the recorder simulate them on `E`. A point, a form, the draws,
a bus and a builder are related field by field. The data fields of a bus and a builder are equal.
-/

@[expose] public section

namespace Pi1.Proof.Record

open Spec Spec.Scalar Spec.Transcript LeanVM.Parameters Spec.Record Spec.Pi1
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

variable {env : Env}

/-! ## Related structures -/

instance : Rel (Point Nat) (Point E) where
  R w p p' := match p, p' with
    | .eq c, .eq c' => Rel.R w c c'
    | .sum, .sum => True
    | _, _ => False
  mono := by
    intro _ _ h p p' hp
    cases p <;> cases p' <;> simp_all only
    exact Rel.mono h hp

instance : Rel (Aff Nat) (Aff E) where
  R w a a' := Rel.R w a.constant a'.constant ∧ Rel.R w a.terms a'.terms
  mono := by intro _ _ h _ _ ha; exact ⟨Rel.mono h ha.1, Rel.mono h ha.2⟩

instance : Rel (Draws Nat) (Draws E) where
  R w d d' := Rel.R w d.alpha d'.alpha ∧ Rel.R w d.zeta d'.zeta ∧ Rel.R w d.gamma d'.gamma ∧ Rel.R w d.t d'.t ∧
    Rel.R w d.eta d'.eta
  mono := by
    intro _ _ h _ _ hd
    exact ⟨Rel.mono h hd.1, Rel.mono h hd.2.1, Rel.mono h hd.2.2.1, Rel.mono h hd.2.2.2.1, Rel.mono h hd.2.2.2.2⟩

instance : Rel (Bus Nat) (Bus E) where
  R w b b' := Rel.R w b.points b'.points ∧ b.reads = b'.reads ∧ Rel.R w b.pairs b'.pairs
  mono := by intro _ _ h _ _ hb; exact ⟨Rel.mono h hb.1, hb.2.1, Rel.mono h hb.2.2⟩

instance : Rel (Builder Nat) (Builder E) where
  R w b b' := b.layout = b'.layout ∧ Rel.R w b.draws b'.draws ∧ Rel.R w b.w b'.w ∧ b.index = b'.index ∧
    b.points = b'.points ∧ Rel.R w b.list b'.list ∧ Rel.R w b.pulled b'.pulled ∧ b.reads = b'.reads
  mono := by
    intro _ _ h _ _ hb
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hb
    exact ⟨h1, Rel.mono h h2, Rel.mono h h3, h4, h5, Rel.mono h h6, Rel.mono h h7, h8⟩

/-! ## Maps, points and forms -/

theorem rel_pointEq {w : Val} {c : List Nat} {c' : List E} (h : Rel.R w c c') :
    Rel.R w (Point.eq c) (Point.eq c') := h

theorem rel_pointSum {w : Val} : Rel.R w (Point.sum : Point Nat) (Point.sum : Point E) := trivial

theorem rel_ofConstant {w : Val} {c : Nat} {c' : E} (h : Rel.R w c c') :
    Rel.R w (Aff.ofConstant c) (Aff.ofConstant c') := ⟨h, rel_nil⟩

theorem sim_entryAdd {κ : Type} [Ord κ] [Rel κ κ] [Rel.Data κ] {w : Val} {map : List (κ × Nat)}
    {map' : List (κ × E)} (hm : Rel.R w map map') (key : κ) {value : RecordM Nat} {value' : ChannelM Id E}
    (hv : ∀ w', w.Le w' → SimAt env w' value value') :
    SimAt env w (entryAdd map key value) (entryAdd map' key value') := by
  unfold entryAdd
  have hl := rel_lookupOrdered hm key
  generalize lookupOrdered map key = o at hl ⊢
  generalize lookupOrdered map' key = o' at hl ⊢
  rcases o with _ | o <;> rcases o' with _ | o' <;> dsimp only
  all_goals first
  | exact (hl : False).elim
  | refine SimAt.bind (α := Nat) (β := E) (γ := List (κ × Nat)) (δ := List (κ × E))
      (by first | exact sim_zero | exact SimAt.pure hl) fun w1 a a' hw1 ha ↦ ?_
    refine SimAt.bind (hv w1 hw1) fun w2 x x' hw2 hx ↦ ?_
    refine SimAt.bind (sim_add (Rel.mono hw2 ha) hx) fun w3 s s' hw3 hs ↦ ?_
    exact SimAt.pure (rel_insertOrdered ⟨Rel.Data.refl _ key, hs⟩ (Rel.mono ((hw1.trans hw2).trans hw3) hm))

theorem sim_entryAddMul {κ : Type} [Ord κ] [Rel κ κ] [Rel.Data κ] {w : Val} {map : List (κ × Nat)}
    {map' : List (κ × E)} (hm : Rel.R w map map') (key : κ) {k x : Nat} {k' x' : E} (hk : Rel.R w k k')
    (hx : Rel.R w x x') :
    SimAt env w (entryAdd map key (Channel.mul k x)) (entryAdd map' key (Channel.mul k' x')) :=
  sim_entryAdd hm key fun _ hw ↦ sim_mul (Rel.mono hw hk) (Rel.mono hw hx)

theorem sim_pointAt {w : Val} {p : Point Nat} {p' : Point E} (hp : Rel.R w p p') {r : List Nat} {r' : List E}
    (hr : Rel.R w r r') : SimAt env w (p.at r) (p'.at r') := by
  rcases p with c | _ <;> rcases p' with c' | _
  · have hc : Rel.R w c c' := hp
    unfold Point.at
    dsimp only
    sauto
  · exact (hp : False).elim
  · exact (hp : False).elim
  · exact sim_one

theorem sim_affAdd {w : Val} {form other : Aff Nat} {form' other' : Aff E} (hf : Rel.R w form form')
    (ho : Rel.R w other other') {k : Nat} {k' : E} (hk : Rel.R w k k') :
    SimAt env w (form.add other k) (form'.add other' k') := by
  obtain ⟨hfc, hft⟩ := hf
  obtain ⟨hoc, hot⟩ := ho
  unfold Aff.add
  sstep (sim_mul hk hoc)
  refine SimAt.bind (sim_add hfc (by assumption)) fun w1 c c' hw1 hc ↦ ?_
  rel_up hw1
  refine SimAt.bind (SimAt.foldlM (fun w2 t t' p p' hw2 ht hp ↦ ?_) hot hft) fun w3 t t' hw3 ht ↦ ?_
  · obtain ⟨read, x⟩ := p
    obtain ⟨read', x'⟩ := p'
    obtain ⟨hread, hx⟩ := hp
    cases Rel.Data.eq hread
    exact sim_entryAddMul ht read (Rel.mono hw2 hk) hx
  · exact SimAt.pure ⟨Rel.mono hw3 hc, ht⟩

theorem sim_affScaled {w : Val} {form : Aff Nat} {form' : Aff E} (hf : Rel.R w form form') {k : Nat} {k' : E}
    (hk : Rel.R w k k') : SimAt env w (form.scaled k) (form'.scaled k') := by
  unfold Aff.scaled
  refine SimAt.bind sim_zero fun w1 z z' hw1 hz ↦ ?_
  exact sim_affAdd ⟨hz, rel_nil⟩ (Rel.mono hw1 hf) (Rel.mono hw1 hk)

theorem sim_affAt {w : Val} {form : Aff Nat} {form' : Aff E} (hf : Rel.R w form form') {values : List Nat}
    {values' : List E} (hv : Rel.R w values values') : SimAt env w (form.at values) (form'.at values') := by
  obtain ⟨hc, ht⟩ := hf
  unfold Aff.at
  refine SimAt.bind (sim_sumMap ht fun w1 p p' hw1 hp ↦ ?_) fun w2 s s' hw2 hs ↦ ?_
  · obtain ⟨read, k⟩ := p
    obtain ⟨read', k'⟩ := p'
    obtain ⟨hread, hk⟩ := hp
    cases Rel.Data.eq hread
    exact sim_mul hk (rel_getElem! Rel.default (Rel.mono hw1 hv) read)
  · exact sim_add (Rel.mono hw2 hc) hs

/-! ## The builder -/

theorem sim_pulls {w : Val} {b : Builder Nat} {b' : Builder E} (hb : Rel.R w b b') (o v : Nat) :
    SimAt env w (b.pulls o v) (b'.pulls o v) := by
  rel_split
  unfold Builder.pulls
  sauto

theorem sim_point {w : Val} {b : Builder Nat} {b' : Builder E} (hb : Rel.R w b b') (at_ : At) (v : Nat) :
    SimAt env w (b.point at_ v) (b'.point at_ v) := by
  rel_split
  unfold Builder.point
  dsimp only
  sauto

theorem sim_read {w : Val} {b : Builder Nat} {b' : Builder E} (hb : Rel.R w b b') (column : Column) (at_ : At) :
    SimAt env w (b.read column at_) (b'.read column at_) := by
  rel_split
  unfold Builder.read
  dsimp only
  sauto

theorem sim_limbs {w : Val} {b : Builder Nat} {b' : Builder E} (hb : Rel.R w b b') (limbs : List Column)
    (at_ : At) : SimAt env w (b.limbs limbs at_) (b'.limbs limbs at_) := by
  unfold Builder.limbs
  sauto

theorem sim_others {w : Val} {values : List Nat} {values' : List E} (hv : Rel.R w values values') :
    SimAt env w (others values) (others values') := by
  unfold others
  sauto

/-! ## The bus -/

/-- The recorder's bus simulates the verifier's bus on related ports and draws. -/
theorem sim_bus {w : Val} (layout : Layout) {ports : List Nat} {ports' : List E} (hp : Rel.R w ports ports')
    {draws : Draws Nat} {draws' : Draws E} (hd : Rel.R w draws draws') :
    SimAt env w (bus layout ports draws) (bus layout ports' draws') := by
  obtain ⟨alpha, zeta, gamma, t, eta⟩ := draws
  obtain ⟨alpha', zeta', gamma', t', eta'⟩ := draws'
  obtain ⟨ha, hz, hg, ht, he⟩ := hd
  unfold bus
  dsimp only
  sauto

theorem sim_selector {w : Val} {places : List ((Nat × Nat) × Nat)} {places' : List ((Nat × Nat) × E)}
    (hp : Rel.R w places places') (offset from_ : Nat) {r : List Nat} {r' : List E} (hr : Rel.R w r r') :
    SimAt env w (selector places offset from_ r) (selector places' offset from_ r') := by
  unfold selector
  rw [← rel_length' hr]
  by_cases hl : r.length ≤ from_
  · rw [ite_pos hl, ite_pos hl]
    sauto
  · rw [ite_neg hl, ite_neg hl]
    sauto
    all_goals sstep (sim_selector (by assumption) offset (from_ + 1) (by assumption))
    all_goals sauto
termination_by r.length - from_
decreasing_by all_goals omega

theorem sim_combine {w : Val} {bus : Bus Nat} {bus' : Bus E} (hb : Rel.R w bus bus') {rb : List Nat}
    {rb' : List E} (hrb : Rel.R w rb rb') {a : List Nat} {a' : List E} (ha : Rel.R w a a') {rho : Nat} {rho' : E}
    (hrho : Rel.R w rho rho') (bytecode : Column) {point : List Nat} {point' : List E}
    (hpoint : Rel.R w point point') :
    SimAt env w (bus.combine rb a rho bytecode point) (bus'.combine rb' a' rho' bytecode point') := by
  rel_split
  unfold Bus.combine
  refine SimAt.bind (sim_eqKernel hrb) fun w1 eq eq' hw1 heq ↦ ?_
  rel_up hw1
  rw [← rel_arr_size heq]
  dsimp only
  sauto

theorem sim_weights {w : Val} {bus : Bus Nat} {bus' : Bus E} (hb : Rel.R w bus bus') {form : Aff Nat}
    {form' : Aff E} (hf : Rel.R w form form') {r : List Nat} {r' : List E} (hr : Rel.R w r r') :
    SimAt env w (bus.weights form r) (bus'.weights form' r') := by
  rel_split
  unfold Bus.weights
  dsimp only
  sauto

end Pi1.Proof.Record

end
