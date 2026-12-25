-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCircuit.Compile

/-!
# Relational IV simulation of the circuit builder (`RecCircuit.Builder`)

Proves that varying `r.iv` (among 32-byte IVs) affects `RecCircuit.Builder.compileM` only through the
256 `κ` entries of the seed sponge's first permutation block (and the recorded seed sponge message/input
traces): every other builder state field, region, row, placement, permutation `σ`, final view `View`,
`bitSelf`, and `freeReads` is bit-for-bit identical.
-/

namespace RecCircuit

open Primitives PcsCircuit.Builder

namespace IvSim

/-- Every builder state field except `kappa` and `sponges`. -/
def _root_.RecCircuit.St.skel (s : St) : St := { s with kappa := #[], sponges := #[] }

/-- Slot formula at raw pre-`finish` position `p`. -/
def _root_.RecCircuit.St.formulaAtRaw (s : St) (p : ℕ) : Formula :=
  let w := 2 ^ s.logWidth
  (s.regions.getD (s.rowRegion.getD (p / w) 0) default).roles.getD (p % w) .forward

/-- Two sponge traces agree on `perms`, `digest`, `lanes`, and `out`. -/
def SpongeEqUpToMsg (a b : SpongeT) : Prop :=
  a.perms = b.perms ∧ a.digest = b.digest ∧ a.lanes = b.lanes ∧ a.out = b.out

/-- Builder-state equivalence up to zeroing `kappa` at raw positions `Z` and differing sponge 0 message/inputs. -/
structure StRel (Z : List ℕ) (s1 s2 : St) : Prop where
  skel : s1.skel = s2.skel
  klen : s1.kappa.size = s2.kappa.size
  kval : ∀ p, s2.kappa.getD p 0 = if Z.contains p then 0 else s1.kappa.getD p 0
  slen : s1.sponges.size = s2.sponges.size
  sval : ∀ i (h1 : i < s1.sponges.size) (h2 : i < s2.sponges.size),
    (i = 0 ∧ SpongeEqUpToMsg s1.sponges[i] s2.sponges[i]) ∨ s1.sponges[i] = s2.sponges[i]

/-- Structural invariant on run 1 (established by `initD16`) ensuring all unit regions are valid
and no subsequent `setKappa` overwrites any position in `Z`. -/
structure Inv (Z : List ℕ) (s : St) : Prop where
  logW : s.logWidth = 4
  kSize : s.kappa.size = s.rowRegion.size * 16
  pSize : s.produced.size = s.rowRegion.size * 16
  cSize : s.cell.size = s.rowRegion.size * 16
  regSize : ∀ i < s.rowRegion.size, s.rowRegion.getD i 0 < s.regions.size
  zProt : ∀ p ∈ Z, p < s.kappa.size ∧ s.produced.getD p 0 ≠ NONE ∧ s.formulaAtRaw p = Builder.spare
  spareKappaZero : ∀ p, s.produced.getD p 0 = NONE → s.formulaAtRaw p = Builder.spare → s.kappa.getD p 0 = 0
  spareOk : ∀ slot ∈ s.spare.toList,
    slot.1 < s.rowRegion.size ∧ slot.2 < 16 ∧
    (s.regions.getD (s.rowRegion.getD slot.1 0) default).roles.getD slot.2 .forward = Builder.spare
  constOk : ∀ u, s.constUnits = some u →
    u.region < s.regions.size ∧ u.size = 1 ∧ u.perRow = 16 ∧ u.used ≤ u.perRow ∧
    (u.used < u.perRow → u.row < s.rowRegion.size ∧ s.rowRegion.getD u.row 0 = u.region) ∧
    (s.regions.getD u.region default).roles = Array.replicate 16 Builder.spare
  k0Ok : s.k0 < s.regions.size ∧ (s.regions.getD s.k0 default).roles = Builder.k0Roles
  k1Ok : s.k1 < s.regions.size ∧ (s.regions.getD s.k1 default).roles = Builder.k1Roles
  kdOk : s.kd < s.regions.size
  kprepOk : s.kprep < s.regions.size
  xorOk : s.xorUnits.region < s.regions.size
  copyOk : s.copyUnits.region < s.regions.size
  bitOk : s.bitUnits.region < s.regions.size
  packTopOk : s.packTop.region < s.regions.size
  packNextOk : s.packNext.region < s.regions.size
  endedOk : ∀ i < s.ended.size, (s.ended.getD i default).region < s.regions.size
  fwdOk : ∀ i < s.forwarded.size, (s.forwarded.getD i default).region < s.regions.size
  portOk : ∀ i < s.portUnits.size, (s.portUnits.getD i default).region < s.regions.size
  zeroReg : 0 < s.regions.size

/-! ## `BM` evaluation lemmas -/

@[simp] theorem except_pure {α : Type} (a : α) : (pure a : Except String α) = .ok a := rfl
@[simp] theorem except_throw {α : Type} (e : String) : (throw e : Except String α) = .error e := rfl
@[simp] theorem except_bind_ok {α β : Type} (a : α) (f : α → Except String β) :
    ((Except.ok a : Except String α) >>= f) = f a := rfl
@[simp] theorem except_bind_error {α β : Type} (e : String) (f : α → Except String β) :
    ((Except.error e : Except String α) >>= f) = .error e := rfl
@[simp] theorem bm_run_pure {α : Type} (a : α) (s : St) : (pure a : BM α).run s = .ok (a, s) := rfl
@[simp] theorem bm_run_throw {α : Type} (msg : String) (s : St) : (throw msg : BM α).run s = .error msg := rfl
@[simp] theorem bm_run_get (s : St) : (get : BM St).run s = .ok (s, s) := rfl
@[simp] theorem bm_run_modify (f : St → St) (s : St) : (modify f : BM Unit).run s = .ok ((), f s) := rfl
@[simp] theorem bm_run_ite {α : Type} (c : Prop) [Decidable c] (a b : BM α) (s : St) :
    (if c then a else b).run s = if c then a.run s else b.run s := by split <;> rfl
@[simp] theorem bm_run_need (b : Bool) (msg : String) (s : St) :
    (need b msg).run s = if b then .ok ((), s) else .error msg := by unfold need; split <;> rfl
@[simp] theorem bm_run_bind {α β : Type} (m : BM α) (f : α → BM β) (s : St) :
    (m >>= f).run s = match m.run s with | .error e => .error e | .ok (a, s') => (f a).run s' := by
  change (m.run s >>= fun p => (f p.1).run p.2) = _
  cases m.run s <;> rfl
@[simp] theorem bm_run_pos (rw role : ℕ) (s : St) :
    (Builder.pos rw role).run s =
      if role < 2 ^ s.logWidth then .ok (rw * 2 ^ s.logWidth + role, s) else .error "a role past the row" := by
  unfold Builder.pos Builder.width
  by_cases h : role < 2 ^ s.logWidth <;> simp [h]
@[simp] theorem bm_run_formula (rw role : ℕ) (s : St) :
    (Builder.formula rw role).run s =
      .ok ((s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward, s) := rfl

/-! ## Field projections from `St.skel` -/

section Skel

variable {s1 s2 : St}

theorem skel_logWidth (h : s1.skel = s2.skel) : s1.logWidth = s2.logWidth := by simpa [St.skel] using congrArg St.logWidth h
theorem skel_regions (h : s1.skel = s2.skel) : s1.regions = s2.regions := by simpa [St.skel] using congrArg St.regions h
theorem skel_regionIndex (h : s1.skel = s2.skel) : s1.regionIndex = s2.regionIndex := by simpa [St.skel] using congrArg St.regionIndex h
theorem skel_readByRow (h : s1.skel = s2.skel) : s1.readByRow = s2.readByRow := by simpa [St.skel] using congrArg St.readByRow h
theorem skel_rowRegion (h : s1.skel = s2.skel) : s1.rowRegion = s2.rowRegion := by simpa [St.skel] using congrArg St.rowRegion h
theorem skel_cell (h : s1.skel = s2.skel) : s1.cell = s2.cell := by simpa [St.skel] using congrArg St.cell h
theorem skel_produced (h : s1.skel = s2.skel) : s1.produced = s2.produced := by simpa [St.skel] using congrArg St.produced h
theorem skel_portSrc (h : s1.skel = s2.skel) : s1.portSrc = s2.portSrc := by simpa [St.skel] using congrArg St.portSrc h
theorem skel_producer (h : s1.skel = s2.skel) : s1.producer = s2.producer := by simpa [St.skel] using congrArg St.producer h
theorem skel_calls (h : s1.skel = s2.skel) : s1.calls = s2.calls := by simpa [St.skel] using congrArg St.calls h
theorem skel_hashed (h : s1.skel = s2.skel) : s1.hashed = s2.hashed := by simpa [St.skel] using congrArg St.hashed h
theorem skel_narrow (h : s1.skel = s2.skel) : s1.narrow = s2.narrow := by simpa [St.skel] using congrArg St.narrow h
theorem skel_constUnits (h : s1.skel = s2.skel) : s1.constUnits = s2.constUnits := by simpa [St.skel] using congrArg St.constUnits h
theorem skel_spare (h : s1.skel = s2.skel) : s1.spare = s2.spare := by simpa [St.skel] using congrArg St.spare h
theorem skel_constMade (h : s1.skel = s2.skel) : s1.constMade = s2.constMade := by simpa [St.skel] using congrArg St.constMade h
theorem skel_constOwnRows (h : s1.skel = s2.skel) : s1.constOwnRows = s2.constOwnRows := by simpa [St.skel] using congrArg St.constOwnRows h
theorem skel_xorUnits (h : s1.skel = s2.skel) : s1.xorUnits = s2.xorUnits := by simpa [St.skel] using congrArg St.xorUnits h
theorem skel_k0 (h : s1.skel = s2.skel) : s1.k0 = s2.k0 := by simpa [St.skel] using congrArg St.k0 h
theorem skel_k1 (h : s1.skel = s2.skel) : s1.k1 = s2.k1 := by simpa [St.skel] using congrArg St.k1 h
theorem skel_kd (h : s1.skel = s2.skel) : s1.kd = s2.kd := by simpa [St.skel] using congrArg St.kd h
theorem skel_kprep (h : s1.skel = s2.skel) : s1.kprep = s2.kprep := by simpa [St.skel] using congrArg St.kprep h
theorem skel_pool (h : s1.skel = s2.skel) : s1.pool = s2.pool := by simpa [St.skel] using congrArg St.pool h
theorem skel_poolHead (h : s1.skel = s2.skel) : s1.poolHead = s2.poolHead := by simpa [St.skel] using congrArg St.poolHead h
theorem skel_permutations (h : s1.skel = s2.skel) : s1.permutations = s2.permutations := by simpa [St.skel] using congrArg St.permutations h
theorem skel_planesUnmade (h : s1.skel = s2.skel) : s1.planesUnmade = s2.planesUnmade := by simpa [St.skel] using congrArg St.planesUnmade h
theorem skel_copyUnits (h : s1.skel = s2.skel) : s1.copyUnits = s2.copyUnits := by simpa [St.skel] using congrArg St.copyUnits h
theorem skel_bitUnits (h : s1.skel = s2.skel) : s1.bitUnits = s2.bitUnits := by simpa [St.skel] using congrArg St.bitUnits h
theorem skel_packTop (h : s1.skel = s2.skel) : s1.packTop = s2.packTop := by simpa [St.skel] using congrArg St.packTop h
theorem skel_packNext (h : s1.skel = s2.skel) : s1.packNext = s2.packNext := by simpa [St.skel] using congrArg St.packNext h
theorem skel_packZero (h : s1.skel = s2.skel) : s1.packZero = s2.packZero := by simpa [St.skel] using congrArg St.packZero h
theorem skel_ended (h : s1.skel = s2.skel) : s1.ended = s2.ended := by simpa [St.skel] using congrArg St.ended h
theorem skel_forwarded (h : s1.skel = s2.skel) : s1.forwarded = s2.forwarded := by simpa [St.skel] using congrArg St.forwarded h
theorem skel_arithCounts (h : s1.skel = s2.skel) : s1.arithCounts = s2.arithCounts := by simpa [St.skel] using congrArg St.arithCounts h
theorem skel_portUnits (h : s1.skel = s2.skel) : s1.portUnits = s2.portUnits := by simpa [St.skel] using congrArg St.portUnits h
theorem skel_keccaks (h : s1.skel = s2.skel) : s1.keccaks = s2.keccaks := by simpa [St.skel] using congrArg St.keccaks h
theorem skel_packs (h : s1.skel = s2.skel) : s1.packs = s2.packs := by simpa [St.skel] using congrArg St.packs h

theorem skel_formulaAtRaw (h : s1.skel = s2.skel) (p : ℕ) : s1.formulaAtRaw p = s2.formulaAtRaw p := by
  unfold St.formulaAtRaw
  rw [skel_logWidth h, skel_regions h, skel_rowRegion h]

end Skel

/-! ## Array helper lemmas -/

theorem array_getD_push_lt {α : Type} (a : Array α) (x d : α) (i : ℕ) (h : i < a.size) :
    (a.push x).getD i d = a.getD i d := by
  simp [Array.getD, h, Nat.lt_succ_of_lt h, Array.getElem_push_lt]

theorem array_getD_push_eq {α : Type} (a : Array α) (x d : α) :
    (a.push x).getD a.size d = x := by
  simp [Array.getD]

theorem array_getD_append_lt {α : Type} (a b : Array α) (d : α) (i : ℕ) (h : i < a.size) :
    (a ++ b).getD i d = a.getD i d := by
  simp [Array.getD, h, Nat.lt_of_lt_of_le h (Nat.le_add_right _ _), Array.getElem_append_left]

theorem array_getD_append_ge {α : Type} (a b : Array α) (d : α) (i : ℕ) (h : a.size ≤ i) :
    (a ++ b).getD i d = b.getD (i - a.size) d := by
  simp only [Array.getD, Array.size_append]
  split_ifs with h1 h2
  · exact Array.getElem_append_right h
  · omega
  · omega
  · rfl

theorem array_getD_set!_eq {α : Type} [Inhabited α] (a : Array α) (i : ℕ) (x d : α) (h : i < a.size) :
    (a.set! i x).getD i d = x := by
  simp [Array.getD, Array.set!, Array.setIfInBounds, h]

theorem array_getD_set!_ne {α : Type} [Inhabited α] (a : Array α) (i j : ℕ) (x d : α) (h : j ≠ i) :
    (a.set! i x).getD j d = a.getD j d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds_ne (by omega)]

/-! ## Monadic preservation predicate & combinators -/

/-- A `BM` action preserves `(Inv Z, StRel Z)`, increases `producer.size` monotonically,
keeps existing `producer` and placed `cell` entries stable, and only appends to `sponges`. -/
structure Preserves {α : Type} (m : BM α) : Prop where
  mono : ∀ {s s' : St} {a : α}, m.run s = .ok (a, s') → s.producer.size ≤ s'.producer.size
  prodStable : ∀ {s s' : St} {a : α}, m.run s = .ok (a, s') →
    ∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE
  cellStable : ∀ {s s' : St} {a : α}, m.run s = .ok (a, s') →
    ∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE
  spongeStable : ∀ {s s' : St} {a : α}, m.run s = .ok (a, s') →
    s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default
  sim : ∀ {Z : List ℕ} {s1 s2 s1' : St} {a : α},
    Inv Z s1 → StRel Z s1 s2 → m.run s1 = .ok (a, s1') → s1'.producer.size < NONE →
    ∃ s2', m.run s2 = .ok (a, s2') ∧ Inv Z s1' ∧ StRel Z s1' s2'

theorem preserves_pure {α : Type} (a : α) : Preserves (pure a : BM α) where
  mono h := by simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
  prodStable h := by simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; intro _ _; rfl
  cellStable h := by simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; intro _ _; rfl
  spongeStable h := by simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  sim hI hR h _ := by simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨_, rfl, hI, hR⟩

theorem preserves_throw {α : Type} (msg : String) : Preserves (throw msg : BM α) where
  mono h := by change Except.error msg = Except.ok _ at h; cases h
  prodStable h := by change Except.error msg = Except.ok _ at h; cases h
  cellStable h := by change Except.error msg = Except.ok _ at h; cases h
  spongeStable h := by change Except.error msg = Except.ok _ at h; cases h
  sim _ _ h _ := by change Except.error msg = Except.ok _ at h; cases h

theorem preserves_need (b : Bool) (msg : String) : Preserves (need b msg) := by
  unfold need; split
  · exact preserves_pure ()
  · exact preserves_throw msg

theorem preserves_bind {α β : Type} {m : BM α} {f : α → BM β}
    (hm : Preserves m) (hf : ∀ a, Preserves (f a)) : Preserves (m >>= f) where
  mono h := by
    rw [bm_run_bind] at h
    cases hm1 : m.run _ with
    | error e => rw [hm1] at h; cases h
    | ok p => rw [hm1] at h; exact Nat.le_trans (hm.mono hm1) ((hf p.1).mono h)
  prodStable h := by
    rw [bm_run_bind] at h
    cases hm1 : m.run _ with
    | error e => rw [hm1] at h; cases h
    | ok p =>
      rw [hm1] at h
      intro v hv
      rw [(hf p.1).prodStable h v (Nat.lt_of_lt_of_le hv (hm.mono hm1)), hm.prodStable hm1 v hv]
  cellStable h := by
    rw [bm_run_bind] at h
    cases hm1 : m.run _ with
    | error e => rw [hm1] at h; cases h
    | ok p =>
      rw [hm1] at h
      intro q hq
      have h1 := hm.cellStable hm1 q hq
      rw [(hf p.1).cellStable h q (h1 ▸ hq), h1]
  spongeStable h := by
    rw [bm_run_bind] at h
    cases hm1 : m.run _ with
    | error e => rw [hm1] at h; cases h
    | ok p =>
      rw [hm1] at h
      obtain ⟨hs1, he1⟩ := hm.spongeStable hm1
      obtain ⟨hs2, he2⟩ := (hf p.1).spongeStable h
      exact ⟨Nat.le_trans hs1 hs2, fun i hi => by rw [he2 i (Nat.lt_of_lt_of_le hi hs1), he1 i hi]⟩
  sim hI hR h hlt := by
    rw [bm_run_bind] at h
    cases hm1 : m.run _ with
    | error e => rw [hm1] at h; cases h
    | ok p =>
      rw [hm1] at h
      have hlt1 : p.2.producer.size < NONE := Nat.lt_of_le_of_lt ((hf p.1).mono h) hlt
      obtain ⟨s2m, hm2, hIm, hRm⟩ := hm.sim hI hR hm1 hlt1
      obtain ⟨s2', hf2, hI', hR'⟩ := (hf p.1).sim hIm hRm h hlt
      refine ⟨s2', ?_, hI', hR'⟩
      rw [bm_run_bind, hm2]; exact hf2

/-- `let s ← get; f s` preserves when `f` depends only on `s.skel` and each `f s` preserves. -/
theorem preserves_get_bind {α : Type} (f : St → BM α)
    (hsk : ∀ s1 s2, s1.skel = s2.skel → f s1 = f s2)
    (hf : ∀ s, Preserves (f s)) : Preserves (get >>= f) where
  mono h := by simp only [bm_run_bind, bm_run_get] at h; exact (hf _).mono h
  prodStable h := by simp only [bm_run_bind, bm_run_get] at h; exact (hf _).prodStable h
  cellStable h := by simp only [bm_run_bind, bm_run_get] at h; exact (hf _).cellStable h
  spongeStable h := by simp only [bm_run_bind, bm_run_get] at h; exact (hf _).spongeStable h
  sim hI hR h hlt := by
    simp only [bm_run_bind, bm_run_get] at h ⊢
    rw [← hsk _ _ hR.skel]
    exact (hf _).sim hI hR h hlt

/-- `let s ← get; f s` preserves when `f` depends only on `s.skel` and preserves starting from `s` itself. -/
theorem preserves_get_bind_at {α : Type} (f : St → BM α)
    (hsk : ∀ s1 s2, s1.skel = s2.skel → f s1 = f s2)
    (hmono : ∀ {s s' : St} {a : α}, (f s).run s = .ok (a, s') →
      s.producer.size ≤ s'.producer.size ∧
      (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
      (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
      (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default))
    (hsim : ∀ {Z : List ℕ} {s1 s2 s1' : St} {a : α},
      Inv Z s1 → StRel Z s1 s2 → (f s1).run s1 = .ok (a, s1') → s1'.producer.size < NONE →
      ∃ s2', (f s1).run s2 = .ok (a, s2') ∧ Inv Z s1' ∧ StRel Z s1' s2') :
    Preserves (get >>= f) where
  mono h := by simp only [bm_run_bind, bm_run_get] at h; exact (hmono h).1
  prodStable h := by simp only [bm_run_bind, bm_run_get] at h; exact (hmono h).2.1
  cellStable h := by simp only [bm_run_bind, bm_run_get] at h; exact (hmono h).2.2.1
  spongeStable h := by simp only [bm_run_bind, bm_run_get] at h; exact (hmono h).2.2.2
  sim hI hR h hlt := by
    simp only [bm_run_bind, bm_run_get] at h ⊢
    rw [← hsk _ _ hR.skel]
    exact hsim hI hR h hlt

/-- `modify f` preserves when `f` does not touch `kappa`/`sponges`, respects `skel`, and preserves `Inv`. -/
theorem preserves_modify_skel (f : St → St)
    (hmono : ∀ s, s.producer.size ≤ (f s).producer.size)
    (hprod : ∀ s v, v < s.producer.size → (f s).producer.getD v NONE = s.producer.getD v NONE)
    (hcell : ∀ s p, s.cell.getD p NONE ≠ NONE → (f s).cell.getD p NONE = s.cell.getD p NONE)
    (hinv : ∀ Z s, Inv Z s → Inv Z (f s))
    (hsk : ∀ s1 s2, s1.skel = s2.skel → (f s1).skel = (f s2).skel)
    (hkap : ∀ s, (f s).kappa = s.kappa)
    (hsp : ∀ s, (f s).sponges = s.sponges) : Preserves (modify f) where
  mono h := by simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hmono _
  prodStable h := by simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hprod _
  cellStable h := by simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hcell _
  spongeStable h := by
    simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
    exact ⟨by rw [hsp], fun _ _ => by rw [hsp]⟩
  sim {Z s1 s2 s1' a} hI hR h _ := by
    simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨ha, rfl⟩
    cases a
    refine ⟨f s2, rfl, hinv _ _ hI, ?_⟩
    exact ⟨hsk _ _ hR.skel, by rw [hkap, hkap]; exact hR.klen,
      fun p => by rw [hkap, hkap]; exact hR.kval p,
      by rw [hsp, hsp]; exact hR.slen,
      fun i h1 h2 => by
        have h1' : i < s1.sponges.size := by rwa [hsp] at h1
        have h2' : i < s2.sponges.size := by rwa [hsp] at h2
        simpa [hsp] using hR.sval i h1' h2'⟩

theorem preserves_forIn_list {α β : Type} (xs : List α) (init : β)
    (f : α → β → BM (ForInStep β))
    (hf : ∀ x ∈ xs, ∀ b, Preserves (f x b)) :
    Preserves (forIn xs init f) := by
  induction xs generalizing init with
  | nil => simpa [forIn] using preserves_pure init
  | cons x xs ih =>
    have hx := hf x List.mem_cons_self init
    have hrest : ∀ b, Preserves (forIn xs b f) :=
      fun b => ih b (fun y hy => hf y (List.mem_cons_of_mem x hy))
    rw [List.forIn_cons]
    refine preserves_bind hx fun step => ?_
    cases step with
    | done b => exact preserves_pure b
    | yield b => exact hrest b

theorem preserves_forIn_array {α β : Type} (xs : Array α) (init : β)
    (f : α → β → BM (ForInStep β))
    (hf : ∀ x ∈ xs.toList, ∀ b, Preserves (f x b)) :
    Preserves (forIn xs init f) := by
  rw [← Array.forIn_toList]
  exact preserves_forIn_list xs.toList init f hf

theorem preserves_forIn_range {β : Type} (r : Std.Legacy.Range) (init : β)
    (f : ℕ → β → BM (ForInStep β)) (hf : ∀ i b, Preserves (f i b)) :
    Preserves (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact preserves_forIn_list _ init f fun i _ => hf i

/-! ## `Layout.lean` primitives -/

theorem preserves_width : Preserves Builder.width where
  mono h := by simp [Builder.width] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
  prodStable h := by simp [Builder.width] at h; rcases h with ⟨_, rfl⟩; intro _ _; rfl
  cellStable h := by simp [Builder.width] at h; rcases h with ⟨_, rfl⟩; intro _ _; rfl
  spongeStable h := by simp [Builder.width] at h; rcases h with ⟨_, rfl⟩; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  sim hI hR h _ := by
    simp [Builder.width] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨_, by simp [Builder.width, skel_logWidth hR.skel], hI, hR⟩

theorem preserves_pos (rw role : ℕ) : Preserves (Builder.pos rw role) := by
  unfold Builder.pos
  exact preserves_bind preserves_width fun w =>
    preserves_bind (preserves_need (decide (role < w)) _) fun _ => preserves_pure (rw * w + role)

theorem preserves_formula (rw role : ℕ) : Preserves (Builder.formula rw role) where
  mono h := by simp [Builder.formula] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
  prodStable h := by simp [Builder.formula] at h; rcases h with ⟨_, rfl⟩; intro _ _; rfl
  cellStable h := by simp [Builder.formula] at h; rcases h with ⟨_, rfl⟩; intro _ _; rfl
  spongeStable h := by simp [Builder.formula] at h; rcases h with ⟨_, rfl⟩; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  sim hI hR h _ := by
    simp [Builder.formula] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨_, by simp [Builder.formula, skel_regions hR.skel, skel_rowRegion hR.skel], hI, hR⟩

theorem preserves_region (name : String) (roles : Array Formula) : Preserves (Builder.region name roles) := by
  unfold Builder.region
  refine preserves_bind preserves_width fun w => ?_
  refine preserves_bind (preserves_need (roles.size == w) _) fun _ => ?_
  refine preserves_get_bind _ (fun s1 s2 h => by rw [skel_regionIndex h, skel_regions h]) fun s => ?_
  cases s.regionIndex.lookup name with
  | some r =>
    exact preserves_bind (preserves_need _ _) fun _ => preserves_pure r
  | none =>
    refine preserves_bind (preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ ?_ (fun _ => rfl) (fun _ => rfl)) fun _ =>
      preserves_pure s.regions.size
    · intro Z st hI
      have hw : 2 ^ st.logWidth = 16 := by rw [hI.logW]; decide
      refine ⟨hI.logW, hI.kSize, hI.pSize, hI.cSize, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        by simp; exact Nat.le_of_lt hI.kdOk, by simp; exact Nat.le_of_lt hI.kprepOk,
        by simp; exact Nat.le_of_lt hI.xorOk, by simp; exact Nat.le_of_lt hI.copyOk,
        by simp; exact Nat.le_of_lt hI.bitOk, by simp; exact Nat.le_of_lt hI.packTopOk,
        by simp; exact Nat.le_of_lt hI.packNextOk,
        fun i hi => by rw [Array.size_push]; exact Nat.lt_succ_of_lt (hI.endedOk i hi),
        fun i hi => by rw [Array.size_push]; exact Nat.lt_succ_of_lt (hI.fwdOk i hi),
        fun i hi => by rw [Array.size_push]; exact Nat.lt_succ_of_lt (hI.portOk i hi),
        by simp⟩
      · intro i hi; rw [Array.size_push]; exact Nat.lt_succ_of_lt (hI.regSize i hi)
      · intro p hp
        obtain ⟨hpk, hprod, hform⟩ := hI.zProt p hp
        have hrow : p / 16 < st.rowRegion.size := by have := hI.kSize; omega
        have hreg : st.rowRegion.getD (p / 16) 0 < st.regions.size := hI.regSize _ hrow
        refine ⟨hpk, hprod, ?_⟩
        unfold St.formulaAtRaw at hform ⊢
        dsimp only at hform ⊢
        rw [hw] at hform ⊢
        rw [array_getD_push_lt _ _ _ _ hreg]; exact hform
      · intro p hp hf
        by_cases hlt : p < st.kappa.size
        · have hrow : p / 16 < st.rowRegion.size := by have := hI.kSize; omega
          have hreg : st.rowRegion.getD (p / 16) 0 < st.regions.size := hI.regSize _ hrow
          have hf' : st.formulaAtRaw p = Builder.spare := by
            unfold St.formulaAtRaw at hf ⊢
            dsimp only at hf ⊢
            rw [hw] at hf ⊢
            rwa [array_getD_push_lt _ _ _ _ hreg] at hf
          exact hI.spareKappaZero p hp hf'
        · simp [Array.getD, hlt]
      · intro slot hsl
        obtain ⟨h1, h2, h3⟩ := hI.spareOk slot hsl
        refine ⟨h1, h2, ?_⟩
        rw [array_getD_push_lt _ _ _ _ (hI.regSize _ h1)]; exact h3
      · intro u hu
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI.constOk u hu
        refine ⟨by simp; exact Nat.le_of_lt h1, h2, h3, h4, h5, ?_⟩
        rw [array_getD_push_lt _ _ _ _ h1]; exact h6
      · obtain ⟨h1, h2⟩ := hI.k0Ok
        refine ⟨by simp; exact Nat.le_of_lt h1, ?_⟩
        rw [array_getD_push_lt _ _ _ _ h1]; exact h2
      · obtain ⟨h1, h2⟩ := hI.k1Ok
        refine ⟨by simp; exact Nat.le_of_lt h1, ?_⟩
        rw [array_getD_push_lt _ _ _ _ h1]; exact h2
    · intro s1 s2 h
      cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h]

theorem preserves_row_in (reg : ℕ) :
    (∀ {s s' : St} {r : ℕ}, (Builder.row reg).run s = .ok (r, s') →
      s.producer.size ≤ s'.producer.size ∧
      (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
      (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
      (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default)) ∧
    (∀ {Z : List ℕ} {s1 s2 s1' : St} {r : ℕ},
      Inv Z s1 → StRel Z s1 s2 → reg < s1.regions.size →
      (Builder.row reg).run s1 = .ok (r, s1') →
      ∃ s2', (Builder.row reg).run s2 = .ok (r, s2') ∧ Inv Z s1' ∧ StRel Z s1' s2') := by
  constructor
  · intro s s' r h
    simp [Builder.row, Builder.width] at h; rcases h with ⟨_, rfl⟩
    refine ⟨Nat.le_refl _, fun _ _ => rfl, ?_, Nat.le_refl _, fun _ _ => rfl⟩
    intro p hp
    by_cases hlt : p < s.cell.size
    · exact array_getD_append_lt _ _ _ _ hlt
    · simp [Array.getD, hlt] at hp
  · intro Z s1 s2 s1' r hI hR hreg h
    simp [Builder.row, Builder.width] at h
    rcases h with ⟨rfl, rfl⟩
    have hw1 : 2 ^ s1.logWidth = 16 := by rw [hI.logW]; decide
    have hw2 : 2 ^ s2.logWidth = 16 := by rw [← skel_logWidth hR.skel, hI.logW]; decide
    simp only [Builder.row, Builder.width, bm_run_bind, bm_run_get, bm_run_modify, bm_run_pure,
      ← skel_rowRegion hR.skel]
    refine ⟨_, rfl, ?_, ?_⟩
    · refine ⟨hI.logW, by simp [hI.kSize, hw1, Nat.add_mul], by simp [hI.pSize, hw1, Nat.add_mul],
        by simp [hI.cSize, hw1, Nat.add_mul], ?_, ?_, ?_, ?_, ?_, hI.k0Ok, hI.k1Ok,
        hI.kdOk, hI.kprepOk, hI.xorOk, hI.copyOk, hI.bitOk, hI.packTopOk, hI.packNextOk,
        hI.endedOk, hI.fwdOk, hI.portOk, hI.zeroReg⟩
      · intro i hi
        dsimp only at hi ⊢
        simp only [Array.size_push] at hi
        by_cases hlt : i < s1.rowRegion.size
        · rw [array_getD_push_lt _ _ _ _ hlt]; exact hI.regSize i hlt
        · have heq : i = s1.rowRegion.size := by omega
          subst heq; rw [array_getD_push_eq]; exact hreg
      · intro p hp
        obtain ⟨hpk, hprod, hform⟩ := hI.zProt p hp
        have hkS := hI.kSize
        have hpS := hI.pSize
        have hpp : p < s1.produced.size := by omega
        have hrow : p / 16 < s1.rowRegion.size := by omega
        refine ⟨by simp; omega, by dsimp only; rw [array_getD_append_lt _ _ _ _ hpp]; exact hprod, ?_⟩
        unfold St.formulaAtRaw at hform ⊢
        dsimp only
        rw [hw1] at hform ⊢
        rw [array_getD_push_lt _ _ _ _ hrow]
        exact hform
      · intro p hp hf
        dsimp only at hp hf ⊢
        by_cases hlt : p < s1.kappa.size
        · have hkS := hI.kSize
          have hpS := hI.pSize
          have hpp : p < s1.produced.size := by omega
          have hrow : p / 16 < s1.rowRegion.size := by omega
          rw [array_getD_append_lt _ _ _ _ hpp] at hp
          rw [array_getD_append_lt _ _ _ _ hlt]
          have hf' : s1.formulaAtRaw p = Builder.spare := by
            unfold St.formulaAtRaw at hf ⊢
            dsimp only at hf
            rw [hw1] at hf ⊢
            rwa [array_getD_push_lt _ _ _ _ hrow] at hf
          exact hI.spareKappaZero p hp hf'
        · rw [array_getD_append_ge _ _ _ _ (Nat.le_of_not_lt hlt)]
          simp [Array.getD]
      · intro slot hsl
        obtain ⟨h1, h2, h3⟩ := hI.spareOk slot hsl
        dsimp only
        refine ⟨by simp; omega, h2, ?_⟩
        rw [array_getD_push_lt _ _ _ _ h1]; exact h3
      · intro u hu
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI.constOk u hu
        refine ⟨h1, h2, h3, h4, fun hlt => ?_, h6⟩
        obtain ⟨hr, hrr⟩ := h5 hlt
        exact ⟨by simp; omega, by dsimp only; rw [array_getD_push_lt _ _ _ _ hr]; exact hrr⟩
    · refine ⟨?_, by simp [hR.klen, hw1, hw2], ?_, hR.slen, hR.sval⟩
      · have hs := hR.skel
        cases s1; cases s2
        simp only [St.skel, St.mk.injEq] at hs ⊢
        simp [hs, hw2]
      · intro p
        dsimp only
        by_cases hlt : p < s1.kappa.size
        · have hlt2 : p < s2.kappa.size := hR.klen ▸ hlt
          rw [array_getD_append_lt _ _ _ _ hlt, array_getD_append_lt _ _ _ _ hlt2]
          exact hR.kval p
        · have hge1 : s1.kappa.size ≤ p := Nat.le_of_not_lt hlt
          have hge2 : s2.kappa.size ≤ p := hR.klen ▸ hge1
          rw [array_getD_append_ge _ _ _ _ hge1, array_getD_append_ge _ _ _ _ hge2]
          simp [Array.getD]

theorem preserves_place (rw role val : ℕ) : Preserves (Builder.place rw role val) where
  mono {s s' a} h := by
    unfold Builder.place at h
    simp only [bm_run_bind, bm_run_pos, bm_run_get, bm_run_need, bm_run_modify] at h
    by_cases h1 : role < 2 ^ s.logWidth
    · simp only [h1, ↓reduceIte] at h
      cases h2 : (s.cell.getD (rw * 2 ^ s.logWidth + role) 0 == NONE)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h2, ↓reduceIte] at h
        cases h3 : decide (val < s.producer.size)
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [h3, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
    · simp only [h1, ↓reduceIte] at h; cases h
  prodStable {s s' a} h := by
    unfold Builder.place at h
    simp only [bm_run_bind, bm_run_pos, bm_run_get, bm_run_need, bm_run_modify] at h
    by_cases h1 : role < 2 ^ s.logWidth
    · simp only [h1, ↓reduceIte] at h
      cases h2 : (s.cell.getD (rw * 2 ^ s.logWidth + role) 0 == NONE)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h2, ↓reduceIte] at h
        cases h3 : decide (val < s.producer.size)
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [h3, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; intro _ _; rfl
    · simp only [h1, ↓reduceIte] at h; cases h
  cellStable {s s' a} h := by
    unfold Builder.place at h
    simp only [bm_run_bind, bm_run_pos, bm_run_get, bm_run_need, bm_run_modify] at h
    by_cases h1 : role < 2 ^ s.logWidth
    · simp only [h1, ↓reduceIte] at h
      cases h2 : (s.cell.getD (rw * 2 ^ s.logWidth + role) 0 == NONE)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h2, ↓reduceIte] at h
        cases h3 : decide (val < s.producer.size)
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [h3, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          intro q hq
          by_cases heq : q = rw * 2 ^ s.logWidth + role
          · subst heq
            by_cases hlt : rw * 2 ^ s.logWidth + role < s.cell.size
            · simp only [beq_iff_eq, Array.getD, hlt, ↓reduceDIte] at h2
              simp only [Array.getD, hlt, ↓reduceDIte] at hq
              exact absurd h2 hq
            · simp only [Array.getD, hlt, ↓reduceDIte] at hq
              exact absurd rfl hq
          · exact array_getD_set!_ne _ _ _ _ _ heq
    · simp only [h1, ↓reduceIte] at h; cases h
  spongeStable {s s' a} h := by
    unfold Builder.place at h
    simp only [bm_run_bind, bm_run_pos, bm_run_get, bm_run_need, bm_run_modify] at h
    by_cases h1 : role < 2 ^ s.logWidth
    · simp only [h1, ↓reduceIte] at h
      cases h2 : (s.cell.getD (rw * 2 ^ s.logWidth + role) 0 == NONE)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h2, ↓reduceIte] at h
        cases h3 : decide (val < s.producer.size)
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [h3, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
    · simp only [h1, ↓reduceIte] at h; cases h
  sim {Z s1 s2 s1' a} hI hR h _ := by
    unfold Builder.place at h ⊢
    simp only [bm_run_bind, bm_run_pos, bm_run_get, bm_run_need, bm_run_modify,
      ← skel_logWidth hR.skel] at h ⊢
    by_cases h1 : role < 2 ^ s1.logWidth
    · simp only [h1, ↓reduceIte, ← skel_cell hR.skel, ← skel_producer hR.skel] at h ⊢
      cases h2 : (s1.cell.getD (rw * 2 ^ s1.logWidth + role) 0 == NONE)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h2, ↓reduceIte] at h ⊢
        cases h3 : decide (val < s1.producer.size)
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [h3, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
          rcases h with ⟨_, rfl⟩; cases a
          refine ⟨_, ⟨trivial, rfl⟩, { hI with cSize := by simp [hI.cSize] },
            ⟨?_, hR.klen, hR.kval, hR.slen, hR.sval⟩⟩
          have hs := hR.skel; cases s1; cases s2; simp only [St.skel, St.mk.injEq] at hs ⊢; simp [hs]
    · simp only [h1, ↓reduceIte] at h; cases h

theorem preserves_newValue (prod : ℕ) : Preserves (Builder.newValue prod) := by
  unfold Builder.newValue
  refine preserves_get_bind _ (fun s1 s2 h => by rw [skel_producer h]) fun s => ?_
  refine preserves_bind (preserves_modify_skel _ (fun _ => by simp)
    (fun st v hv => array_getD_push_lt _ _ _ _ hv) (fun _ _ _ => rfl) ?_ ?_ (fun _ => rfl) (fun _ => rfl)) fun _ =>
    preserves_pure s.producer.size
  · intro Z st hI
    exact { hI with }
  · intro s1 s2 h; cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h]

theorem preserves_produce (rw role : ℕ) : Preserves (Builder.produce rw role) where
  mono {s s' a} h := by
    unfold Builder.produce Builder.newValue at h
    simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_get, bm_run_modify, bm_run_pure] at h
    by_cases h1 : role < 2 ^ s.logWidth
    · simp only [h1, ↓reduceIte] at h
      cases h2 : Builder.isExpr ((s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h2, ↓reduceIte] at h
        cases h3 : (s.produced.getD (rw * 2 ^ s.logWidth + role) 0 == NONE)
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [h3, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; simp
    · simp only [h1, ↓reduceIte] at h; cases h
  prodStable {s s' a} h := by
    unfold Builder.produce Builder.newValue at h
    simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_get, bm_run_modify, bm_run_pure] at h
    by_cases h1 : role < 2 ^ s.logWidth
    · simp only [h1, ↓reduceIte] at h
      cases h2 : Builder.isExpr ((s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h2, ↓reduceIte] at h
        cases h3 : (s.produced.getD (rw * 2 ^ s.logWidth + role) 0 == NONE)
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [h3, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; intro v hv; exact array_getD_push_lt _ _ _ _ hv
    · simp only [h1, ↓reduceIte] at h; cases h
  cellStable {s s' a} h := by
    unfold Builder.produce Builder.newValue at h
    simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_get, bm_run_modify, bm_run_pure] at h
    by_cases h1 : role < 2 ^ s.logWidth
    · simp only [h1, ↓reduceIte] at h
      cases h2 : Builder.isExpr ((s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h2, ↓reduceIte] at h
        cases h3 : (s.produced.getD (rw * 2 ^ s.logWidth + role) 0 == NONE)
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [h3, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; intro _ _; rfl
    · simp only [h1, ↓reduceIte] at h; cases h
  spongeStable {s s' a} h := by
    unfold Builder.produce Builder.newValue at h
    simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_get, bm_run_modify, bm_run_pure] at h
    by_cases h1 : role < 2 ^ s.logWidth
    · simp only [h1, ↓reduceIte] at h
      cases h2 : Builder.isExpr ((s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h2, ↓reduceIte] at h
        cases h3 : (s.produced.getD (rw * 2 ^ s.logWidth + role) 0 == NONE)
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [h3, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
    · simp only [h1, ↓reduceIte] at h; cases h
  sim {Z s1 s2 s1' a} hI hR h _ := by
    have hw1 : 2 ^ s1.logWidth = 16 := by rw [hI.logW]; decide
    unfold Builder.produce Builder.newValue at h ⊢
    simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_get, bm_run_modify, bm_run_pure,
      ← skel_logWidth hR.skel, hw1] at h ⊢
    by_cases h1 : role < 16
    · simp only [h1, ↓reduceIte, ← skel_regions hR.skel, ← skel_rowRegion hR.skel] at h ⊢
      cases h2 : Builder.isExpr ((s1.regions.getD (s1.rowRegion.getD rw 0) default).roles.getD role .forward)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h2, ↓reduceIte, ← skel_produced hR.skel] at h ⊢
        cases h3 : (s1.produced.getD (rw * 16 + role) 0 == NONE)
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [h3, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
          rcases h with ⟨rfl, rfl⟩
          refine ⟨_, ⟨by rw [skel_producer hR.skel], rfl⟩,
            { hI with pSize := by simp [hI.pSize], zProt := ?_, spareKappaZero := ?_ },
            ⟨?_, hR.klen, hR.kval, hR.slen, hR.sval⟩⟩
          · intro q hq
            obtain ⟨hqk, hprod, hfm⟩ := hI.zProt q hq
            have hne : q ≠ rw * 16 + role := by
              intro heq; subst heq
              simp only [beq_iff_eq] at h3
              exact hprod h3
            exact ⟨hqk, by dsimp only; rw [array_getD_set!_ne _ _ _ _ _ hne]; exact hprod, hfm⟩
          · intro q hq hfm
            dsimp only at hq
            by_cases hne : q = rw * 16 + role
            · subst hne
              simp only [beq_iff_eq] at h3
              exact hI.spareKappaZero _ h3 hfm
            · rw [array_getD_set!_ne _ _ _ _ _ hne] at hq
              exact hI.spareKappaZero q hq hfm
          · have hs := hR.skel; cases s1; cases s2; simp only [St.skel, St.mk.injEq] at hs ⊢; simp [hs]
    · simp only [h1, ↓reduceIte] at h; cases h

theorem preserves_free : Preserves Builder.free := preserves_newValue NONE

theorem preserves_port (rw role : ℕ) (src : Source) : Preserves (Builder.port rw role src) := by
  unfold Builder.port
  refine preserves_bind (preserves_pos rw role) fun p => ?_
  refine preserves_bind (preserves_formula rw role) fun f => ?_
  refine preserves_bind (preserves_need f.isPort _) fun _ => ?_
  refine preserves_get_bind _ (fun s1 s2 h => by rw [skel_portSrc h]) fun s => ?_
  refine preserves_bind (preserves_need _ _) fun _ => ?_
  refine preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ ?_ (fun _ => rfl) (fun _ => rfl)
  · intro Z st hI
    exact { hI with }
  · intro s1 s2 h; cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h]

theorem preserves_setKappa_not_mem (rw role : ℕ) (k : K) :
    (∀ {s s' : St} {a : Unit}, (Builder.setKappa rw role k).run s = .ok (a, s') →
      s.producer.size ≤ s'.producer.size ∧
      (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
      (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
      (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default)) ∧
    (∀ {Z : List ℕ} {s1 s2 s1' : St} {a : Unit},
      Inv Z s1 → StRel Z s1 s2 → (rw * 16 + role ∉ Z) →
      (k = 0 ∨ s1.formulaAtRaw (rw * 16 + role) ≠ Builder.spare) →
      (Builder.setKappa rw role k).run s1 = .ok (a, s1') →
      ∃ s2', (Builder.setKappa rw role k).run s2 = .ok (a, s2') ∧ Inv Z s1' ∧ StRel Z s1' s2') := by
  constructor
  · intro s s' a h
    unfold Builder.setKappa at h
    simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_ite, bm_run_modify, bm_run_pure] at h
    by_cases h1 : role < 2 ^ s.logWidth
    · simp only [h1, ↓reduceIte] at h
      cases h2 : Builder.isExpr ((s.regions.getD (s.rowRegion.getD rw 0) default).roles.getD role .forward)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h2, ↓reduceIte] at h
        cases hk : (k != 0)
        · simp only [hk, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; exact ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl⟩
        · simp only [hk, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; exact ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl⟩
    · simp only [h1, ↓reduceIte] at h; cases h
  · intro Z s1 s2 s1' a hI hR hnotZ hns h
    have hw1 : 2 ^ s1.logWidth = 16 := by rw [hI.logW]; decide
    unfold Builder.setKappa at h ⊢
    simp only [bm_run_bind, bm_run_pos, bm_run_formula, bm_run_need, bm_run_ite, bm_run_modify, bm_run_pure,
      ← skel_logWidth hR.skel, hw1] at h ⊢
    by_cases h1 : role < 16
    · simp only [h1, ↓reduceIte, ← skel_regions hR.skel, ← skel_rowRegion hR.skel] at h ⊢
      cases h2 : Builder.isExpr ((s1.regions.getD (s1.rowRegion.getD rw 0) default).roles.getD role .forward)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h2, ↓reduceIte] at h ⊢
        cases hk : (k != 0)
        · simp only [hk, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
          rcases h with ⟨_, rfl⟩; cases a
          exact ⟨s2, ⟨trivial, rfl⟩, hI, hR⟩
        · simp only [hk, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
          rcases h with ⟨_, rfl⟩; cases a
          have hne0 : k ≠ 0 := by simpa [bne_iff_ne] using hk
          have hnotsp : s1.formulaAtRaw (rw * 16 + role) ≠ Builder.spare :=
            hns.resolve_left hne0
          refine ⟨_, ⟨trivial, rfl⟩, { hI with kSize := by simp [hI.kSize], zProt := ?_, spareKappaZero := ?_ },
            ⟨?_, by simp [hR.klen], ?_, hR.slen, hR.sval⟩⟩
          · intro p hp; obtain ⟨hpk, hprod, hfm⟩ := hI.zProt p hp; exact ⟨by simp; exact hpk, hprod, hfm⟩
          · intro p hp hfm
            dsimp only
            have hnep : p ≠ rw * 16 + role := fun heq => hnotsp (heq ▸ hfm)
            rw [array_getD_set!_ne _ _ _ _ _ hnep]
            exact hI.spareKappaZero p hp hfm
          · have hs := hR.skel; cases s1; cases s2; simp only [St.skel, St.mk.injEq] at hs ⊢; exact hs
          · intro p
            dsimp only
            by_cases heq : p = rw * 16 + role
            · subst heq
              have hnotZ' : Z.contains (rw * 16 + role) = false :=
                Bool.eq_false_iff.mpr fun hc => hnotZ (List.contains_iff_mem.mp hc)
              simp only [hnotZ', Bool.false_eq_true, ↓reduceIte]
              by_cases hlt : rw * 16 + role < s1.kappa.size
              · have hlt2 : rw * 16 + role < s2.kappa.size := hR.klen ▸ hlt
                rw [array_getD_set!_eq _ _ _ _ hlt, array_getD_set!_eq _ _ _ _ hlt2]
              · simp [Array.getD, Array.set!, Array.setIfInBounds, hlt, hR.klen ▸ hlt]
            · rw [array_getD_set!_ne _ _ _ _ _ heq, array_getD_set!_ne _ _ _ _ _ heq]
              exact hR.kval p
    · simp only [h1, ↓reduceIte] at h; cases h

theorem preserves_unitsNext (u : Units) :
    (∀ {s s' : St} {a : Units × ℕ × ℕ}, u.next.run s = .ok (a, s') →
      s.producer.size ≤ s'.producer.size ∧
      (∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE) ∧
      (∀ p, s.cell.getD p NONE ≠ NONE → s'.cell.getD p NONE = s.cell.getD p NONE) ∧
      (s.sponges.size ≤ s'.sponges.size ∧ ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default)) ∧
    (∀ {Z : List ℕ} {s1 s2 s1' : St} {a : Units × ℕ × ℕ},
      Inv Z s1 → StRel Z s1 s2 → u.region < s1.regions.size →
      u.next.run s1 = .ok (a, s1') →
      ∃ s2', u.next.run s2 = .ok (a, s2') ∧ Inv Z s1' ∧ StRel Z s1' s2' ∧
        a.1.region = u.region ∧ a.1.size = u.size ∧ a.1.perRow = u.perRow) := by
  constructor
  · intro s s' a h
    unfold Units.next at h
    cases heq : (u.used == u.perRow)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl⟩
    · simp only [heq, ↓reduceIte, bm_run_bind, bm_run_pure] at h
      cases hr : (Builder.row u.region).run s with
      | error e => simp [hr] at h
      | ok pr =>
        simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        exact (preserves_row_in u.region).1 hr
  · intro Z s1 s2 s1' a hI hR hreg h
    unfold Units.next at h ⊢
    cases heq : (u.used == u.perRow)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl⟩
      exact ⟨s2, ⟨rfl, rfl⟩, hI, hR, rfl, rfl, rfl⟩
    · simp only [heq, ↓reduceIte, bm_run_bind, bm_run_pure] at h ⊢
      cases hr : (Builder.row u.region).run s1 with
      | error e => simp [hr] at h
      | ok pr =>
        simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨s2', hr2, hI', hR'⟩ := (preserves_row_in u.region).2 hI hR hreg hr
        exact ⟨s2', by rw [hr2], hI', hR', rfl, rfl, rfl⟩

/-- Stronger `Units.next` postcondition for `constUnits` (tracks row bounds and `used ≤ perRow`). -/
theorem unitsNext_const_spec {u u' : Units} {rw role : ℕ} {s s' : St}
    (h1 : u.size = 1) (h2 : u.perRow = 16) (h3 : u.used ≤ u.perRow)
    (h4 : u.used < u.perRow → u.row < s.rowRegion.size ∧ s.rowRegion.getD u.row 0 = u.region)
    (hn : u.next.run s = .ok ((u', rw, role), s')) :
    u'.region = u.region ∧ u'.size = 1 ∧ u'.perRow = 16 ∧ u'.used ≤ u'.perRow ∧
    (u'.used < u'.perRow → u'.row < s'.rowRegion.size ∧ s'.rowRegion.getD u'.row 0 = u'.region) ∧
    rw < s'.rowRegion.size ∧ s'.rowRegion.getD rw 0 = u.region ∧ role < 16 := by
  unfold Units.next at hn
  cases heq : (u.used == u.perRow)
  · simp only [heq, Bool.false_eq_true, ↓reduceIte, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hn
    rcases hn with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    have hne : u.used ≠ u.perRow := by simpa [beq_iff_eq] using heq
    have hlt : u.used < u.perRow := by omega
    obtain ⟨hr, hrr⟩ := h4 hlt
    exact ⟨rfl, h1, h2, by dsimp only; omega, fun _ => ⟨hr, hrr⟩, hr, hrr, by rw [h1]; omega⟩
  · simp only [heq, ↓reduceIte, bm_run_bind, bm_run_pure] at hn
    cases hr : (Builder.row u.region).run s with
    | error _ => simp [hr] at hn
    | ok pr =>
      simp only [hr, Except.ok.injEq, Prod.mk.injEq] at hn
      rcases hn with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      simp [Builder.row, Builder.width] at hr
      rcases hr with ⟨rfl, rfl⟩
      refine ⟨rfl, h1, h2, by dsimp only; omega, fun _ => ⟨by simp, by simp⟩,
        by simp, by simp, by simp⟩

/-- Generic `Preserves` for `(← get).<units>.next >>= fun (u, r, base) => modify (upd u) >>= ...`. -/
theorem preserves_unitsStep {α : Type} (proj : St → Units) (upd : Units → St → St)
    (k : ℕ → ℕ → BM α)
    (hproj_sk : ∀ s1 s2, s1.skel = s2.skel → proj s1 = proj s2)
    (hproj_reg : ∀ Z s, Inv Z s → (proj s).region < s.regions.size)
    (hupd_mono : ∀ u s, s.producer.size ≤ (upd u s).producer.size)
    (hupd_prod : ∀ u s v, v < s.producer.size → (upd u s).producer.getD v NONE = s.producer.getD v NONE)
    (hupd_cell : ∀ u s p, s.cell.getD p NONE ≠ NONE → (upd u s).cell.getD p NONE = s.cell.getD p NONE)
    (hupd_inv : ∀ Z u s, Inv Z s → u.region < s.regions.size → Inv Z (upd u s))
    (hupd_sk : ∀ u s1 s2, s1.skel = s2.skel → (upd u s1).skel = (upd u s2).skel)
    (hupd_kap : ∀ u s, (upd u s).kappa = s.kappa)
    (hupd_sp : ∀ u s, (upd u s).sponges = s.sponges)
    (hk : ∀ rw base, Preserves (k rw base)) :
    Preserves (do let (u, rw, base) ← (proj (← get)).next; modify (upd u); k rw base) := by
  refine preserves_get_bind_at _ (fun s1 s2 h => by rw [hproj_sk _ _ h]) ?_ ?_
  · intro s s' a h
    rw [bm_run_bind] at h
    cases hn : (proj s).next.run s with
    | error _ => rw [hn] at h; cases h
    | ok pn =>
      rcases pn with ⟨⟨u', rw, base⟩, sm⟩
      rw [hn] at h
      simp only [bm_run_bind, bm_run_modify] at h
      have h1 := (preserves_unitsNext (proj s)).1 hn
      have h2 := hk rw base
      refine ⟨Nat.le_trans h1.1 (Nat.le_trans (hupd_mono _ _) (h2.mono h)), ?_, ?_, ?_⟩
      · intro v hv
        rw [h2.prodStable h v (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hv h1.1) (hupd_mono _ _)),
          hupd_prod _ _ v (Nat.lt_of_lt_of_le hv h1.1), h1.2.1 v hv]
      · intro p hp
        have hp1 := h1.2.2.1 p hp
        have hp2 := hupd_cell u' sm p (hp1 ▸ hp)
        rw [h2.cellStable h p (hp2 ▸ hp1 ▸ hp), hp2, hp1]
      · obtain ⟨a1, b1⟩ := h1.2.2.2
        obtain ⟨a2, b2⟩ := h2.spongeStable h
        refine ⟨Nat.le_trans a1 (by rw [← hupd_sp u' sm]; exact a2), fun i hi => ?_⟩
        rw [b2 i (by rw [hupd_sp]; exact Nat.lt_of_lt_of_le hi a1), hupd_sp, b1 i hi]
  · intro Z s1 s2 s1' a hI hR h hlt
    rw [bm_run_bind] at h ⊢
    cases hn : (proj s1).next.run s1 with
    | error _ => rw [hn] at h; cases h
    | ok pn =>
      rcases pn with ⟨⟨u', rw, base⟩, sm⟩
      rw [hn] at h
      simp only [bm_run_bind, bm_run_modify] at h
      obtain ⟨s2n, hn2, hIn, hRn, hregEq, _, _⟩ :=
        (preserves_unitsNext (proj s1)).2 hI hR (hproj_reg Z s1 hI) hn
      have hreg_n : u'.region < sm.regions.size := by
        rw [hregEq]
        unfold Units.next at hn
        cases heq : ((proj s1).used == (proj s1).perRow)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hn
          rcases hn with ⟨_, rfl⟩; exact hproj_reg Z s1 hI
        · simp only [heq, ↓reduceIte, bm_run_bind, bm_run_pure] at hn
          cases hr : (Builder.row (proj s1).region).run s1 with
          | error _ => simp [hr] at hn
          | ok pr =>
            simp only [hr, Except.ok.injEq, Prod.mk.injEq] at hn; rcases hn with ⟨_, rfl⟩
            simp [Builder.row, Builder.width] at hr; rcases hr with ⟨_, rfl⟩; exact hproj_reg Z s1 hI
      have hIm : Inv Z (upd u' sm) := hupd_inv Z u' sm hIn hreg_n
      have hRm : StRel Z (upd u' sm) (upd u' s2n) :=
        ⟨hupd_sk _ _ _ hRn.skel, by rw [hupd_kap, hupd_kap]; exact hRn.klen,
         fun p => by rw [hupd_kap, hupd_kap]; exact hRn.kval p,
         by rw [hupd_sp, hupd_sp]; exact hRn.slen,
         fun i h1 h2 => by
           have h1' : i < sm.sponges.size := by rwa [hupd_sp] at h1
           have h2' : i < s2n.sponges.size := by rwa [hupd_sp] at h2
           simpa [hupd_sp] using hRn.sval i h1' h2'⟩
      obtain ⟨s2', hk2, hI', hR'⟩ := (hk rw base).sim hIm hRm h hlt
      exact ⟨s2', by rw [hn2]; simp only [bm_run_bind, bm_run_modify]; exact hk2, hI', hR'⟩

def formulaLinLen : Formula → ℕ
  | .expr p => p.linear.length
  | _ => 0

theorem k0Roles_zero_ne_spare : Builder.k0Roles.getD 0 .forward ≠ Builder.spare := by
  have h0 : Builder.k0Roles.getD 0 .forward = .expr (Builder.chiB 0).build := by
    simp only [Builder.k0Roles, Id.run, forwards, Std.Legacy.Range.forIn_eq_forIn_range']
    simp [List.range']; simp [Pure.pure]
  rw [h0]
  intro h
  have := congrArg formulaLinLen h
  exact absurd this (by decide)

theorem k0Roles_five_ne_spare : Builder.k0Roles.getD 5 .forward ≠ Builder.spare := by
  have h5 : Builder.k0Roles.getD 5 .forward = .expr (Builder.chiB 0).build := by
    simp only [Builder.k0Roles, Id.run, forwards, Std.Legacy.Range.forIn_eq_forIn_range']
    simp [List.range']; simp [Pure.pure]
  rw [h5]
  intro h
  have := congrArg formulaLinLen h
  exact absurd this (by decide)

theorem k1Roles_fifteen_eq_spare : Builder.k1Roles.getD 15 .forward = Builder.spare := by
  simp only [Builder.k1Roles, Id.run, forwards, Std.Legacy.Range.forIn_eq_forIn_range']
  simp [List.range']; simp [Pure.pure]

end IvSim

end RecCircuit
