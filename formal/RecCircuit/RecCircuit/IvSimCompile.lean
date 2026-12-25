-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCircuit.IvCheck

/-!
# End-to-end IV factorization of `RecCircuit.compile` (`compile_iv_patch`)

Proves that for any `r : Recorded` with `r.iv.length = 32`, if compiling `r` at the all-ones IV
succeeds (`RecCircuit.compile { r with iv := List.replicate 32 0xff } = .ok c1`), then compiling `r`
succeeds (`RecCircuit.compile r = .ok c2`) with `c2.circuit` equal to `c1.circuit` with the `κ`
entries at `r.iv`'s zero-bit seed positions removed, and `c2.view = c1.view`,
`c2.bitSelf = c1.bitSelf`, `c2.freeReads = c1.freeReads`.
-/

namespace RecCircuit

open Primitives PcsCircuit.Builder LeanVM.Parameters

namespace IvSim

/-! ## Helper invariants: `Outside`, `NotInProduced`, `KSUnchanged`, `PostInv`, `PostStep` -/

private theorem outside_zero {lo hi : ℕ} (hlo : 0 < lo) : Outside lo hi 0 := Or.inl hlo

private theorem bm_ite_elim {α : Type} {c : Prop} [Decidable c] {m1 m2 : BM α} {s : St} {r : α × St} {P : Prop}
    (h : (if c then m1 else m2).run s = .ok r)
    (h1 : m1.run s = .ok r → P) (h2 : m2.run s = .ok r → P) : P := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact h1 h
  · simp only [hc, ↓reduceIte] at h; exact h2 h

private theorem array_getD_eq_getElem {α : Type} (a : Array α) (d : α) {i : ℕ} (hi : i < a.size) :
    a.getD i d = a[i]'hi := by simp [Array.getD, hi]

private theorem array_getD_set!_oob {α : Type} (a : Array α) (i : ℕ) (v d : α) (h : ¬ i < a.size) :
    (a.set! i v).getD i d = d := by simp [Array.getD, h]

private theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | error _ => simp [bind, Except.bind] | ok a => simp [bind, Except.bind]

private theorem except_bind_eq_error {ε α β : Type} {e : ε} {f : α → Except ε β} :
    (Except.error e >>= f) = Except.error e := rfl

private theorem range'_zero_one_eq_range (n : ℕ) : List.range' 0 n 1 = List.range n := by
  have hcat : ∀ (s k : ℕ), List.range' s (k + 1) 1 = List.range' s k 1 ++ [s + k] := by
    intro s k; induction k generalizing s with
    | zero => simp [List.range']
    | succ k ih =>
      conv_lhs => rw [List.range']
      conv_rhs => rw [List.range', List.cons_append]
      rw [ih (s + 1), show s + 1 + k = s + (k + 1) by omega]
  induction n with
  | zero => rfl
  | succ n ih => rw [hcat 0 n, List.range_succ, ih]; simp

private theorem outside_NONE {lo hi : ℕ} (hhi : hi < NONE) : Outside lo hi NONE :=
  Or.inr (Nat.le_of_lt hhi)

private theorem outside_of_getD_0 {lo hi : ℕ} (hlo : 0 < lo) {a : Array Val}
    (ha : ∀ i < a.size, Outside lo hi (a.getD i NONE)) (i : ℕ) : Outside lo hi (a.getD i 0) := by
  by_cases hi' : i < a.size
  · have h1 := ha i hi'
    simpa [Array.getD, hi'] using h1
  · simp [Array.getD, hi']; exact Or.inl hlo

private theorem outside_beBits {lo hi : ℕ} {bit : ℕ → Val} (h : ∀ k, Outside lo hi (bit k))
    (first nbytes : ℕ) : ∀ t ∈ beBits bit first nbytes, Outside lo hi t.2 := by
  intro t ht
  unfold beBits at ht
  simp only [List.mem_map, List.mem_range] at ht
  rcases ht with ⟨e, _, rfl⟩
  exact h _

/-- `v` is a valid value index that never appears in `s.produced`. -/
private def NotInProduced (v : Val) (s : St) : Prop :=
  v < s.producer.size ∧ ∀ p < s.produced.size, s.produced.getD p 0 ≠ v

private theorem notInProduced_of_free {s s' : St} {v : Val}
    (hK : KLive s) (h : Builder.free.run s = .ok (v, s')) (hlt : s'.producer.size < NONE) :
    NotInProduced v s' := by
  simp only [Builder.free, Builder.newValue, bm_run_bind, bm_run_get, bm_run_modify, bm_run_pure,
    Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  refine ⟨by simp, fun p hp heq => ?_⟩
  have hvne : s.producer.size ≠ NONE := by dsimp only at hlt; simp at hlt; omega
  have h1 := (hK.prodBi p hp (heq ▸ hvne)).1
  rw [heq] at h1; exact Nat.lt_irrefl _ h1

private theorem notInProduced_of_pmono {v : Val} {s s' : St}
    (h : NotInProduced v s) (hpm : ProducedMono s s') (hlt : s'.producer.size < NONE) :
    NotInProduced v s' := by
  refine ⟨Nat.lt_of_lt_of_le h.1 hpm.1, fun p hp heq => ?_⟩
  have hvne : v ≠ NONE := Nat.ne_of_lt (Nat.lt_trans (Nat.lt_of_lt_of_le h.1 hpm.1) hlt)
  rcases hpm.2 p hp (heq ▸ hvne) with ⟨hp1, hpeq⟩ | hge
  · exact h.2 p hp1 (hpeq.symm.trans heq)
  · exact Nat.not_lt.mpr hge (heq ▸ h.1)

private theorem bm_run_bind_need {α : Type} (c : Bool) (msg : String) (f : Unit → BM α) (s : St) :
    (need c msg >>= f).run s = if c = true then (f ()).run s else .error msg := by
  rw [bm_run_bind, bm_run_need]; split_ifs <;> rfl

private theorem bm_bind_congr {α β : Type} {m1 m2 : BM α} {f1 f2 : α → BM β}
    (hm : m1 = m2) (hf : ∀ a, f1 a = f2 a) : (m1 >>= f1) = (m2 >>= f2) := by
  subst hm; congr 1; funext a; exact hf a

/-- Action leaves `keccaks` and `sponges` unchanged. -/
private structure KSUnchanged {α : Type} (m : BM α) : Prop where
  ks : ∀ {s s' : St} {a : α}, m.run s = .ok (a, s') → s'.keccaks = s.keccaks ∧ s'.sponges = s.sponges

private theorem preserves_ite {α : Type} {c : Prop} [Decidable c] {a b : BM α}
    (ha : Preserves a) (hb : Preserves b) : Preserves (if c then a else b) := by
  split_ifs <;> assumption

private theorem kpres_ite {α : Type} {c : Prop} [Decidable c] {a b : BM α}
    (ha : KPreserves a) (hb : KPreserves b) : KPreserves (if c then a else b) := by
  split_ifs <;> assumption

private theorem ks_ite {α : Type} {c : Prop} [Decidable c] {a b : BM α}
    (ha : KSUnchanged a) (hb : KSUnchanged b) : KSUnchanged (if c then a else b) := by
  split_ifs <;> assumption

private theorem ks_pure {α : Type} (a : α) : KSUnchanged (pure a : BM α) := ⟨fun h => by
  simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩⟩

private theorem ks_throw {α : Type} (msg : String) : KSUnchanged (throw msg : BM α) := ⟨fun h => by
  simp only [bm_run_throw] at h; cases h⟩

private theorem ks_need (c : Bool) (msg : String) : KSUnchanged (need c msg) := ⟨fun h => by
  rw [bm_run_need] at h; cases c <;> simp at h; subst h; exact ⟨rfl, rfl⟩⟩

private theorem ks_get : KSUnchanged (get : BM St) := ⟨fun h => by
  rw [bm_run_get] at h; cases h; exact ⟨rfl, rfl⟩⟩

private theorem ks_modify {f : St → St} (hk : ∀ s, (f s).keccaks = s.keccaks)
    (hs : ∀ s, (f s).sponges = s.sponges) : KSUnchanged (modify f : BM Unit) := ⟨fun h => by
  rw [bm_run_modify] at h; cases h; exact ⟨hk _, hs _⟩⟩

private theorem ks_bind {α β : Type} {m : BM α} {f : α → BM β}
    (hm : KSUnchanged m) (hf : ∀ a, KSUnchanged (f a)) : KSUnchanged (m >>= f) := ⟨fun h => by
  rw [bm_run_bind] at h
  cases h1 : m.run _ with
  | error _ => rw [h1] at h; cases h
  | ok p =>
    rw [h1] at h; dsimp only at h
    have c1 := hm.ks h1; have c2 := (hf p.1).ks h
    exact ⟨c2.1.trans c1.1, c2.2.trans c1.2⟩⟩

private theorem ks_forIn_list {α β : Type} {xs : List α} {init : β} {f : α → β → BM (ForInStep β)}
    (hf : ∀ x b, KSUnchanged (f x b)) : KSUnchanged (forIn (m := BM) xs init f) := ⟨by
  induction xs generalizing init with
  | nil => exact (ks_pure init).ks
  | cons x xs ih =>
    intro s s' r h
    rw [List.forIn_cons, bm_run_bind] at h
    cases h1 : (f x init).run s with
    | error _ => rw [h1] at h; cases h
    | ok p =>
      rw [h1] at h; dsimp only at h
      have c1 := (hf x init).ks h1
      cases hp : p.1 with
      | done b => rw [hp, bm_run_pure] at h; cases h; exact c1
      | yield b => rw [hp] at h; have c2 := ih (init := b) h; exact ⟨c2.1.trans c1.1, c2.2.trans c1.2⟩⟩

private theorem ks_forIn_range {β : Type} {r : Std.Legacy.Range} {init : β} {f : ℕ → β → BM (ForInStep β)}
    (hf : ∀ x b, KSUnchanged (f x b)) : KSUnchanged (forIn (m := BM) r init f) := ⟨by
  intro s s' res h
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  exact (ks_forIn_list hf).ks h⟩

private theorem ks_forIn_array {α β : Type} {xs : Array α} {init : β} {f : α → β → BM (ForInStep β)}
    (hf : ∀ x b, KSUnchanged (f x b)) : KSUnchanged (forIn (m := BM) xs init f) := ⟨by
  intro s s' res h
  rw [← Array.forIn_toList] at h
  exact (ks_forIn_list hf).ks h⟩

private theorem ks_width : KSUnchanged Builder.width := by
  unfold Builder.width; exact ks_bind ks_get fun _ => ks_pure _

private theorem ks_pos (rw role : ℕ) : KSUnchanged (Builder.pos rw role) := by
  unfold Builder.pos; exact ks_bind ks_width fun _ => ks_bind (ks_need _ _) fun _ => ks_pure _

private theorem ks_formula (rw role : ℕ) : KSUnchanged (Builder.formula rw role) := by
  unfold Builder.formula; exact ks_bind ks_get fun _ => ks_pure _

private theorem ks_newValue (p : ℕ) : KSUnchanged (Builder.newValue p) := by
  unfold Builder.newValue; exact ks_bind ks_get fun _ => ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ => ks_pure _

private theorem ks_region (name : String) (roles : Array Formula) : KSUnchanged (Builder.region name roles) := by
  unfold Builder.region
  refine ks_bind ks_width fun _ => ks_bind (ks_need _ _) fun _ => ks_bind ks_get fun s => ?_
  cases s.regionIndex.lookup name with
  | some _ => exact ks_bind (ks_need _ _) fun _ => ks_pure _
  | none => exact ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ => ks_pure _

private theorem ks_row (reg : ℕ) : KSUnchanged (Builder.row reg) := by
  unfold Builder.row
  exact ks_bind ks_width fun _ => ks_bind ks_get fun _ => ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ => ks_pure _

private theorem ks_place (rw role : ℕ) (v : Val) : KSUnchanged (Builder.place rw role v) := by
  unfold Builder.place
  exact ks_bind (ks_pos _ _) fun _ => ks_bind ks_get fun _ => ks_bind (ks_need _ _) fun _ =>
    ks_bind (ks_need _ _) fun _ => ks_modify (fun _ => rfl) (fun _ => rfl)

private theorem ks_produce (rw role : ℕ) : KSUnchanged (Builder.produce rw role) := by
  unfold Builder.produce
  exact ks_bind (ks_pos _ _) fun _ => ks_bind (ks_formula _ _) fun _ => ks_bind (ks_need _ _) fun _ =>
    ks_bind ks_get fun _ => ks_bind (ks_need _ _) fun _ => ks_bind (ks_newValue _) fun _ =>
      ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ => ks_pure _

private theorem ks_free : KSUnchanged Builder.free := ks_newValue NONE

private theorem ks_setKappa (rw role : ℕ) (k : K) : KSUnchanged (Builder.setKappa rw role k) := by
  unfold Builder.setKappa
  refine ks_bind (ks_pos _ _) fun _ => ks_bind (ks_formula _ _) fun _ => ks_bind (ks_need _ _) fun _ => ?_
  split_ifs
  · exact ks_modify (fun _ => rfl) (fun _ => rfl)
  · exact ks_pure ()

private theorem ks_poolPush (u : ℕ × ℕ) : KSUnchanged (Builder.poolPush u) := by
  unfold Builder.poolPush; exact ks_modify (fun _ => rfl) (fun _ => rfl)

private theorem ks_poolPop : KSUnchanged Builder.poolPop := by
  unfold Builder.poolPop
  refine ks_bind ks_get fun s => ?_
  split_ifs
  · exact ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ => ks_pure _
  · exact ks_pure none

private theorem ks_offer (rw role : ℕ) : KSUnchanged (Builder.offer rw role) := by
  unfold Builder.offer; exact ks_modify (fun _ => rfl) (fun _ => rfl)

private theorem ks_port (rw role : ℕ) (src : Source) : KSUnchanged (Builder.port rw role src) := by
  unfold Builder.port
  exact ks_bind (ks_pos _ _) fun _ => ks_bind (ks_formula _ _) fun _ => ks_bind (ks_need _ _) fun _ =>
    ks_bind ks_get fun _ => ks_bind (ks_need _ _) fun _ => ks_modify (fun _ => rfl) (fun _ => rfl)

private theorem ks_unitsNext (u : Units) : KSUnchanged u.next := by
  unfold Units.next
  split_ifs
  · exact ks_bind (ks_row _) fun _ => ks_bind (ks_pure _) fun _ => ks_pure _
  · exact ks_bind (ks_pure _) fun _ => ks_pure _

private theorem ks_fresh (k : K) : KSUnchanged (Builder.fresh k) := by
  unfold Builder.fresh
  refine ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ => ks_bind ks_get fun s => ?_
  have hTail : ∀ (p : ℕ × ℕ), KSUnchanged (do Builder.setKappa p.1 p.2 k; Builder.produce p.1 p.2) := fun p =>
    ks_bind (ks_setKappa p.1 p.2 k) fun _ => ks_produce p.1 p.2
  cases s.spare.back? with
  | some slot =>
    exact ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ => ks_bind (ks_pure slot) hTail
  | none =>
    have hRest : ∀ (u : Units), KSUnchanged (do
        let (u, row, role) ← u.next
        modify fun s => { s with constUnits := some u }
        if role == 0 then modify fun s => { s with constOwnRows := s.constOwnRows + 1 }
        let p ← pure (row, role)
        Builder.setKappa p.1 p.2 k
        Builder.produce p.1 p.2) := fun u => by
      refine ks_bind (ks_unitsNext u) fun t =>
        ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ => ?_
      split_ifs
      · exact ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ => ks_bind (ks_pure (t.2.1, t.2.2)) hTail
      · exact ks_bind (ks_pure (t.2.1, t.2.2)) hTail
    cases s.constUnits with
    | some u => exact ks_bind (ks_pure u) hRest
    | none => exact ks_bind ks_width fun _ => ks_bind (ks_region _ _) fun _ => ks_bind (ks_pure _) hRest

private theorem ks_initXors : KSUnchanged Builder.initXors := by
  unfold Builder.initXors
  exact ks_bind ks_width fun _ => ks_bind (ks_region _ _) fun _ => ks_modify (fun _ => rfl) (fun _ => rfl)

private theorem ks_initBools : KSUnchanged Builder.initBools := by
  unfold Builder.initBools
  exact ks_bind ks_width fun _ => ks_bind (ks_region _ _) fun _ => ks_modify (fun _ => rfl) (fun _ => rfl)

private theorem ks_initCopies : KSUnchanged Builder.initCopies := by
  unfold Builder.initCopies
  exact ks_bind ks_width fun _ => ks_bind (ks_region _ _) fun _ => ks_modify (fun _ => rfl) (fun _ => rfl)

private theorem ks_initPacker : KSUnchanged Builder.initPacker := by
  unfold Builder.initPacker
  exact ks_bind ks_width fun _ => ks_bind (ks_region _ _) fun _ => ks_bind (ks_region _ _) fun _ => ks_modify (fun _ => rfl) (fun _ => rfl)

private theorem ks_initPorts : KSUnchanged Builder.initPorts := by
  unfold Builder.initPorts
  exact ks_bind ks_width fun _ => ks_bind (ks_region _ _) fun _ => ks_bind (ks_region _ _) fun _ => ks_modify (fun _ => rfl) (fun _ => rfl)

private theorem ks_initArith : KSUnchanged Builder.initArith := by
  unfold Builder.initArith
  exact ks_bind ks_width fun _ => ks_bind (ks_region _ _) fun _ => ks_bind (ks_region _ _) fun _ =>
    ks_bind (ks_region _ _) fun _ => ks_bind (ks_region _ _) fun _ => ks_modify (fun _ => rfl) (fun _ => rfl)

private theorem ks_bitAndCopy : KSUnchanged Builder.bitAndCopy := by
  unfold Builder.bitAndCopy
  exact ks_bind ks_get fun s => ks_bind (ks_unitsNext s.bitUnits) fun _ =>
    ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ =>
      ks_bind (ks_produce _ _) fun _ => ks_bind (ks_place _ _ _) fun _ =>
        ks_bind (ks_produce _ _) fun _ => ks_pure _

private theorem ks_copy (v : Val) : KSUnchanged (Builder.copy v) := by
  unfold Builder.copy
  exact ks_bind ks_get fun s => ks_bind (ks_unitsNext s.copyUnits) fun _ =>
    ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ =>
      ks_bind (ks_place _ _ _) fun _ => ks_produce _ _

private theorem ks_xor (a b : Val) : KSUnchanged (Builder.xor a b) := by
  unfold Builder.xor
  exact ks_bind ks_get fun s => ks_bind (ks_unitsNext s.xorUnits) fun _ =>
    ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ =>
      ks_bind (ks_place _ _ _) fun _ => ks_bind (ks_place _ _ _) fun _ => ks_produce _ _

private theorem ks_pack (bits : List (ℕ × Val)) : KSUnchanged (Builder.pack bits) := by
  unfold Builder.pack
  refine ks_bind (ks_need _ _) fun _ =>
    ks_bind (ks_forIn_list fun _ _ => ks_bind (ks_need _ _) fun _ => ks_pure _) fun at_ =>
    ks_bind ks_get fun s => ?_
  have hTail : KSUnchanged (do
      let topE := bits.foldl (fun m t => max m t.1) 0
      let tTop := topE / Builder.WINDOW
      let topK := topE - Builder.WINDOW * tTop + 1
      let kOf := fun (t : ℕ) => if t == tTop && topK ≤ Builder.TOP then Builder.TOP else Builder.WINDOW
      let mut acc : Option Val := none
      let mut windows : Array (Array Val × Option Val × Val) := #[]
      for t' in [0:tTop + 1] do
        let t := tTop - t'
        let lo := Builder.WINDOW * t
        let k := kOf t
        let zero := (← get).packZero
        let mut cells : Array Val := #[]
        for i in [0:k] do
          match (at_.getD (lo + i) none).orElse fun _ => zero with
          | some v => cells := cells.push v
          | none => throw "a zero when a bit is absent"
        let (r, base, accRole, accIn) ← match acc with
          | none =>
            if k == Builder.TOP then do
              let (u, r, base) ← (← get).packTop.next
              modify fun s => { s with packTop := u }
              pure (r, base, base + Builder.TOP, none)
            else do
              let (u, r, base) ← (← get).packNext.next
              modify fun s => { s with packNext := u }
              let z ← Builder.fresh 0
              Builder.place r (base + 15) z
              pure (r, base, base + 15, some z)
          | some prev => do
            let (u, r, base) ← (← get).packNext.next
            modify fun s => { s with packNext := u }
            Builder.place r (base + 15) prev
            pure (r, base, base + 15, some prev)
        for i in [0:cells.size] do Builder.place r (base + i) (cells.getD i 0)
        let out ← Builder.produce r accRole
        windows := windows.push (cells, accIn, out)
        acc := some out
      match acc with
      | some out =>
        modify fun s => { s with packs := s.packs.push ⟨bits, windows, out⟩ }
        return out
      | none => throw "a window") := by
    refine ks_bind (ks_forIn_range fun _ st =>
      ks_bind ks_get fun _ =>
      ks_bind (ks_forIn_range fun _ _ => by
        cases Option.orElse _ _ with | some _ => exact ks_pure _ | none => exact ks_throw _) fun cells => ?_) fun res => ?_
    · have hAfter : ∀ (x : ℕ × ℕ × ℕ × Option Val), KSUnchanged (do
          for i in [0:cells.size] do Builder.place x.1 (x.2.1 + i) (cells.getD i 0)
          let out ← Builder.produce x.1 x.2.2.1
          pure (ForInStep.yield (some out, st.2.push (cells, x.2.2.2, out)))) := fun _ =>
        ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_place _ _ _) fun _ => ks_pure _) fun _ =>
        ks_bind (ks_produce _ _) fun _ => ks_pure _
      cases st.1 with
      | none =>
        split_ifs
        · exact ks_bind ks_get fun s => ks_bind (ks_unitsNext s.packTop) fun _ =>
            ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ => ks_bind (ks_pure _) hAfter
        · exact ks_bind ks_get fun s => ks_bind (ks_unitsNext s.packNext) fun _ =>
            ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ =>
            ks_bind (ks_fresh 0) fun _ => ks_bind (ks_place _ _ _) fun _ => ks_bind (ks_pure _) hAfter
      | some _ =>
        exact ks_bind ks_get fun s => ks_bind (ks_unitsNext s.packNext) fun _ =>
          ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ =>
          ks_bind (ks_place _ _ _) fun _ => ks_bind (ks_pure _) hAfter
    · cases res.1 with
      | some out => exact ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ => ks_pure out
      | none => exact ks_throw _
  split_ifs
  · exact ks_bind (ks_fresh 0) fun _ => ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ => hTail
  · exact hTail

private theorem ks_arith (op : Op) (a b : Array Val) (endA : Bool) : KSUnchanged (Builder.arith op a b endA) := by
  unfold Builder.arith
  refine ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ =>
    ks_bind ks_get fun _ => ks_bind (ks_unitsNext _) fun _ =>
    ks_bind (ks_modify (fun s => by split_ifs <;> rfl) (fun s => by split_ifs <;> rfl)) fun _ =>
    ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_place _ _ _) fun _ => ks_bind (ks_place _ _ _) fun _ => ks_pure _) fun _ =>
    ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_produce _ _) fun _ => ks_pure _) fun _ => ks_pure _

private theorem ks_portOf (limbs : Array Val) (src : Source) : KSUnchanged (Builder.portOf limbs src) := by
  unfold Builder.portOf
  refine ks_bind (ks_need _ _) fun _ => ks_bind ks_width fun _ => ks_bind ks_get fun _ =>
    ks_bind (ks_unitsNext _) fun _ => ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ =>
    ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_place _ _ _) fun _ => ks_pure _) fun _ =>
    ks_port _ _ _

private theorem ks_freeElement (l : Array Val) (id : ℕ) (msg : Array Bit) : KSUnchanged (Builder.freeElement l id msg) := by
  unfold Builder.freeElement
  refine ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_forIn_range fun _ _ =>
      ks_bind ks_bitAndCopy fun _ => ks_pure _) fun _ => ks_pure _) fun _ =>
    ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_pack _) fun _ => ks_pure _) fun _ =>
    ks_bind (ks_arith _ _ _ _) fun _ => ks_bind (ks_portOf _ _) fun _ => ks_pure _

private theorem ks_roundRows (planes : ℕ) : KSUnchanged (Builder.roundRows planes) := by
  unfold Builder.roundRows
  refine ks_bind ks_get fun _ =>
    ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_row _) fun _ => ks_pure _) fun _ =>
    ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_row _) fun _ => ks_pure _) fun _ => ks_pure _) fun _ =>
    ks_bind (ks_forIn_array fun _ _ => ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_poolPush _) fun _ => ks_pure _) fun _ => ks_pure _) fun _ =>
    ks_bind (ks_forIn_array fun _ _ => ks_bind (ks_forIn_array fun _ _ => ks_bind (ks_offer _ _) fun _ => ks_pure _) fun _ => ks_pure _) fun _ =>
    ks_pure _

private theorem ks_dMix (c : Array Val) : KSUnchanged (Builder.dMix c) := by
  unfold Builder.dMix
  refine ks_bind (ks_forIn_range fun x _ =>
    ks_bind (ks_forIn_range fun z _ =>
      ks_bind ks_poolPop fun opt => ?_) fun _ => ks_pure _) fun _ => ks_pure _
  cases opt with
  | some unit => exact ks_bind (ks_pure unit) fun _ => ks_bind (ks_place _ _ _) fun _ => ks_bind (ks_place _ _ _) fun _ => ks_bind (ks_produce _ _) fun _ => ks_pure _
  | none =>
    exact ks_bind ks_get fun _ => ks_bind (ks_row _) fun _ =>
      ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_poolPush _) fun _ => ks_pure _) fun _ =>
      ks_bind (ks_pure _) fun _ => ks_bind (ks_place _ _ _) fun _ => ks_bind (ks_place _ _ _) fun _ => ks_bind (ks_produce _ _) fun _ => ks_pure _

private theorem ks_permute_push {input : Array Bit} {lanes : ℕ} {s s' : St} {out : Array Val}
    (h : (Builder.permute input lanes).run s = .ok (out, s')) :
    ∃ kt, s'.keccaks = s.keccaks.push kt ∧ s'.sponges = s.sponges := by
  unfold Builder.permute at h
  rw [bm_run_bind_need] at h; split_ifs at h
  · rw [bm_run_bind_need] at h; split_ifs at h
    · rw [bm_run_bind] at h; cases h1 : (forIn (m := BM) [0:24] (#[] : Array (Array ℕ × Array (Array ℕ))) _).run s with | error _ => rw [h1] at h; cases h | ok p1 =>
      rw [h1] at h; dsimp only at h; rw [bm_run_bind] at h
      cases h2 : (forIn (m := BM) input (#[] : Array Val) _).run p1.2 with | error _ => rw [h2] at h; cases h | ok p2 =>
      rw [h2] at h; dsimp only at h; rw [bm_run_bind] at h
      cases h3 : (forIn (m := BM) [0:320] (Array.replicate 320 0, 0) _).run p2.2 with | error _ => rw [h3] at h; cases h | ok p3 =>
      rw [h3] at h; dsimp only at h; rw [bm_run_bind] at h
      cases h4 : (Builder.dMix p3.1.1).run p3.2 with | error _ => rw [h4] at h; cases h | ok p4 =>
      rw [h4] at h; dsimp only at h; rw [bm_run_bind] at h
      cases h5 : (forIn (m := BM) [0:24] (p2.1, #[p2.1], p3.1.1, #[p3.1.1], p4.1, #[p4.1], (#[] : Array (Array (Array Val)))) _).run p4.2 with | error _ => rw [h5] at h; cases h | ok p5 =>
      rw [h5] at h; simp only [bm_run_bind, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      have k1 := (ks_forIn_range fun _ _ => ks_bind (ks_roundRows _) fun _ => ks_pure _).ks h1
      have k2 := (ks_forIn_array fun x _ => by cases x with | v _ => exact ks_bind (ks_pure _) fun _ => ks_pure _ | zero => exact ks_bind (ks_fresh 0) fun _ => ks_pure _ | one => exact ks_bind (ks_fresh 1) fun _ => ks_pure _).ks h2
      have k3 := (ks_forIn_range fun _ _ => by
        split_ifs
        · exact ks_bind ks_get fun _ => ks_bind (ks_row _) fun _ => ks_bind (ks_poolPush _) fun _ => ks_bind (ks_poolPush _) fun _ =>
            ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_place _ _ _) fun _ => ks_pure _) fun _ => ks_bind (ks_produce _ _) fun _ => ks_pure _
        · exact ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_place _ _ _) fun _ => ks_pure _) fun _ => ks_bind (ks_produce _ _) fun _ => ks_pure _).ks h3
      have k4 := (ks_dMix _).ks h4
      have k5 : p5.2.keccaks = p4.2.keccaks ∧ p5.2.sponges = p4.2.sponges := by
        refine (ks_forIn_range fun _ _ => ?_).ks h5
        refine ks_bind (ks_forIn_range fun _ _ =>
          ks_ite (ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_place _ _ _) fun _ => ks_bind (ks_place _ _ _) fun _ => ks_pure _) fun _ => ks_pure _)
                 (ks_pure _)) fun _ =>
          ks_bind (ks_forIn_range fun _ _ =>
            ks_ite
              (ks_bind (ks_setKappa _ _ _) fun _ => ks_bind (ks_setKappa _ _ _) fun _ =>
                ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_produce _ _) fun _ =>
                  ks_ite (ks_bind (ks_produce _ _) fun _ => ks_pure _) (ks_pure _)) fun _ => ks_pure _)
              (ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_produce _ _) fun _ =>
                ks_ite (ks_bind (ks_produce _ _) fun _ => ks_pure _) (ks_pure _)) fun _ => ks_pure _)) fun _ =>
          ks_bind (ks_forIn_range fun _ _ =>
            ks_bind (ks_forIn_range fun _ _ =>
              ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_place _ _ _) fun _ => ks_pure _) fun _ =>
              ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_produce _ _) fun _ => ks_bind (ks_produce _ _) fun _ => ks_pure _) fun _ => ks_pure _) fun _ => ks_pure _) fun _ =>
          ks_ite (ks_bind (ks_dMix _) fun _ => ks_pure _) (ks_pure _)
      exact ⟨_, by dsimp only; rw [k5.1, k4.1, k3.1, k2.1, k1.1], by dsimp only; rw [k5.2, k4.2, k3.2, k2.2, k1.2]⟩

private theorem keccak256Lanes_keccaks_perms {message : Array Bit} {lanes : ℕ} {s s' : St} {out : Array Val}
    (h : (Builder.keccak256Lanes message lanes).run s = .ok (out, s')) :
    s.keccaks.size < s'.keccaks.size ∧
    (∀ i < s.keccaks.size, s'.keccaks.getD i default = s.keccaks.getD i default) ∧
    s'.sponges.size = s.sponges.size + 1 ∧
    (∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default) ∧
    (let sp := s'.sponges.getD s.sponges.size default
     sp.message = message ∧ sp.digest = out.extract 0 256 ∧ sp.perms.getD 0 0 < s'.keccaks.size) := by
  unfold Builder.keccak256Lanes at h
  rw [bm_run_bind_need] at h; split_ifs at h
  · rw [bm_run_bind_need] at h; split_ifs at h
    · rw [bm_run_bind] at h
      set blocks := message.size / Builder.RATE_BITS + 1
      let bitOf := fun (i : ℕ) => if i < message.size then message.getD i .zero
        else if i == message.size || i == blocks * Builder.RATE_BITS - 1 then Bit.one else Bit.zero
      cases hbl : (forIn (m := BM) [0:blocks] ((#[] : Array Val), (#[] : Array ℕ), (#[] : Array (Array Bit))) _).run s with
      | error _ => rw [hbl] at h; cases h
      | ok pbl =>
        rcases pbl with ⟨⟨state, perms, inputs⟩, sbl⟩
        rw [hbl] at h; dsimp only at h
        rw [bm_run_bind_need] at h; split_ifs at h
        · simp only [bm_run_bind, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          let blockBody : ℕ → Array Val × Array ℕ × Array (Array Bit) → BM (ForInStep (Array Val × Array ℕ × Array (Array Bit))) :=
            fun block st =>
              have state := st.1; have perms := st.2.1; have inputs := st.2.2
              do
                let mut input : Array Bit := Array.replicate 1600 .zero
                for i in [0:Builder.RATE_BITS] do
                  let bit := bitOf (block * Builder.RATE_BITS + i)
                  if block == 0 then input := input.set! i bit
                  else
                    let x ← match bit with
                      | .v v => Builder.xor (state.getD i 0) v
                      | .zero => pure (state.getD i 0)
                      | .one => do let one ← Builder.fresh 1; Builder.xor (state.getD i 0) one
                    input := input.set! i (.v x)
                if block > 0 then
                  for i in [Builder.RATE_BITS:1600] do input := input.set! i (.v (state.getD i 0))
                let inputs := inputs.push input
                let perms := perms.push (← get).keccaks.size
                let read := if block + 1 == blocks then lanes else 25
                let state ← Builder.permute input read
                modify fun s => { s with permutations := s.permutations + 1, planesUnmade := s.planesUnmade + (5 - (read + 4) / 5) }
                pure (ForInStep.yield (state, perms, inputs))
          have hStep : ∀ block st {sa sb : St} {res : ForInStep (Array Val × Array ℕ × Array (Array Bit))},
              (blockBody block st).run sa = .ok (res, sb) →
              ∃ st' kt, res = .yield st' ∧ sb.keccaks = sa.keccaks.push kt ∧ sb.sponges = sa.sponges ∧
                st'.2.1 = st.2.1.push sa.keccaks.size := by
            intro block st sa sb res hr
            dsimp only [blockBody] at hr
            rw [bm_run_bind] at hr
            cases hi1 : (forIn (m := BM) [0:Builder.RATE_BITS] (Array.replicate 1600 Bit.zero) _).run sa with
            | error _ => rw [hi1] at hr; cases hr
            | ok pi1 =>
              rw [hi1] at hr; dsimp only at hr
              have k1 : pi1.2.keccaks = sa.keccaks ∧ pi1.2.sponges = sa.sponges := by
                refine (ks_forIn_range fun i _ => ?_).ks hi1
                split_ifs
                · exact ks_pure _
                · cases bitOf (block * Builder.RATE_BITS + i) with
                  | v _ => exact ks_bind (ks_xor _ _) fun _ => ks_pure _
                  | zero => exact ks_bind (ks_pure _) fun _ => ks_pure _
                  | one => exact ks_bind (ks_fresh 1) fun _ => ks_bind (ks_xor _ _) fun _ => ks_pure _
              have hTail : ∀ (inp : Array Bit) (sm : St), sm.keccaks = sa.keccaks → sm.sponges = sa.sponges →
                  (do
                    let sCur : St ← get
                    let read := if block + 1 == blocks then lanes else 25
                    let state ← Builder.permute inp read
                    modify fun (s : St) => { s with permutations := s.permutations + 1, planesUnmade := s.planesUnmade + (5 - (read + 4) / 5) }
                    pure (ForInStep.yield (state, st.2.1.push sCur.keccaks.size, st.2.2.push inp))).run sm = .ok (res, sb) →
                  ∃ (st' : Array Val × Array ℕ × Array (Array Bit)) (kt : KeccakT), res = .yield st' ∧ sb.keccaks = sa.keccaks.push kt ∧ sb.sponges = sa.sponges ∧
                    st'.2.1 = st.2.1.push sa.keccaks.size := by
                intro inp sm hkk hsp hrt
                rw [bm_run_bind, bm_run_get] at hrt; dsimp only at hrt; rw [bm_run_bind] at hrt
                cases hp : (Builder.permute inp _).run sm with
                | error _ => rw [hp] at hrt; cases hrt
                | ok pp =>
                  rw [hp] at hrt; simp only [bm_run_bind, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hrt
                  rcases hrt with ⟨rfl, rfl⟩
                  obtain ⟨kt, hkp, hsp'⟩ := ks_permute_push hp
                  exact ⟨_, kt, rfl, by dsimp only; rw [hkp, hkk], by dsimp only; rw [hsp', hsp], by rw [hkk]⟩
              by_cases hbp : block > 0
              · simp only [hbp, ↓reduceIte] at hr; rw [bm_run_bind] at hr
                cases hi2 : (forIn (m := BM) [Builder.RATE_BITS:1600] pi1.1 _).run pi1.2 with
                | error _ => rw [hi2] at hr; cases hr
                | ok pi2 =>
                  rw [hi2] at hr; dsimp only at hr
                  have k2 := (ks_forIn_range fun _ _ => ks_pure _).ks hi2
                  exact hTail pi2.1 pi2.2 (k2.1.trans k1.1) (k2.2.trans k1.2) hr
              · simp only [hbp, ↓reduceIte] at hr
                exact hTail pi1.1 pi1.2 k1.1 k1.2 hr
          have hLoop : ∀ (xs : List ℕ) (st0 : Array Val × Array ℕ × Array (Array Bit)) {sa sb : St}
              {stf : Array Val × Array ℕ × Array (Array Bit)},
              (∀ p ∈ st0.2.1.toList, p < sa.keccaks.size) →
              (forIn (m := BM) xs st0 blockBody).run sa = .ok (stf, sb) →
              sb.keccaks.size = sa.keccaks.size + xs.length ∧
              (∀ i < sa.keccaks.size, sb.keccaks.getD i default = sa.keccaks.getD i default) ∧
              sb.sponges = sa.sponges ∧
              stf.2.1.size = st0.2.1.size + xs.length ∧
              (∀ p ∈ stf.2.1.toList, p < sb.keccaks.size) := by
            intro xs; induction xs with
            | nil =>
              intro st0 sa sb stf hp0 hr
              simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
              rcases hr with ⟨rfl, rfl⟩; exact ⟨by simp, fun _ _ => rfl, rfl, by simp, hp0⟩
            | cons b xs ih =>
              intro st0 sa sb stf hp0 hr
              rw [List.forIn_cons, bm_run_bind] at hr
              cases hs1 : (blockBody b st0).run sa with
              | error _ => rw [hs1] at hr; cases hr
              | ok p1 =>
                rw [hs1] at hr; dsimp only at hr
                obtain ⟨st1, kt, hy, hkk1, hsp1, hpm1⟩ := hStep b st0 hs1
                rw [hy] at hr; dsimp only at hr
                have hp1 : ∀ p ∈ st1.2.1.toList, p < p1.2.keccaks.size := by
                  intro p hp
                  rw [hpm1, Array.toList_push, List.mem_append, List.mem_singleton] at hp
                  rw [hkk1, Array.size_push]
                  rcases hp with hp | rfl
                  · exact Nat.lt_succ_of_lt (hp0 p hp)
                  · exact Nat.lt_succ_self _
                obtain ⟨a1, a2, a3, a4, a5⟩ := ih st1 hp1 hr
                refine ⟨by rw [a1, hkk1, Array.size_push]; simp; omega,
                  fun i hi => by
                    rw [a2 i (by rw [hkk1, Array.size_push]; exact Nat.lt_succ_of_lt hi), hkk1]
                    exact array_getD_push_lt _ _ _ _ hi,
                  a3.trans hsp1, by rw [a4, hpm1, Array.size_push]; simp; omega, a5⟩
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hbl
          have hrg_len : (List.range' ([0:blocks] : Std.Legacy.Range).start ([0:blocks] : Std.Legacy.Range).size ([0:blocks] : Std.Legacy.Range).step).length = blocks := by
            simp [Std.Legacy.Range.size]
          obtain ⟨hkSz, hkEq, hspEq, hpSz, hpLt⟩ := hLoop _ _ (fun _ hp => by cases hp) hbl
          have hbl_pos : 0 < blocks := Nat.succ_pos _
          have hp0_lt : perms.getD 0 0 < sbl.keccaks.size := by
            have h0lt : 0 < perms.size := by rw [hpSz, hrg_len]; simp; exact hbl_pos
            simpa [Array.getD, h0lt] using hpLt _ (Array.getElem_mem_toList h0lt)
          refine ⟨by dsimp only; rw [hkSz, hrg_len]; omega, hkEq,
            by dsimp only; rw [Array.size_push, hspEq],
            fun i hi => by dsimp only; rw [← hspEq] at hi ⊢; exact array_getD_push_lt _ _ _ _ hi, ?_⟩
          dsimp only; rw [← hspEq, array_getD_push_eq]; exact ⟨rfl, rfl, hp0_lt⟩

private theorem keccak256_extract_256 {message : Array Bit} {s s' : St} {out : Array Val}
    (h : (Builder.keccak256 message).run s = .ok (out, s')) : out.extract 0 256 = out := by
  unfold Builder.keccak256 Builder.keccak256Lanes at h
  rw [bm_run_bind_need] at h; split_ifs at h
  · rw [bm_run_bind_need] at h; split_ifs at h
    · rw [bm_run_bind] at h
      cases hbl : (forIn (m := BM) [0:message.size / Builder.RATE_BITS + 1] ((#[] : Array Val), (#[] : Array ℕ), (#[] : Array (Array Bit))) _).run s with
      | error _ => rw [hbl] at h; cases h
      | ok pbl =>
        rw [hbl] at h; dsimp only at h; rw [bm_run_bind_need] at h; split_ifs at h
        · simp only [bm_run_bind, bm_run_modify, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          ext i hi1 hi2
          · simp
          · simp only [Array.getElem_extract, Nat.zero_add]

/-- `finish` preserves `keccaks` and `sponges`, grows `producer`, and sets `V.producerF.size = s'.producer.size`. -/
private theorem finish_meta {s s' : St} {C : Circuit} {V : View}
    (h : finish.run s = .ok ((C, V), s')) :
    s.producer.size ≤ s'.producer.size ∧ V.producerF.size = s'.producer.size ∧
    s'.keccaks = s.keccaks ∧ s'.sponges = s.sponges := by
  have hNoMod_forIn_range : ∀ {β : Type} (r : Std.Legacy.Range) (init : β) (f : ℕ → β → BM (ForInStep β)),
      (∀ i b sa sb r', (f i b).run sa = .ok (r', sb) → sb = sa) →
      ∀ sa sb res, (forIn (m := BM) r init f).run sa = .ok (res, sb) → sb = sa := by
    intro β r init f hf sa sb res hr
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hr
    have hL : ∀ (xs : List ℕ) (b : β) (sx sy : St) (res' : β),
        (forIn (m := BM) xs b f).run sx = .ok (res', sy) → sy = sx := by
      intro xs; induction xs with
      | nil => intro b sx sy res' h0; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h0; exact h0.2.symm
      | cons x xs ih =>
        intro b sx sy res' h0; rw [List.forIn_cons, bm_run_bind] at h0
        cases h1 : (f x b).run sx with
        | error _ => rw [h1] at h0; cases h0
        | ok p =>
          rw [h1] at h0; dsimp only at h0
          have heq := hf x b sx p.2 p.1 h1; rw [heq] at h0
          cases hp : p.1 with
          | done _ => rw [hp, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h0; exact h0.2.symm
          | yield b' => rw [hp] at h0; exact ih b' sx sy res' h0
    exact hL _ init sa sb res hr
  have hNoMod_forIn_array : ∀ {α β : Type} (xs : Array α) (init : β) (f : α → β → BM (ForInStep β)),
      (∀ x b sa sb r', (f x b).run sa = .ok (r', sb) → sb = sa) →
      ∀ sa sb res, (forIn (m := BM) xs init f).run sa = .ok (res, sb) → sb = sa := by
    intro α β xs init f hf sa sb res hr
    rw [← Array.forIn_toList] at hr
    have hL : ∀ (ys : List α) (b : β) (sx sy : St) (res' : β),
        (forIn (m := BM) ys b f).run sx = .ok (res', sy) → sy = sx := by
      intro ys; induction ys with
      | nil => intro b sx sy res' h0; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h0; exact h0.2.symm
      | cons y ys ih =>
        intro b sx sy res' h0; rw [List.forIn_cons, bm_run_bind] at h0
        cases h1 : (f y b).run sx with
        | error _ => rw [h1] at h0; cases h0
        | ok p =>
          rw [h1] at h0; dsimp only at h0
          have heq := hf y b sx p.2 p.1 h1; rw [heq] at h0
          cases hp : p.1 with
          | done _ => rw [hp, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h0; exact h0.2.symm
          | yield b' => rw [hp] at h0; exact ih b' sx sy res' h0
    exact hL xs.toList init sa sb res hr
  have hNoMod_forIn_list : ∀ {α β : Type} (xs : List α) (init : β) (f : α → β → BM (ForInStep β)),
      (∀ x b sa sb r', (f x b).run sa = .ok (r', sb) → sb = sa) →
      ∀ sa sb res, (forIn (m := BM) xs init f).run sa = .ok (res, sb) → sb = sa := by
    intro α β xs init f hf sa sb res hr
    have hL : ∀ (ys : List α) (b : β) (sx sy : St) (res' : β),
        (forIn (m := BM) ys b f).run sx = .ok (res', sy) → sy = sx := by
      intro ys; induction ys with
      | nil => intro b sx sy res' h0; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h0; exact h0.2.symm
      | cons y ys ih =>
        intro b sx sy res' h0; rw [List.forIn_cons, bm_run_bind] at h0
        cases h1 : (f y b).run sx with
        | error _ => rw [h1] at h0; cases h0
        | ok p =>
          rw [h1] at h0; dsimp only at h0
          have heq := hf y b sx p.2 p.1 h1; rw [heq] at h0
          cases hp : p.1 with
          | done _ => rw [hp, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h0; exact h0.2.symm
          | yield b' => rw [hp] at h0; exact ih b' sx sy res' h0
    exact hL xs init sa sb res hr
  unfold finish finish.width' at h
  rw [bm_run_bind, bm_run_bind, bm_run_get] at h; dsimp only at h
  rw [bm_run_pure] at h; dsimp only at h
  rw [bm_run_bind, bm_run_get] at h; dsimp only at h
  rw [bm_run_bind] at h
  cases hp : (forIn (m := BM) [0:s.rowRegion.size * 2 ^ s.logWidth] () _).run s with
  | error _ => rw [hp] at h; cases h
  | ok pp =>
    rw [hp] at h; dsimp only at h
    have hpp : pp.2 = s := hNoMod_forIn_range _ () _ (fun p _ sa sb r' hr => by
      split_ifs at hr
      · rw [bm_run_bind_need] at hr; split_ifs at hr; rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm
      · rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm) s pp.2 pp.1 hp
    rw [hpp] at h; rw [bm_run_bind] at h
    cases hj : (forIn (m := BM) [0:s.rowRegion.size * 2 ^ s.logWidth] () _).run s with
    | error _ => rw [hj] at h; cases h
    | ok pj =>
      rw [hj] at h; dsimp only at h
      have hj_ks : pj.2.keccaks = s.keccaks ∧ pj.2.sponges = s.sponges :=
        (ks_forIn_range fun p _ => ks_bind ks_get fun st => by
          split_ifs
          · exact ks_bind (ks_newValue p) fun _ => ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ => ks_pure _
          · exact ks_pure _).ks hj
      have hj_pr : s.producer.size ≤ pj.2.producer.size := by
        have hAux : ∀ (xs : List ℕ) (sa sb : St) (u : Unit),
            (forIn (m := BM) xs () fun p _ => do
              let s' : St ← get
              if Builder.isExpr ((s'.regions.getD (s'.rowRegion.getD (p / 2 ^ s.logWidth) 0) default).roles.getD (p % 2 ^ s.logWidth) .forward) &&
                  s'.produced.getD p 0 == NONE && s'.cell.getD p 0 != NONE then
                let v ← Builder.newValue p
                modify fun s => { s with produced := s.produced.set! p v }
              pure (ForInStep.yield ())).run sa = .ok (u, sb) → sa.producer.size ≤ sb.producer.size := by
          intro xs; induction xs with
          | nil => intro sa sb u hr; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨_, rfl⟩; exact Nat.le_refl _
          | cons x xs ih =>
            intro sa sb u hr; rw [List.forIn_cons, bm_run_bind, bm_run_bind, bm_run_get] at hr; dsimp only at hr
            split_ifs at hr
            · simp only [Builder.newValue, bm_run_bind, bm_run_get, bm_run_modify, bm_run_pure] at hr
              exact Nat.le_trans (Nat.le_succ _) (by simpa [Array.size_push] using ih _ sb u hr)
            · rw [bm_run_pure] at hr; exact ih sa sb u hr
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hj; exact hAux _ s pj.2 pj.1 hj
      rw [bm_run_bind, bm_run_get] at h; dsimp only at h
      rw [bm_run_bind] at h; cases h1 : (forIn (m := BM) [0:s.rowRegion.size * 2 ^ s.logWidth] _ _).run pj.2 with | error _ => rw [h1] at h; cases h | ok p1 =>
      have e1 : p1.2 = pj.2 := hNoMod_forIn_range _ _ _ (fun _ _ sa sb _ hr => by
        split_ifs at hr
        · split at hr
          · rw [bm_run_bind_need] at hr; split_ifs at hr; rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm
          · rw [bm_run_bind_need] at hr; split_ifs at hr
            rw [bm_run_bind_need] at hr; split_ifs at hr
            rw [bm_run_bind_need] at hr; split_ifs at hr
            rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm
          · rw [bm_run_bind, bm_run_throw] at hr; cases hr
        · rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm) pj.2 p1.2 p1.1 h1
      rw [h1] at h; dsimp only at h; rw [e1, bm_run_bind] at h
      cases h2 : (forIn (m := BM) [0:s.rowRegion.size * 2 ^ s.logWidth] () _).run pj.2 with | error _ => rw [h2] at h; cases h | ok p2 =>
      have e2 : p2.2 = pj.2 := hNoMod_forIn_range _ () _ (fun _ _ sa sb _ hr => by
        split_ifs at hr
        · rw [bm_run_bind] at hr
          cases hi : (forIn (m := BM) (_ : List ℕ) () _).run sa with | error _ => rw [hi] at hr; cases hr | ok pi =>
          have ei := hNoMod_forIn_list _ () _ (fun _ _ sx sy _ hri => by
            rw [bm_run_bind_need] at hri; split_ifs at hri; rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hri; exact hri.2.symm) sa pi.2 pi.1 hi
          rw [hi] at hr; dsimp only at hr; rw [ei, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm
        · rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm) pj.2 p2.2 p2.1 h2
      rw [h2] at h; dsimp only at h; rw [e2, bm_run_bind] at h
      cases h3 : (forIn (m := BM) pj.2.rowRegion _ _).run pj.2 with | error _ => rw [h3] at h; cases h | ok p3 =>
      have e3 : p3.2 = pj.2 := hNoMod_forIn_array _ _ _ (fun _ _ sa sb _ hr => by rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm) pj.2 p3.2 p3.1 h3
      rw [h3] at h; dsimp only at h; rw [e3, bm_run_bind] at h
      cases h4 : (finish.liftExcept (padCounts p3.1 pj.2.regions)).run pj.2 with | error _ => rw [h4] at h; cases h | ok p4 =>
      have e4 : p4.2 = pj.2 := by
        unfold finish.liftExcept at h4; split at h4
        · rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h4; exact h4.2.symm
        · rw [bm_run_throw] at h4; cases h4
      rw [h4] at h; dsimp only at h; rw [e4, bm_run_bind] at h
      cases h5 : (forIn (m := BM) [0:p4.1.size] _ _).run pj.2 with | error _ => rw [h5] at h; cases h | ok p5 =>
      have e5 : p5.2 = pj.2 := hNoMod_forIn_range _ _ _ (fun _ _ sa sb _ hr => by
        rw [bm_run_bind] at hr; cases hi : (forIn (m := BM) [0:64] _ _).run sa with | error _ => rw [hi] at hr; cases hr | ok pi =>
        have ei := hNoMod_forIn_range _ _ _ (fun _ _ sx sy _ hri => by split_ifs at hri <;> (rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hri; exact hri.2.symm)) sa pi.2 pi.1 hi
        rw [hi] at hr; dsimp only at hr; rw [ei, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm) pj.2 p5.2 p5.1 h5
      rw [h5] at h; dsimp only at h; rw [e5, bm_run_bind] at h
      cases h6 : (forIn (m := BM) (_ : Array (ℕ × ℕ)) _ _).run pj.2 with | error _ => rw [h6] at h; cases h | ok p6 =>
      have e6 : p6.2 = pj.2 := hNoMod_forIn_array _ _ _ (fun _ _ sa sb _ hr => by rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm) pj.2 p6.2 p6.1 h6
      rw [h6] at h; dsimp only at h; rw [e6, bm_run_bind] at h
      cases h7 : (forIn (m := BM) [0:s.rowRegion.size] _ _).run pj.2 with | error _ => rw [h7] at h; cases h | ok p7 =>
      have e7 : p7.2 = pj.2 := hNoMod_forIn_range _ _ _ (fun _ _ sa sb _ hr => by rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm) pj.2 p7.2 p7.1 h7
      rw [h7] at h; dsimp only at h; rw [e7, bm_run_bind] at h
      cases h8 : (forIn (m := BM) [0:_] _ _).run pj.2 with | error _ => rw [h8] at h; cases h | ok p8 =>
      have e8 : p8.2 = pj.2 := hNoMod_forIn_range _ _ _ (fun _ _ sa sb _ hr => by rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm) pj.2 p8.2 p8.1 h8
      rw [h8] at h; dsimp only at h; rw [e8, bm_run_bind] at h
      cases h9 : (forIn (m := BM) [0:s.rowRegion.size * 2 ^ s.logWidth] _ _).run pj.2 with | error _ => rw [h9] at h; cases h | ok p9 =>
      have e9 : p9.2 = pj.2 := hNoMod_forIn_range _ _ _ (fun _ _ sa sb _ hr => by split_ifs at hr <;> (rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm)) pj.2 p9.2 p9.1 h9
      rw [h9] at h; dsimp only at h; rw [e9, bm_run_bind] at h
      cases h10 : (forIn (m := BM) [0:pj.2.producer.size] _ _).run pj.2 with | error _ => rw [h10] at h; cases h | ok p10 =>
      have e10 : p10.2 = pj.2 := hNoMod_forIn_range _ _ _ (fun _ _ sa sb _ hr => by
        split_ifs at hr
        · rw [bm_run_bind_need] at hr; split_ifs at hr; rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm
        · rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm) pj.2 p10.2 p10.1 h10
      rw [h10] at h; dsimp only at h; rw [e10, bm_run_bind_need] at h; split_ifs at h
      · rw [bm_run_bind] at h
        cases h11 : (forIn (m := BM) [0:pj.2.producer.size] _ _).run pj.2 with | error _ => rw [h11] at h; cases h | ok p11 =>
        have e11 : p11.2 = pj.2 := hNoMod_forIn_range _ _ _ (fun _ _ sa sb _ hr => by
          split_ifs at hr
          · rw [bm_run_bind] at hr; cases hi : (forIn (m := BM) [0:_] _ _).run sa with | error _ => rw [hi] at hr; cases hr | ok pi =>
            have ei := hNoMod_forIn_range _ _ _ (fun _ _ sx sy _ hri => by rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hri; exact hri.2.symm) sa pi.2 pi.1 hi
            rw [hi] at hr; dsimp only at hr; rw [ei, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm
          · rw [bm_run_bind] at hr; cases hi : (forIn (m := BM) (_ : Array ℕ) _ _).run sa with | error _ => rw [hi] at hr; cases hr | ok pi =>
            have ei := hNoMod_forIn_array _ _ _ (fun _ _ sx sy _ hri => by rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hri; exact hri.2.symm) sa pi.2 pi.1 hi
            rw [hi] at hr; dsimp only at hr; rw [ei, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm) pj.2 p11.2 p11.1 h11
        rw [h11] at h; dsimp only at h; rw [e11, bm_run_bind] at h
        cases h12 : (forIn (m := BM) [0:s.rowRegion.size * 2 ^ s.logWidth] _ _).run pj.2 with | error _ => rw [h12] at h; cases h | ok p12 =>
        have e12 : p12.2 = pj.2 := hNoMod_forIn_range _ _ _ (fun _ _ sa sb _ hr => by split_ifs at hr <;> (rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm)) pj.2 p12.2 p12.1 h12
        rw [h12] at h; dsimp only at h; rw [e12, bm_run_bind] at h
        cases h13 : (forIn (m := BM) [0:s.rowRegion.size * 2 ^ s.logWidth] _ _).run pj.2 with | error _ => rw [h13] at h; cases h | ok p13 =>
        have e13 : p13.2 = pj.2 := hNoMod_forIn_range _ _ _ (fun _ _ sa sb _ hr => by rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm) pj.2 p13.2 p13.1 h13
        rw [h13] at h; dsimp only at h; rw [e13, bm_run_bind] at h
        cases h14 : (forIn (m := BM) [0:pj.2.producer.size] _ _).run pj.2 with | error _ => rw [h14] at h; cases h | ok p14 =>
        have e14 : p14.2 = pj.2 := hNoMod_forIn_range _ _ _ (fun _ _ sa sb _ hr => by
          rw [bm_run_bind] at hr; cases hi : (forIn (m := BM) (_ : Std.Legacy.Range) _ _).run sa with | error _ => rw [hi] at hr; cases hr | ok pi =>
          have ei := hNoMod_forIn_range _ _ _ (fun _ _ sx sy _ hri => by rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hri; exact hri.2.symm) sa pi.2 pi.1 hi
          rw [hi] at hr; dsimp only at hr; rw [ei, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.2.symm) pj.2 p14.2 p14.1 h14
        rw [h14] at h; dsimp only at h; rw [e14] at h; simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨hj_pr, by simp, hj_ks.1, hj_ks.2⟩

/-- Post-seed state invariant maintained across all phases after the seed sponge. -/
private structure PostInv (lo hi : ℕ) (s : St) : Prop where
  logW : s.logWidth = 4
  hiLe : hi ≤ s.producer.size
  pz : PackZeroOut lo hi s
  rk : RegionsKnown s
  spPos : 0 < s.sponges.size
  sp0PermLt : (s.sponges.getD 0 default).perms.getD 0 0 < s.keccaks.size
  nonSeed : ∀ k, 0 < k → k < s.sponges.size →
    let sp := s.sponges.getD k default
    sp.perms.getD 0 0 < s.keccaks.size ∧
    ∀ i < 1600, (if i < 1088 then Ctx.padBitOf sp.message i else .zero) = .one →
      hi ≤ ((s.keccaks.getD (sp.perms.getD 0 0) default).a.getD 0 #[]).getD i NONE

/-- Post-seed state transition relation. -/
private structure PostStep (lo hi : ℕ) (s s' : St) : Prop where
  sp : SafePost lo hi s s'
  pm : ProducedMono s s'
  prodEq : ∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE
  spLe : s.sponges.size ≤ s'.sponges.size
  spEq : ∀ i < s.sponges.size, s'.sponges.getD i default = s.sponges.getD i default
  kkLe : s.keccaks.size ≤ s'.keccaks.size
  kkEq : ∀ i < s.keccaks.size, s'.keccaks.getD i default = s.keccaks.getD i default

private theorem postStep_refl (lo hi : ℕ) (s : St) : PostStep lo hi s s where
  sp := safePost_refl lo hi s
  pm := producedMono_refl s
  prodEq := fun _ _ => rfl
  spLe := Nat.le_refl _
  spEq := fun _ _ => rfl
  kkLe := Nat.le_refl _
  kkEq := fun _ _ => rfl

private theorem postStep_trans {lo hi : ℕ} {s1 s2 s3 : St}
    (h1 : PostStep lo hi s1 s2) (h2 : PostStep lo hi s2 s3) : PostStep lo hi s1 s3 where
  sp := safePost_trans h1.sp h2.sp
  pm := producedMono_trans h1.pm h2.pm
  prodEq := fun v hv => (h2.prodEq v (Nat.lt_of_lt_of_le hv h1.sp.prodLe)).trans (h1.prodEq v hv)
  spLe := Nat.le_trans h1.spLe h2.spLe
  spEq := fun i hi' => (h2.spEq i (Nat.lt_of_lt_of_le hi' h1.spLe)).trans (h1.spEq i hi')
  kkLe := Nat.le_trans h1.kkLe h2.kkLe
  kkEq := fun i hi' => (h2.kkEq i (Nat.lt_of_lt_of_le hi' h1.kkLe)).trans (h1.kkEq i hi')

private theorem postStep_of_ks {lo hi : ℕ} {s s' : St}
    (hsp : SafePost lo hi s s') (hpm : ProducedMono s s')
    (hpr : ∀ v < s.producer.size, s'.producer.getD v NONE = s.producer.getD v NONE)
    (hks : s'.keccaks = s.keccaks ∧ s'.sponges = s.sponges) : PostStep lo hi s s' where
  sp := hsp
  pm := hpm
  prodEq := hpr
  spLe := by rw [hks.2]
  spEq := fun _ _ => by rw [hks.2]
  kkLe := by rw [hks.1]
  kkEq := fun _ _ => by rw [hks.1]

private theorem postInv_of_ks {lo hi : ℕ} {s s' : St}
    (hPI : PostInv lo hi s) (hsp : SafePost lo hi s s')
    (hks : s'.keccaks = s.keccaks ∧ s'.sponges = s.sponges) : PostInv lo hi s' where
  logW := hsp.logEq.trans hPI.logW
  hiLe := Nat.le_trans hPI.hiLe hsp.prodLe
  pz := hsp.pzOut hPI.pz
  rk := regionsKnown_of_safePost hPI.rk hsp
  spPos := by rw [hks.2]; exact hPI.spPos
  sp0PermLt := by rw [hks.1, hks.2]; exact hPI.sp0PermLt
  nonSeed := by rw [hks.1, hks.2]; exact hPI.nonSeed

private theorem postInv_keccak256Lanes {lo hi lanes : ℕ} {msg : Array Bit} {s s' : St} {out : Array Val}
    (hPI : PostInv lo hi s)
    (hmsg : ∀ i < msg.size, ∀ v, msg.getD i .zero = .v v → Outside lo hi v)
    (h : (Builder.keccak256Lanes msg lanes).run s = .ok (out, s'))
    (hlt : s'.producer.size < NONE) :
    PostInv lo hi s' ∧ PostStep lo hi s s' ∧ ∀ i < out.size, hi ≤ out.getD i NONE := by
  obtain ⟨hsp, hout⟩ := safePost_keccak256Lanes hPI.logW hPI.hiLe hmsg h
  have hpm := (kpres_keccak256Lanes msg lanes).pmono h
  obtain ⟨hkkLt, hkkEq, hspSz, hspEq, hNewMsg, _, hNewPermLt⟩ := keccak256Lanes_keccaks_perms h
  obtain ⟨_, _, _, _, _, hNewB0, _⟩ := keccak256Lanes_post_spec hPI.logW hPI.hiLe h hlt
  have hStep : PostStep lo hi s s' :=
    ⟨hsp, hpm, (preserves_keccak256Lanes msg lanes).prodStable h, by omega, hspEq, Nat.le_of_lt hkkLt, hkkEq⟩
  refine ⟨?_, hStep, hout⟩
  refine ⟨hsp.logEq.trans hPI.logW, Nat.le_trans hPI.hiLe hsp.prodLe, hsp.pzOut hPI.pz,
    regionsKnown_of_safePost hPI.rk hsp, by omega, ?_, ?_⟩
  · rw [hspEq 0 hPI.spPos]; exact Nat.lt_trans hPI.sp0PermLt hkkLt
  · intro k hkpos hklt
    by_cases hks : k < s.sponges.size
    · rw [hspEq k hks]
      obtain ⟨hplt, hb0⟩ := hPI.nonSeed k hkpos hks
      refine ⟨Nat.lt_trans hplt hkkLt, fun i hi' h1 => ?_⟩
      rw [hkkEq _ hplt]; exact hb0 i hi' h1
    · have hkeq : k = s.sponges.size := by omega
      subst hkeq
      refine ⟨hNewPermLt, fun i hi' h1 => ?_⟩
      rw [hNewMsg] at h1
      exact hNewB0 i hi' h1

/-! ## Modular `compileM` phase definitions (defined once, reused cleanly) -/

private def phaseInit : BM Unit := do
  Builder.initD16; Builder.initXors; Builder.initBools; Builder.initPacker
  Builder.initArith; Builder.initPorts; Builder.initCopies

private def phaseStreamBits (streamLen : ℕ) (hashed firstBlock : Array Bool) :
    BM (Array (Option Val) × Array (Option Val)) := do
  let mut bitSelf : Array (Option Val) := Array.replicate (8 * streamLen) none
  let mut bitCopy : Array (Option Val) := Array.replicate (8 * streamLen) none
  for i in [0:streamLen] do
    if hashed.getD i false then
      for j in [0:8] do
        let (v, c) ← Builder.bitAndCopy
        bitSelf := bitSelf.set! (8 * i + j) (some v)
        if firstBlock.getD i false then bitCopy := bitCopy.set! (8 * i + j) (some c)
  return (bitSelf, bitCopy)

private def phasePubBits : BM (Array Val × Array Val) := do
  let mut publicSelf : Array Val := #[]
  let mut publicCopy : Array Val := #[]
  for _ in [0:256] do
    let (v, c) ← Builder.bitAndCopy
    publicSelf := publicSelf.push v
    publicCopy := publicCopy.push c
  return (publicSelf, publicCopy)

private def digestBody (g : Array Node) (live : Array Bool) (lanesOf : Array ℕ)
    (bitSelf bitCopy : Array (Option Val)) (publicCopy : Array Val) (iv : List UInt8)
    (id : ℕ) (st : Array (Option (Array Val)) × Array (Option (Array Val))) :
    BM (ForInStep (Array (Option (Array Val)) × Array (Option (Array Val)))) := do
  if live.getD id false then
    match g.getD id default with
    | .seed =>
      let message := Builder.constantBits NAME ++ Builder.constantBits iv ++ publicCopy.map Bit.v
      pure (ForInStep.yield (st.1.set! id (some (← Builder.keccak256 message)), st.2))
    | .hash s f t =>
      let state := (st.1.getD s none).getD #[]
      let mut message : Array Bit := state.map Bit.v
      for i in [f:t] do
        for j in [0:8] do
          let k := 8 * i + j
          match bitCopy.getD k none with
          | some c => message := message.push (.v c)
          | none =>
            need ((bitSelf.getD k none).isSome) "a hashed bit"
            message := message.push (.v ((bitSelf.getD k none).getD NONE))
      let lanes := lanesOf.getD id 4
      let out ← Builder.keccak256Lanes message lanes
      let d := st.1.set! id (some (out.extract 0 256))
      let rt := if lanes > 4 then st.2.set! id (some out) else st.2
      pure (ForInStep.yield (d, rt))
    | _ => pure (ForInStep.yield st)
  else pure (ForInStep.yield st)

private def phaseDigests (g : Array Node) (live : Array Bool) (lanesOf : Array ℕ)
    (bitSelf bitCopy : Array (Option Val)) (publicCopy : Array Val) (iv : List UInt8) :
    BM (Array (Option (Array Val)) × Array (Option (Array Val))) :=
  forIn (m := BM) [0:g.size] (Array.replicate g.size none, Array.replicate g.size none)
    (digestBody g live lanesOf bitSelf bitCopy publicCopy iv)

private def phaseStatement (publicSelf : Array Val) : BM (Array Val) := do
  let mut statementLimb : Array Val := #[]
  for k in [0:4] do
    statementLimb := statementLimb.push (← Builder.pack (beBits (fun i => publicSelf.getD i 0) (8 * k) 8))
  return statementLimb

private def limbBody (g : Array Node) (live hashed : Array Bool)
    (bitSelf : Array (Option Val)) (digests rates : Array (Option (Array Val)))
    (statementLimb : Array Val) (id : ℕ)
    (st : Array ℕ × Array (Option (Array Val)) × Array Bool × Array (ℕ × Array Val)) :
    BM (ForInStep (Array ℕ × Array (Option (Array Val)) × Array Bool × Array (ℕ × Array Val))) := do
  let mut uses := st.1
  let mut limbs := st.2.1
  let mut endable := st.2.2.1
  let mut freeReads := st.2.2.2
  if live.getD id false then
    let node := g.getD id default
    let streamBit := fun (i : ℕ) => (bitSelf.getD i none).getD NONE
    let res : Option (Array Val × Bool) ← match node with
      | .const c0 c1 c2 => do
        let a ← Builder.fresh (F64.ofU64 c0)
        let b ← Builder.fresh (F64.ofU64 c1)
        let c ← Builder.fresh (F64.ofU64 c2)
        pure (some (#[a, b, c], true))
      | .statement k => do
        let z1 ← Builder.fresh 0
        let z2 ← Builder.fresh 0
        pure (some (#[statementLimb.getD k 0, z1, z2], true))
      | .input offset len => do
        let allHashed := (List.range len).all fun i => hashed.getD (offset + i) false
        need (allHashed || (List.range len).all fun i => !hashed.getD (offset + i) false) "a read partly hashed"
        if !allHashed then
          need (len == 24) "a read never hashed is a 24-byte scalar (Lean compiler's check)"
          let l0 ← Builder.free
          let l1 ← Builder.free
          let l2 ← Builder.free
          freeReads := freeReads.push (offset, #[l0, l1, l2])
          pure (some (#[l0, l1, l2], false))
        else
          let pk := fun (first n : ℕ) => Builder.pack (beBits streamBit first n)
          if len == 24 then do
            let a ← pk (offset + 16) 8; let b ← pk (offset + 8) 8; let c ← pk offset 8
            pure (some (#[a, b, c], true))
          else if len == 16 then do
            let c0 ← pk (offset + 8) 8; let c1 ← pk offset 8; let z ← Builder.fresh 0
            pure (some (#[c0, c1, z], true))
          else do
            let c0 ← pk offset len; let z1 ← Builder.fresh 0; let z2 ← Builder.fresh 0
            pure (some (#[c0, z1, z2], true))
      | .low h => do
        let d := (digests.getD h none).getD #[]; let db := fun i => d.getD i 0
        let l0 ← Builder.pack (beBits db 24 8); let l1 ← Builder.pack (beBits db 16 8); let l2 ← Builder.pack (beBits db 8 8)
        pure (some (#[l0, l1, l2], true))
      | .narrow h => do
        let d := (digests.getD h none).getD #[]; let db := fun i => d.getD i 0
        let l0 ← Builder.pack (beBits db 24 8); let l1 ← Builder.pack (beBits db 16 8); let l2 ← Builder.pack (beBits db 12 4)
        pure (some (#[l0, l1, l2], true))
      | .wide h k => do
        let rt ← match rates.getD h none with
          | some rt => pure rt
          | none => throw "a wide challenge of a hash without its rate"
        let rb := fun i => rt.getD i 0
        let l0 ← Builder.pack (beBits rb (24 * k + 24) 8); let l1 ← Builder.pack (beBits rb (24 * k + 16) 8); let l2 ← Builder.pack (beBits rb (24 * k + 8) 8)
        pure (some (#[l0, l1, l2], true))
      | .bits v shift width => do
        let (offset, len) ← match g.getD v default with
          | .input offset len => pure (offset, len)
          | _ => throw "a bit field of a read integer"
        need (len ≤ 8) "a bit field of an integer of at most 8 bytes (Lean compiler's check)"
        let field := (beBits streamBit offset len).filterMap fun (e, x) =>
          if shift ≤ e && e < shift + width then some (e - shift, x) else none
        let z1 ← Builder.fresh 0; let z2 ← Builder.fresh 0
        match field with
        | [] => do let z ← Builder.fresh 0; pure (some (#[z, z1, z2], true))
        | [(0, x)] => pure (some (#[x, z1, z2], false))
        | _ => do let p ← Builder.pack field; pure (some (#[p, z1, z2], true))
      | .add x y | .mul x y => do
        let op := match node with | .add .. => Op.add | _ => if x == y then Op.square else Op.mul
        let lx := (limbs.getD x none).getD #[]; let ly := (limbs.getD y none).getD #[]
        let (ex, ey) := (endable.getD x false, endable.getD y false)
        let endX := ex && (!ey || uses.getD x 0 ≤ uses.getD y 0)
        let (a, c, en, ended) :=
          if op == .square then (lx, lx, ex, x)
          else if endX then (lx, ly, true, x)
          else if ey then (ly, lx, true, y)
          else (lx, ly, false, x)
        if en then endable := endable.set! ended false
        uses := uses.modify x (· - 1)
        if x != y then uses := uses.modify y (· - 1)
        pure (some (← Builder.arith op a c en, true))
      | .seed | .hash .. => pure none
      | .ringWeight .. => throw "expanded"
    match res with
    | some (l, canEnd) =>
      limbs := limbs.set! id (some l)
      endable := endable.set! id canEnd
    | none => pure ()
  pure (ForInStep.yield (uses, limbs, endable, freeReads))

private def phaseLimbs (g : Array Node) (live hashed : Array Bool)
    (bitSelf : Array (Option Val)) (digests rates : Array (Option (Array Val)))
    (statementLimb : Array Val) (uses0 : Array ℕ) :
    BM (Array ℕ × Array (Option (Array Val)) × Array Bool × Array (ℕ × Array Val)) :=
  forIn (m := BM) [0:g.size] (uses0, Array.replicate g.size none, Array.replicate g.size false, #[])
    (limbBody g live hashed bitSelf digests rates statementLimb)

private def claimWordBody (g : Array Node) (hashed : Array Bool) (bitSelf : Array (Option Val))
    (limbs : Array (Option (Array Val))) (words : List Word) (k : ℕ)
    (st : Array Bit × Array (ℕ × Array Val × Array Val × Array Val)) :
    BM (ForInStep (Array Bit × Array (ℕ × Array Val × Array Val × Array Val))) := do
  let (message, frees) := st
  let streamBit := fun (i : ℕ) => (bitSelf.getD i none).getD NONE
  match k, words.getD k default with
  | 0, .stream at_ =>
    need ((List.range 32).all fun i => hashed.getD (at_ + i) false) "a root is hashed"
    let mut msg := message
    for i in [8 * at_:8 * (at_ + 32)] do
      let v := streamBit i
      msg := msg.push (.v (← if msg.size < 1088 then Builder.copy v else pure v))
    pure (ForInStep.yield (msg, frees))
  | 0, .const w => pure (ForInStep.yield (message ++ Builder.constantBits (wordBytes32 w), frees))
  | _, .const w =>
    need ((wordBytes32 w).take 8 == List.replicate 8 0) "an element word"
    pure (ForInStep.yield (message ++ Builder.constantBits ((wordBytes32 w).drop 8), frees))
  | _, .node id =>
    let hashedRead := match g.getD id default with
      | .input offset len => len == 24 && (List.range 24).all fun i => hashed.getD (offset + i) false
      | _ => false
    match g.getD id default with
    | .const c0 c1 c2 =>
      pure (ForInStep.yield (message ++ Builder.constantBits ((wordBytes32 (elementWord (F192.new c0 c1 c2))).drop 8), frees))
    | .input offset _ =>
      if hashedRead then
        let mut msg := message
        for i in [8 * offset:8 * (offset + 24)] do
          let v := streamBit i
          msg := msg.push (.v (← if msg.size < 1088 then Builder.copy v else pure v))
        pure (ForInStep.yield (msg, frees))
      else
        let l ← match limbs.getD id none with | some l => pure l | none => throw "a claim's element has limbs"
        let (msg, fr) ← Builder.freeElement l id message
        pure (ForInStep.yield (msg, frees.push fr))
    | _ =>
      let l ← match limbs.getD id none with | some l => pure l | none => throw "a claim's element has limbs"
      let (msg, fr) ← Builder.freeElement l id message
      pure (ForInStep.yield (msg, frees.push fr))
  | _, _ => throw "a claim's word"

private def claimBody (g : Array Node) (hashed : Array Bool) (callWords : List (List Word))
    (hashedClaims : List ℕ) (bitSelf : Array (Option Val)) (limbs : Array (Option (Array Val)))
    (j : ℕ) (claims : Array ClaimT) : BM (ForInStep (Array ClaimT)) := do
  let ci := hashedClaims.getD j 0
  let words := callWords.getD ci []
  need (3 ≤ words.length && words.length - 3 < 256) "a claim's words (Lean compiler's check)"
  let n := words.length - 3
  let (message, frees) ← forIn (m := BM) [0:words.length] (Builder.constantBits [1, n.toUInt8], #[])
    (claimWordBody g hashed bitSelf limbs words)
  need (message.size == 8 * (82 + 24 * n)) "the claim's encoding"
  let digest ← Builder.keccak256 message
  let db := fun i => digest.getD i 0
  let mut limbs4 : Array Val := #[]
  for l in [0:4] do limbs4 := limbs4.push (← Builder.pack (beBits db (8 * l) 8))
  Builder.portOf limbs4 (.claimHash j)
  pure (ForInStep.yield (claims.push ⟨ci, message, digest, limbs4, frees⟩))

private def phaseClaims (g : Array Node) (hashed : Array Bool) (callWords : List (List Word))
    (hashedClaims : List ℕ) (bitSelf : Array (Option Val)) (limbs : Array (Option (Array Val))) :
    BM (Array ClaimT) :=
  forIn (m := BM) [0:hashedClaims.length] #[] (claimBody g hashed callWords hashedClaims bitSelf limbs)

private def phasePorts (g : Array Node) (hashed : Array Bool) (bitSelf : Array (Option Val))
    (limbs : Array (Option (Array Val))) (statementLimb : Array Val) (zero rootsAt : List ℕ)
    (callWords : List (List Word)) (hashedClaims : List ℕ) :
    BM (Array (Array Val) × Array ℕ) := do
  let mut zeroPorts := 0
  for id in zero do
    match g.getD id default with
    | .const c0 c1 c2 => need (c0 == 0 && c1 == 0 && c2 == 0) "a zero check on a nonzero constant"
    | _ =>
      Builder.portOf ((limbs.getD id none).getD #[]) .zero
      zeroPorts := zeroPorts + 1
  if zeroPorts > 1 then
    for _ in [zeroPorts:nextPow2 zeroPorts] do
      let a ← Builder.fresh 0; let b ← Builder.fresh 0; let c ← Builder.fresh 0
      Builder.portOf #[a, b, c] .pad
  Builder.portOf statementLimb .statement
  let encoded := (List.range callWords.length).filter fun ci => !hashedClaims.contains ci
  let mut rootOf : List (ℕ × ℕ) := []
  let mut nRoots := 0
  let mut rootLimbs : Array (Array Val) := #[]
  let streamBit := fun (i : ℕ) => (bitSelf.getD i none).getD NONE
  for at_ in rootsAt do
    need ((List.range 32).all fun i => hashed.getD (at_ + i) false) "a root is hashed"
    let mut rl : Array Val := #[]
    for first in [24, 16, 8, 0] do
      rl := rl.push (← Builder.pack (beBits streamBit (at_ + first) 8))
    rootOf := rootOf ++ [(at_, nRoots)]
    rootLimbs := rootLimbs.push rl
    Builder.portOf rl (.root nRoots)
    nRoots := nRoots + 1
  let mut elementNodes : Array ℕ := #[]
  let mut circuitCalls : List (List CallWord) := []
  for call in encoded.map fun ci => callWords.getD ci [] do
    let mut words : List CallWord := []
    let mut k := 0
    for w in call do
      let cw ← match w with
        | .const bytes => pure (CallWord.const bytes)
        | .stream at_ => match rootOf.lookup at_ with
          | some i => pure (CallWord.root i)
          | none => throw "a stream word that is no root"
        | .node id =>
          match g.getD id default, pairCoordinate g id with
          | .const c0 c1 c2, _ => pure (CallWord.const (elementWord (F192.new c0 c1 c2)))
          | _, some (z, coordinate) => do
            let e ← match elementNodes.findIdx? (· == z) with
              | some e => pure e
              | none => do elementNodes := elementNodes.push z; pure (elementNodes.size - 1)
            pure (CallWord.pair e coordinate)
          | _, none => do
            let e ← match elementNodes.findIdx? (· == id) with
              | some e => pure e
              | none => do elementNodes := elementNodes.push id; pure (elementNodes.size - 1)
            pure (CallWord.element e)
      words := words ++ [cw]
      k := k + 1
    circuitCalls := circuitCalls ++ [words]
  for e in [0:elementNodes.size] do
    Builder.portOf ((limbs.getD (elementNodes.getD e 0) none).getD #[]) (.element e)
  let narrow := (List.range elementNodes.size).filter fun e => match g.getD (elementNodes.getD e 0) default with
    | .narrow _ => true
    | _ => false
  modify fun s => { s with calls := circuitCalls, hashed := hashedClaims, narrow := narrow }
  return (rootLimbs, elementNodes)

private def pureHashedFB (g : Array Node) (live : Array Bool) (streamLen : ℕ) : Array Bool × Array Bool := Id.run do
  let mut hashed := Array.replicate streamLen false
  let mut firstBlock := Array.replicate streamLen false
  for id in [0:g.size] do
    if live.getD id false then
      match g.getD id default with
      | .hash _ f t =>
        for i in [f:t] do hashed := hashed.set! i true
        for i in [f:min t (f + 136 - 32)] do firstBlock := firstBlock.set! i true
      | _ => pure ()
  return (hashed, firstBlock)

private def pureLanesOf (g : Array Node) (live : Array Bool) : Array ℕ := Id.run do
  let mut lanesOf : Array ℕ := Array.replicate g.size 4
  for id in [0:g.size] do
    if live.getD id false then
      match g.getD id default with
      | .wide h k => lanesOf := lanesOf.modify h (max · (4 + 3 * k))
      | _ => pure ()
  return lanesOf

private def pureUses (g : Array Node) (live : Array Bool) : Array ℕ := Id.run do
  let mut uses : Array ℕ := Array.replicate g.size 0
  for id in [0:g.size] do
    if live.getD id false then
      match g.getD id default with
      | .add a c | .mul a c =>
        uses := uses.modify a (· + 1)
        if a != c then uses := uses.modify c (· + 1)
      | _ => pure ()
  return uses

set_option maxHeartbeats 800000 in
/-- Exact factorization of `Builder.compileM` into the 8 modular phases + `finish`. -/
private theorem compileM_eq_phases (r : Recorded) (g : Array Node) (map : Array ℕ) :
    Builder.compileM r g map = (do
      let streamLen := r.graph.streamLen
      let mapW := fun (w : Word) => match w with | .node id => Word.node (map.getD id 0) | other => other
      let callWords := r.graph.calls.map (·.map mapW)
      let zero := r.graph.zero.map fun id => map.getD id 0
      need r.graph.nonzero.isEmpty "π1's verifier checks nothing nonzero"
      let outputs := (callWords.flatten.filterMap fun w => match w with | .node id => some id | _ => none) ++ zero
      let live := RecCircuit.live g outputs
      let hashedClaims := r.hashed.filter (· < callWords.length)
      need (hashedClaims.Pairwise (· < ·)) "the hashed claims increase (Lean compiler's check)"
      phaseInit
      let (hashed, firstBlock) := pureHashedFB g live streamLen
      let (bitSelf, bitCopy) ← phaseStreamBits streamLen hashed firstBlock
      let (publicSelf, publicCopy) ← phasePubBits
      let lanesOf := pureLanesOf g live
      let (digests, rates) ← phaseDigests g live lanesOf bitSelf bitCopy publicCopy r.iv
      let statementLimb ← phaseStatement publicSelf
      let uses0 := pureUses g live
      let (_, limbs, _, freeReads) ← phaseLimbs g live hashed bitSelf digests rates statementLimb uses0
      let claims ← phaseClaims g hashed callWords hashedClaims bitSelf limbs
      let encoded := (List.range callWords.length).filter fun ci => !hashedClaims.contains ci
      let named := encoded.flatMap fun ci => (callWords.getD ci []).filterMap fun w => match w with | .stream at_ => some at_ | _ => none
      let rootsAt := r.rootsAt.filter named.contains
      let (rootLimbs, elementNodes) ← phasePorts g hashed bitSelf limbs statementLimb zero rootsAt callWords hashedClaims
      let (circuit, view) ← finish
      need (circuit.logN ≤ FIT_LOG_N) s!"π2's circuit does not fit 2^{FIT_LOG_N} positions: 2^{circuit.logN}"
      let st ← get
      return (Compiled.mk circuit view st g map live limbs digests bitSelf bitCopy publicSelf publicCopy freeReads
        statementLimb rootLimbs zero elementNodes rates claims rootsAt)) := by
  have hPureForIn : ∀ {α β : Type} (xs : List α) (init : β) (f : α → β → β),
      (forIn (m := BM) xs init fun x b => pure (ForInStep.yield (f x b))) =
        pure (Id.run (forIn xs init fun x b => pure (ForInStep.yield (f x b)))) := by
    intro α β xs; induction xs with
    | nil => intro init f; rfl
    | cons x xs ih =>
      intro init f; apply bm_ext; intro s
      simp only [List.forIn_cons, bm_run_bind, bm_run_pure, Id.run_bind]
      exact congrArg (fun m => m.run s) (ih (f x init) f)
  have hPureRange : ∀ {β : Type} (rg : Std.Legacy.Range) (init : β) (f : ℕ → β → β),
      (forIn (m := BM) rg init fun x b => pure (ForInStep.yield (f x b))) =
        pure (Id.run (forIn rg init fun x b => pure (ForInStep.yield (f x b)))) := by
    intro β rg init f
    rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
    exact hPureForIn _ init f
  have hHF : ∀ (live : Array Bool),
      (forIn (m := BM) [0:g.size] (Array.replicate r.graph.streamLen false, Array.replicate r.graph.streamLen false) fun id __s => do
        let mut hashed := __s.1; let mut firstBlock := __s.2
        if live.getD id false then
          match g.getD id default with
          | .hash _ f t =>
            for i in [f:t] do hashed := hashed.set! i true
            for i in [f:min t (f + 136 - 32)] do firstBlock := firstBlock.set! i true
          | _ => pure ()
        pure (ForInStep.yield (hashed, firstBlock))) =
      pure (pureHashedFB g live r.graph.streamLen) := by
    intro live; unfold pureHashedFB
    let stepId : ℕ → Array Bool × Array Bool → Array Bool × Array Bool := fun id st =>
      if live.getD id false then
        match g.getD id default with
        | .hash _ f t =>
          (Id.run (forIn [f:t] st.1 fun i h => pure (ForInStep.yield (h.set! i true))),
           Id.run (forIn [f:min t (f + 136 - 32)] st.2 fun i h => pure (ForInStep.yield (h.set! i true))))
        | _ => st
      else st
    have hBodyBM : ∀ id st,
        (do
          let mut hashed := st.1; let mut firstBlock := st.2
          if live.getD id false then
            match g.getD id default with
            | .hash _ f t =>
              for i in [f:t] do hashed := hashed.set! i true
              for i in [f:min t (f + 136 - 32)] do firstBlock := firstBlock.set! i true
            | _ => pure ()
          pure (ForInStep.yield (hashed, firstBlock)) : BM _) =
        pure (ForInStep.yield (stepId id st)) := by
      intro id st; dsimp only [stepId]; split_ifs
      · cases g.getD id default with
        | hash _ f t =>
          apply bm_ext; intro s; simp only [bm_run_bind, hPureRange, bm_run_pure]
        | _ => rfl
      · rfl
    have hBodyId : ∀ id st,
        (do
          let mut hashed := st.1; let mut firstBlock := st.2
          if live.getD id false then
            match g.getD id default with
            | .hash _ f t =>
              for i in [f:t] do hashed := hashed.set! i true
              for i in [f:min t (f + 136 - 32)] do firstBlock := firstBlock.set! i true
            | _ => pure ()
          pure (ForInStep.yield (hashed, firstBlock)) : Id _) =
        pure (ForInStep.yield (stepId id st)) := by
      intro id st; dsimp only [stepId]; split_ifs
      · cases g.getD id default with
        | hash _ f t => rfl
        | _ => rfl
      · rfl
    have hEqBM : (forIn (m := BM) [0:g.size] (Array.replicate r.graph.streamLen false, Array.replicate r.graph.streamLen false) fun id __s => do
        let mut hashed := __s.1; let mut firstBlock := __s.2
        if live.getD id false then
          match g.getD id default with
          | .hash _ f t =>
            for i in [f:t] do hashed := hashed.set! i true
            for i in [f:min t (f + 136 - 32)] do firstBlock := firstBlock.set! i true
          | _ => pure ()
        pure (ForInStep.yield (hashed, firstBlock))) =
        forIn (m := BM) [0:g.size] (Array.replicate r.graph.streamLen false, Array.replicate r.graph.streamLen false)
          fun id st => pure (ForInStep.yield (stepId id st)) := by
      congr 1; funext id st; exact hBodyBM id st
    have hEqId : Id.run (do
        let mut hashed := Array.replicate r.graph.streamLen false
        let mut firstBlock := Array.replicate r.graph.streamLen false
        for id in [0:g.size] do
          if live.getD id false then
            match g.getD id default with
            | .hash _ f t =>
              for i in [f:t] do hashed := hashed.set! i true
              for i in [f:min t (f + 136 - 32)] do firstBlock := firstBlock.set! i true
            | _ => pure ()
        return (hashed, firstBlock)) =
        Id.run (forIn [0:g.size] (Array.replicate r.graph.streamLen false, Array.replicate r.graph.streamLen false)
          fun id st => pure (ForInStep.yield (stepId id st))) := by
      change Id.run (forIn [0:g.size] _ _ >>= pure) = _
      have : (forIn (m := Id) [0:g.size] (Array.replicate r.graph.streamLen false, Array.replicate r.graph.streamLen false) fun id __s => do
          let mut hashed := __s.1; let mut firstBlock := __s.2
          if live.getD id false then
            match g.getD id default with
            | .hash _ f t =>
              for i in [f:t] do hashed := hashed.set! i true
              for i in [f:min t (f + 136 - 32)] do firstBlock := firstBlock.set! i true
            | _ => pure ()
          pure (ForInStep.yield (hashed, firstBlock))) =
          forIn (m := Id) [0:g.size] (Array.replicate r.graph.streamLen false, Array.replicate r.graph.streamLen false)
            fun id st => pure (ForInStep.yield (stepId id st)) := by
        congr 1; funext id st; exact hBodyId id st
      exact congrArg Id.run this
    rw [hEqBM, hEqId, hPureRange]
  have hLO : ∀ (live : Array Bool),
      (forIn (m := BM) [0:g.size] (Array.replicate g.size 4) fun id __s => do
        let mut lanesOf := __s
        if live.getD id false then
          match g.getD id default with
          | .wide h k => lanesOf := lanesOf.modify h (max · (4 + 3 * k))
          | _ => pure ()
        pure (ForInStep.yield lanesOf)) =
      pure (pureLanesOf g live) := by
    intro live; unfold pureLanesOf
    let step : ℕ → Array ℕ → Array ℕ := fun id st =>
      if live.getD id false then
        match g.getD id default with
        | .wide h k => st.modify h (max · (4 + 3 * k))
        | _ => st
      else st
    have hBM : (forIn (m := BM) [0:g.size] (Array.replicate g.size 4) fun id __s => do
        let mut lanesOf := __s
        if live.getD id false then
          match g.getD id default with
          | .wide h k => lanesOf := lanesOf.modify h (max · (4 + 3 * k))
          | _ => pure ()
        pure (ForInStep.yield lanesOf)) =
        forIn (m := BM) [0:g.size] (Array.replicate g.size 4) fun id st => pure (ForInStep.yield (step id st)) := by
      congr 1; funext id st; dsimp only [step]; split_ifs
      · cases g.getD id default <;> rfl
      · rfl
    have hId : Id.run (do
        let mut lanesOf : Array ℕ := Array.replicate g.size 4
        for id in [0:g.size] do
          if live.getD id false then
            match g.getD id default with
            | .wide h k => lanesOf := lanesOf.modify h (max · (4 + 3 * k))
            | _ => pure ()
        return lanesOf) =
        Id.run (forIn [0:g.size] (Array.replicate g.size 4) fun id st => pure (ForInStep.yield (step id st))) := by
      change Id.run (forIn [0:g.size] _ _ >>= pure) = _
      have : (forIn (m := Id) [0:g.size] (Array.replicate g.size 4) fun id __s => do
          let mut lanesOf := __s
          if live.getD id false then
            match g.getD id default with
            | .wide h k => lanesOf := lanesOf.modify h (max · (4 + 3 * k))
            | _ => pure ()
          pure (ForInStep.yield lanesOf)) =
          forIn (m := Id) [0:g.size] (Array.replicate g.size 4) fun id st => pure (ForInStep.yield (step id st)) := by
        congr 1; funext id st; dsimp only [step]; split_ifs
        · cases g.getD id default <;> rfl
        · rfl
      exact congrArg Id.run this
    rw [hBM, hId, hPureRange]
  have hUs : ∀ (live : Array Bool),
      (forIn (m := BM) [0:g.size] (Array.replicate g.size 0) fun id __s => do
        let mut uses := __s
        if live.getD id false then
          match g.getD id default with
          | .add a c | .mul a c =>
            uses := uses.modify a (· + 1)
            if a != c then uses := uses.modify c (· + 1)
          | _ => pure ()
        pure (ForInStep.yield uses)) =
      pure (pureUses g live) := by
    intro live; unfold pureUses
    let step : ℕ → Array ℕ → Array ℕ := fun id st =>
      if live.getD id false then
        match g.getD id default with
        | .add a c | .mul a c =>
          let st := st.modify a (· + 1)
          if a != c then st.modify c (· + 1) else st
        | _ => st
      else st
    have hBM : (forIn (m := BM) [0:g.size] (Array.replicate g.size 0) fun id __s => do
        let mut uses := __s
        if live.getD id false then
          match g.getD id default with
          | .add a c | .mul a c =>
            uses := uses.modify a (· + 1)
            if a != c then uses := uses.modify c (· + 1)
          | _ => pure ()
        pure (ForInStep.yield uses)) =
        forIn (m := BM) [0:g.size] (Array.replicate g.size 0) fun id st => pure (ForInStep.yield (step id st)) := by
      congr 1; funext id st; dsimp only [step]; split_ifs
      · cases g.getD id default <;> (dsimp only; try split_ifs) <;> rfl
      · rfl
    have hId : Id.run (do
        let mut uses : Array ℕ := Array.replicate g.size 0
        for id in [0:g.size] do
          if live.getD id false then
            match g.getD id default with
            | .add a c | .mul a c =>
              uses := uses.modify a (· + 1)
              if a != c then uses := uses.modify c (· + 1)
            | _ => pure ()
        return uses) =
        Id.run (forIn [0:g.size] (Array.replicate g.size 0) fun id st => pure (ForInStep.yield (step id st))) := by
      change Id.run (forIn [0:g.size] _ _ >>= pure) = _
      have : (forIn (m := Id) [0:g.size] (Array.replicate g.size 0) fun id __s => do
          let mut uses := __s
          if live.getD id false then
            match g.getD id default with
            | .add a c | .mul a c =>
              uses := uses.modify a (· + 1)
              if a != c then uses := uses.modify c (· + 1)
            | _ => pure ()
          pure (ForInStep.yield uses)) =
          forIn (m := Id) [0:g.size] (Array.replicate g.size 0) fun id st => pure (ForInStep.yield (step id st)) := by
        congr 1; funext id st; dsimp only [step]; split_ifs
        · cases g.getD id default <;> (dsimp only; try split_ifs) <;> rfl
        · rfl
      exact congrArg Id.run this
    rw [hBM, hId, hPureRange]
  have hDigBody : ∀ (live : Array Bool) (lanesOf : Array ℕ)
      (bitSelf bitCopy : Array (Option Val)) (publicCopy : Array Val),
      (forIn (m := BM) [0:g.size] (Array.replicate g.size (none : Option (Array Val)), Array.replicate g.size (none : Option (Array Val))) fun id __s => do
        let mut digests := __s.1; let mut rates := __s.2
        if live.getD id false then
          match g.getD id default with
          | .seed =>
            let message := Builder.constantBits NAME ++ Builder.constantBits r.iv ++ publicCopy.map Bit.v
            digests := digests.set! id (some (← Builder.keccak256 message))
          | .hash s f t =>
            let state := (digests.getD s none).getD #[]
            let mut message : Array Bit := state.map Bit.v
            for i in [f:t] do
              for j in [0:8] do
                let k := 8 * i + j
                match bitCopy.getD k none with
                | some c => message := message.push (.v c)
                | none =>
                  need ((bitSelf.getD k none).isSome) "a hashed bit"
                  message := message.push (.v ((bitSelf.getD k none).getD NONE))
            let lanes := lanesOf.getD id 4
            let out ← Builder.keccak256Lanes message lanes
            digests := digests.set! id (some (out.extract 0 256))
            if lanes > 4 then rates := rates.set! id (some out)
          | _ => pure ()
        pure (ForInStep.yield (digests, rates))) =
      phaseDigests g live lanesOf bitSelf bitCopy publicCopy r.iv := by
    intro live lanesOf bitSelf bitCopy publicCopy
    unfold phaseDigests digestBody
    congr 1; funext id st
    by_cases hlv : live.getD id false = true
    · simp only [hlv, ↓reduceIte]
      cases g.getD id default <;> try rfl
      dsimp only
      refine bm_bind_congr rfl fun _ => bm_bind_congr rfl fun out => ?_
      split_ifs <;> rfl
    · simp only [hlv, Bool.false_eq_true, ↓reduceIte]
  have hClaimsBody : ∀ (hashed : Array Bool) (callWords : List (List Word)) (hashedClaims : List ℕ)
      (bitSelf : Array (Option Val)) (limbs : Array (Option (Array Val))),
      (forIn (m := BM) [0:hashedClaims.length] (#[] : Array ClaimT) fun j __s => do
        let mut claims := __s
        let ci := hashedClaims.getD j 0
        let words := callWords.getD ci []
        need (3 ≤ words.length && words.length - 3 < 256) "a claim's words (Lean compiler's check)"
        let n := words.length - 3
        let mut message : Array Bit := Builder.constantBits [1, n.toUInt8]
        let mut frees : Array (ℕ × Array Val × Array Val × Array Val) := #[]
        for k in [0:words.length] do
          match k, words.getD k default with
          | 0, .stream at_ =>
            need ((List.range 32).all fun i => hashed.getD (at_ + i) false) "a root is hashed"
            for i in [8 * at_:8 * (at_ + 32)] do
              let v := (bitSelf.getD i none).getD NONE
              message := message.push (.v (← if message.size < 1088 then Builder.copy v else pure v))
          | 0, .const w => message := message ++ Builder.constantBits (wordBytes32 w)
          | _, .const w =>
            need ((wordBytes32 w).take 8 == List.replicate 8 0) "an element word"
            message := message ++ Builder.constantBits ((wordBytes32 w).drop 8)
          | _, .node id =>
            let hashedRead := match g.getD id default with
              | .input offset len => len == 24 && (List.range 24).all fun i => hashed.getD (offset + i) false
              | _ => false
            match g.getD id default with
            | .const c0 c1 c2 =>
              message := message ++ Builder.constantBits ((wordBytes32 (elementWord (F192.new c0 c1 c2))).drop 8)
            | .input offset _ =>
              if hashedRead then
                for i in [8 * offset:8 * (offset + 24)] do
                  let v := (bitSelf.getD i none).getD NONE
                  message := message.push (.v (← if message.size < 1088 then Builder.copy v else pure v))
              else
                let l ← match limbs.getD id none with
                  | some l => pure l
                  | none => throw "a claim's element has limbs"
                let (msg, fr) ← Builder.freeElement l id message
                message := msg
                frees := frees.push fr
            | _ =>
              let l ← match limbs.getD id none with
                | some l => pure l
                | none => throw "a claim's element has limbs"
              let (msg, fr) ← Builder.freeElement l id message
              message := msg
              frees := frees.push fr
          | _, _ => throw "a claim's word"
        need (message.size == 8 * (82 + 24 * n)) "the claim's encoding"
        let digest ← Builder.keccak256 message
        let db := fun i => digest.getD i 0
        let mut limbs4 : Array Val := #[]
        for l in [0:4] do limbs4 := limbs4.push (← Builder.pack (beBits db (8 * l) 8))
        Builder.portOf limbs4 (.claimHash j)
        claims := claims.push ⟨ci, message, digest, limbs4, frees⟩
        pure (ForInStep.yield claims)) =
      phaseClaims g hashed callWords hashedClaims bitSelf limbs := by
    intro hashed callWords hashedClaims bitSelf limbs
    unfold phaseClaims claimBody claimWordBody
    rfl
  have hBindPure : ∀ {α β : Type} (a : α) (f : α → BM β), (pure a >>= f) = f a := fun _ _ => rfl
  have hBindAssoc : ∀ {α β γ : Type} (m : BM α) (f : α → BM β) (k : β → BM γ),
      ((m >>= f) >>= k) = (m >>= fun a => f a >>= k) := fun m f k => by
    apply bm_ext; intro s; simp only [bm_run_bind]; cases m.run s <;> rfl
  have hPhaseInit : ∀ (k : Unit → BM Compiled),
      (phaseInit >>= k) = (Builder.initD16 >>= fun _ => Builder.initXors >>= fun _ => Builder.initBools >>= fun _ =>
        Builder.initPacker >>= fun _ => Builder.initArith >>= fun _ => Builder.initPorts >>= fun _ => Builder.initCopies >>= k) := fun k => by
    unfold phaseInit; simp only [hBindAssoc]
  have hPhaseStreamBits : ∀ (n : ℕ) (h1 h2 : Array Bool) (k : Array (Option Val) × Array (Option Val) → BM Compiled),
      (phaseStreamBits n h1 h2 >>= k) =
        ((forIn (m := BM) [0:n] (Array.replicate (8 * n) none, Array.replicate (8 * n) none) fun i __s => do
          let mut bitSelf := __s.1; let mut bitCopy := __s.2
          if h1.getD i false then
            for j in [0:8] do
              let (v, c) ← Builder.bitAndCopy
              bitSelf := bitSelf.set! (8 * i + j) (some v)
              if h2.getD i false then bitCopy := bitCopy.set! (8 * i + j) (some c)
          pure (ForInStep.yield (bitSelf, bitCopy))) >>= k) := fun n h1 h2 k => by
    unfold phaseStreamBits; simp only [hBindAssoc, hBindPure]
  have hPhasePubBits : ∀ (k : Array Val × Array Val → BM Compiled),
      (phasePubBits >>= k) =
        ((forIn (m := BM) [0:256] (#[], #[]) fun _ __s => do
          let mut publicSelf := __s.1; let mut publicCopy := __s.2
          let (v, c) ← Builder.bitAndCopy
          publicSelf := publicSelf.push v; publicCopy := publicCopy.push c
          pure (ForInStep.yield (publicSelf, publicCopy))) >>= k) := fun k => by
    unfold phasePubBits; simp only [hBindAssoc, hBindPure]
  have hPhaseStatement : ∀ (ps : Array Val) (k : Array Val → BM Compiled),
      (phaseStatement ps >>= k) =
        ((forIn (m := BM) [0:4] #[] fun i __s => do
          let mut statementLimb := __s
          statementLimb := statementLimb.push (← Builder.pack (beBits (fun j => ps.getD j 0) (8 * i) 8))
          pure (ForInStep.yield statementLimb)) >>= k) := fun ps k => by
    unfold phaseStatement; simp only [hBindAssoc, hBindPure]
  have hPhasePorts : ∀ (hashed : Array Bool) (bitSelf : Array (Option Val)) (limbs : Array (Option (Array Val)))
      (statementLimb : Array Val) (zero rootsAt : List ℕ) (callWords : List (List Word)) (hashedClaims : List ℕ)
      (k : Array (Array Val) × Array ℕ → BM Compiled),
      (phasePorts g hashed bitSelf limbs statementLimb zero rootsAt callWords hashedClaims >>= k) = (do
        let mut zeroPorts := 0
        for id in zero do
          match g.getD id default with
          | .const c0 c1 c2 => need (c0 == 0 && c1 == 0 && c2 == 0) "a zero check on a nonzero constant"
          | _ =>
            Builder.portOf ((limbs.getD id none).getD #[]) .zero
            zeroPorts := zeroPorts + 1
        if zeroPorts > 1 then
          for _ in [zeroPorts:nextPow2 zeroPorts] do
            let a ← Builder.fresh 0; let b ← Builder.fresh 0; let c ← Builder.fresh 0
            Builder.portOf #[a, b, c] .pad
        Builder.portOf statementLimb .statement
        let encoded := (List.range callWords.length).filter fun ci => !hashedClaims.contains ci
        let mut rootOf : List (ℕ × ℕ) := []
        let mut nRoots := 0
        let mut rootLimbs : Array (Array Val) := #[]
        let streamBit := fun (i : ℕ) => (bitSelf.getD i none).getD NONE
        for at_ in rootsAt do
          need ((List.range 32).all fun i => hashed.getD (at_ + i) false) "a root is hashed"
          let mut rl : Array Val := #[]
          for first in [24, 16, 8, 0] do
            rl := rl.push (← Builder.pack (beBits streamBit (at_ + first) 8))
          rootOf := rootOf ++ [(at_, nRoots)]
          rootLimbs := rootLimbs.push rl
          Builder.portOf rl (.root nRoots)
          nRoots := nRoots + 1
        let mut elementNodes : Array ℕ := #[]
        let mut circuitCalls : List (List CallWord) := []
        for call in encoded.map fun ci => callWords.getD ci [] do
          let mut words : List CallWord := []
          let mut k := 0
          for w in call do
            let cw ← match w with
              | .const bytes => pure (CallWord.const bytes)
              | .stream at_ => match rootOf.lookup at_ with
                | some i => pure (CallWord.root i)
                | none => throw "a stream word that is no root"
              | .node id =>
                match g.getD id default, pairCoordinate g id with
                | .const c0 c1 c2, _ => pure (CallWord.const (elementWord (F192.new c0 c1 c2)))
                | _, some (z, coordinate) => do
                  let e ← match elementNodes.findIdx? (· == z) with
                    | some e => pure e
                    | none => do elementNodes := elementNodes.push z; pure (elementNodes.size - 1)
                  pure (CallWord.pair e coordinate)
                | _, none => do
                  let e ← match elementNodes.findIdx? (· == id) with
                    | some e => pure e
                    | none => do elementNodes := elementNodes.push id; pure (elementNodes.size - 1)
                  pure (CallWord.element e)
            words := words ++ [cw]
            k := k + 1
          circuitCalls := circuitCalls ++ [words]
        for e in [0:elementNodes.size] do
          Builder.portOf ((limbs.getD (elementNodes.getD e 0) none).getD #[]) (.element e)
        let narrow := (List.range elementNodes.size).filter fun e => match g.getD (elementNodes.getD e 0) default with
          | .narrow _ => true
          | _ => false
        modify fun s => { s with calls := circuitCalls, hashed := hashedClaims, narrow := narrow }
        k (rootLimbs, elementNodes)) := fun hashed bitSelf limbs statementLimb zero rootsAt callWords hashedClaims k => by
    unfold phasePorts
    rw [hBindAssoc]
    refine bm_bind_congr rfl fun a => ?_
    by_cases ha : a > 1 <;> simp only [ha, ↓reduceIte, hBindAssoc, hBindPure]
  unfold Builder.compileM
  refine bm_bind_congr rfl fun _ => bm_bind_congr rfl fun _ => ?_
  rw [hPhaseInit]
  refine bm_bind_congr rfl fun _ => bm_bind_congr rfl fun _ => bm_bind_congr rfl fun _ =>
    bm_bind_congr rfl fun _ => bm_bind_congr rfl fun _ => bm_bind_congr rfl fun _ =>
    bm_bind_congr rfl fun _ => ?_
  refine (bm_bind_congr (hHF _) fun _ => rfl).trans ?_
  rw [hBindPure]; dsimp only; rw [hPhaseStreamBits]
  refine bm_bind_congr rfl fun pBS => ?_
  rw [hPhasePubBits]
  refine bm_bind_congr rfl fun pPS => ?_
  refine (bm_bind_congr (hLO _) fun _ => rfl).trans ?_
  rw [hBindPure]
  refine bm_bind_congr (hDigBody _ _ _ _ _) fun pDig => ?_
  rw [hPhaseStatement]
  refine bm_bind_congr rfl fun pSL => ?_
  refine (bm_bind_congr (hUs _) fun _ => rfl).trans ?_
  rw [hBindPure]
  unfold phaseLimbs limbBody
  refine bm_bind_congr rfl fun pLm => ?_
  refine bm_bind_congr (hClaimsBody _ _ _ _ _) fun pCl => ?_
  rw [hPhasePorts]
  rfl

/-! ## `Preserves`, `KPreserves`, and `KSUnchanged` for each phase (proved once!) -/

private theorem preserves_digestBody (g : Array Node) (live : Array Bool) (lanesOf : Array ℕ)
    (bitSelf bitCopy : Array (Option Val)) (publicCopy : Array Val) (iv : List UInt8)
    (id : ℕ) (st : Array (Option (Array Val)) × Array (Option (Array Val))) :
    Preserves (digestBody g live lanesOf bitSelf bitCopy publicCopy iv id st) := by
  unfold digestBody; split_ifs
  · cases g.getD id default with
    | seed => exact preserves_bind (preserves_keccak256 _) fun _ => preserves_pure _
    | hash _ _ _ =>
      exact preserves_bind (preserves_forIn_range _ _ _ fun i _ =>
        preserves_bind (preserves_forIn_range _ _ _ fun j m => by
          change Preserves (match bitCopy.getD (8 * i + j) none with
            | some c => pure (ForInStep.yield (m.push (.v c)))
            | none => do need ((bitSelf.getD (8 * i + j) none).isSome) "a hashed bit"; pure (ForInStep.yield (m.push (.v ((bitSelf.getD (8 * i + j) none).getD NONE)))))
          cases bitCopy.getD (8 * i + j) none with
          | some _ => exact preserves_pure _
          | none => exact preserves_bind (preserves_need _ _) fun _ => preserves_pure _) fun _ => preserves_pure _)
        fun _ => preserves_bind (preserves_keccak256Lanes _ _) fun _ => preserves_pure _
    | _ => exact preserves_pure _
  · exact preserves_pure _

private theorem kpres_digestBody (g : Array Node) (live : Array Bool) (lanesOf : Array ℕ)
    (bitSelf bitCopy : Array (Option Val)) (publicCopy : Array Val) (iv : List UInt8)
    (id : ℕ) (st : Array (Option (Array Val)) × Array (Option (Array Val))) :
    KPreserves (digestBody g live lanesOf bitSelf bitCopy publicCopy iv id st) := by
  unfold digestBody; split_ifs
  · cases g.getD id default with
    | seed => exact kpres_bind (preserves_keccak256 _) (kpres_keccak256 _) fun _ => kpres_pure _
    | hash _ _ _ =>
      have hInP : ∀ i (m : Array Bit), Preserves (forIn (m := BM) [0:8] m fun j message =>
          match bitCopy.getD (8 * i + j) none with
          | some c => pure (ForInStep.yield (message.push (.v c)))
          | none => do need ((bitSelf.getD (8 * i + j) none).isSome) "a hashed bit"; pure (ForInStep.yield (message.push (.v ((bitSelf.getD (8 * i + j) none).getD NONE))))) := fun i m =>
        preserves_forIn_range _ _ _ fun j _ => by cases bitCopy.getD (8 * i + j) none with | some _ => exact preserves_pure _ | none => exact preserves_bind (preserves_need _ _) fun _ => preserves_pure _
      have hInKP : ∀ i (m : Array Bit), KPreserves (forIn (m := BM) [0:8] m fun j message =>
          match bitCopy.getD (8 * i + j) none with
          | some c => pure (ForInStep.yield (message.push (.v c)))
          | none => do need ((bitSelf.getD (8 * i + j) none).isSome) "a hashed bit"; pure (ForInStep.yield (message.push (.v ((bitSelf.getD (8 * i + j) none).getD NONE))))) := fun i m =>
        kpres_forIn_range _ _ _
          (fun j _ => by cases bitCopy.getD (8 * i + j) none with | some _ => exact preserves_pure _ | none => exact preserves_bind (preserves_need _ _) fun _ => preserves_pure _)
          (fun j _ => by cases bitCopy.getD (8 * i + j) none with | some _ => exact kpres_pure _ | none => exact kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ => kpres_pure _)
      exact kpres_bind
        (preserves_forIn_range _ _ _ fun i m => preserves_bind (hInP i m) fun _ => preserves_pure _)
        (kpres_forIn_range _ _ _ (fun i m => preserves_bind (hInP i m) fun _ => preserves_pure _)
          (fun i m => kpres_bind (hInP i m) (hInKP i m) fun _ => kpres_pure _))
        fun _ => kpres_bind (preserves_keccak256Lanes _ _) (kpres_keccak256Lanes _ _) fun _ => kpres_pure _
    | _ => exact kpres_pure _
  · exact kpres_pure _

private theorem preserves_phaseDigests (g : Array Node) (live : Array Bool) (lanesOf : Array ℕ)
    (bitSelf bitCopy : Array (Option Val)) (publicCopy : Array Val) (iv : List UInt8) :
    Preserves (phaseDigests g live lanesOf bitSelf bitCopy publicCopy iv) :=
  preserves_forIn_range _ _ _ (preserves_digestBody g live lanesOf bitSelf bitCopy publicCopy iv)

private theorem kpres_phaseDigests (g : Array Node) (live : Array Bool) (lanesOf : Array ℕ)
    (bitSelf bitCopy : Array (Option Val)) (publicCopy : Array Val) (iv : List UInt8) :
    KPreserves (phaseDigests g live lanesOf bitSelf bitCopy publicCopy iv) :=
  kpres_forIn_range _ _ _ (preserves_digestBody g live lanesOf bitSelf bitCopy publicCopy iv)
    (kpres_digestBody g live lanesOf bitSelf bitCopy publicCopy iv)

private theorem preserves_phaseStatement (ps : Array Val) : Preserves (phaseStatement ps) := by
  unfold phaseStatement
  exact preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_pack _) fun _ => preserves_pure _) fun _ => preserves_pure _

private theorem kpres_phaseStatement (ps : Array Val) : KPreserves (phaseStatement ps) := by
  unfold phaseStatement
  exact kpres_bind
    (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_pack _) fun _ => preserves_pure _)
    (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind (preserves_pack _) fun _ => preserves_pure _)
      (fun _ _ => kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_pure _))
    fun _ => kpres_pure _

private theorem ks_phaseStatement (ps : Array Val) : KSUnchanged (phaseStatement ps) := by
  unfold phaseStatement
  exact ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_pack _) fun _ => ks_pure _) fun _ => ks_pure _

private theorem preserves_limbBody (g : Array Node) (live hashed : Array Bool)
    (bitSelf : Array (Option Val)) (digests rates : Array (Option (Array Val)))
    (statementLimb : Array Val) (id : ℕ)
    (st : Array ℕ × Array (Option (Array Val)) × Array Bool × Array (ℕ × Array Val)) :
    Preserves (limbBody g live hashed bitSelf digests rates statementLimb id st) := by
  unfold limbBody
  split_ifs
  · have hPost : ∀ (r : Option (Array Val × Bool)) (u : Array ℕ) (e : Array Bool) (fr : Array (ℕ × Array Val)),
        Preserves (match r with
          | some (l, canEnd) => pure (ForInStep.yield (u, st.2.1.set! id (some l), e.set! id canEnd, fr))
          | none => pure (ForInStep.yield (u, st.2.1, e, fr))) := fun r _ _ _ => by
      cases r <;> exact preserves_pure _
    cases g.getD id default with
    | const _ _ _ => exact preserves_bind (preserves_fresh _) fun _ => preserves_bind (preserves_fresh _) fun _ => preserves_bind (preserves_fresh _) fun _ => preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _
    | statement _ => exact preserves_bind (preserves_fresh _) fun _ => preserves_bind (preserves_fresh _) fun _ => preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _
    | input _ _ =>
      refine preserves_bind (preserves_need _ _) fun _ => ?_; split_ifs
      · exact preserves_bind (preserves_need _ _) fun _ => preserves_bind preserves_free fun _ => preserves_bind preserves_free fun _ => preserves_bind preserves_free fun _ => preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _
      · exact preserves_bind (preserves_pack _) fun _ => preserves_bind (preserves_pack _) fun _ => preserves_bind (preserves_pack _) fun _ => preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _
      · exact preserves_bind (preserves_pack _) fun _ => preserves_bind (preserves_pack _) fun _ => preserves_bind (preserves_fresh _) fun _ => preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _
      · exact preserves_bind (preserves_pack _) fun _ => preserves_bind (preserves_fresh _) fun _ => preserves_bind (preserves_fresh _) fun _ => preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _
    | low _ | narrow _ => exact preserves_bind (preserves_pack _) fun _ => preserves_bind (preserves_pack _) fun _ => preserves_bind (preserves_pack _) fun _ => preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _
    | wide h _ =>
      dsimp only
      cases rates.getD h none with
      | none => exact preserves_bind (preserves_throw _) fun _ => preserves_bind (preserves_pack _) fun _ => preserves_bind (preserves_pack _) fun _ => preserves_bind (preserves_pack _) fun _ => preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _
      | some _ => exact preserves_bind (preserves_pure _) fun _ => preserves_bind (preserves_pack _) fun _ => preserves_bind (preserves_pack _) fun _ => preserves_bind (preserves_pack _) fun _ => preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _
    | bits v shift width =>
      have hRest : ∀ (ol : ℕ × ℕ), Preserves (do
          need (ol.2 ≤ 8) "a bit field of an integer of at most 8 bytes (Lean compiler's check)"
          let field := (beBits (fun i => (bitSelf.getD i none).getD NONE) ol.1 ol.2).filterMap fun (e, x) =>
            if shift ≤ e && e < shift + width then some (e - shift, x) else none
          let z1 ← Builder.fresh 0; let z2 ← Builder.fresh 0
          let res ← match field with
            | [] => do let z ← Builder.fresh 0; pure (some (#[z, z1, z2], true))
            | [(0, x)] => pure (some (#[x, z1, z2], false))
            | _ => do let p ← Builder.pack field; pure (some (#[p, z1, z2], true))
          match res with
          | some (l, canEnd) => pure (ForInStep.yield (st.1, st.2.1.set! id (some l), st.2.2.1.set! id canEnd, st.2.2.2))
          | none => pure (ForInStep.yield st)) := fun _ =>
        preserves_bind (preserves_need _ _) fun _ => preserves_bind (preserves_fresh _) fun _ => preserves_bind (preserves_fresh _) fun _ => by
          split
          · exact preserves_bind (preserves_fresh _) fun _ => preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _
          · exact preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _
          · exact preserves_bind (preserves_pack _) fun _ => preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _
      dsimp only
      cases g.getD v default with
      | input _ _ => exact preserves_bind (preserves_pure _) hRest
      | _ => exact preserves_bind (preserves_throw _) hRest
    | add _ _ | mul _ _ =>
      exact preserves_ite
        (preserves_ite (preserves_bind (preserves_arith _ _ _ _) fun _ => preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _)
                       (preserves_bind (preserves_arith _ _ _ _) fun _ => preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _))
        (preserves_ite (preserves_bind (preserves_arith _ _ _ _) fun _ => preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _)
                       (preserves_bind (preserves_arith _ _ _ _) fun _ => preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _))
    | seed | hash _ _ _ => exact preserves_bind (preserves_pure _) fun _ => hPost _ _ _ _
    | ringWeight _ _ => exact preserves_bind (preserves_throw _) fun _ => hPost _ _ _ _
  · exact preserves_pure _

private theorem kpres_limbBody (g : Array Node) (live hashed : Array Bool)
    (bitSelf : Array (Option Val)) (digests rates : Array (Option (Array Val)))
    (statementLimb : Array Val) (id : ℕ)
    (st : Array ℕ × Array (Option (Array Val)) × Array Bool × Array (ℕ × Array Val)) :
    KPreserves (limbBody g live hashed bitSelf digests rates statementLimb id st) := by
  unfold limbBody
  split_ifs
  · have hPost : ∀ (r : Option (Array Val × Bool)) (u : Array ℕ) (e : Array Bool) (fr : Array (ℕ × Array Val)),
        KPreserves (match r with
          | some (l, canEnd) => pure (ForInStep.yield (u, st.2.1.set! id (some l), e.set! id canEnd, fr))
          | none => pure (ForInStep.yield (u, st.2.1, e, fr))) := fun r _ _ _ => by
      cases r <;> exact kpres_pure _
    cases g.getD id default with
    | const _ _ _ => exact kpres_bind (preserves_fresh _) (kpres_fresh _) fun _ => kpres_bind (preserves_fresh _) (kpres_fresh _) fun _ => kpres_bind (preserves_fresh _) (kpres_fresh _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _
    | statement _ => exact kpres_bind (preserves_fresh _) (kpres_fresh _) fun _ => kpres_bind (preserves_fresh _) (kpres_fresh _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _
    | input _ _ =>
      refine kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ => ?_; split_ifs
      · exact kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ => kpres_bind preserves_free kpres_free fun _ => kpres_bind preserves_free kpres_free fun _ => kpres_bind preserves_free kpres_free fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _
      · exact kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _
      · exact kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_fresh _) (kpres_fresh _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _
      · exact kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_fresh _) (kpres_fresh _) fun _ => kpres_bind (preserves_fresh _) (kpres_fresh _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _
    | low _ | narrow _ => exact kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _
    | wide h _ =>
      dsimp only
      cases rates.getD h none with
      | none => exact kpres_bind (preserves_throw _) (kpres_throw _) fun _ => kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _
      | some _ => exact kpres_bind (preserves_pure _) (kpres_pure _) fun _ => kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _
    | bits v _ _ =>
      dsimp only
      cases g.getD v default with
      | input _ _ =>
        refine kpres_bind (preserves_pure _) (kpres_pure _) fun _ => kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ => kpres_bind (preserves_fresh _) (kpres_fresh _) fun _ => kpres_bind (preserves_fresh _) (kpres_fresh _) fun _ => ?_
        split
        · exact kpres_bind (preserves_fresh _) (kpres_fresh _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _
        · exact kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _
        · exact kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _
      | _ =>
        refine kpres_bind (preserves_throw _) (kpres_throw _) fun _ => kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ => kpres_bind (preserves_fresh _) (kpres_fresh _) fun _ => kpres_bind (preserves_fresh _) (kpres_fresh _) fun _ => ?_
        split
        · exact kpres_bind (preserves_fresh _) (kpres_fresh _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _
        · exact kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _
        · exact kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _
    | add _ _ | mul _ _ =>
      exact kpres_ite
        (kpres_ite (kpres_bind (preserves_arith _ _ _ _) (kpres_arith _ _ _ _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _)
                   (kpres_bind (preserves_arith _ _ _ _) (kpres_arith _ _ _ _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _))
        (kpres_ite (kpres_bind (preserves_arith _ _ _ _) (kpres_arith _ _ _ _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _)
                   (kpres_bind (preserves_arith _ _ _ _) (kpres_arith _ _ _ _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _))
    | seed | hash _ _ _ => exact kpres_bind (preserves_pure _) (kpres_pure _) fun _ => hPost _ _ _ _
    | ringWeight _ _ => exact kpres_bind (preserves_throw _) (kpres_throw _) fun _ => hPost _ _ _ _
  · exact kpres_pure _

private theorem ks_limbBody (g : Array Node) (live hashed : Array Bool)
    (bitSelf : Array (Option Val)) (digests rates : Array (Option (Array Val)))
    (statementLimb : Array Val) (id : ℕ)
    (st : Array ℕ × Array (Option (Array Val)) × Array Bool × Array (ℕ × Array Val)) :
    KSUnchanged (limbBody g live hashed bitSelf digests rates statementLimb id st) := by
  unfold limbBody
  split_ifs
  · have hPost : ∀ (r : Option (Array Val × Bool)) (u : Array ℕ) (e : Array Bool) (fr : Array (ℕ × Array Val)),
        KSUnchanged (match r with
          | some (l, canEnd) => pure (ForInStep.yield (u, st.2.1.set! id (some l), e.set! id canEnd, fr))
          | none => pure (ForInStep.yield (u, st.2.1, e, fr))) := fun r _ _ _ => by
      cases r <;> exact ks_pure _
    cases g.getD id default with
    | const _ _ _ => exact ks_bind (ks_fresh _) fun _ => ks_bind (ks_fresh _) fun _ => ks_bind (ks_fresh _) fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _
    | statement _ => exact ks_bind (ks_fresh _) fun _ => ks_bind (ks_fresh _) fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _
    | input _ _ =>
      refine ks_bind (ks_need _ _) fun _ => ?_; split_ifs
      · exact ks_bind (ks_need _ _) fun _ => ks_bind ks_free fun _ => ks_bind ks_free fun _ => ks_bind ks_free fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _
      · exact ks_bind (ks_pack _) fun _ => ks_bind (ks_pack _) fun _ => ks_bind (ks_pack _) fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _
      · exact ks_bind (ks_pack _) fun _ => ks_bind (ks_pack _) fun _ => ks_bind (ks_fresh _) fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _
      · exact ks_bind (ks_pack _) fun _ => ks_bind (ks_fresh _) fun _ => ks_bind (ks_fresh _) fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _
    | low _ | narrow _ => exact ks_bind (ks_pack _) fun _ => ks_bind (ks_pack _) fun _ => ks_bind (ks_pack _) fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _
    | wide h _ =>
      dsimp only
      cases rates.getD h none with
      | none => exact ks_bind (ks_throw _) fun _ => ks_bind (ks_pack _) fun _ => ks_bind (ks_pack _) fun _ => ks_bind (ks_pack _) fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _
      | some _ => exact ks_bind (ks_pure _) fun _ => ks_bind (ks_pack _) fun _ => ks_bind (ks_pack _) fun _ => ks_bind (ks_pack _) fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _
    | bits v _ _ =>
      dsimp only
      cases g.getD v default with
      | input _ _ =>
        refine ks_bind (ks_pure _) fun _ => ks_bind (ks_need _ _) fun _ => ks_bind (ks_fresh _) fun _ => ks_bind (ks_fresh _) fun _ => ?_
        split
        · exact ks_bind (ks_fresh _) fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _
        · exact ks_bind (ks_pure _) fun _ => hPost _ _ _ _
        · exact ks_bind (ks_pack _) fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _
      | _ =>
        refine ks_bind (ks_throw _) fun _ => ks_bind (ks_need _ _) fun _ => ks_bind (ks_fresh _) fun _ => ks_bind (ks_fresh _) fun _ => ?_
        split
        · exact ks_bind (ks_fresh _) fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _
        · exact ks_bind (ks_pure _) fun _ => hPost _ _ _ _
        · exact ks_bind (ks_pack _) fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _
    | add _ _ | mul _ _ =>
      exact ks_ite
        (ks_ite (ks_bind (ks_arith _ _ _ _) fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _)
                (ks_bind (ks_arith _ _ _ _) fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _))
        (ks_ite (ks_bind (ks_arith _ _ _ _) fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _)
                (ks_bind (ks_arith _ _ _ _) fun _ => ks_bind (ks_pure _) fun _ => hPost _ _ _ _))
    | seed | hash _ _ _ => exact ks_bind (ks_pure _) fun _ => hPost _ _ _ _
    | ringWeight _ _ => exact ks_bind (ks_throw _) fun _ => hPost _ _ _ _
  · exact ks_pure _

private theorem preserves_phaseLimbs (g : Array Node) (live hashed : Array Bool)
    (bitSelf : Array (Option Val)) (digests rates : Array (Option (Array Val)))
    (statementLimb : Array Val) (uses0 : Array ℕ) :
    Preserves (phaseLimbs g live hashed bitSelf digests rates statementLimb uses0) :=
  preserves_forIn_range _ _ _ (preserves_limbBody g live hashed bitSelf digests rates statementLimb)

private theorem kpres_phaseLimbs (g : Array Node) (live hashed : Array Bool)
    (bitSelf : Array (Option Val)) (digests rates : Array (Option (Array Val)))
    (statementLimb : Array Val) (uses0 : Array ℕ) :
    KPreserves (phaseLimbs g live hashed bitSelf digests rates statementLimb uses0) :=
  kpres_forIn_range _ _ _ (preserves_limbBody g live hashed bitSelf digests rates statementLimb)
    (kpres_limbBody g live hashed bitSelf digests rates statementLimb)

private theorem ks_phaseLimbs (g : Array Node) (live hashed : Array Bool)
    (bitSelf : Array (Option Val)) (digests rates : Array (Option (Array Val)))
    (statementLimb : Array Val) (uses0 : Array ℕ) :
    KSUnchanged (phaseLimbs g live hashed bitSelf digests rates statementLimb uses0) :=
  ks_forIn_range (ks_limbBody g live hashed bitSelf digests rates statementLimb)

private theorem preserves_claimWordBody (g : Array Node) (hashed : Array Bool) (bitSelf : Array (Option Val))
    (limbs : Array (Option (Array Val))) (words : List Word) (k : ℕ)
    (st : Array Bit × Array (ℕ × Array Val × Array Val × Array Val)) :
    Preserves (claimWordBody g hashed bitSelf limbs words k st) := by
  rcases st with ⟨msg, frees⟩; unfold claimWordBody; dsimp only
  have hFE : ∀ id, Preserves (do
      let l ← match limbs.getD id none with | some l => pure l | none => throw "a claim's element has limbs"
      let (msg', fr) ← Builder.freeElement l id msg
      pure (ForInStep.yield (msg', frees.push fr))) := fun id => by
    cases limbs.getD id none with
    | none => exact preserves_bind (preserves_throw _) fun l => preserves_bind (preserves_freeElement l id msg) fun _ => preserves_pure _
    | some l => exact preserves_bind (preserves_pure l) fun l => preserves_bind (preserves_freeElement l id msg) fun _ => preserves_pure _
  have hCp : ∀ a b, Preserves (forIn (m := BM) [a:b] msg fun i m => do
      let x ← if m.size < 1088 then Builder.copy ((bitSelf.getD i none).getD NONE) else pure ((bitSelf.getD i none).getD NONE)
      pure (ForInStep.yield (m.push (.v x)))) := fun a b =>
    preserves_forIn_range _ _ _ fun _ _ => by
      split_ifs
      · exact preserves_bind (preserves_copy _) fun _ => preserves_pure _
      · exact preserves_bind (preserves_pure _) fun _ => preserves_pure _
  split
  · exact preserves_bind (preserves_need _ _) fun _ => preserves_bind (hCp _ _) fun _ => preserves_pure _
  · exact preserves_pure _
  · exact preserves_bind (preserves_need _ _) fun _ => preserves_pure _
  · next _ id _ =>
    cases g.getD id default with
    | const _ _ _ => exact preserves_pure _
    | input _ _ => exact preserves_ite (preserves_bind (hCp _ _) fun _ => preserves_pure _) (hFE id)
    | _ => exact hFE id
  · exact preserves_throw _

private theorem kpres_claimWordBody (g : Array Node) (hashed : Array Bool) (bitSelf : Array (Option Val))
    (limbs : Array (Option (Array Val))) (words : List Word) (k : ℕ)
    (st : Array Bit × Array (ℕ × Array Val × Array Val × Array Val)) :
    KPreserves (claimWordBody g hashed bitSelf limbs words k st) := by
  rcases st with ⟨msg, frees⟩; unfold claimWordBody; dsimp only
  have hFE : ∀ id, KPreserves (do
      let l ← match limbs.getD id none with | some l => pure l | none => throw "a claim's element has limbs"
      let (msg', fr) ← Builder.freeElement l id msg
      pure (ForInStep.yield (msg', frees.push fr))) := fun id => by
    cases limbs.getD id none with
    | none => exact kpres_bind (preserves_throw _) (kpres_throw _) fun l => kpres_bind (preserves_freeElement l id msg) (kpres_freeElement l id msg) fun _ => kpres_pure _
    | some l => exact kpres_bind (preserves_pure l) (kpres_pure l) fun l => kpres_bind (preserves_freeElement l id msg) (kpres_freeElement l id msg) fun _ => kpres_pure _
  have hCp : ∀ a b, Preserves (forIn (m := BM) [a:b] msg fun i m => do
      let x ← if m.size < 1088 then Builder.copy ((bitSelf.getD i none).getD NONE) else pure ((bitSelf.getD i none).getD NONE)
      pure (ForInStep.yield (m.push (.v x)))) ∧
      KPreserves (forIn (m := BM) [a:b] msg fun i m => do
      let x ← if m.size < 1088 then Builder.copy ((bitSelf.getD i none).getD NONE) else pure ((bitSelf.getD i none).getD NONE)
      pure (ForInStep.yield (m.push (.v x)))) := fun a b =>
    ⟨preserves_forIn_range _ _ _ fun _ _ => by
       split_ifs
       · exact preserves_bind (preserves_copy _) fun _ => preserves_pure _
       · exact preserves_bind (preserves_pure _) fun _ => preserves_pure _,
     kpres_forIn_range _ _ _
       (fun _ _ => by
         split_ifs
         · exact preserves_bind (preserves_copy _) fun _ => preserves_pure _
         · exact preserves_bind (preserves_pure _) fun _ => preserves_pure _)
       (fun _ _ => by
         split_ifs
         · exact kpres_bind (preserves_copy _) (kpres_copy _) fun _ => kpres_pure _
         · exact kpres_bind (preserves_pure _) (kpres_pure _) fun _ => kpres_pure _)⟩
  split
  · exact kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ => kpres_bind (hCp _ _).1 (hCp _ _).2 fun _ => kpres_pure _
  · exact kpres_pure _
  · exact kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ => kpres_pure _
  · next _ id _ =>
    cases g.getD id default with
    | const _ _ _ => exact kpres_pure _
    | input _ _ => exact kpres_ite (kpres_bind (hCp _ _).1 (hCp _ _).2 fun _ => kpres_pure _) (hFE id)
    | _ => exact hFE id
  · exact kpres_throw _

private theorem ks_claimWordBody (g : Array Node) (hashed : Array Bool) (bitSelf : Array (Option Val))
    (limbs : Array (Option (Array Val))) (words : List Word) (k : ℕ)
    (st : Array Bit × Array (ℕ × Array Val × Array Val × Array Val)) :
    KSUnchanged (claimWordBody g hashed bitSelf limbs words k st) := by
  rcases st with ⟨msg, frees⟩; unfold claimWordBody; dsimp only
  have hFE : ∀ id, KSUnchanged (do
      let l ← match limbs.getD id none with | some l => pure l | none => throw "a claim's element has limbs"
      let (msg', fr) ← Builder.freeElement l id msg
      pure (ForInStep.yield (msg', frees.push fr))) := fun id => by
    cases limbs.getD id none with
    | none => exact ks_bind (ks_throw _) fun l => ks_bind (ks_freeElement l id msg) fun _ => ks_pure _
    | some l => exact ks_bind (ks_pure l) fun l => ks_bind (ks_freeElement l id msg) fun _ => ks_pure _
  have hCp : ∀ a b, KSUnchanged (forIn (m := BM) [a:b] msg fun i m => do
      let x ← if m.size < 1088 then Builder.copy ((bitSelf.getD i none).getD NONE) else pure ((bitSelf.getD i none).getD NONE)
      pure (ForInStep.yield (m.push (.v x)))) := fun a b =>
    ks_forIn_range fun _ _ => by
      split_ifs
      · exact ks_bind (ks_copy _) fun _ => ks_pure _
      · exact ks_bind (ks_pure _) fun _ => ks_pure _
  split
  · exact ks_bind (ks_need _ _) fun _ => ks_bind (hCp _ _) fun _ => ks_pure _
  · exact ks_pure _
  · exact ks_bind (ks_need _ _) fun _ => ks_pure _
  · next _ id _ =>
    cases g.getD id default with
    | const _ _ _ => exact ks_pure _
    | input _ _ => exact ks_ite (ks_bind (hCp _ _) fun _ => ks_pure _) (hFE id)
    | _ => exact hFE id
  · exact ks_throw _

private theorem preserves_claimBody (g : Array Node) (hashed : Array Bool) (callWords : List (List Word))
    (hashedClaims : List ℕ) (bitSelf : Array (Option Val)) (limbs : Array (Option (Array Val)))
    (j : ℕ) (claims : Array ClaimT) :
    Preserves (claimBody g hashed callWords hashedClaims bitSelf limbs j claims) := by
  unfold claimBody
  exact preserves_bind (preserves_need _ _) fun _ =>
    preserves_bind (preserves_forIn_range _ _ _ (preserves_claimWordBody g hashed bitSelf limbs _)) fun _ =>
    preserves_bind (preserves_need _ _) fun _ =>
    preserves_bind (preserves_keccak256 _) fun _ =>
    preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_pack _) fun _ => preserves_pure _) fun _ =>
    preserves_bind (preserves_portOf _ _) fun _ => preserves_pure _

private theorem kpres_claimBody (g : Array Node) (hashed : Array Bool) (callWords : List (List Word))
    (hashedClaims : List ℕ) (bitSelf : Array (Option Val)) (limbs : Array (Option (Array Val)))
    (j : ℕ) (claims : Array ClaimT) :
    KPreserves (claimBody g hashed callWords hashedClaims bitSelf limbs j claims) := by
  unfold claimBody
  exact kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ =>
    kpres_bind (preserves_forIn_range _ _ _ (preserves_claimWordBody g hashed bitSelf limbs _))
      (kpres_forIn_range _ _ _ (preserves_claimWordBody g hashed bitSelf limbs _) (kpres_claimWordBody g hashed bitSelf limbs _)) fun _ =>
    kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ =>
    kpres_bind (preserves_keccak256 _) (kpres_keccak256 _) fun _ =>
    kpres_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_pack _) fun _ => preserves_pure _)
      (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind (preserves_pack _) fun _ => preserves_pure _)
        (fun _ _ => kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_pure _)) fun _ =>
    kpres_bind (preserves_portOf _ _) (kpres_portOf _ _) fun _ => kpres_pure _

private theorem preserves_phaseClaims (g : Array Node) (hashed : Array Bool) (callWords : List (List Word))
    (hashedClaims : List ℕ) (bitSelf : Array (Option Val)) (limbs : Array (Option (Array Val))) :
    Preserves (phaseClaims g hashed callWords hashedClaims bitSelf limbs) :=
  preserves_forIn_range _ _ _ (preserves_claimBody g hashed callWords hashedClaims bitSelf limbs)

private theorem kpres_phaseClaims (g : Array Node) (hashed : Array Bool) (callWords : List (List Word))
    (hashedClaims : List ℕ) (bitSelf : Array (Option Val)) (limbs : Array (Option (Array Val))) :
    KPreserves (phaseClaims g hashed callWords hashedClaims bitSelf limbs) :=
  kpres_forIn_range _ _ _ (preserves_claimBody g hashed callWords hashedClaims bitSelf limbs)
    (kpres_claimBody g hashed callWords hashedClaims bitSelf limbs)

private theorem preserves_phasePorts (g : Array Node) (hashed : Array Bool) (bitSelf : Array (Option Val))
    (limbs : Array (Option (Array Val))) (statementLimb : Array Val) (zero rootsAt : List ℕ)
    (callWords : List (List Word)) (hashedClaims : List ℕ) :
    Preserves (phasePorts g hashed bitSelf limbs statementLimb zero rootsAt callWords hashedClaims) := by
  unfold phasePorts
  have hAfterPad : Preserves (do
      Builder.portOf statementLimb .statement
      let encoded := (List.range callWords.length).filter fun ci => !hashedClaims.contains ci
      let mut rootOf : List (ℕ × ℕ) := []
      let mut nRoots := 0
      let mut rootLimbs : Array (Array Val) := #[]
      let streamBit := fun (i : ℕ) => (bitSelf.getD i none).getD NONE
      for at_ in rootsAt do
        need ((List.range 32).all fun i => hashed.getD (at_ + i) false) "a root is hashed"
        let mut rl : Array Val := #[]
        for first in [24, 16, 8, 0] do
          rl := rl.push (← Builder.pack (beBits streamBit (at_ + first) 8))
        rootOf := rootOf ++ [(at_, nRoots)]
        rootLimbs := rootLimbs.push rl
        Builder.portOf rl (.root nRoots)
        nRoots := nRoots + 1
      let mut elementNodes : Array ℕ := #[]
      let mut circuitCalls : List (List CallWord) := []
      for call in encoded.map fun ci => callWords.getD ci [] do
        let mut words : List CallWord := []
        let mut k := 0
        for w in call do
          let cw ← match w with
            | .const bytes => pure (CallWord.const bytes)
            | .stream at_ => match rootOf.lookup at_ with
              | some i => pure (CallWord.root i)
              | none => throw "a stream word that is no root"
            | .node id =>
              match g.getD id default, pairCoordinate g id with
              | .const c0 c1 c2, _ => pure (CallWord.const (elementWord (F192.new c0 c1 c2)))
              | _, some (z, coordinate) => do
                let e ← match elementNodes.findIdx? (· == z) with
                  | some e => pure e
                  | none => do elementNodes := elementNodes.push z; pure (elementNodes.size - 1)
                pure (CallWord.pair e coordinate)
              | _, none => do
                let e ← match elementNodes.findIdx? (· == id) with
                  | some e => pure e
                  | none => do elementNodes := elementNodes.push id; pure (elementNodes.size - 1)
                pure (CallWord.element e)
          words := words ++ [cw]
          k := k + 1
        circuitCalls := circuitCalls ++ [words]
      for e in [0:elementNodes.size] do
        Builder.portOf ((limbs.getD (elementNodes.getD e 0) none).getD #[]) (.element e)
      let narrow := (List.range elementNodes.size).filter fun e => match g.getD (elementNodes.getD e 0) default with
        | .narrow _ => true
        | _ => false
      modify fun s => { s with calls := circuitCalls, hashed := hashedClaims, narrow := narrow }
      return (rootLimbs, elementNodes)) :=
    preserves_bind (preserves_portOf _ _) fun _ =>
    preserves_bind (preserves_forIn_list _ _ _ fun _ _ _ => preserves_bind (preserves_need _ _) fun _ => preserves_bind (preserves_forIn_list _ _ _ fun _ _ _ => preserves_bind (preserves_pack _) fun _ => preserves_pure _) fun _ => preserves_bind (preserves_portOf _ _) fun _ => preserves_pure _) fun rt =>
    preserves_bind (preserves_forIn_list _ _ _ fun _ _ _ => preserves_bind (preserves_forIn_list _ _ _ fun w _ _ => by
      cases w with
      | const _ => dsimp only; exact preserves_bind (preserves_pure _) fun _ => preserves_pure _
      | stream _ => dsimp only; split <;> first | exact preserves_bind (preserves_pure _) fun _ => preserves_pure _ | exact preserves_bind (preserves_throw _) fun _ => preserves_pure _
      | node _ =>
        dsimp only; split
        · exact preserves_bind (preserves_pure _) fun _ => preserves_pure _
        · split <;> exact preserves_bind (preserves_pure _) fun _ => preserves_bind (preserves_pure _) fun _ => preserves_pure _
        · split <;> exact preserves_bind (preserves_pure _) fun _ => preserves_bind (preserves_pure _) fun _ => preserves_pure _) fun _ => preserves_pure _) fun _ =>
    preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_portOf _ _) fun _ => preserves_pure _) fun _ =>
    preserves_bind (preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ hI => { hI with }) (fun s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h]) (fun _ => rfl) (fun _ => rfl)) fun _ => preserves_pure _
  exact preserves_bind (preserves_forIn_list _ _ _ fun id _ _ => by cases g.getD id default <;> first | exact preserves_bind (preserves_need _ _) fun _ => preserves_pure _ | exact preserves_bind (preserves_portOf _ _) fun _ => preserves_pure _) fun _ =>
    preserves_ite
      (preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_fresh 0) fun _ => preserves_bind (preserves_fresh 0) fun _ => preserves_bind (preserves_fresh 0) fun _ => preserves_bind (preserves_portOf _ _) fun _ => preserves_pure _) fun _ => hAfterPad)
      hAfterPad

private theorem kpres_phasePorts (g : Array Node) (hashed : Array Bool) (bitSelf : Array (Option Val))
    (limbs : Array (Option (Array Val))) (statementLimb : Array Val) (zero rootsAt : List ℕ)
    (callWords : List (List Word)) (hashedClaims : List ℕ) :
    KPreserves (phasePorts g hashed bitSelf limbs statementLimb zero rootsAt callWords hashedClaims) := by
  unfold phasePorts
  have hWP : ∀ (rt : List (ℕ × ℕ)) (w : Word) (st : Array ℕ × List CallWord × ℕ),
      Preserves (do
        let mut elementNodes := st.1; let mut words := st.2.1; let mut k := st.2.2
        let cw ← match w with
          | .const bytes => pure (CallWord.const bytes)
          | .stream at_ => match rt.lookup at_ with | some i => pure (CallWord.root i) | none => throw "a stream word that is no root"
          | .node id =>
            match g.getD id default, pairCoordinate g id with
            | .const c0 c1 c2, _ => pure (CallWord.const (elementWord (F192.new c0 c1 c2)))
            | _, some (z, coordinate) => do
              let e ← match elementNodes.findIdx? (· == z) with | some e => pure e | none => do elementNodes := elementNodes.push z; pure (elementNodes.size - 1)
              pure (CallWord.pair e coordinate)
            | _, none => do
              let e ← match elementNodes.findIdx? (· == id) with | some e => pure e | none => do elementNodes := elementNodes.push id; pure (elementNodes.size - 1)
              pure (CallWord.element e)
        words := words ++ [cw]; k := k + 1; pure (ForInStep.yield (elementNodes, words, k))) := fun rt w _ => by
    cases w with
    | const _ => dsimp only; exact preserves_bind (preserves_pure _) fun _ => preserves_pure _
    | stream _ => dsimp only; split <;> first | exact preserves_bind (preserves_pure _) fun _ => preserves_pure _ | exact preserves_bind (preserves_throw _) fun _ => preserves_pure _
    | node _ =>
      dsimp only; split
      · exact preserves_bind (preserves_pure _) fun _ => preserves_pure _
      · split <;> exact preserves_bind (preserves_pure _) fun _ => preserves_bind (preserves_pure _) fun _ => preserves_pure _
      · split <;> exact preserves_bind (preserves_pure _) fun _ => preserves_bind (preserves_pure _) fun _ => preserves_pure _
  have hWKP : ∀ (rt : List (ℕ × ℕ)) (w : Word) (st : Array ℕ × List CallWord × ℕ),
      KPreserves (do
        let mut elementNodes := st.1; let mut words := st.2.1; let mut k := st.2.2
        let cw ← match w with
          | .const bytes => pure (CallWord.const bytes)
          | .stream at_ => match rt.lookup at_ with | some i => pure (CallWord.root i) | none => throw "a stream word that is no root"
          | .node id =>
            match g.getD id default, pairCoordinate g id with
            | .const c0 c1 c2, _ => pure (CallWord.const (elementWord (F192.new c0 c1 c2)))
            | _, some (z, coordinate) => do
              let e ← match elementNodes.findIdx? (· == z) with | some e => pure e | none => do elementNodes := elementNodes.push z; pure (elementNodes.size - 1)
              pure (CallWord.pair e coordinate)
            | _, none => do
              let e ← match elementNodes.findIdx? (· == id) with | some e => pure e | none => do elementNodes := elementNodes.push id; pure (elementNodes.size - 1)
              pure (CallWord.element e)
        words := words ++ [cw]; k := k + 1; pure (ForInStep.yield (elementNodes, words, k))) := fun rt w _ => by
    cases w with
    | const _ => dsimp only; exact kpres_bind (preserves_pure _) (kpres_pure _) fun _ => kpres_pure _
    | stream _ => dsimp only; split <;> first | exact kpres_bind (preserves_pure _) (kpres_pure _) fun _ => kpres_pure _ | exact kpres_bind (preserves_throw _) (kpres_throw _) fun _ => kpres_pure _
    | node _ =>
      dsimp only; split
      · exact kpres_bind (preserves_pure _) (kpres_pure _) fun _ => kpres_pure _
      · split <;> exact kpres_bind (preserves_pure _) (kpres_pure _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => kpres_pure _
      · split <;> exact kpres_bind (preserves_pure _) (kpres_pure _) fun _ => kpres_bind (preserves_pure _) (kpres_pure _) fun _ => kpres_pure _
  have hAfterPad : KPreserves (do
      Builder.portOf statementLimb .statement
      let encoded := (List.range callWords.length).filter fun ci => !hashedClaims.contains ci
      let mut rootOf : List (ℕ × ℕ) := []
      let mut nRoots := 0
      let mut rootLimbs : Array (Array Val) := #[]
      let streamBit := fun (i : ℕ) => (bitSelf.getD i none).getD NONE
      for at_ in rootsAt do
        need ((List.range 32).all fun i => hashed.getD (at_ + i) false) "a root is hashed"
        let mut rl : Array Val := #[]
        for first in [24, 16, 8, 0] do
          rl := rl.push (← Builder.pack (beBits streamBit (at_ + first) 8))
        rootOf := rootOf ++ [(at_, nRoots)]
        rootLimbs := rootLimbs.push rl
        Builder.portOf rl (.root nRoots)
        nRoots := nRoots + 1
      let mut elementNodes : Array ℕ := #[]
      let mut circuitCalls : List (List CallWord) := []
      for call in encoded.map fun ci => callWords.getD ci [] do
        let mut words : List CallWord := []
        let mut k := 0
        for w in call do
          let cw ← match w with
            | .const bytes => pure (CallWord.const bytes)
            | .stream at_ => match rootOf.lookup at_ with
              | some i => pure (CallWord.root i)
              | none => throw "a stream word that is no root"
            | .node id =>
              match g.getD id default, pairCoordinate g id with
              | .const c0 c1 c2, _ => pure (CallWord.const (elementWord (F192.new c0 c1 c2)))
              | _, some (z, coordinate) => do
                let e ← match elementNodes.findIdx? (· == z) with
                  | some e => pure e
                  | none => do elementNodes := elementNodes.push z; pure (elementNodes.size - 1)
                pure (CallWord.pair e coordinate)
              | _, none => do
                let e ← match elementNodes.findIdx? (· == id) with
                  | some e => pure e
                  | none => do elementNodes := elementNodes.push id; pure (elementNodes.size - 1)
                pure (CallWord.element e)
          words := words ++ [cw]
          k := k + 1
        circuitCalls := circuitCalls ++ [words]
      for e in [0:elementNodes.size] do
        Builder.portOf ((limbs.getD (elementNodes.getD e 0) none).getD #[]) (.element e)
      let narrow := (List.range elementNodes.size).filter fun e => match g.getD (elementNodes.getD e 0) default with
        | .narrow _ => true
        | _ => false
      modify fun s => { s with calls := circuitCalls, hashed := hashedClaims, narrow := narrow }
      return (rootLimbs, elementNodes)) :=
    kpres_bind (preserves_portOf _ _) (kpres_portOf _ _) fun _ =>
    kpres_bind
      (preserves_forIn_list _ _ _ fun _ _ _ => preserves_bind (preserves_need _ _) fun _ => preserves_bind (preserves_forIn_list _ _ _ fun _ _ _ => preserves_bind (preserves_pack _) fun _ => preserves_pure _) fun _ => preserves_bind (preserves_portOf _ _) fun _ => preserves_pure _)
      (kpres_forIn_list _ _ _
        (fun _ _ _ => preserves_bind (preserves_need _ _) fun _ => preserves_bind (preserves_forIn_list _ _ _ fun _ _ _ => preserves_bind (preserves_pack _) fun _ => preserves_pure _) fun _ => preserves_bind (preserves_portOf _ _) fun _ => preserves_pure _)
        (fun _ _ _ => kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ =>
          kpres_bind (preserves_forIn_list _ _ _ fun _ _ _ => preserves_bind (preserves_pack _) fun _ => preserves_pure _)
            (kpres_forIn_list _ _ _ (fun _ _ _ => preserves_bind (preserves_pack _) fun _ => preserves_pure _) (fun _ _ _ => kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_pure _)) fun _ =>
          kpres_bind (preserves_portOf _ _) (kpres_portOf _ _) fun _ => kpres_pure _)) fun rt =>
    kpres_bind
      (preserves_forIn_list _ _ _ fun _ _ _ => preserves_bind (preserves_forIn_list _ _ _ fun w _ st => hWP rt.1 w st) fun _ => preserves_pure _)
      (kpres_forIn_list _ _ _
        (fun _ _ _ => preserves_bind (preserves_forIn_list _ _ _ fun w _ st => hWP rt.1 w st) fun _ => preserves_pure _)
        (fun _ _ _ => kpres_bind (preserves_forIn_list _ _ _ fun w _ st => hWP rt.1 w st) (kpres_forIn_list _ _ _ (fun w _ st => hWP rt.1 w st) (fun w _ st => hWKP rt.1 w st)) fun _ => kpres_pure _)) fun _ =>
    kpres_bind
      (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_portOf _ _) fun _ => preserves_pure _)
      (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind (preserves_portOf _ _) fun _ => preserves_pure _) (fun _ _ => kpres_bind (preserves_portOf _ _) (kpres_portOf _ _) fun _ => kpres_pure _)) fun _ =>
    kpres_bind
      (preserves_modify_skel _ (fun _ => Nat.le_refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ hI => { hI with }) (fun s1 s2 h => by cases s1; cases s2; simp only [St.skel, St.mk.injEq] at h ⊢; simp [h]) (fun _ => rfl) (fun _ => rfl))
      (kpres_modify_meta _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ => kpres_pure _
  exact kpres_bind
    (preserves_forIn_list _ _ _ fun id _ _ => by cases g.getD id default <;> first | exact preserves_bind (preserves_need _ _) fun _ => preserves_pure _ | exact preserves_bind (preserves_portOf _ _) fun _ => preserves_pure _)
    (kpres_forIn_list _ _ _ (fun id _ _ => by cases g.getD id default <;> first | exact preserves_bind (preserves_need _ _) fun _ => preserves_pure _ | exact preserves_bind (preserves_portOf _ _) fun _ => preserves_pure _)
      (fun id _ _ => by cases g.getD id default <;> first | exact kpres_bind (preserves_need _ _) (kpres_need _ _) fun _ => kpres_pure _ | exact kpres_bind (preserves_portOf _ _) (kpres_portOf _ _) fun _ => kpres_pure _)) fun _ =>
    kpres_ite
      (kpres_bind
        (preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_fresh 0) fun _ => preserves_bind (preserves_fresh 0) fun _ => preserves_bind (preserves_fresh 0) fun _ => preserves_bind (preserves_portOf _ _) fun _ => preserves_pure _)
        (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind (preserves_fresh 0) fun _ => preserves_bind (preserves_fresh 0) fun _ => preserves_bind (preserves_fresh 0) fun _ => preserves_bind (preserves_portOf _ _) fun _ => preserves_pure _) (fun _ _ => kpres_bind (preserves_fresh 0) (kpres_fresh 0) fun _ => kpres_bind (preserves_fresh 0) (kpres_fresh 0) fun _ => kpres_bind (preserves_fresh 0) (kpres_fresh 0) fun _ => kpres_bind (preserves_portOf _ _) (kpres_portOf _ _) fun _ => kpres_pure _))
        fun _ => hAfterPad)
      hAfterPad

private theorem ks_phasePorts (g : Array Node) (hashed : Array Bool) (bitSelf : Array (Option Val))
    (limbs : Array (Option (Array Val))) (statementLimb : Array Val) (zero rootsAt : List ℕ)
    (callWords : List (List Word)) (hashedClaims : List ℕ) :
    KSUnchanged (phasePorts g hashed bitSelf limbs statementLimb zero rootsAt callWords hashedClaims) := by
  unfold phasePorts
  have hAfterPad : KSUnchanged (do
      Builder.portOf statementLimb .statement
      let encoded := (List.range callWords.length).filter fun ci => !hashedClaims.contains ci
      let mut rootOf : List (ℕ × ℕ) := []
      let mut nRoots := 0
      let mut rootLimbs : Array (Array Val) := #[]
      let streamBit := fun (i : ℕ) => (bitSelf.getD i none).getD NONE
      for at_ in rootsAt do
        need ((List.range 32).all fun i => hashed.getD (at_ + i) false) "a root is hashed"
        let mut rl : Array Val := #[]
        for first in [24, 16, 8, 0] do
          rl := rl.push (← Builder.pack (beBits streamBit (at_ + first) 8))
        rootOf := rootOf ++ [(at_, nRoots)]
        rootLimbs := rootLimbs.push rl
        Builder.portOf rl (.root nRoots)
        nRoots := nRoots + 1
      let mut elementNodes : Array ℕ := #[]
      let mut circuitCalls : List (List CallWord) := []
      for call in encoded.map fun ci => callWords.getD ci [] do
        let mut words : List CallWord := []
        let mut k := 0
        for w in call do
          let cw ← match w with
            | .const bytes => pure (CallWord.const bytes)
            | .stream at_ => match rootOf.lookup at_ with
              | some i => pure (CallWord.root i)
              | none => throw "a stream word that is no root"
            | .node id =>
              match g.getD id default, pairCoordinate g id with
              | .const c0 c1 c2, _ => pure (CallWord.const (elementWord (F192.new c0 c1 c2)))
              | _, some (z, coordinate) => do
                let e ← match elementNodes.findIdx? (· == z) with
                  | some e => pure e
                  | none => do elementNodes := elementNodes.push z; pure (elementNodes.size - 1)
                pure (CallWord.pair e coordinate)
              | _, none => do
                let e ← match elementNodes.findIdx? (· == id) with
                  | some e => pure e
                  | none => do elementNodes := elementNodes.push id; pure (elementNodes.size - 1)
                pure (CallWord.element e)
          words := words ++ [cw]
          k := k + 1
        circuitCalls := circuitCalls ++ [words]
      for e in [0:elementNodes.size] do
        Builder.portOf ((limbs.getD (elementNodes.getD e 0) none).getD #[]) (.element e)
      let narrow := (List.range elementNodes.size).filter fun e => match g.getD (elementNodes.getD e 0) default with
        | .narrow _ => true
        | _ => false
      modify fun s => { s with calls := circuitCalls, hashed := hashedClaims, narrow := narrow }
      return (rootLimbs, elementNodes)) :=
    ks_bind (ks_portOf _ _) fun _ =>
    ks_bind (ks_forIn_list fun _ _ => ks_bind (ks_need _ _) fun _ => ks_bind (ks_forIn_list fun _ _ => ks_bind (ks_pack _) fun _ => ks_pure _) fun _ => ks_bind (ks_portOf _ _) fun _ => ks_pure _) fun rt =>
    ks_bind (ks_forIn_list fun _ _ => ks_bind (ks_forIn_list fun w _ => by
      cases w with
      | const _ => dsimp only; exact ks_bind (ks_pure _) fun _ => ks_pure _
      | stream _ => dsimp only; split <;> first | exact ks_bind (ks_pure _) fun _ => ks_pure _ | exact ks_bind (ks_throw _) fun _ => ks_pure _
      | node _ =>
        dsimp only; split
        · exact ks_bind (ks_pure _) fun _ => ks_pure _
        · split <;> exact ks_bind (ks_pure _) fun _ => ks_bind (ks_pure _) fun _ => ks_pure _
        · split <;> exact ks_bind (ks_pure _) fun _ => ks_bind (ks_pure _) fun _ => ks_pure _) fun _ => ks_pure _) fun _ =>
    ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_portOf _ _) fun _ => ks_pure _) fun _ =>
    ks_bind (ks_modify (fun _ => rfl) (fun _ => rfl)) fun _ => ks_pure _
  exact ks_bind (ks_forIn_list fun id _ => by cases g.getD id default <;> first | exact ks_bind (ks_need _ _) fun _ => ks_pure _ | exact ks_bind (ks_portOf _ _) fun _ => ks_pure _) fun _ =>
    ks_ite
      (ks_bind (ks_forIn_range fun _ _ => ks_bind (ks_fresh 0) fun _ => ks_bind (ks_fresh 0) fun _ => ks_bind (ks_fresh 0) fun _ => ks_bind (ks_portOf _ _) fun _ => ks_pure _) fun _ => hAfterPad)
      hAfterPad

/-! ## Phase specifications -/

private theorem preSeed_init_spec {s : St} (h : phaseInit.run { logWidth := 4 } = .ok ((), s)) :
    Inv [] s ∧ KLive s ∧ RegionsKnown s ∧ s.packZero = none ∧
    s.sponges.size = 0 ∧ s.keccaks.size = 0 ∧
    (∀ p, s.cell.getD p NONE ≠ NONE → s.cell.getD p NONE < s.producer.size) := by
  unfold phaseInit at h; rw [bm_run_bind] at h
  cases h0 : Builder.initD16.run { logWidth := 4 } with
  | error _ => rw [h0] at h; cases h
  | ok p0 =>
    rw [h0] at h; dsimp only at h
    obtain ⟨hI0, _, hpr0, hsp0⟩ := initD16_establishes_inv h0
    have hK0 := kLive_initD16 h0
    obtain ⟨hRK0, hpz0, hcel0⟩ := initD16_regionsKnown h0
    have hkk0 : p0.2.keccaks.size = 0 := by
      unfold Builder.initD16 Builder.region Builder.width at h0
      simp only [bm_run_bind, bm_run_get, bm_run_need, bm_run_modify, bm_run_pure,
        k0Roles_size, k1Roles_size, kdRoles_size, kprepRoles_size] at h0
      simp [List.lookup] at h0; rcases h0 with ⟨_, rfl⟩; rfl
    have hTailPres : Preserves (do Builder.initXors; Builder.initBools; Builder.initPacker; Builder.initArith; Builder.initPorts; Builder.initCopies) :=
      preserves_bind preserves_initXors fun _ => preserves_bind preserves_initBools fun _ =>
      preserves_bind preserves_initPacker fun _ => preserves_bind preserves_initArith fun _ =>
      preserves_bind preserves_initPorts fun _ => preserves_initCopies
    have hTailKPres : KPreserves (do Builder.initXors; Builder.initBools; Builder.initPacker; Builder.initArith; Builder.initPorts; Builder.initCopies) :=
      kpres_bind preserves_initXors kpres_initXors fun _ =>
      kpres_bind preserves_initBools kpres_initBools fun _ =>
      kpres_bind preserves_initPacker kpres_initPacker fun _ =>
      kpres_bind preserves_initArith kpres_initArith fun _ =>
      kpres_bind preserves_initPorts kpres_initPorts fun _ => kpres_initCopies
    have hTailKS : KSUnchanged (do Builder.initXors; Builder.initBools; Builder.initPacker; Builder.initArith; Builder.initPorts; Builder.initCopies) :=
      ks_bind ks_initXors fun _ => ks_bind ks_initBools fun _ =>
      ks_bind ks_initPacker fun _ => ks_bind ks_initArith fun _ =>
      ks_bind ks_initPorts fun _ => ks_initCopies
    have h6 : SafePost 0 0 p0.2 s ∧ s.packZero = p0.2.packZero ∧ s.cell = p0.2.cell ∧ s.producer.size = 0 := by
      have hp_region : ∀ {nm : String} {rs : Array Formula} {sa : St} {pr : ℕ × St},
          (Builder.region nm rs).run sa = .ok pr → pr.2.producer = sa.producer := by
        intro nm rs sa pr hr; unfold Builder.region Builder.width at hr
        rw [bm_run_bind, bm_run_bind, bm_run_get] at hr; dsimp only at hr
        rw [bm_run_pure] at hr; dsimp only at hr; rw [bm_run_bind_need] at hr; split at hr
        · rw [bm_run_bind, bm_run_get] at hr; dsimp only at hr
          cases hl : sa.regionIndex.lookup nm with
          | some _ =>
            rw [hl] at hr; dsimp only at hr; rw [bm_run_bind_need] at hr; split at hr
            · simp only [bm_run_pure, Except.ok.injEq] at hr; rw [← hr]
            · cases hr
          | none => rw [hl] at hr; dsimp only at hr; simp only [bm_run_bind, bm_run_modify, bm_run_pure, Except.ok.injEq] at hr; rw [← hr]
        · cases hr
      rw [bm_run_bind] at h; cases h1 : Builder.initXors.run p0.2 with | error _ => rw [h1] at h; cases h | ok p1 =>
      rw [h1] at h; dsimp only at h; rw [bm_run_bind] at h
      obtain ⟨sp1, pz1, cl1⟩ := safePost_initXors (lo := 0) (hi := 0) hI0.logW h1
      cases h2 : Builder.initBools.run p1.2 with | error _ => rw [h2] at h; cases h | ok p2 =>
      rw [h2] at h; dsimp only at h; rw [bm_run_bind] at h
      obtain ⟨sp2, pz2, cl2⟩ := safePost_initBools (lo := 0) (hi := 0) (sp1.logEq.trans hI0.logW) h2
      cases h3 : Builder.initPacker.run p2.2 with | error _ => rw [h3] at h; cases h | ok p3 =>
      rw [h3] at h; dsimp only at h; rw [bm_run_bind] at h
      obtain ⟨sp3, pz3, cl3⟩ := safePost_initPacker (lo := 0) (hi := 0) (sp2.logEq.trans (sp1.logEq.trans hI0.logW)) h3
      cases h4 : Builder.initArith.run p3.2 with | error _ => rw [h4] at h; cases h | ok p4 =>
      rw [h4] at h; dsimp only at h; rw [bm_run_bind] at h
      obtain ⟨sp4, pz4, cl4⟩ := safePost_initArith (lo := 0) (hi := 0) (sp3.logEq.trans (sp2.logEq.trans (sp1.logEq.trans hI0.logW))) h4
      cases h5 : Builder.initPorts.run p4.2 with | error _ => rw [h5] at h; cases h | ok p5 =>
      rw [h5] at h; dsimp only at h
      obtain ⟨sp5, pz5, cl5⟩ := safePost_initPorts (lo := 0) (hi := 0) (sp4.logEq.trans (sp3.logEq.trans (sp2.logEq.trans (sp1.logEq.trans hI0.logW)))) h5
      obtain ⟨sp6, pz6, cl6⟩ := safePost_initCopies (lo := 0) (hi := 0) (sp5.logEq.trans (sp4.logEq.trans (sp3.logEq.trans (sp2.logEq.trans (sp1.logEq.trans hI0.logW))))) h
      have h1p : p1.2.producer = p0.2.producer := by
        unfold Builder.initXors Builder.width at h1; simp only [bm_run_bind, bm_run_get, bm_run_pure] at h1
        cases hr : (Builder.region _ _).run p0.2 with | error _ => rw [hr] at h1; cases h1 | ok pr =>
        rw [hr] at h1; simp only [bm_run_modify, Except.ok.injEq] at h1; rw [← h1]; exact hp_region hr
      have h2p : p2.2.producer = p1.2.producer := by
        unfold Builder.initBools Builder.width at h2; simp only [bm_run_bind, bm_run_get, bm_run_pure] at h2
        cases hr : (Builder.region _ _).run p1.2 with | error _ => rw [hr] at h2; cases h2 | ok pr =>
        rw [hr] at h2; simp only [bm_run_modify, Except.ok.injEq] at h2; rw [← h2]; exact hp_region hr
      have h3p : p3.2.producer = p2.2.producer := by
        unfold Builder.initPacker Builder.width at h3; simp only [bm_run_bind, bm_run_get, bm_run_pure] at h3
        cases hr1 : (Builder.region _ _).run p2.2 with | error _ => rw [hr1] at h3; cases h3 | ok pr1 =>
        rw [hr1] at h3; dsimp only at h3
        cases hr2 : (Builder.region _ _).run pr1.2 with | error _ => rw [hr2] at h3; cases h3 | ok pr2 =>
        rw [hr2] at h3; simp only [bm_run_modify, Except.ok.injEq] at h3; rw [← h3]; exact (hp_region hr2).trans (hp_region hr1)
      have h4p : p4.2.producer = p3.2.producer := by
        unfold Builder.initArith Builder.width at h4; simp only [bm_run_bind, bm_run_get, bm_run_pure] at h4
        cases hr1 : (Builder.region _ _).run p3.2 with | error _ => rw [hr1] at h4; cases h4 | ok pr1 =>
        rw [hr1] at h4; dsimp only at h4
        cases hr2 : (Builder.region _ _).run pr1.2 with | error _ => rw [hr2] at h4; cases h4 | ok pr2 =>
        rw [hr2] at h4; dsimp only at h4
        cases hr3 : (Builder.region _ _).run pr2.2 with | error _ => rw [hr3] at h4; cases h4 | ok pr3 =>
        rw [hr3] at h4; dsimp only at h4
        cases hr4 : (Builder.region _ _).run pr3.2 with | error _ => rw [hr4] at h4; cases h4 | ok pr4 =>
        rw [hr4] at h4; simp only [bm_run_modify, Except.ok.injEq] at h4; rw [← h4]
        exact (hp_region hr4).trans ((hp_region hr3).trans ((hp_region hr2).trans (hp_region hr1)))
      have h5p : p5.2.producer = p4.2.producer := by
        unfold Builder.initPorts Builder.width at h5; simp only [bm_run_bind, bm_run_get, bm_run_pure] at h5
        cases hr1 : (Builder.region _ _).run p4.2 with | error _ => rw [hr1] at h5; cases h5 | ok pr1 =>
        rw [hr1] at h5; dsimp only at h5
        cases hr2 : (Builder.region _ _).run pr1.2 with | error _ => rw [hr2] at h5; cases h5 | ok pr2 =>
        rw [hr2] at h5; simp only [bm_run_modify, Except.ok.injEq] at h5; rw [← h5]; exact (hp_region hr2).trans (hp_region hr1)
      have h6p : s.producer = p5.2.producer := by
        unfold Builder.initCopies Builder.width at h; simp only [bm_run_bind, bm_run_get, bm_run_pure] at h
        cases hr : (Builder.region _ _).run p5.2 with | error _ => rw [hr] at h; cases h | ok pr =>
        rw [hr] at h; simp only [bm_run_modify, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hp_region hr
      exact ⟨safePost_trans sp1 (safePost_trans sp2 (safePost_trans sp3 (safePost_trans sp4 (safePost_trans sp5 sp6)))),
        pz6.trans (pz5.trans (pz4.trans (pz3.trans (pz2.trans pz1)))),
        cl6.trans (cl5.trans (cl4.trans (cl3.trans (cl2.trans cl1)))), by rw [h6p, h5p, h4p, h3p, h2p, h1p, hpr0]⟩
    have hlt_s : s.producer.size < NONE := by rw [h6.2.2.2]; decide
    have hIs : Inv [] s := (hTailPres.sim hI0 (stRel_nil_refl _) h hlt_s).choose_spec.2.1
    have hKs : KLive s := hTailKPres.klive hI0 hK0 h hlt_s
    obtain ⟨hkk, hsp⟩ := hTailKS.ks h
    refine ⟨hIs, hKs, regionsKnown_of_safePost hRK0 h6.1, h6.2.1.trans hpz0,
      by rw [hsp, hsp0], by rw [hkk, hkk0], fun p hp => ?_⟩
    rw [h6.2.2.1] at hp; exact absurd (hcel0 p) hp

private theorem preSeed_streamBits_spec (streamLen : ℕ) (hashed firstBlock : Array Bool)
    {s0 s1 : St} {bitSelf bitCopy : Array (Option Val)}
    (hI0 : Inv [] s0) (hK0 : KLive s0) (hRK0 : RegionsKnown s0) (hpz0 : s0.packZero = none)
    (hCell0 : ∀ p, s0.cell.getD p NONE ≠ NONE → s0.cell.getD p NONE < s0.producer.size)
    (h : (phaseStreamBits streamLen hashed firstBlock).run s0 = .ok ((bitSelf, bitCopy), s1))
    (hlt : s1.producer.size < NONE) :
    Inv [] s1 ∧ KLive s1 ∧ RegionsKnown s1 ∧ s1.packZero = none ∧
    s1.keccaks = s0.keccaks ∧ s1.sponges = s0.sponges ∧
    (∀ p, s1.cell.getD p NONE ≠ NONE → s1.cell.getD p NONE < s1.producer.size) ∧
    (∀ k v, bitSelf.getD k none = some v → v < s1.producer.size) ∧
    (∀ k c, bitCopy.getD k none = some c → c < s1.producer.size) := by
  unfold phaseStreamBits at h
  have hP : Preserves (do
      let mut bitSelf : Array (Option Val) := Array.replicate (8 * streamLen) none
      let mut bitCopy : Array (Option Val) := Array.replicate (8 * streamLen) none
      for i in [0:streamLen] do
        if hashed.getD i false then
          for j in [0:8] do
            let (v, c) ← Builder.bitAndCopy
            bitSelf := bitSelf.set! (8 * i + j) (some v)
            if firstBlock.getD i false then bitCopy := bitCopy.set! (8 * i + j) (some c)
      return (bitSelf, bitCopy)) :=
    preserves_bind (preserves_forIn_range _ _ _ fun _ _ =>
      preserves_ite
        (preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind preserves_bitAndCopy fun _ => preserves_ite (preserves_pure _) (preserves_pure _)) fun _ => preserves_pure _)
        (preserves_pure _)) fun _ => preserves_pure _
  have hKP : KPreserves (do
      let mut bitSelf : Array (Option Val) := Array.replicate (8 * streamLen) none
      let mut bitCopy : Array (Option Val) := Array.replicate (8 * streamLen) none
      for i in [0:streamLen] do
        if hashed.getD i false then
          for j in [0:8] do
            let (v, c) ← Builder.bitAndCopy
            bitSelf := bitSelf.set! (8 * i + j) (some v)
            if firstBlock.getD i false then bitCopy := bitCopy.set! (8 * i + j) (some c)
      return (bitSelf, bitCopy)) :=
    kpres_bind
      (preserves_forIn_range _ _ _ fun _ _ =>
        preserves_ite
          (preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind preserves_bitAndCopy fun _ => preserves_ite (preserves_pure _) (preserves_pure _)) fun _ => preserves_pure _)
          (preserves_pure _))
      (kpres_forIn_range _ _ _
        (fun _ _ =>
          preserves_ite
            (preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind preserves_bitAndCopy fun _ => preserves_ite (preserves_pure _) (preserves_pure _)) fun _ => preserves_pure _)
            (preserves_pure _))
        (fun _ _ =>
          kpres_ite
            (kpres_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind preserves_bitAndCopy fun _ => preserves_ite (preserves_pure _) (preserves_pure _))
              (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind preserves_bitAndCopy fun _ => preserves_ite (preserves_pure _) (preserves_pure _))
                (fun _ _ => kpres_bind preserves_bitAndCopy kpres_bitAndCopy fun _ => kpres_ite (kpres_pure _) (kpres_pure _))) fun _ => kpres_pure _)
            (kpres_pure _))) fun _ => kpres_pure _
  have hKS : KSUnchanged (do
      let mut bitSelf : Array (Option Val) := Array.replicate (8 * streamLen) none
      let mut bitCopy : Array (Option Val) := Array.replicate (8 * streamLen) none
      for i in [0:streamLen] do
        if hashed.getD i false then
          for j in [0:8] do
            let (v, c) ← Builder.bitAndCopy
            bitSelf := bitSelf.set! (8 * i + j) (some v)
            if firstBlock.getD i false then bitCopy := bitCopy.set! (8 * i + j) (some c)
      return (bitSelf, bitCopy)) :=
    ks_bind (ks_forIn_range fun _ _ =>
      ks_ite
        (ks_bind (ks_forIn_range fun _ _ => ks_bind ks_bitAndCopy fun _ => ks_ite (ks_pure _) (ks_pure _)) fun _ => ks_pure _)
        (ks_pure _)) fun _ => ks_pure _
  have hI1 : Inv [] s1 := (hP.sim hI0 (stRel_nil_refl _) h hlt).choose_spec.2.1
  have hK1 : KLive s1 := hKP.klive hI0 hK0 h hlt
  obtain ⟨hkk1, hsp1⟩ := hKS.ks h
  rw [bm_run_bind] at h
  cases hl : (forIn (m := BM) [0:streamLen] _ _).run s0 with
  | error _ => rw [hl] at h; cases h
  | ok pl =>
    simp only [hl, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    have hInner : ∀ (i : ℕ) (xs : List ℕ) (bs0 bc0 : Array (Option Val)) {sa sb : St} {bsf bcf : Array (Option Val)},
        (∀ p, sa.cell.getD p NONE ≠ NONE → sa.cell.getD p NONE < sa.producer.size) →
        (∀ k v, bs0.getD k none = some v → v < sa.producer.size) →
        (∀ k c, bc0.getD k none = some c → c < sa.producer.size) →
        (forIn (m := BM) xs (bs0, bc0) fun j p => do
          let mut bs := p.1; let mut bc := p.2
          let (v, c) ← Builder.bitAndCopy
          bs := bs.set! (8 * i + j) (some v)
          if firstBlock.getD i false then bc := bc.set! (8 * i + j) (some c)
          pure (ForInStep.yield (bs, bc))).run sa = .ok ((bsf, bcf), sb) →
        sb.regions = sa.regions ∧ sb.packZero = sa.packZero ∧ sa.producer.size ≤ sb.producer.size ∧
        (∀ p, sb.cell.getD p NONE ≠ NONE → sb.cell.getD p NONE < sb.producer.size) ∧
        (∀ k v, bsf.getD k none = some v → v < sb.producer.size) ∧
        (∀ k c, bcf.getD k none = some c → c < sb.producer.size) := by
      intro i xs; induction xs with
      | nil =>
        intro bs0 bc0 sa sb bsf bcf hcl hbs hbc hr
        simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
        rcases hr with ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl, Nat.le_refl _, hcl, hbs, hbc⟩
      | cons j xs ih =>
        intro bs0 bc0 sa sb bsf bcf hcl hbs hbc hr
        rw [List.forIn_cons, bm_run_bind, bm_run_bind] at hr
        cases hb : Builder.bitAndCopy.run sa with
        | error _ => rw [hb] at hr; cases hr
        | ok pb =>
          rw [hb] at hr; dsimp only at hr
          obtain ⟨hreg, hpz, hle, hv1, hv2, hcl'⟩ := bitAndCopy_pre_spec hcl hb
          have hbs' : ∀ k v, (bs0.set! (8 * i + j) (some pb.1.1)).getD k none = some v → v < pb.2.producer.size := by
            intro k v hk
            by_cases hke : k = 8 * i + j
            · subst hke
              by_cases hlt' : 8 * i + j < bs0.size
              · rw [array_getD_set!_eq _ _ _ _ hlt'] at hk; cases hk; exact hv1
              · simp [Array.getD, hlt'] at hk
            · rw [array_getD_set!_ne _ _ _ _ _ hke] at hk; exact Nat.lt_of_lt_of_le (hbs k v hk) hle
          by_cases hfb : firstBlock.getD i false = true
          · rw [ite_eq_left hfb, bm_run_pure] at hr; dsimp only at hr
            have hbc' : ∀ k c, (bc0.set! (8 * i + j) (some pb.1.2)).getD k none = some c → c < pb.2.producer.size := by
              intro k c hk
              by_cases hke : k = 8 * i + j
              · subst hke
                by_cases hlt' : 8 * i + j < bc0.size
                · rw [array_getD_set!_eq _ _ _ _ hlt'] at hk; cases hk; exact hv2
                · simp [Array.getD, hlt'] at hk
              · rw [array_getD_set!_ne _ _ _ _ _ hke] at hk; exact Nat.lt_of_lt_of_le (hbc k c hk) hle
            obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih _ _ hcl' hbs' hbc' hr
            exact ⟨a1.trans hreg, a2.trans hpz, Nat.le_trans hle a3, a4, a5, a6⟩
          · rw [ite_eq_right hfb, bm_run_pure] at hr; dsimp only at hr
            obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih _ _ hcl' hbs' (fun k c hk => Nat.lt_of_lt_of_le (hbc k c hk) hle) hr
            exact ⟨a1.trans hreg, a2.trans hpz, Nat.le_trans hle a3, a4, a5, a6⟩
    have hOuter : ∀ (xs : List ℕ) (bs0 bc0 : Array (Option Val)) {sa sb : St} {bsf bcf : Array (Option Val)},
        (∀ p, sa.cell.getD p NONE ≠ NONE → sa.cell.getD p NONE < sa.producer.size) →
        (∀ k v, bs0.getD k none = some v → v < sa.producer.size) →
        (∀ k c, bc0.getD k none = some c → c < sa.producer.size) →
        (forIn (m := BM) xs (bs0, bc0) fun i st => do
          if hashed.getD i false then
            let mut bs := st.1; let mut bc := st.2
            for j in [0:8] do
              let (v, c) ← Builder.bitAndCopy
              bs := bs.set! (8 * i + j) (some v)
              if firstBlock.getD i false then bc := bc.set! (8 * i + j) (some c)
            pure (ForInStep.yield (bs, bc))
          else pure (ForInStep.yield st)).run sa = .ok ((bsf, bcf), sb) →
        sb.regions = sa.regions ∧ sb.packZero = sa.packZero ∧ sa.producer.size ≤ sb.producer.size ∧
        (∀ p, sb.cell.getD p NONE ≠ NONE → sb.cell.getD p NONE < sb.producer.size) ∧
        (∀ k v, bsf.getD k none = some v → v < sb.producer.size) ∧
        (∀ k c, bcf.getD k none = some c → c < sb.producer.size) := by
      intro xs; induction xs with
      | nil =>
        intro bs0 bc0 sa sb bsf bcf hcl hbs hbc hr
        simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
        rcases hr with ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl, Nat.le_refl _, hcl, hbs, hbc⟩
      | cons i xs ih =>
        intro bs0 bc0 sa sb bsf bcf hcl hbs hbc hr
        rw [List.forIn_cons, bm_run_bind] at hr
        by_cases hh : hashed.getD i false = true
        · simp only [hh, ↓reduceIte, bm_run_bind] at hr
          cases hi' : (forIn (m := BM) [0:8] (bs0, bc0) _).run sa with
          | error _ => rw [hi'] at hr; cases hr
          | ok pi =>
            rw [hi'] at hr; simp only [bm_run_pure] at hr
            rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hi'
            obtain ⟨r1, pz1, le1, cl1, bs1, bc1⟩ := hInner i _ bs0 bc0 hcl hbs hbc hi'
            obtain ⟨r2, pz2, le2, cl2, bs2, bc2⟩ := ih _ _ cl1 bs1 bc1 hr
            exact ⟨r2.trans r1, pz2.trans pz1, Nat.le_trans le1 le2, cl2, bs2, bc2⟩
        · simp only [hh, Bool.false_eq_true, ↓reduceIte, bm_run_pure] at hr
          exact ih bs0 bc0 hcl hbs hbc hr
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hl
    have hNone : ∀ k v, (Array.replicate (8 * streamLen) (none : Option Val)).getD k none = some v → v < s0.producer.size := by
      intro k v hk; simp [Array.getD] at hk
    obtain ⟨hreg1, hpz1, _, hcl1, hbs1, hbc1⟩ := hOuter _ _ _ hCell0 hNone hNone hl
    exact ⟨hI1, hK1, by rw [RegionsKnown, hreg1]; exact hRK0, hpz1.trans hpz0, hkk1, hsp1, hcl1, hbs1, hbc1⟩

private theorem preSeed_pubBits_spec {s0 s1 : St} {publicSelf publicCopy : Array Val}
    (hI0 : Inv [] s0) (hK0 : KLive s0) (hRK0 : RegionsKnown s0) (hpz0 : s0.packZero = none)
    (hCell0 : ∀ p, s0.cell.getD p NONE ≠ NONE → s0.cell.getD p NONE < s0.producer.size)
    (h : phasePubBits.run s0 = .ok ((publicSelf, publicCopy), s1))
    (hlt : s1.producer.size < NONE) :
    Inv [] s1 ∧ KLive s1 ∧ RegionsKnown s1 ∧ s1.packZero = none ∧
    s0.producer.size ≤ s1.producer.size ∧
    s1.keccaks = s0.keccaks ∧ s1.sponges = s0.sponges ∧
    (∀ p, s1.cell.getD p NONE ≠ NONE → s1.cell.getD p NONE < s1.producer.size) ∧
    publicSelf.size = 256 ∧ publicCopy.size = 256 ∧
    (∀ i < 256, publicSelf.getD i 0 < s1.producer.size) ∧
    (∀ i < 256, publicCopy.getD i 0 < s1.producer.size) := by
  unfold phasePubBits at h
  have hP : Preserves (do
      let mut publicSelf : Array Val := #[]; let mut publicCopy : Array Val := #[]
      for _ in [0:256] do let (v, c) ← Builder.bitAndCopy; publicSelf := publicSelf.push v; publicCopy := publicCopy.push c
      return (publicSelf, publicCopy)) :=
    preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind preserves_bitAndCopy fun _ => preserves_pure _) fun _ => preserves_pure _
  have hKP : KPreserves (do
      let mut publicSelf : Array Val := #[]; let mut publicCopy : Array Val := #[]
      for _ in [0:256] do let (v, c) ← Builder.bitAndCopy; publicSelf := publicSelf.push v; publicCopy := publicCopy.push c
      return (publicSelf, publicCopy)) :=
    kpres_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind preserves_bitAndCopy fun _ => preserves_pure _)
      (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind preserves_bitAndCopy fun _ => preserves_pure _)
        (fun _ _ => kpres_bind preserves_bitAndCopy kpres_bitAndCopy fun _ => kpres_pure _)) fun _ => kpres_pure _
  have hKS : KSUnchanged (do
      let mut publicSelf : Array Val := #[]; let mut publicCopy : Array Val := #[]
      for _ in [0:256] do let (v, c) ← Builder.bitAndCopy; publicSelf := publicSelf.push v; publicCopy := publicCopy.push c
      return (publicSelf, publicCopy)) :=
    ks_bind (ks_forIn_range fun _ _ => ks_bind ks_bitAndCopy fun _ => ks_pure _) fun _ => ks_pure _
  have hI1 : Inv [] s1 := (hP.sim hI0 (stRel_nil_refl _) h hlt).choose_spec.2.1
  have hK1 : KLive s1 := hKP.klive hI0 hK0 h hlt
  obtain ⟨hkk1, hsp1⟩ := hKS.ks h
  rw [bm_run_bind] at h
  cases hl : (forIn (m := BM) [0:256] _ _).run s0 with
  | error _ => rw [hl] at h; cases h
  | ok pl =>
    simp only [hl, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    have hAux : ∀ (xs : List ℕ) (ps0 pc0 : Array Val) {sa sb : St} {psf pcf : Array Val},
        (∀ p, sa.cell.getD p NONE ≠ NONE → sa.cell.getD p NONE < sa.producer.size) →
        (∀ i < ps0.size, ps0.getD i 0 < sa.producer.size) →
        (∀ i < pc0.size, pc0.getD i 0 < sa.producer.size) →
        (forIn (m := BM) xs (ps0, pc0) fun _ st => do let (v, c) ← Builder.bitAndCopy; pure (ForInStep.yield (st.1.push v, st.2.push c))).run sa = .ok ((psf, pcf), sb) →
        sb.regions = sa.regions ∧ sb.packZero = sa.packZero ∧ sa.producer.size ≤ sb.producer.size ∧
        (∀ p, sb.cell.getD p NONE ≠ NONE → sb.cell.getD p NONE < sb.producer.size) ∧
        psf.size = ps0.size + xs.length ∧ pcf.size = pc0.size + xs.length ∧
        (∀ i < psf.size, psf.getD i 0 < sb.producer.size) ∧
        (∀ i < pcf.size, pcf.getD i 0 < sb.producer.size) := by
      intro xs; induction xs with
      | nil =>
        intro ps0 pc0 sa sb psf pcf hcl hps hpc hr
        simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
        rcases hr with ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl, Nat.le_refl _, hcl, by simp, by simp, hps, hpc⟩
      | cons _ xs ih =>
        intro ps0 pc0 sa sb psf pcf hcl hps hpc hr
        rw [List.forIn_cons, bm_run_bind, bm_run_bind] at hr
        cases hb : Builder.bitAndCopy.run sa with
        | error _ => rw [hb] at hr; cases hr
        | ok pb =>
          rw [hb] at hr; simp only [bm_run_pure] at hr
          obtain ⟨hreg, hpz, hle, hv1, hv2, hcl'⟩ := bitAndCopy_pre_spec hcl hb
          have hps' : ∀ i < (ps0.push pb.1.1).size, (ps0.push pb.1.1).getD i 0 < pb.2.producer.size := by
            intro i hi'; rw [Array.size_push] at hi'
            by_cases hlt' : i < ps0.size
            · rw [array_getD_push_lt _ _ _ _ hlt']; exact Nat.lt_of_lt_of_le (hps i hlt') hle
            · have : i = ps0.size := (by omega); subst this; rw [array_getD_push_eq]; exact hv1
          have hpc' : ∀ i < (pc0.push pb.1.2).size, (pc0.push pb.1.2).getD i 0 < pb.2.producer.size := by
            intro i hi'; rw [Array.size_push] at hi'
            by_cases hlt' : i < pc0.size
            · rw [array_getD_push_lt _ _ _ _ hlt']; exact Nat.lt_of_lt_of_le (hpc i hlt') hle
            · have : i = pc0.size := (by omega); subst this; rw [array_getD_push_eq]; exact hv2
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih _ _ hcl' hps' hpc' hr
          exact ⟨a1.trans hreg, a2.trans hpz, Nat.le_trans hle a3, a4,
            by rw [a5, Array.size_push]; simp; omega, by rw [a6, Array.size_push]; simp; omega, a7, a8⟩
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hl
    have hlen : (List.range' ([0:256] : Std.Legacy.Range).start ([0:256] : Std.Legacy.Range).size ([0:256] : Std.Legacy.Range).step).length = 256 := by simp [Std.Legacy.Range.size]
    obtain ⟨hreg, hpz, hle, hcl, hpsSz, hpcSz, hpsLt, hpcLt⟩ := hAux _ #[] #[] hCell0 (fun _ hi => by simp at hi) (fun _ hi => by simp at hi) hl
    rw [hlen] at hpsSz hpcSz; simp at hpsSz hpcSz
    exact ⟨hI1, hK1, by rw [RegionsKnown, hreg]; exact hRK0, hpz.trans hpz0, hle, hkk1, hsp1, hcl,
      hpsSz, hpcSz, fun i hi => hpsLt i (hpsSz ▸ hi), fun i hi => hpcLt i (hpcSz ▸ hi)⟩

private theorem digests_loop_noSeed {g : Array Node} {live : Array Bool} {lanesOf : Array ℕ}
    {bitSelf bitCopy : Array (Option Val)} {publicCopy : Array Val} {iv1 iv2 : List UInt8}
    (hl0 : live.getD 0 false = false)
    (hNoOther : ∀ id, 0 < id → id < g.size → g.getD id default ≠ .seed)
    {s0 s1 : St} {digests rates : Array (Option (Array Val))}
    (h1 : (phaseDigests g live lanesOf bitSelf bitCopy publicCopy iv1).run s0 = .ok ((digests, rates), s1)) :
    (phaseDigests g live lanesOf bitSelf bitCopy publicCopy iv2).run s0 = .ok ((digests, rates), s1) ∧
    (∀ sp ∈ s1.sponges.toList, sp ∈ s0.sponges.toList ∨ sp.message.size = 0 ∨ ∃ v, sp.message.getD 0 .zero = .v v) := by
  have hHashMsg : ∀ (st : Array (Option (Array Val)) × Array (Option (Array Val))) (s f t : ℕ) {sa sb : St} {msg : Array Bit},
      (forIn (m := BM) [f:t] (((st.1.getD s none).getD #[]).map Bit.v) fun i message => do
        let msg' ← forIn (m := BM) [0:8] message fun j message =>
          match bitCopy.getD (8 * i + j) none with
          | some c => pure (ForInStep.yield (message.push (.v c)))
          | none => do
            need ((bitSelf.getD (8 * i + j) none).isSome) "a hashed bit"
            pure (ForInStep.yield (message.push (.v ((bitSelf.getD (8 * i + j) none).getD NONE))))
        pure (ForInStep.yield msg')).run sa = .ok (msg, sb) →
      sb = sa ∧ (msg.size = 0 ∨ ∃ v, msg.getD 0 .zero = .v v) := by
    intro st s f t sa sb msg hr
    have hVOnly : ∀ (xs : List ℕ) (m0 : Array Bit) {sx sy : St} {mf : Array Bit},
        (∀ idx < m0.size, ∃ v, m0.getD idx .zero = .v v) →
        (forIn (m := BM) xs m0 fun i message => do
          let msg' ← forIn (m := BM) [0:8] message fun j message =>
            match bitCopy.getD (8 * i + j) none with
            | some c => pure (ForInStep.yield (message.push (.v c)))
            | none => do
              need ((bitSelf.getD (8 * i + j) none).isSome) "a hashed bit"
              pure (ForInStep.yield (message.push (.v ((bitSelf.getD (8 * i + j) none).getD NONE))))
          pure (ForInStep.yield msg')).run sx = .ok (mf, sy) →
        sy = sx ∧ ∀ idx < mf.size, ∃ v, mf.getD idx .zero = .v v := by
      intro xs; induction xs with
      | nil =>
        intro m0 sx sy mf hm0 h0
        simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h0
        rcases h0 with ⟨rfl, rfl⟩; exact ⟨rfl, hm0⟩
      | cons i xs ih =>
        intro m0 sx sy mf hm0 h0
        rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h0
        have hIn : ∀ (ys : List ℕ) (m1 : Array Bit) {su sv : St} {m2 : Array Bit},
            (∀ idx < m1.size, ∃ v, m1.getD idx .zero = .v v) →
            (forIn (m := BM) ys m1 fun j message =>
              match bitCopy.getD (8 * i + j) none with
              | some c => pure (ForInStep.yield (message.push (.v c)))
              | none => do
                need ((bitSelf.getD (8 * i + j) none).isSome) "a hashed bit"
                pure (ForInStep.yield (message.push (.v ((bitSelf.getD (8 * i + j) none).getD NONE))))).run su = .ok (m2, sv) →
            sv = su ∧ ∀ idx < m2.size, ∃ v, m2.getD idx .zero = .v v := by
          intro ys; induction ys with
          | nil =>
            intro m1 su sv m2 hm1 h1'
            simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1'
            rcases h1' with ⟨rfl, rfl⟩; exact ⟨rfl, hm1⟩
          | cons j ys ihy =>
            intro m1 su sv m2 hm1 h1'
            rw [List.forIn_cons, bm_run_bind] at h1'
            have hPushV : ∀ (v : Val), ∀ idx < (m1.push (.v v)).size, ∃ w, (m1.push (.v v)).getD idx .zero = .v w := by
              intro v idx hidx; rw [Array.size_push] at hidx
              by_cases hlt : idx < m1.size
              · rw [array_getD_push_lt _ _ _ _ hlt]; exact hm1 idx hlt
              · have : idx = m1.size := (by omega); subst this; exact ⟨v, array_getD_push_eq _ _ _⟩
            cases hbc : bitCopy.getD (8 * i + j) none with
            | some c => simp only [hbc, bm_run_pure] at h1'; exact ihy _ (hPushV c) h1'
            | none =>
              rw [hbc] at h1'; dsimp only at h1'; rw [bm_run_bind_need] at h1'
              by_cases his : (bitSelf.getD (8 * i + j) none).isSome = true
              · simp only [his, ↓reduceIte, bm_run_pure] at h1'; exact ihy _ (hPushV _) h1'
              · rw [ite_eq_right his] at h1'; cases h1'
        cases hi' : (forIn (m := BM) [0:8] m0 _).run sx with
        | error _ => rw [hi'] at h0; cases h0
        | ok pi =>
          simp only [hi', bm_run_pure] at h0
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hi'
          obtain ⟨hsu, hm1⟩ := hIn _ m0 hm0 hi'
          subst hsu; exact ih pi.1 hm1 h0
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hr
    obtain ⟨hsb, hall⟩ := hVOnly _ _ (fun idx hidx => by
      simp only [Array.size_map] at hidx
      exact ⟨((st.1.getD s none).getD #[]).getD idx 0, by
        rw [array_getD_eq_getElem _ _ (by simp only [Array.size_map]; exact hidx), array_getD_eq_getElem _ _ hidx, Array.getElem_map]⟩) hr
    refine ⟨hsb, ?_⟩
    by_cases h0 : msg.size = 0
    · exact Or.inl h0
    · exact Or.inr (hall 0 (Nat.pos_of_ne_zero h0))
  have hAux : ∀ (xs : List ℕ) (st0 : Array (Option (Array Val)) × Array (Option (Array Val))) {sa sb : St}
      {stf : Array (Option (Array Val)) × Array (Option (Array Val))},
      (∀ id ∈ xs, id < g.size) →
      (forIn (m := BM) xs st0 (digestBody g live lanesOf bitSelf bitCopy publicCopy iv1)).run sa = .ok (stf, sb) →
      (forIn (m := BM) xs st0 (digestBody g live lanesOf bitSelf bitCopy publicCopy iv2)).run sa = .ok (stf, sb) ∧
      (∀ sp ∈ sb.sponges.toList, sp ∈ sa.sponges.toList ∨ sp.message.size = 0 ∨ ∃ v, sp.message.getD 0 .zero = .v v) := by
    intro xs; induction xs with
    | nil =>
      intro st0 sa sb stf _ hr
      simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩; exact ⟨rfl, fun _ h => Or.inl h⟩
    | cons id xs ih =>
      intro st0 sa sb stf hlt hr
      have hid_lt : id < g.size := hlt id List.mem_cons_self
      have hxs_lt : ∀ x ∈ xs, x < g.size := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      rw [List.forIn_cons, bm_run_bind] at hr ⊢
      unfold digestBody at hr ⊢
      by_cases hlv : live.getD id false = true
      · simp only [hlv, ↓reduceIte] at hr ⊢
        have hne_seed : g.getD id default ≠ .seed := by
          by_cases h0 : id = 0
          · subst h0; rw [hl0] at hlv; exact absurd hlv Bool.false_ne_true
          · exact hNoOther id (Nat.pos_of_ne_zero h0) hid_lt
        cases hnd : g.getD id default with
        | seed => exact absurd hnd hne_seed
        | hash s f t =>
          rw [hnd] at hr; dsimp only at hr ⊢; rw [bm_run_bind] at hr ⊢
          cases hmsg : (forIn (m := BM) [f:t] (((st0.1.getD s none).getD #[]).map Bit.v) _).run sa with
          | error _ => rw [hmsg] at hr; cases hr
          | ok pm =>
            simp only [hmsg] at hr ⊢
            obtain ⟨hpm_st, hpm_v⟩ := hHashMsg st0 s f t hmsg
            rw [bm_run_bind] at hr ⊢
            cases hk : (Builder.keccak256Lanes pm.1 (lanesOf.getD id 4)).run pm.2 with
            | error _ => rw [hk] at hr; cases hr
            | ok pk =>
              simp only [hk, bm_run_pure] at hr ⊢
              obtain ⟨_, _, hspSz, hspEq, hspMsg, _, _⟩ := keccak256Lanes_keccaks_perms hk
              obtain ⟨h2, hsp2⟩ := ih _ hxs_lt hr
              refine ⟨h2, fun sp hsp => ?_⟩
              rcases hsp2 sp hsp with hin | h0 | hv
              · rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hin
                obtain ⟨idx, hidx, rfl⟩ := hin
                by_cases hlt' : idx < pm.2.sponges.size
                · left
                  have heq := hspEq idx hlt'
                  rw [array_getD_eq_getElem _ _ hidx, array_getD_eq_getElem _ _ hlt'] at heq
                  rw [heq, ← hpm_st]; exact Array.getElem_mem_toList hlt'
                · have hidx_eq : idx = pm.2.sponges.size := (by omega); subst hidx_eq
                  have hmeq : pk.2.sponges[pm.2.sponges.size].message = pm.1 := by simpa [Array.getD, hidx] using hspMsg
                  rw [hmeq]; exact Or.inr hpm_v
              · exact Or.inr (Or.inl h0)
              · exact Or.inr (Or.inr hv)
        | _ => rw [hnd] at hr; simp only [bm_run_pure] at hr ⊢; exact ih st0 hxs_lt hr
      · simp only [hlv, Bool.false_eq_true, ↓reduceIte, bm_run_pure] at hr ⊢
        exact ih st0 hxs_lt hr
  unfold phaseDigests at h1 ⊢
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1 ⊢
  exact hAux _ _ (fun id hid => by rw [List.mem_range'] at hid; simp [Std.Legacy.Range.size] at hid; omega) h1

private theorem postSeed_digestsTail_spec {g : Array Node} {live : Array Bool} {lanesOf : Array ℕ}
    {bitSelf bitCopy : Array (Option Val)} {publicCopy : Array Val} {iv1 iv2 : List UInt8}
    {lo hi : ℕ} {Z : List ℕ}
    (hBS_lt : ∀ k v, bitSelf.getD k none = some v → v < lo)
    (hBC_lt : ∀ k c, bitCopy.getD k none = some c → c < lo)
    (hNoOther : ∀ id, 0 < id → id < g.size → g.getD id default ≠ .seed)
    {s1 s2 s1' : St} {dig0 rt0 dig1 rt1 : Array (Option (Array Val))}
    (hI : Inv Z s1) (hR : StRel Z s1 s2) (hK : KLive s1) (hPI : PostInv lo hi s1)
    (hDig0 : ∀ id d, dig0.getD id none = some d → ∀ i < d.size, Outside lo hi (d.getD i NONE))
    (hRt0 : ∀ id rt, rt0.getD id none = some rt → ∀ i < rt.size, Outside lo hi (rt.getD i NONE))
    (h1 : (forIn (m := BM) (List.range' 1 (g.size - 1) 1) (dig0, rt0) (digestBody g live lanesOf bitSelf bitCopy publicCopy iv1)).run s1 = .ok ((dig1, rt1), s1'))
    (hlt : s1'.producer.size < NONE) :
    ∃ s2', (forIn (m := BM) (List.range' 1 (g.size - 1) 1) (dig0, rt0) (digestBody g live lanesOf bitSelf bitCopy publicCopy iv2)).run s2 = .ok ((dig1, rt1), s2') ∧
      Inv Z s1' ∧ StRel Z s1' s2' ∧ KLive s1' ∧ PostInv lo hi s1' ∧ PostStep lo hi s1 s1' ∧
      dig1.getD 0 none = dig0.getD 0 none ∧
      (∀ id d, dig1.getD id none = some d → ∀ i < d.size, Outside lo hi (d.getD i NONE)) ∧
      (∀ id rt, rt1.getD id none = some rt → ∀ i < rt.size, Outside lo hi (rt.getD i NONE)) := by
  have hMsgOut : ∀ (dig : Array (Option (Array Val))) (s f t : ℕ) {sa sb : St} {msg : Array Bit},
      (∀ id d, dig.getD id none = some d → ∀ i < d.size, Outside lo hi (d.getD i NONE)) →
      (forIn (m := BM) [f:t] (((dig.getD s none).getD #[]).map Bit.v) fun i message => do
        let msg' ← forIn (m := BM) [0:8] message fun j message =>
          match bitCopy.getD (8 * i + j) none with
          | some c => pure (ForInStep.yield (message.push (.v c)))
          | none => do
            need ((bitSelf.getD (8 * i + j) none).isSome) "a hashed bit"
            pure (ForInStep.yield (message.push (.v ((bitSelf.getD (8 * i + j) none).getD NONE))))
        pure (ForInStep.yield msg')).run sa = .ok (msg, sb) →
      sb = sa ∧ ∀ i < msg.size, ∀ v, msg.getD i .zero = .v v → Outside lo hi v := by
    intro dig s f t sa sb msg hdig hr
    have hLoop : ∀ (xs : List ℕ) (m0 : Array Bit) {sx sy : St} {mf : Array Bit},
        (∀ idx < m0.size, ∀ v, m0.getD idx .zero = .v v → Outside lo hi v) →
        (forIn (m := BM) xs m0 fun i message => do
          let msg' ← forIn (m := BM) [0:8] message fun j message =>
            match bitCopy.getD (8 * i + j) none with
            | some c => pure (ForInStep.yield (message.push (.v c)))
            | none => do
              need ((bitSelf.getD (8 * i + j) none).isSome) "a hashed bit"
              pure (ForInStep.yield (message.push (.v ((bitSelf.getD (8 * i + j) none).getD NONE))))
          pure (ForInStep.yield msg')).run sx = .ok (mf, sy) →
        sy = sx ∧ ∀ idx < mf.size, ∀ v, mf.getD idx .zero = .v v → Outside lo hi v := by
      intro xs; induction xs with
      | nil =>
        intro m0 sx sy mf hm0 h0
        simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h0
        rcases h0 with ⟨rfl, rfl⟩; exact ⟨rfl, hm0⟩
      | cons i xs ih =>
        intro m0 sx sy mf hm0 h0
        rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h0
        have hIn : ∀ (ys : List ℕ) (m1 : Array Bit) {su sv : St} {m2 : Array Bit},
            (∀ idx < m1.size, ∀ v, m1.getD idx .zero = .v v → Outside lo hi v) →
            (forIn (m := BM) ys m1 fun j message =>
              match bitCopy.getD (8 * i + j) none with
              | some c => pure (ForInStep.yield (message.push (.v c)))
              | none => do
                need ((bitSelf.getD (8 * i + j) none).isSome) "a hashed bit"
                pure (ForInStep.yield (message.push (.v ((bitSelf.getD (8 * i + j) none).getD NONE))))).run su = .ok (m2, sv) →
            sv = su ∧ ∀ idx < m2.size, ∀ v, m2.getD idx .zero = .v v → Outside lo hi v := by
          intro ys; induction ys with
          | nil =>
            intro m1 su sv m2 hm1 h1'
            simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1'
            rcases h1' with ⟨rfl, rfl⟩; exact ⟨rfl, hm1⟩
          | cons j ys ihy =>
            intro m1 su sv m2 hm1 h1'
            rw [List.forIn_cons, bm_run_bind] at h1'
            have hPush : ∀ (v : Val), Outside lo hi v → ∀ idx < (m1.push (.v v)).size, ∀ w, (m1.push (.v v)).getD idx .zero = .v w → Outside lo hi w := by
              intro v hv idx hidx w hw; rw [Array.size_push] at hidx
              by_cases hlt' : idx < m1.size
              · rw [array_getD_push_lt _ _ _ _ hlt'] at hw; exact hm1 idx hlt' w hw
              · have : idx = m1.size := (by omega); subst this; rw [array_getD_push_eq] at hw; cases hw; exact hv
            cases hbc : bitCopy.getD (8 * i + j) none with
            | some c => simp only [hbc, bm_run_pure] at h1'; exact ihy _ (hPush c (Or.inl (hBC_lt _ c hbc))) h1'
            | none =>
              rw [hbc] at h1'; dsimp only at h1'; rw [bm_run_bind_need] at h1'
              cases hbs : bitSelf.getD (8 * i + j) none with
              | none => simp [hbs] at h1'
              | some v => simp only [hbs, Option.isSome_some, ↓reduceIte, Option.getD_some, bm_run_pure] at h1'; exact ihy _ (hPush v (Or.inl (hBS_lt _ v hbs))) h1'
        cases hi' : (forIn (m := BM) [0:8] m0 _).run sx with
        | error _ => rw [hi'] at h0; cases h0
        | ok pi =>
          simp only [hi', bm_run_pure] at h0
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hi'
          obtain ⟨hsu, hm1⟩ := hIn _ m0 hm0 hi'
          subst hsu; exact ih pi.1 hm1 h0
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hr
    refine hLoop _ _ (fun idx hidx v hv => ?_) hr
    simp only [Array.size_map] at hidx
    cases hds : dig.getD s none with
    | none => simp [hds] at hidx
    | some d =>
      rw [hds] at hidx hv
      simp only [Option.getD_some] at hidx hv
      rw [array_getD_eq_getElem _ _ (by simp [hidx]), Array.getElem_map] at hv
      cases hv
      have := hdig s d hds idx hidx
      simpa [Array.getD, hidx] using this
  have hAux : ∀ (xs : List ℕ) (digA rtA : Array (Option (Array Val))) {sa1 sa2 sb1 : St} {digB rtB : Array (Option (Array Val))},
      (∀ id ∈ xs, 0 < id ∧ id < g.size) →
      Inv Z sa1 → StRel Z sa1 sa2 → KLive sa1 → PostInv lo hi sa1 →
      (∀ id d, digA.getD id none = some d → ∀ i < d.size, Outside lo hi (d.getD i NONE)) →
      (∀ id rt, rtA.getD id none = some rt → ∀ i < rt.size, Outside lo hi (rt.getD i NONE)) →
      (forIn (m := BM) xs (digA, rtA) (digestBody g live lanesOf bitSelf bitCopy publicCopy iv1)).run sa1 = .ok ((digB, rtB), sb1) →
      sb1.producer.size < NONE →
      ∃ sb2, (forIn (m := BM) xs (digA, rtA) (digestBody g live lanesOf bitSelf bitCopy publicCopy iv2)).run sa2 = .ok ((digB, rtB), sb2) ∧
        Inv Z sb1 ∧ StRel Z sb1 sb2 ∧ KLive sb1 ∧ PostInv lo hi sb1 ∧ PostStep lo hi sa1 sb1 ∧
        digB.getD 0 none = digA.getD 0 none ∧
        (∀ id d, digB.getD id none = some d → ∀ i < d.size, Outside lo hi (d.getD i NONE)) ∧
        (∀ id rt, rtB.getD id none = some rt → ∀ i < rt.size, Outside lo hi (rt.getD i NONE)) := by
    intro xs; induction xs with
    | nil =>
      intro digA rtA sa1 sa2 sb1 digB rtB _ hIa hRa hKa hPIa hda hra hr _
      simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨sa2, rfl, hIa, hRa, hKa, hPIa, postStep_refl lo hi sa1, rfl, hda, hra⟩
    | cons id xs ih =>
      intro digA rtA sa1 sa2 sb1 digB rtB hxs hIa hRa hKa hPIa hda hra hr hltb
      obtain ⟨hid_pos, hid_lt⟩ := hxs id List.mem_cons_self
      have hxs' : ∀ x ∈ xs, 0 < x ∧ x < g.size := fun x hx => hxs x (List.mem_cons_of_mem _ hx)
      have hne_seed : g.getD id default ≠ .seed := hNoOther id hid_pos hid_lt
      rw [List.forIn_cons, bm_run_bind] at hr ⊢
      unfold digestBody at hr ⊢
      by_cases hlv : live.getD id false = true
      · simp only [hlv, ↓reduceIte] at hr ⊢
        cases hnd : g.getD id default with
        | seed => exact absurd hnd hne_seed
        | hash s f t =>
          rw [hnd] at hr; dsimp only at hr ⊢; rw [bm_run_bind] at hr ⊢
          cases hmsg : (forIn (m := BM) [f:t] (((digA.getD s none).getD #[]).map Bit.v) _).run sa1 with
          | error _ => rw [hmsg] at hr; cases hr
          | ok pm =>
            rw [hmsg] at hr; dsimp only at hr
            obtain ⟨hpm_eq, hpm_out⟩ := hMsgOut digA s f t hda hmsg
            have hMsgPres : Preserves (forIn (m := BM) [f:t] (((digA.getD s none).getD #[]).map Bit.v) fun i message => do
                let msg' ← forIn (m := BM) [0:8] message fun j message =>
                  match bitCopy.getD (8 * i + j) none with
                  | some c => pure (ForInStep.yield (message.push (.v c)))
                  | none => do need ((bitSelf.getD (8 * i + j) none).isSome) "a hashed bit"; pure (ForInStep.yield (message.push (.v ((bitSelf.getD (8 * i + j) none).getD NONE))))
                pure (ForInStep.yield msg')) :=
              preserves_forIn_range _ _ _ fun _ _ =>
                preserves_bind (preserves_forIn_range _ _ _ fun _ _ => by
                  cases bitCopy.getD _ none with | some _ => exact preserves_pure _ | none => exact preserves_bind (preserves_need _ _) fun _ => preserves_pure _) fun _ => preserves_pure _
            rw [bm_run_bind] at hr
            cases hk : (Builder.keccak256Lanes pm.1 (lanesOf.getD id 4)).run pm.2 with
            | error _ => rw [hk] at hr; cases hr
            | ok pk =>
              rw [hk] at hr; simp only [bm_run_pure] at hr
              have hlt_pk : pk.2.producer.size < NONE :=
                Nat.lt_of_le_of_lt ((preserves_forIn_list xs _ _ fun id' _ st => preserves_digestBody g live lanesOf bitSelf bitCopy publicCopy iv1 id' st).mono hr) hltb
              have hlt_pm : pm.2.producer.size < NONE := Nat.lt_of_le_of_lt ((preserves_keccak256Lanes _ _).mono hk) hlt_pk
              obtain ⟨s2m, hmsg2, hIm, hRm⟩ := hMsgPres.sim hIa hRa hmsg hlt_pm
              rw [hmsg2]; dsimp only; rw [bm_run_bind]
              have hKm : KLive pm.2 := hpm_eq ▸ hKa
              have hPIm : PostInv lo hi pm.2 := hpm_eq ▸ hPIa
              obtain ⟨s2k, hk2, hIk, hRk⟩ := (preserves_keccak256Lanes _ _).sim hIm hRm hk hlt_pk
              rw [hk2]; simp only [bm_run_pure]
              have hKk : KLive pk.2 := (kpres_keccak256Lanes _ _).klive hIm.toEmpty hKm hk hlt_pk
              obtain ⟨hPIk, hStepk, houtGe⟩ := postInv_keccak256Lanes hPIm hpm_out hk hlt_pk
              have hda' : ∀ id' d, (digA.set! id (some (pk.1.extract 0 256))).getD id' none = some d → ∀ i < d.size, Outside lo hi (d.getD i NONE) := by
                intro id' d hd i hi'
                by_cases he : id' = id
                · subst he
                  by_cases hlt' : id' < digA.size
                  · rw [array_getD_set!_eq _ _ _ _ hlt'] at hd; cases hd
                    have hilt : i < pk.1.size := by simp only [Array.size_extract] at hi'; omega
                    have hget : (pk.1.extract 0 256).getD i NONE = pk.1.getD i NONE := by
                      rw [array_getD_eq_getElem _ NONE hi', array_getD_eq_getElem _ NONE hilt, Array.getElem_extract]; simp
                    rw [hget]; exact Or.inr (houtGe i hilt)
                  · rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hd; simp [hlt'] at hd
                · rw [array_getD_set!_ne _ _ _ _ _ he] at hd; exact hda id' d hd i hi'
              have hra' : ∀ id' rt, (if lanesOf.getD id 4 > 4 then rtA.set! id (some pk.1) else rtA).getD id' none = some rt → ∀ i < rt.size, Outside lo hi (rt.getD i NONE) := by
                intro id' rt hrt i hi'
                split_ifs at hrt
                · by_cases he : id' = id
                  · subst he
                    by_cases hlt' : id' < rtA.size
                    · rw [array_getD_set!_eq _ _ _ _ hlt'] at hrt; cases hrt; exact Or.inr (houtGe i hi')
                    · rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hrt; simp [hlt'] at hrt
                  · rw [array_getD_set!_ne _ _ _ _ _ he] at hrt; exact hra id' rt hrt i hi'
                · exact hra id' rt hrt i hi'
              obtain ⟨sb2, h2, hIb, hRb, hKb, hPIb, hStepb, hDig0b, hdb, hrb⟩ := ih _ _ hxs' hIk hRk hKk hPIk hda' hra' hr hltb
              have h0ne : (0 : ℕ) ≠ id := Nat.ne_of_lt hid_pos
              refine ⟨sb2, h2, hIb, hRb, hKb, hPIb, postStep_trans (hpm_eq ▸ hStepk) hStepb, ?_, hdb, hrb⟩
              rw [hDig0b, array_getD_set!_ne _ _ _ _ _ h0ne]
        | _ => rw [hnd] at hr; simp only [bm_run_pure] at hr ⊢; exact ih digA rtA hxs' hIa hRa hKa hPIa hda hra hr hltb
      · simp only [hlv, Bool.false_eq_true, ↓reduceIte, bm_run_pure] at hr ⊢
        exact ih digA rtA hxs' hIa hRa hKa hPIa hda hra hr hltb
  exact hAux (List.range' 1 (g.size - 1) 1) dig0 rt0 (fun id hid => by rw [List.mem_range'] at hid; omega)
    hI hR hK hPI hDig0 hRt0 h1 hlt

private theorem postSeed_statement_spec {publicSelf : Array Val} {lo hi : ℕ} {Z : List ℕ}
    (hPS_lt : ∀ i < 256, publicSelf.getD i 0 < lo)
    {s1 s2 s1' : St} {sl : Array Val}
    (hI : Inv Z s1) (hR : StRel Z s1 s2) (hK : KLive s1) (hPI : PostInv lo hi s1)
    (h1 : (phaseStatement publicSelf).run s1 = .ok (sl, s1'))
    (hlt : s1'.producer.size < NONE) :
    ∃ s2', (phaseStatement publicSelf).run s2 = .ok (sl, s2') ∧
      Inv Z s1' ∧ StRel Z s1' s2' ∧ KLive s1' ∧ PostInv lo hi s1' ∧ PostStep lo hi s1 s1' ∧
      ∀ i < sl.size, hi ≤ sl.getD i NONE := by
  obtain ⟨s2', h2, hI', hR'⟩ := (preserves_phaseStatement publicSelf).sim hI hR h1 hlt
  have hK' := (kpres_phaseStatement publicSelf).klive hI.toEmpty hK h1 hlt
  have hpm := (kpres_phaseStatement publicSelf).pmono h1
  have hpr := (preserves_phaseStatement publicSelf).prodStable h1
  have hks := (ks_phaseStatement publicSelf).ks h1
  unfold phaseStatement at h1; rw [bm_run_bind] at h1
  cases hl : (forIn (m := BM) [0:4] (#[] : Array Val) _).run s1 with
  | error _ => rw [hl] at h1; cases h1
  | ok pl =>
    simp only [hl, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
    have hAux : ∀ (xs : List ℕ) (a0 : Array Val) {sa sb : St} {af : Array Val},
        (∀ k ∈ xs, k < 4) → PostInv lo hi sa → (∀ i < a0.size, hi ≤ a0.getD i NONE) →
        (forIn (m := BM) xs a0 fun k statementLimb => do
          let v ← Builder.pack (beBits (fun i => publicSelf.getD i 0) (8 * k) 8)
          pure (ForInStep.yield (statementLimb.push v))).run sa = .ok (af, sb) →
        SafePost lo hi sa sb ∧ ∀ i < af.size, hi ≤ af.getD i NONE := by
      intro xs; induction xs with
      | nil => intro a0 sa sb af _ _ ha hr; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩; exact ⟨safePost_refl lo hi sa, ha⟩
      | cons k xs ih =>
        intro a0 sa sb af hxs hPIa ha hr
        have hk4 : k < 4 := hxs k List.mem_cons_self
        rw [List.forIn_cons, bm_run_bind, bm_run_bind] at hr
        cases hp : (Builder.pack (beBits (fun i => publicSelf.getD i 0) (8 * k) 8)).run sa with
        | error _ => rw [hp] at hr; cases hr
        | ok pp =>
          simp only [hp, bm_run_pure] at hr
          have hbits : ∀ t ∈ beBits (fun i => publicSelf.getD i 0) (8 * k) 8, Outside lo hi t.2 := by
            intro t ht; unfold beBits at ht; simp only [List.mem_map, List.mem_range] at ht
            rcases ht with ⟨e, he, rfl⟩; exact Or.inl (hPS_lt _ (by omega))
          obtain ⟨hsp1, hv1⟩ := safePost_pack hPIa.logW hPIa.hiLe hPIa.pz hbits hp
          have ha1 : ∀ i < (a0.push pp.1).size, hi ≤ (a0.push pp.1).getD i NONE := by
            intro i hi'; rw [Array.size_push] at hi'
            by_cases hlt' : i < a0.size
            · rw [array_getD_push_lt _ _ _ _ hlt']; exact ha i hlt'
            · have : i = a0.size := (by omega); subst this; rw [array_getD_push_eq]; exact hv1
          obtain ⟨hsp2, haf⟩ := ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) (postInv_of_ks hPIa hsp1 ((ks_pack _).ks hp)) ha1 hr
          exact ⟨safePost_trans hsp1 hsp2, haf⟩
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hl
    obtain ⟨hsp, hsl⟩ := hAux _ #[] (fun k hk => by rw [List.mem_range'] at hk; simp [Std.Legacy.Range.size] at hk; omega)
      hPI (fun _ hi' => by simp at hi') hl
    exact ⟨s2', h2, hI', hR', hK', postInv_of_ks hPI hsp hks, postStep_of_ks hsp hpm hpr hks, hsl⟩

/-- Track `NotInProduced` for `freeReads` across `phaseLimbs` (used in both Case 1 and Case 2). -/
private theorem phaseLimbs_freeReads_notInProduced {g : Array Node} {live hashed : Array Bool}
    {bitSelf : Array (Option Val)} {digests rates : Array (Option (Array Val))}
    {statementLimb : Array Val} {uses0 : Array ℕ}
    {s1 s1' : St} {limbs : Array (Option (Array Val))} {endable : Array Bool} {freeReads : Array (ℕ × Array Val)} {usesF : Array ℕ}
    (hI : Inv [] s1) (hK : KLive s1)
    (h1 : (phaseLimbs g live hashed bitSelf digests rates statementLimb uses0).run s1 = .ok ((usesF, limbs, endable, freeReads), s1'))
    (hlt : s1'.producer.size < NONE) :
    Inv [] s1' ∧ KLive s1' ∧ ∀ e < freeReads.size, ∀ m < 3, NotInProduced ((freeReads.getD e default).2.getD m NONE) s1' := by
  have hAux : ∀ (xs : List ℕ) (st0 : Array ℕ × Array (Option (Array Val)) × Array Bool × Array (ℕ × Array Val))
      {sa sb : St} {stf : Array ℕ × Array (Option (Array Val)) × Array Bool × Array (ℕ × Array Val)},
      Inv [] sa → KLive sa → sb.producer.size < NONE →
      (∀ e < st0.2.2.2.size, ∀ m < 3, NotInProduced ((st0.2.2.2.getD e default).2.getD m NONE) sa) →
      (forIn (m := BM) xs st0 (limbBody g live hashed bitSelf digests rates statementLimb)).run sa = .ok (stf, sb) →
      Inv [] sb ∧ KLive sb ∧ ∀ e < stf.2.2.2.size, ∀ m < 3, NotInProduced ((stf.2.2.2.getD e default).2.getD m NONE) sb := by
    intro xs; induction xs with
    | nil =>
      intro st0 sa sb stf hIa hKa _ hfr hr
      simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩; exact ⟨hIa, hKa, hfr⟩
    | cons id xs ih =>
      intro ⟨uA, lA, eA, frA⟩ sa sb stf hIa hKa hltb hfr hr
      rw [List.forIn_cons, bm_run_bind] at hr
      cases h1' : (limbBody g live hashed bitSelf digests rates statementLimb id (uA, lA, eA, frA)).run sa with
      | error _ => rw [h1'] at hr; cases hr
      | ok p1 =>
        rcases p1 with ⟨r1_, s1_⟩
        rw [h1'] at hr; dsimp only at hr
        have hlt1 : s1_.producer.size < NONE := by
          cases hp1 : r1_ with
          | done _ => simp only [hp1, bm_run_pure] at hr; cases hr; exact hltb
          | yield st1 => rw [hp1] at hr; exact Nat.lt_of_le_of_lt ((preserves_forIn_list xs st1 _ fun id' _ st => preserves_limbBody g live hashed bitSelf digests rates statementLimb id' st).mono hr) hltb
        have hI1 : Inv [] s1_ := ((preserves_limbBody g live hashed bitSelf digests rates statementLimb id _).sim hIa (stRel_nil_refl _) h1' hlt1).choose_spec.2.1
        have hK1 : KLive s1_ := (kpres_limbBody g live hashed bitSelf digests rates statementLimb id _).klive hIa hKa h1' hlt1
        have hpm1 : ProducedMono sa s1_ := (kpres_limbBody g live hashed bitSelf digests rates statementLimb id _).pmono h1'
        have hfrOld : ∀ e < frA.size, ∀ m < 3, NotInProduced ((frA.getD e default).2.getD m NONE) s1_ :=
          fun e he m hm => notInProduced_of_pmono (hfr e he m hm) hpm1 hlt1
        have hfr1 : ∃ st1, r1_ = .yield st1 ∧ ∀ e < st1.2.2.2.size, ∀ m < 3, NotInProduced ((st1.2.2.2.getD e default).2.getD m NONE) s1_ := by
          unfold limbBody at h1'; dsimp only at h1'
          by_cases hlv : live.getD id false = true
          · simp only [hlv, ↓reduceIte] at h1'
            cases hnd : g.getD id default with
            | input offset len =>
              rw [hnd] at h1'; dsimp only at h1'; rw [bm_run_bind_need] at h1'
              split at h1'
              · by_cases hall : ((List.range len).all fun i => hashed.getD (offset + i) false) = true
                · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1'
                  by_cases h24 : (len == 24) = true
                  · simp only [h24, ↓reduceIte] at h1'; rw [bm_run_bind] at h1'
                    cases a1 : (Builder.pack _).run sa with | error _ => rw [a1] at h1'; cases h1' | ok pa1 =>
                    rw [a1] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
                    cases a2 : (Builder.pack _).run pa1.2 with | error _ => rw [a2] at h1'; cases h1' | ok pa2 =>
                    rw [a2] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
                    cases a3 : (Builder.pack _).run pa2.2 with | error _ => rw [a3] at h1'; cases h1' | ok pa3 =>
                    simp only [a3, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1'; rcases h1' with ⟨rfl, rfl⟩; exact ⟨_, rfl, hfrOld⟩
                  · simp only [h24, Bool.false_eq_true, ↓reduceIte] at h1'
                    by_cases h16 : (len == 16) = true
                    · simp only [h16, ↓reduceIte] at h1'; rw [bm_run_bind] at h1'
                      cases a1 : (Builder.pack _).run sa with | error _ => rw [a1] at h1'; cases h1' | ok pa1 =>
                      rw [a1] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
                      cases a2 : (Builder.pack _).run pa1.2 with | error _ => rw [a2] at h1'; cases h1' | ok pa2 =>
                      rw [a2] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
                      cases a3 : (Builder.fresh 0).run pa2.2 with | error _ => rw [a3] at h1'; cases h1' | ok pa3 =>
                      simp only [a3, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1'; rcases h1' with ⟨rfl, rfl⟩; exact ⟨_, rfl, hfrOld⟩
                    · simp only [h16, Bool.false_eq_true, ↓reduceIte] at h1'; rw [bm_run_bind] at h1'
                      cases a1 : (Builder.pack _).run sa with | error _ => rw [a1] at h1'; cases h1' | ok pa1 =>
                      rw [a1] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
                      cases a2 : (Builder.fresh 0).run pa1.2 with | error _ => rw [a2] at h1'; cases h1' | ok pa2 =>
                      rw [a2] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
                      cases a3 : (Builder.fresh 0).run pa2.2 with | error _ => rw [a3] at h1'; cases h1' | ok pa3 =>
                      simp only [a3, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1'; rcases h1' with ⟨rfl, rfl⟩; exact ⟨_, rfl, hfrOld⟩
                · simp only [Bool.eq_false_iff.mpr hall, Bool.not_false, ↓reduceIte, bm_run_bind_need] at h1'
                  split at h1'
                  · rw [bm_run_bind] at h1'
                    cases f1 : Builder.free.run sa with | error _ => rw [f1] at h1'; cases h1' | ok pf1 =>
                    rw [f1] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
                    cases f2 : Builder.free.run pf1.2 with | error _ => rw [f2] at h1'; cases h1' | ok pf2 =>
                    rw [f2] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
                    cases f3 : Builder.free.run pf2.2 with | error _ => rw [f3] at h1'; cases h1' | ok pf3 =>
                    simp only [f3, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1'; rcases h1' with ⟨rfl, rfl⟩
                    have hltf2 : pf2.2.producer.size < NONE := Nat.lt_of_le_of_lt (preserves_free.mono f3) hlt1
                    have hltf1 : pf1.2.producer.size < NONE := Nat.lt_of_le_of_lt (preserves_free.mono f2) hltf2
                    have hIf1 := (preserves_free.sim hIa (stRel_nil_refl _) f1 hltf1).choose_spec.2.1
                    have hKf1 := kpres_free.klive hIa hKa f1 hltf1
                    have hKf2 := kpres_free.klive hIf1 hKf1 f2 hltf2
                    have hn0 := notInProduced_of_pmono (notInProduced_of_pmono (notInProduced_of_free hKa f1 hltf1) (kpres_free.pmono f2) hltf2) (kpres_free.pmono f3) hlt1
                    have hn1 := notInProduced_of_pmono (notInProduced_of_free hKf1 f2 hltf2) (kpres_free.pmono f3) hlt1
                    have hn2 := notInProduced_of_free hKf2 f3 hlt1
                    refine ⟨_, rfl, fun e he m hm => ?_⟩
                    rw [Array.size_push] at he
                    by_cases hlt' : e < frA.size
                    · rw [array_getD_push_lt _ _ _ _ hlt']; exact hfrOld e hlt' m hm
                    · have : e = frA.size := (by omega); subst this; rw [array_getD_push_eq]
                      interval_cases m <;> simpa [Array.getD] using (by first | exact hn0 | exact hn1 | exact hn2)
                  · cases h1'
              · cases h1'
            | const _ _ _ =>
              rw [hnd] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
              cases a1 : (Builder.fresh _).run sa with | error _ => rw [a1] at h1'; cases h1' | ok pa1 =>
              rw [a1] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
              cases a2 : (Builder.fresh _).run pa1.2 with | error _ => rw [a2] at h1'; cases h1' | ok pa2 =>
              rw [a2] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
              cases a3 : (Builder.fresh _).run pa2.2 with | error _ => rw [a3] at h1'; cases h1' | ok pa3 =>
              simp only [a3, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1'; rcases h1' with ⟨rfl, rfl⟩; exact ⟨_, rfl, hfrOld⟩
            | statement _ =>
              rw [hnd] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
              cases a1 : (Builder.fresh 0).run sa with | error _ => rw [a1] at h1'; cases h1' | ok pa1 =>
              rw [a1] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
              cases a2 : (Builder.fresh 0).run pa1.2 with | error _ => rw [a2] at h1'; cases h1' | ok pa2 =>
              simp only [a2, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1'; rcases h1' with ⟨rfl, rfl⟩; exact ⟨_, rfl, hfrOld⟩
            | low _ | narrow _ =>
              rw [hnd] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
              cases a1 : (Builder.pack _).run sa with | error _ => rw [a1] at h1'; cases h1' | ok pa1 =>
              rw [a1] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
              cases a2 : (Builder.pack _).run pa1.2 with | error _ => rw [a2] at h1'; cases h1' | ok pa2 =>
              rw [a2] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
              cases a3 : (Builder.pack _).run pa2.2 with | error _ => rw [a3] at h1'; cases h1' | ok pa3 =>
              simp only [a3, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1'; rcases h1' with ⟨rfl, rfl⟩; exact ⟨_, rfl, hfrOld⟩
            | wide h _ =>
              rw [hnd] at h1'; dsimp only at h1'
              cases hrt : rates.getD h none with
              | none => rw [hrt] at h1'; dsimp only at h1'; rw [bm_run_bind, bm_run_throw] at h1'; cases h1'
              | some rt =>
                rw [hrt] at h1'; dsimp only at h1'; rw [bm_run_bind, bm_run_pure] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
                cases a1 : (Builder.pack _).run sa with | error _ => rw [a1] at h1'; cases h1' | ok pa1 =>
                rw [a1] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
                cases a2 : (Builder.pack _).run pa1.2 with | error _ => rw [a2] at h1'; cases h1' | ok pa2 =>
                rw [a2] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
                cases a3 : (Builder.pack _).run pa2.2 with | error _ => rw [a3] at h1'; cases h1' | ok pa3 =>
                simp only [a3, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1'; rcases h1' with ⟨rfl, rfl⟩; exact ⟨_, rfl, hfrOld⟩
            | bits v _ _ =>
              rw [hnd] at h1'; dsimp only at h1'
              cases hgv : g.getD v default with
              | input _ _ =>
                rw [hgv] at h1'; dsimp only at h1'; rw [bm_run_bind, bm_run_pure] at h1'; dsimp only at h1'; rw [bm_run_bind_need] at h1'; split at h1'
                · rw [bm_run_bind] at h1'; cases a1 : (Builder.fresh 0).run sa with | error _ => rw [a1] at h1'; cases h1' | ok pa1 =>
                  rw [a1] at h1'; dsimp only at h1'; rw [bm_run_bind] at h1'
                  cases a2 : (Builder.fresh 0).run pa1.2 with | error _ => rw [a2] at h1'; cases h1' | ok pa2 =>
                  rw [a2] at h1'; dsimp only at h1'
                  split at h1'
                  · rw [bm_run_bind] at h1'; cases a3 : (Builder.fresh 0).run pa2.2 with | error _ => rw [a3] at h1'; cases h1' | ok pa3 =>
                    simp only [a3, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1'; rcases h1' with ⟨rfl, rfl⟩; exact ⟨_, rfl, hfrOld⟩
                  · simp only [bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1'; rcases h1' with ⟨rfl, rfl⟩; exact ⟨_, rfl, hfrOld⟩
                  · rw [bm_run_bind] at h1'; cases a3 : (Builder.pack _).run pa2.2 with | error _ => rw [a3] at h1'; cases h1' | ok pa3 =>
                    simp only [a3, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1'; rcases h1' with ⟨rfl, rfl⟩; exact ⟨_, rfl, hfrOld⟩
                · cases h1'
              | _ => rw [hgv] at h1'; dsimp only at h1'; rw [bm_run_bind, bm_run_throw] at h1'; cases h1'
            | add _ _ | mul _ _ =>
              rw [hnd] at h1'; dsimp only at h1'
              have hAr : ∀ (u' : Array ℕ) (e' : Array Bool) (op : Op) (a c : Array Val) (en : Bool),
                  (do
                    let l ← Builder.arith op a c en
                    let res : Option (Array Val × Bool) ← pure (some (l, true))
                    match res with
                    | some (l, canEnd) => pure (ForInStep.yield (u', lA.set! id (some l), e'.set! id canEnd, frA))
                    | none => pure (ForInStep.yield (u', lA, e', frA))).run sa = .ok (r1_, s1_) →
                  ∃ st1, r1_ = .yield st1 ∧ ∀ e < st1.2.2.2.size, ∀ m < 3, NotInProduced ((st1.2.2.2.getD e default).2.getD m NONE) s1_ := by
                intro u' e' op a c en har; rw [bm_run_bind] at har
                cases ha : (Builder.arith op a c en).run sa with | error _ => rw [ha] at har; cases har | ok pa =>
                simp only [ha, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at har; rcases har with ⟨rfl, rfl⟩; exact ⟨_, rfl, hfrOld⟩
              exact bm_ite_elim h1'
                (fun h1' => bm_ite_elim h1' (hAr _ _ _ _ _ _) (hAr _ _ _ _ _ _))
                (fun h1' => bm_ite_elim h1' (hAr _ _ _ _ _ _) (hAr _ _ _ _ _ _))
            | seed | hash _ _ _ =>
              rw [hnd] at h1'; simp only [bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1'; rcases h1' with ⟨rfl, rfl⟩; exact ⟨_, rfl, hfrOld⟩
            | ringWeight _ _ => rw [hnd] at h1'; simp only [bm_run_bind, bm_run_throw] at h1'; cases h1'
          · simp only [hlv, Bool.false_eq_true, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h1'
            rcases h1' with ⟨rfl, rfl⟩; exact ⟨_, rfl, hfrOld⟩
        obtain ⟨st1, hy, hfr_st1⟩ := hfr1
        rw [hy] at hr; dsimp only at hr
        exact ih st1 hI1 hK1 hltb hfr_st1 hr
  unfold phaseLimbs at h1; rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1
  exact hAux _ _ hI hK hlt (fun _ h => by simp at h) h1

private theorem postSeed_limbs_spec {g : Array Node} {live hashed : Array Bool}
    {bitSelf : Array (Option Val)} {digests rates : Array (Option (Array Val))}
    {statementLimb : Array Val} {uses0 : Array ℕ} {lo hi : ℕ} {Z : List ℕ}
    (hlo : 0 < lo) (hhi : hi < NONE)
    (hBS_lt : ∀ k v, bitSelf.getD k none = some v → v < lo)
    (hDig : ∀ id d, digests.getD id none = some d → ∀ i < d.size, Outside lo hi (d.getD i NONE))
    (hRt : ∀ id rt, rates.getD id none = some rt → ∀ i < rt.size, Outside lo hi (rt.getD i NONE))
    (hSL : ∀ i < statementLimb.size, hi ≤ statementLimb.getD i NONE)
    {s1 s2 s1' : St} {limbs : Array (Option (Array Val))} {endable : Array Bool} {freeReads : Array (ℕ × Array Val)} {usesF : Array ℕ}
    (hI : Inv Z s1) (hR : StRel Z s1 s2) (hK : KLive s1) (hPI : PostInv lo hi s1)
    (h1 : (phaseLimbs g live hashed bitSelf digests rates statementLimb uses0).run s1 = .ok ((usesF, limbs, endable, freeReads), s1'))
    (hlt : s1'.producer.size < NONE) :
    ∃ s2', (phaseLimbs g live hashed bitSelf digests rates statementLimb uses0).run s2 = .ok ((usesF, limbs, endable, freeReads), s2') ∧
      Inv Z s1' ∧ StRel Z s1' s2' ∧ KLive s1' ∧ PostInv lo hi s1' ∧ PostStep lo hi s1 s1' ∧
      (∀ id l, limbs.getD id none = some l → ∀ m < l.size, Outside lo hi (l.getD m NONE)) ∧
      (∀ id < g.size, live.getD id false = true → ∀ c0 c1' c2', g.getD id default = .const c0 c1' c2' →
        ∀ m < 3, hi ≤ ((limbs.getD id none).getD #[]).getD m NONE) ∧
      (∀ e < freeReads.size, ∀ m < 3, NotInProduced ((freeReads.getD e default).2.getD m NONE) s1') := by
  have hSB_out : ∀ k, Outside lo hi ((bitSelf.getD k none).getD NONE) := fun k => by
    cases hk : bitSelf.getD k none with
    | none => exact outside_NONE hhi
    | some v => exact Or.inl (hBS_lt k v hk)
  obtain ⟨s2', h2, hI', hR'⟩ := (preserves_phaseLimbs g live hashed bitSelf digests rates statementLimb uses0).sim hI hR h1 hlt
  have hK' := (kpres_phaseLimbs g live hashed bitSelf digests rates statementLimb uses0).klive hI.toEmpty hK h1 hlt
  have hpm := (kpres_phaseLimbs g live hashed bitSelf digests rates statementLimb uses0).pmono h1
  have hpr := (preserves_phaseLimbs g live hashed bitSelf digests rates statementLimb uses0).prodStable h1
  have hks := (ks_phaseLimbs g live hashed bitSelf digests rates statementLimb uses0).ks h1
  obtain ⟨_, _, hFR_nip⟩ := phaseLimbs_freeReads_notInProduced hI.toEmpty hK h1 hlt
  have hStep : ∀ (id : ℕ) (st0 : Array ℕ × Array (Option (Array Val)) × Array Bool × Array (ℕ × Array Val))
      {sa sb : St} {res : ForInStep (Array ℕ × Array (Option (Array Val)) × Array Bool × Array (ℕ × Array Val))},
      id < g.size → st0.2.1.size = g.size → PostInv lo hi sa →
      (∀ id' l, st0.2.1.getD id' none = some l → ∀ m < l.size, Outside lo hi (l.getD m NONE)) →
      (∀ id' < id, live.getD id' false = true → ∀ c0 c1' c2', g.getD id' default = .const c0 c1' c2' →
        ∀ m < 3, hi ≤ ((st0.2.1.getD id' none).getD #[]).getD m NONE) →
      (limbBody g live hashed bitSelf digests rates statementLimb id st0).run sa = .ok (res, sb) →
      ∃ st1, res = .yield st1 ∧ st1.2.1.size = g.size ∧
        SafePost lo hi sa sb ∧ PostInv lo hi sb ∧
        (∀ id' l, st1.2.1.getD id' none = some l → ∀ m < l.size, Outside lo hi (l.getD m NONE)) ∧
        (∀ id' < id + 1, live.getD id' false = true → ∀ c0 c1' c2', g.getD id' default = .const c0 c1' c2' →
          ∀ m < 3, hi ≤ ((st1.2.1.getD id' none).getD #[]).getD m NONE) := by
    intro id ⟨uA, lA, eA, frA⟩ sa sb res hid hlSz hPIa hlOut hConst hr
    have hksb := (ks_limbBody g live hashed bitSelf digests rates statementLimb id (uA, lA, eA, frA)).ks hr
    have hSetOut : ∀ (arr : Array Val), (∀ m < arr.size, Outside lo hi (arr.getD m NONE)) →
        ∀ id' l, (lA.set! id (some arr)).getD id' none = some l → ∀ m < l.size, Outside lo hi (l.getD m NONE) := by
      intro arr harr id' l hl m hm
      by_cases he : id' = id
      · subst he; rw [array_getD_set!_eq _ _ _ _ (hlSz ▸ hid)] at hl; cases hl; exact harr m hm
      · rw [array_getD_set!_ne _ _ _ _ _ he] at hl; exact hlOut id' l hl m hm
    have hConstKeep : ∀ (arr : Array Val), (∀ c0 c1' c2', g.getD id default = .const c0 c1' c2' → ∀ m < 3, hi ≤ arr.getD m NONE) →
        ∀ id' < id + 1, live.getD id' false = true → ∀ c0 c1' c2', g.getD id' default = .const c0 c1' c2' →
          ∀ m < 3, hi ≤ (((lA.set! id (some arr)).getD id' none).getD #[]).getD m NONE := by
      intro arr harr id' hid' hlv' c0 c1' c2' hnd' m hm
      by_cases he : id' = id
      · subst he; rw [array_getD_set!_eq _ _ _ _ (hlSz ▸ hid)]; exact harr c0 c1' c2' hnd' m hm
      · rw [array_getD_set!_ne _ _ _ _ _ he]; exact hConst id' (by omega) hlv' c0 c1' c2' hnd' m hm
    have hOut3 : ∀ {x y z : Val}, Outside lo hi x → Outside lo hi y → Outside lo hi z →
        ∀ m < (#[x, y, z] : Array Val).size, Outside lo hi ((#[x, y, z] : Array Val).getD m NONE) := by
      intro x y z hx hy hz m hm; simp at hm
      interval_cases m <;> simpa [Array.getD] using (by first | exact hx | exact hy | exact hz)
    have hGe3 : ∀ {x y z : Val}, hi ≤ x → hi ≤ y → hi ≤ z →
        ∀ m < 3, hi ≤ (#[x, y, z] : Array Val).getD m NONE := by
      intro x y z hx hy hz m hm; interval_cases m <;> simpa [Array.getD] using (by first | exact hx | exact hy | exact hz)
    unfold limbBody at hr; dsimp only at hr
    by_cases hlv : live.getD id false = true
    · simp only [hlv, ↓reduceIte] at hr
      cases hnd : g.getD id default with
      | const c0 c1' c2' =>
        rw [hnd] at hr; dsimp only at hr; rw [bm_run_bind] at hr
        cases h1' : (Builder.fresh (F64.ofU64 c0)).run sa with | error _ => rw [h1'] at hr; cases hr | ok p1 =>
        rw [h1'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
        cases h2' : (Builder.fresh (F64.ofU64 c1')).run p1.2 with | error _ => rw [h2'] at hr; cases hr | ok p2 =>
        rw [h2'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
        cases h3' : (Builder.fresh (F64.ofU64 c2')).run p2.2 with | error _ => rw [h3'] at hr; cases hr | ok p3 =>
        simp only [h3', bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
        obtain ⟨sp1, hv1, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) hPIa.logW h1'
        obtain ⟨sp2, hv2, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) (sp1.logEq.trans hPIa.logW) h2'
        obtain ⟨sp3, hv3, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) (sp2.logEq.trans (sp1.logEq.trans hPIa.logW)) h3'
        have hv1' : hi ≤ p1.1 := Nat.le_trans hPIa.hiLe hv1
        have hv2' : hi ≤ p2.1 := Nat.le_trans (Nat.le_trans hPIa.hiLe sp1.prodLe) hv2
        have hv3' : hi ≤ p3.1 := Nat.le_trans (Nat.le_trans (Nat.le_trans hPIa.hiLe sp1.prodLe) sp2.prodLe) hv3
        have hsp := safePost_trans sp1 (safePost_trans sp2 sp3)
        exact ⟨_, rfl, by simp [hlSz], hsp, postInv_of_ks hPIa hsp hksb,
          hSetOut _ (hOut3 (Or.inr hv1') (Or.inr hv2') (Or.inr hv3')), hConstKeep _ (fun _ _ _ _ => hGe3 hv1' hv2' hv3')⟩
      | statement k =>
        rw [hnd] at hr; dsimp only at hr; rw [bm_run_bind] at hr
        cases h1' : (Builder.fresh 0).run sa with | error _ => rw [h1'] at hr; cases hr | ok p1 =>
        rw [h1'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
        cases h2' : (Builder.fresh 0).run p1.2 with | error _ => rw [h2'] at hr; cases hr | ok p2 =>
        simp only [h2', bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
        obtain ⟨sp1, hv1, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) hPIa.logW h1'
        obtain ⟨sp2, hv2, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) (sp1.logEq.trans hPIa.logW) h2'
        have hv1' : hi ≤ p1.1 := Nat.le_trans hPIa.hiLe hv1
        have hv2' : hi ≤ p2.1 := Nat.le_trans (Nat.le_trans hPIa.hiLe sp1.prodLe) hv2
        have hsp := safePost_trans sp1 sp2
        exact ⟨_, rfl, by simp [hlSz], hsp, postInv_of_ks hPIa hsp hksb,
          hSetOut _ (hOut3 (outside_of_getD_0 hlo (fun i hi' => Or.inr (hSL i hi')) k) (Or.inr hv1') (Or.inr hv2')),
          hConstKeep _ (fun _ _ _ hc => by rw [hnd] at hc; cases hc)⟩
      | input offset len =>
        rw [hnd] at hr; dsimp only at hr; rw [bm_run_bind_need] at hr; split at hr
        · by_cases hall : ((List.range len).all fun i => hashed.getD (offset + i) false) = true
          · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
            by_cases h24 : (len == 24) = true
            · simp only [h24, ↓reduceIte] at hr; rw [bm_run_bind] at hr
              cases h1' : (Builder.pack _).run sa with | error _ => rw [h1'] at hr; cases hr | ok p1 =>
              rw [h1'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
              cases h2' : (Builder.pack _).run p1.2 with | error _ => rw [h2'] at hr; cases hr | ok p2 =>
              rw [h2'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
              cases h3' : (Builder.pack _).run p2.2 with | error _ => rw [h3'] at hr; cases hr | ok p3 =>
              simp only [h3', bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
              obtain ⟨sp1, hv1⟩ := safePost_pack hPIa.logW hPIa.hiLe hPIa.pz (outside_beBits hSB_out _ _) h1'
              have hPI1 := postInv_of_ks hPIa sp1 ((ks_pack _).ks h1')
              obtain ⟨sp2, hv2⟩ := safePost_pack hPI1.logW hPI1.hiLe hPI1.pz (outside_beBits hSB_out _ _) h2'
              have hPI2 := postInv_of_ks hPI1 sp2 ((ks_pack _).ks h2')
              obtain ⟨sp3, hv3⟩ := safePost_pack hPI2.logW hPI2.hiLe hPI2.pz (outside_beBits hSB_out _ _) h3'
              have hsp := safePost_trans sp1 (safePost_trans sp2 sp3)
              exact ⟨_, rfl, by simp [hlSz], hsp, postInv_of_ks hPIa hsp hksb,
                hSetOut _ (hOut3 (Or.inr hv1) (Or.inr hv2) (Or.inr hv3)), hConstKeep _ (fun _ _ _ hc => by rw [hnd] at hc; cases hc)⟩
            · simp only [h24, Bool.false_eq_true, ↓reduceIte] at hr
              by_cases h16 : (len == 16) = true
              · simp only [h16, ↓reduceIte] at hr; rw [bm_run_bind] at hr
                cases h1' : (Builder.pack _).run sa with | error _ => rw [h1'] at hr; cases hr | ok p1 =>
                rw [h1'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
                cases h2' : (Builder.pack _).run p1.2 with | error _ => rw [h2'] at hr; cases hr | ok p2 =>
                rw [h2'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
                cases h3' : (Builder.fresh 0).run p2.2 with | error _ => rw [h3'] at hr; cases hr | ok p3 =>
                simp only [h3', bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
                obtain ⟨sp1, hv1⟩ := safePost_pack hPIa.logW hPIa.hiLe hPIa.pz (outside_beBits hSB_out _ _) h1'
                have hPI1 := postInv_of_ks hPIa sp1 ((ks_pack _).ks h1')
                obtain ⟨sp2, hv2⟩ := safePost_pack hPI1.logW hPI1.hiLe hPI1.pz (outside_beBits hSB_out _ _) h2'
                have hPI2 := postInv_of_ks hPI1 sp2 ((ks_pack _).ks h2')
                obtain ⟨sp3, hv3, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) hPI2.logW h3'
                have hv3' : hi ≤ p3.1 := Nat.le_trans hPI2.hiLe hv3
                have hsp := safePost_trans sp1 (safePost_trans sp2 sp3)
                exact ⟨_, rfl, by simp [hlSz], hsp, postInv_of_ks hPIa hsp hksb,
                  hSetOut _ (hOut3 (Or.inr hv1) (Or.inr hv2) (Or.inr hv3')), hConstKeep _ (fun _ _ _ hc => by rw [hnd] at hc; cases hc)⟩
              · simp only [h16, Bool.false_eq_true, ↓reduceIte] at hr; rw [bm_run_bind] at hr
                cases h1' : (Builder.pack _).run sa with | error _ => rw [h1'] at hr; cases hr | ok p1 =>
                rw [h1'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
                cases h2' : (Builder.fresh 0).run p1.2 with | error _ => rw [h2'] at hr; cases hr | ok p2 =>
                rw [h2'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
                cases h3' : (Builder.fresh 0).run p2.2 with | error _ => rw [h3'] at hr; cases hr | ok p3 =>
                simp only [h3', bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
                obtain ⟨sp1, hv1⟩ := safePost_pack hPIa.logW hPIa.hiLe hPIa.pz (outside_beBits hSB_out _ _) h1'
                have hPI1 := postInv_of_ks hPIa sp1 ((ks_pack _).ks h1')
                obtain ⟨sp2, hv2, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) hPI1.logW h2'
                obtain ⟨sp3, hv3, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) (sp2.logEq.trans hPI1.logW) h3'
                have hv2' : hi ≤ p2.1 := Nat.le_trans hPI1.hiLe hv2
                have hv3' : hi ≤ p3.1 := Nat.le_trans (Nat.le_trans hPI1.hiLe sp2.prodLe) hv3
                have hsp := safePost_trans sp1 (safePost_trans sp2 sp3)
                exact ⟨_, rfl, by simp [hlSz], hsp, postInv_of_ks hPIa hsp hksb,
                  hSetOut _ (hOut3 (Or.inr hv1) (Or.inr hv2') (Or.inr hv3')), hConstKeep _ (fun _ _ _ hc => by rw [hnd] at hc; cases hc)⟩
          · simp only [Bool.eq_false_iff.mpr hall, Bool.not_false, ↓reduceIte, bm_run_bind_need] at hr
            split at hr
            · rw [bm_run_bind] at hr
              cases h1' : Builder.free.run sa with | error _ => rw [h1'] at hr; cases hr | ok p1 =>
              rw [h1'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
              cases h2' : Builder.free.run p1.2 with | error _ => rw [h2'] at hr; cases hr | ok p2 =>
              rw [h2'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
              cases h3' : Builder.free.run p2.2 with | error _ => rw [h3'] at hr; cases hr | ok p3 =>
              simp only [h3', bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
              obtain ⟨sp1, hv1, _, _⟩ := safePost_free (lo := lo) (hi := hi) h1'
              obtain ⟨sp2, hv2, _, _⟩ := safePost_free (lo := lo) (hi := hi) h2'
              obtain ⟨sp3, hv3, _, _⟩ := safePost_free (lo := lo) (hi := hi) h3'
              have hv1' : hi ≤ p1.1 := hv1 ▸ hPIa.hiLe
              have hv2' : hi ≤ p2.1 := hv2 ▸ Nat.le_trans hPIa.hiLe sp1.prodLe
              have hv3' : hi ≤ p3.1 := hv3 ▸ Nat.le_trans (Nat.le_trans hPIa.hiLe sp1.prodLe) sp2.prodLe
              have hsp := safePost_trans sp1 (safePost_trans sp2 sp3)
              exact ⟨_, rfl, by simp [hlSz], hsp, postInv_of_ks hPIa hsp hksb,
                hSetOut _ (hOut3 (Or.inr hv1') (Or.inr hv2') (Or.inr hv3')), hConstKeep _ (fun _ _ _ hc => by rw [hnd] at hc; cases hc)⟩
            · cases hr
        · cases hr
      | low h =>
        rw [hnd] at hr; dsimp only at hr; rw [bm_run_bind] at hr
        have hdb : ∀ k, Outside lo hi (((digests.getD h none).getD #[]).getD k 0) := fun k => by
          cases hd : digests.getD h none with | none => simp [Array.getD]; exact Or.inl hlo | some d => exact outside_of_getD_0 hlo (hDig h d hd) k
        cases h1' : (Builder.pack _).run sa with | error _ => rw [h1'] at hr; cases hr | ok p1 =>
        rw [h1'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
        cases h2' : (Builder.pack _).run p1.2 with | error _ => rw [h2'] at hr; cases hr | ok p2 =>
        rw [h2'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
        cases h3' : (Builder.pack _).run p2.2 with | error _ => rw [h3'] at hr; cases hr | ok p3 =>
        simp only [h3', bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
        obtain ⟨sp1, hv1⟩ := safePost_pack hPIa.logW hPIa.hiLe hPIa.pz (outside_beBits hdb _ _) h1'
        have hPI1 := postInv_of_ks hPIa sp1 ((ks_pack _).ks h1')
        obtain ⟨sp2, hv2⟩ := safePost_pack hPI1.logW hPI1.hiLe hPI1.pz (outside_beBits hdb _ _) h2'
        have hPI2 := postInv_of_ks hPI1 sp2 ((ks_pack _).ks h2')
        obtain ⟨sp3, hv3⟩ := safePost_pack hPI2.logW hPI2.hiLe hPI2.pz (outside_beBits hdb _ _) h3'
        have hsp := safePost_trans sp1 (safePost_trans sp2 sp3)
        exact ⟨_, rfl, by simp [hlSz], hsp, postInv_of_ks hPIa hsp hksb,
          hSetOut _ (hOut3 (Or.inr hv1) (Or.inr hv2) (Or.inr hv3)), hConstKeep _ (fun _ _ _ hc => by rw [hnd] at hc; cases hc)⟩
      | narrow h =>
        rw [hnd] at hr; dsimp only at hr; rw [bm_run_bind] at hr
        have hdb : ∀ k, Outside lo hi (((digests.getD h none).getD #[]).getD k 0) := fun k => by
          cases hd : digests.getD h none with | none => simp [Array.getD]; exact Or.inl hlo | some d => exact outside_of_getD_0 hlo (hDig h d hd) k
        cases h1' : (Builder.pack _).run sa with | error _ => rw [h1'] at hr; cases hr | ok p1 =>
        rw [h1'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
        cases h2' : (Builder.pack _).run p1.2 with | error _ => rw [h2'] at hr; cases hr | ok p2 =>
        rw [h2'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
        cases h3' : (Builder.pack _).run p2.2 with | error _ => rw [h3'] at hr; cases hr | ok p3 =>
        simp only [h3', bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
        obtain ⟨sp1, hv1⟩ := safePost_pack hPIa.logW hPIa.hiLe hPIa.pz (outside_beBits hdb _ _) h1'
        have hPI1 := postInv_of_ks hPIa sp1 ((ks_pack _).ks h1')
        obtain ⟨sp2, hv2⟩ := safePost_pack hPI1.logW hPI1.hiLe hPI1.pz (outside_beBits hdb _ _) h2'
        have hPI2 := postInv_of_ks hPI1 sp2 ((ks_pack _).ks h2')
        obtain ⟨sp3, hv3⟩ := safePost_pack hPI2.logW hPI2.hiLe hPI2.pz (outside_beBits hdb _ _) h3'
        have hsp := safePost_trans sp1 (safePost_trans sp2 sp3)
        exact ⟨_, rfl, by simp [hlSz], hsp, postInv_of_ks hPIa hsp hksb,
          hSetOut _ (hOut3 (Or.inr hv1) (Or.inr hv2) (Or.inr hv3)), hConstKeep _ (fun _ _ _ hc => by rw [hnd] at hc; cases hc)⟩
      | wide h k =>
        rw [hnd] at hr; dsimp only at hr
        cases hrt : rates.getD h none with
        | none => rw [hrt] at hr; dsimp only at hr; rw [bm_run_bind, bm_run_throw] at hr; cases hr
        | some rt =>
          rw [hrt] at hr; dsimp only at hr; rw [bm_run_bind, bm_run_pure] at hr; dsimp only at hr; rw [bm_run_bind] at hr
          have hrb : ∀ i, Outside lo hi (rt.getD i 0) := outside_of_getD_0 hlo (hRt h rt hrt)
          cases h1' : (Builder.pack _).run sa with | error _ => rw [h1'] at hr; cases hr | ok p1 =>
          rw [h1'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
          cases h2' : (Builder.pack _).run p1.2 with | error _ => rw [h2'] at hr; cases hr | ok p2 =>
          rw [h2'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
          cases h3' : (Builder.pack _).run p2.2 with | error _ => rw [h3'] at hr; cases hr | ok p3 =>
          simp only [h3', bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
          obtain ⟨sp1, hv1⟩ := safePost_pack hPIa.logW hPIa.hiLe hPIa.pz (outside_beBits hrb _ _) h1'
          have hPI1 := postInv_of_ks hPIa sp1 ((ks_pack _).ks h1')
          obtain ⟨sp2, hv2⟩ := safePost_pack hPI1.logW hPI1.hiLe hPI1.pz (outside_beBits hrb _ _) h2'
          have hPI2 := postInv_of_ks hPI1 sp2 ((ks_pack _).ks h2')
          obtain ⟨sp3, hv3⟩ := safePost_pack hPI2.logW hPI2.hiLe hPI2.pz (outside_beBits hrb _ _) h3'
          have hsp := safePost_trans sp1 (safePost_trans sp2 sp3)
          exact ⟨_, rfl, by simp [hlSz], hsp, postInv_of_ks hPIa hsp hksb,
            hSetOut _ (hOut3 (Or.inr hv1) (Or.inr hv2) (Or.inr hv3)), hConstKeep _ (fun _ _ _ hc => by rw [hnd] at hc; cases hc)⟩
      | bits v shift width =>
        rw [hnd] at hr; dsimp only at hr
        cases hv_nd : g.getD v default with
        | input offset len =>
          rw [hv_nd] at hr; dsimp only at hr; rw [bm_run_bind, bm_run_pure] at hr; dsimp only at hr; rw [bm_run_bind_need] at hr; split at hr
          · rw [bm_run_bind] at hr
            cases h1' : (Builder.fresh 0).run sa with | error _ => rw [h1'] at hr; cases hr | ok p1 =>
            rw [h1'] at hr; dsimp only at hr; rw [bm_run_bind] at hr
            cases h2' : (Builder.fresh 0).run p1.2 with | error _ => rw [h2'] at hr; cases hr | ok p2 =>
            rw [h2'] at hr; dsimp only at hr
            obtain ⟨sp1, hv1, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) hPIa.logW h1'
            obtain ⟨sp2, hv2, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) (sp1.logEq.trans hPIa.logW) h2'
            have hv1' : hi ≤ p1.1 := Nat.le_trans hPIa.hiLe hv1
            have hv2' : hi ≤ p2.1 := Nat.le_trans (Nat.le_trans hPIa.hiLe sp1.prodLe) hv2
            have hsp12 := safePost_trans sp1 sp2
            have hPI2 := postInv_of_ks hPIa hsp12 ⟨((ks_fresh 0).ks h2').1.trans ((ks_fresh 0).ks h1').1, ((ks_fresh 0).ks h2').2.trans ((ks_fresh 0).ks h1').2⟩
            set field := (beBits (fun i => (bitSelf.getD i none).getD NONE) offset len).filterMap fun (e, x) =>
              if shift ≤ e && e < shift + width then some (e - shift, x) else none
            have hFieldOut : ∀ t ∈ field, Outside lo hi t.2 := by
              intro t ht; simp only [field, List.mem_filterMap] at ht
              rcases ht with ⟨⟨e, x⟩, hmem, hif⟩; split_ifs at hif; cases hif; exact outside_beBits hSB_out offset len (e, x) hmem
            cases hfl : field with
            | nil =>
              rw [hfl] at hr; dsimp only at hr; rw [bm_run_bind] at hr
              cases h3' : (Builder.fresh 0).run p2.2 with | error _ => rw [h3'] at hr; cases hr | ok p3 =>
              simp only [h3', bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
              obtain ⟨sp3, hv3, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) hPI2.logW h3'
              have hv3' : hi ≤ p3.1 := Nat.le_trans hPI2.hiLe hv3
              have hsp := safePost_trans hsp12 sp3
              exact ⟨_, rfl, by simp [hlSz], hsp, postInv_of_ks hPIa hsp hksb,
                hSetOut _ (hOut3 (Or.inr hv3') (Or.inr hv1') (Or.inr hv2')), hConstKeep _ (fun _ _ _ hc => by rw [hnd] at hc; cases hc)⟩
            | cons a tl =>
              cases tl with
              | nil =>
                rcases a with ⟨e, x⟩
                cases e with
                | zero =>
                  simp only [hfl, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
                  exact ⟨_, rfl, by simp [hlSz], hsp12, postInv_of_ks hPIa hsp12 hksb,
                    hSetOut _ (hOut3 (hFieldOut (0, x) (by rw [hfl]; exact List.mem_cons_self)) (Or.inr hv1') (Or.inr hv2')),
                    hConstKeep _ (fun _ _ _ hc => by rw [hnd] at hc; cases hc)⟩
                | succ e' =>
                  simp only [hfl] at hr; rw [bm_run_bind] at hr
                  cases h3' : (Builder.pack _).run p2.2 with | error _ => rw [h3'] at hr; cases hr | ok p3 =>
                  simp only [h3', bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
                  obtain ⟨sp3, hv3⟩ := safePost_pack hPI2.logW hPI2.hiLe hPI2.pz (fun t ht => hFieldOut t (by rw [hfl]; exact ht)) h3'
                  have hsp := safePost_trans hsp12 sp3
                  exact ⟨_, rfl, by simp [hlSz], hsp, postInv_of_ks hPIa hsp hksb,
                    hSetOut _ (hOut3 (Or.inr hv3) (Or.inr hv1') (Or.inr hv2')), hConstKeep _ (fun _ _ _ hc => by rw [hnd] at hc; cases hc)⟩
              | cons b tl' =>
                simp only [hfl] at hr; rw [bm_run_bind] at hr
                cases h3' : (Builder.pack _).run p2.2 with | error _ => rw [h3'] at hr; cases hr | ok p3 =>
                simp only [h3', bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
                obtain ⟨sp3, hv3⟩ := safePost_pack hPI2.logW hPI2.hiLe hPI2.pz (fun t ht => hFieldOut t (by rw [hfl]; exact ht)) h3'
                have hsp := safePost_trans hsp12 sp3
                exact ⟨_, rfl, by simp [hlSz], hsp, postInv_of_ks hPIa hsp hksb,
                  hSetOut _ (hOut3 (Or.inr hv3) (Or.inr hv1') (Or.inr hv2')), hConstKeep _ (fun _ _ _ hc => by rw [hnd] at hc; cases hc)⟩
          · cases hr
        | _ => rw [hv_nd] at hr; dsimp only at hr; rw [bm_run_bind, bm_run_throw] at hr; cases hr
      | add x y | mul x y =>
        rw [hnd] at hr; dsimp only at hr
        have hLx : ∀ m < 3, Outside lo hi (((lA.getD x none).getD #[]).getD m 0) := fun m _ => by
          cases hx : lA.getD x none with | none => simp [Array.getD]; exact Or.inl hlo | some lx => exact outside_of_getD_0 hlo (hlOut x lx hx) m
        have hLy : ∀ m < 3, Outside lo hi (((lA.getD y none).getD #[]).getD m 0) := fun m _ => by
          cases hy : lA.getD y none with | none => simp [Array.getD]; exact Or.inl hlo | some ly => exact outside_of_getD_0 hlo (hlOut y ly hy) m
        have hAr : ∀ (u' : Array ℕ) (e' : Array Bool) (op : Op) (a c : Array Val) (en : Bool),
            (∀ m < 3, Outside lo hi (a.getD m 0)) → (∀ m < 3, Outside lo hi (c.getD m 0)) →
            (do
              let l ← Builder.arith op a c en
              let res : Option (Array Val × Bool) ← pure (some (l, true))
              match res with
              | some (l, canEnd) => pure (ForInStep.yield (u', lA.set! id (some l), e'.set! id canEnd, frA))
              | none => pure (ForInStep.yield (u', lA, e', frA))).run sa = .ok (res, sb) →
            ∃ st1, res = .yield st1 ∧ st1.2.1.size = g.size ∧ SafePost lo hi sa sb ∧ PostInv lo hi sb ∧
              (∀ id' l, st1.2.1.getD id' none = some l → ∀ m < l.size, Outside lo hi (l.getD m NONE)) ∧
              (∀ id' < id + 1, live.getD id' false = true → ∀ c0 c1' c2', g.getD id' default = .const c0 c1' c2' →
                ∀ m < 3, hi ≤ ((st1.2.1.getD id' none).getD #[]).getD m NONE) := by
          intro u' e' op a c en hAout hBout har; rw [bm_run_bind] at har
          cases ha : (Builder.arith op a c en).run sa with | error _ => rw [ha] at har; cases har | ok pa =>
          simp only [ha, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at har; rcases har with ⟨rfl, rfl⟩
          obtain ⟨hsp, hsz, hv⟩ := safePost_arith hPIa.hiLe hAout hBout ha
          have hOutPa : ∀ m < pa.1.size, Outside lo hi (pa.1.getD m NONE) := fun m hm => by
            rw [array_getD_eq_getElem _ _ hm]
            have hvm := hv m (hsz ▸ hm); rw [array_getD_eq_getElem _ _ hm] at hvm; exact Or.inr hvm
          exact ⟨_, rfl, by simp [hlSz], hsp, postInv_of_ks hPIa hsp hksb, hSetOut _ hOutPa,
            hConstKeep _ (fun _ _ _ hc => by rw [hnd] at hc; cases hc)⟩
        have hAO : ∀ (b1 b2 b3 : Bool) (c1 c2 c3 c4 : Bool) (n1 n2 n3 n4 : ℕ),
            ∀ m < 3, Outside lo hi ((if b1 then ((lA.getD x none).getD #[], (lA.getD x none).getD #[], c1, n1)
              else if b2 then ((lA.getD x none).getD #[], (lA.getD y none).getD #[], c2, n2)
              else if b3 then ((lA.getD y none).getD #[], (lA.getD x none).getD #[], c3, n3)
              else ((lA.getD x none).getD #[], (lA.getD y none).getD #[], c4, n4)).1.getD m 0) :=
          fun _ _ _ _ _ _ _ _ _ _ _ m hm => by split_ifs <;> first | exact hLx m hm | exact hLy m hm
        have hBO : ∀ (b1 b2 b3 : Bool) (c1 c2 c3 c4 : Bool) (n1 n2 n3 n4 : ℕ),
            ∀ m < 3, Outside lo hi ((if b1 then ((lA.getD x none).getD #[], (lA.getD x none).getD #[], c1, n1)
              else if b2 then ((lA.getD x none).getD #[], (lA.getD y none).getD #[], c2, n2)
              else if b3 then ((lA.getD y none).getD #[], (lA.getD x none).getD #[], c3, n3)
              else ((lA.getD x none).getD #[], (lA.getD y none).getD #[], c4, n4)).2.1.getD m 0) :=
          fun _ _ _ _ _ _ _ _ _ _ _ m hm => by split_ifs <;> first | exact hLx m hm | exact hLy m hm
        exact bm_ite_elim hr
          (fun hr => bm_ite_elim hr (hAr _ _ _ _ _ _ (hAO _ _ _ _ _ _ _ _ _ _ _) (hBO _ _ _ _ _ _ _ _ _ _ _)) (hAr _ _ _ _ _ _ (hAO _ _ _ _ _ _ _ _ _ _ _) (hBO _ _ _ _ _ _ _ _ _ _ _)))
          (fun hr => bm_ite_elim hr (hAr _ _ _ _ _ _ (hAO _ _ _ _ _ _ _ _ _ _ _) (hBO _ _ _ _ _ _ _ _ _ _ _)) (hAr _ _ _ _ _ _ (hAO _ _ _ _ _ _ _ _ _ _ _) (hBO _ _ _ _ _ _ _ _ _ _ _)))
      | seed | hash _ _ _ =>
        simp only [hnd, bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
        exact ⟨_, rfl, hlSz, safePost_refl lo hi sa, hPIa, hlOut,
          fun id' hid' hlv' c0 c1' c2' hnd' m hm => by
            by_cases he : id' = id
            · subst he; rw [hnd] at hnd'; cases hnd'
            · exact hConst id' (by omega) hlv' c0 c1' c2' hnd' m hm⟩
      | ringWeight _ _ => rw [hnd] at hr; dsimp only at hr; rw [bm_run_bind, bm_run_throw] at hr; cases hr
    · simp only [hlv, Bool.false_eq_true, ↓reduceIte, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩
      exact ⟨_, rfl, hlSz, safePost_refl lo hi sa, hPIa, hlOut,
        fun id' hid' hlv' c0 c1' c2' hnd' m hm => by
          by_cases he : id' = id
          · subst he; exact absurd hlv' hlv
          · exact hConst id' (by omega) hlv' c0 c1' c2' hnd' m hm⟩
  have hAux : ∀ (rem k : ℕ) (st0 : Array ℕ × Array (Option (Array Val)) × Array Bool × Array (ℕ × Array Val))
      {sa sb : St} {stf : Array ℕ × Array (Option (Array Val)) × Array Bool × Array (ℕ × Array Val)},
      k + rem = g.size → st0.2.1.size = g.size → PostInv lo hi sa →
      (∀ id' l, st0.2.1.getD id' none = some l → ∀ m < l.size, Outside lo hi (l.getD m NONE)) →
      (∀ id' < k, live.getD id' false = true → ∀ c0 c1' c2', g.getD id' default = .const c0 c1' c2' →
        ∀ m < 3, hi ≤ ((st0.2.1.getD id' none).getD #[]).getD m NONE) →
      (forIn (m := BM) (List.range' k rem 1) st0 (limbBody g live hashed bitSelf digests rates statementLimb)).run sa = .ok (stf, sb) →
      SafePost lo hi sa sb ∧
      (∀ id' l, stf.2.1.getD id' none = some l → ∀ m < l.size, Outside lo hi (l.getD m NONE)) ∧
      (∀ id' < g.size, live.getD id' false = true → ∀ c0 c1' c2', g.getD id' default = .const c0 c1' c2' →
        ∀ m < 3, hi ≤ ((stf.2.1.getD id' none).getD #[]).getD m NONE) := by
    intro rem; induction rem with
    | zero =>
      intro k st0 sa sb stf hk _ _ hlO hcO hr
      have hke : k = g.size := (by omega); subst hke
      simp only [List.range'_zero, List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩; exact ⟨safePost_refl lo hi sa, hlO, hcO⟩
    | succ rem ih =>
      intro k st0 sa sb stf hk hlSz hPIa hlO hcO hr
      rw [List.range'_succ, List.forIn_cons, bm_run_bind] at hr
      cases h1' : (limbBody g live hashed bitSelf digests rates statementLimb k st0).run sa with
      | error _ => rw [h1'] at hr; cases hr
      | ok p1 =>
        rw [h1'] at hr; dsimp only at hr
        obtain ⟨st1, hy, hlSz1, hsp1, hPI1, hlO1, hcO1⟩ := hStep k st0 (by omega) hlSz hPIa hlO hcO h1'
        rw [hy] at hr; dsimp only at hr
        obtain ⟨hsp2, hlO2, hcO2⟩ := ih (k + 1) st1 (by omega) hlSz1 hPI1 hlO1 hcO1 hr
        exact ⟨safePost_trans hsp1 hsp2, hlO2, hcO2⟩
  unfold phaseLimbs at h1; rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1
  have hrg : List.range' ([0:g.size] : Std.Legacy.Range).start ([0:g.size] : Std.Legacy.Range).size ([0:g.size] : Std.Legacy.Range).step = List.range' 0 g.size 1 := by
    simp [Std.Legacy.Range.size]
  rw [hrg] at h1
  obtain ⟨hsp, hlO, hcO⟩ := hAux g.size 0 _ (by omega) (by simp) hPI
    (fun id' l hl => by simp [Array.getD] at hl) (fun _ h => by omega) h1
  exact ⟨s2', h2, hI', hR', hK', postInv_of_ks hPI hsp hks, postStep_of_ks hsp hpm hpr hks, hlO, hcO, hFR_nip⟩

private theorem postSeed_claims_spec {g : Array Node} {hashed : Array Bool}
    {callWords : List (List Word)} {hashedClaims : List ℕ}
    {bitSelf : Array (Option Val)} {limbs : Array (Option (Array Val))}
    {lo hi : ℕ} {Z : List ℕ}
    (hlo : 0 < lo) (hhi : hi < NONE)
    (hBS_lt : ∀ k v, bitSelf.getD k none = some v → v < lo)
    (hLimbs : ∀ id l, limbs.getD id none = some l → ∀ m < l.size, Outside lo hi (l.getD m NONE))
    {s1 s2 s1' : St} {claims : Array ClaimT}
    (hI : Inv Z s1) (hR : StRel Z s1 s2) (hK : KLive s1) (hPI : PostInv lo hi s1)
    (h1 : (phaseClaims g hashed callWords hashedClaims bitSelf limbs).run s1 = .ok (claims, s1'))
    (hlt : s1'.producer.size < NONE) :
    ∃ s2', (phaseClaims g hashed callWords hashedClaims bitSelf limbs).run s2 = .ok (claims, s2') ∧
      Inv Z s1' ∧ StRel Z s1' s2' ∧ KLive s1' ∧ PostInv lo hi s1' ∧ PostStep lo hi s1 s1' := by
  have hSB_out : ∀ k, Outside lo hi ((bitSelf.getD k none).getD NONE) := fun k => by
    cases hk : bitSelf.getD k none with | none => exact outside_NONE hhi | some v => exact Or.inl (hBS_lt k v hk)
  have hCB_noV : ∀ (bs : List UInt8) (i : ℕ) (v : Val), (Builder.constantBits bs).getD i .zero ≠ .v v := by
    intro bs i v; unfold Builder.constantBits
    by_cases hlt' : i < 8 * bs.length
    · rw [array_getD_eq_getElem _ _ (by simp [hlt']), List.getElem_toArray, List.getElem_map, List.getElem_range]
      split <;> exact Bit.noConfusion
    · simp [Array.getD, hlt']
  have hAppendCB : ∀ (m : Array Bit) (bs : List UInt8),
      (∀ i < m.size, ∀ v, m.getD i .zero = .v v → Outside lo hi v) →
      ∀ i < (m ++ Builder.constantBits bs).size, ∀ v, (m ++ Builder.constantBits bs).getD i .zero = .v v → Outside lo hi v := by
    intro m bs hm i hi' v hv
    by_cases hlt' : i < m.size
    · rw [array_getD_append_lt _ _ _ _ hlt'] at hv; exact hm i hlt' v hv
    · rw [array_getD_append_ge _ _ _ _ (Nat.le_of_not_lt hlt')] at hv; exact absurd hv (hCB_noV bs _ v)
  have hCopyLoop : ∀ (a b : ℕ) (m0 : Array Bit) {sa sb : St} {mf : Array Bit},
      PostInv lo hi sa → (∀ i < m0.size, ∀ v, m0.getD i .zero = .v v → Outside lo hi v) →
      (forIn (m := BM) [a:b] m0 fun i message =>
        if message.size < 1088 then do
          let x ← Builder.copy ((bitSelf.getD i none).getD NONE)
          pure (ForInStep.yield (message.push (.v x)))
        else do
          let x ← pure ((bitSelf.getD i none).getD NONE)
          pure (ForInStep.yield (message.push (.v x)))).run sa = .ok (mf, sb) →
      SafePost lo hi sa sb ∧ sb.keccaks = sa.keccaks ∧ sb.sponges = sa.sponges ∧
      (∀ i < mf.size, ∀ v, mf.getD i .zero = .v v → Outside lo hi v) := by
    intro a b m0 sa sb mf hPIa hm0 hr
    have hAux : ∀ (xs : List ℕ) (m : Array Bit) {sx sy : St} {m' : Array Bit},
        PostInv lo hi sx → (∀ i < m.size, ∀ v, m.getD i .zero = .v v → Outside lo hi v) →
        (forIn (m := BM) xs m fun i message =>
          if message.size < 1088 then do
            let x ← Builder.copy ((bitSelf.getD i none).getD NONE)
            pure (ForInStep.yield (message.push (.v x)))
          else do
            let x ← pure ((bitSelf.getD i none).getD NONE)
            pure (ForInStep.yield (message.push (.v x)))).run sx = .ok (m', sy) →
        SafePost lo hi sx sy ∧ sy.keccaks = sx.keccaks ∧ sy.sponges = sx.sponges ∧
        (∀ i < m'.size, ∀ v, m'.getD i .zero = .v v → Outside lo hi v) := by
      intro xs; induction xs with
      | nil => intro m sx sy m' _ hm h0; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩; exact ⟨safePost_refl lo hi sx, rfl, rfl, hm⟩
      | cons i xs ih =>
        intro m sx sy m' hPIx hm h0; rw [List.forIn_cons, bm_run_bind] at h0
        have hPush : ∀ (x : Val), Outside lo hi x → ∀ idx < (m.push (.v x)).size, ∀ w, (m.push (.v x)).getD idx .zero = .v w → Outside lo hi w := by
          intro x hx idx hidx w hw; rw [Array.size_push] at hidx
          by_cases hlt' : idx < m.size
          · rw [array_getD_push_lt _ _ _ _ hlt'] at hw; exact hm idx hlt' w hw
          · have : idx = m.size := (by omega); subst this; rw [array_getD_push_eq] at hw; cases hw; exact hx
        by_cases hsz : m.size < 1088
        · simp only [hsz, ↓reduceIte, bm_run_bind] at h0
          cases hc : (Builder.copy ((bitSelf.getD i none).getD NONE)).run sx with
          | error _ => rw [hc] at h0; cases h0
          | ok pc =>
            simp only [hc, bm_run_pure] at h0
            obtain ⟨sp1, hv1⟩ := safePost_copy hPIx.hiLe (hSB_out i) hc
            have hks1 := (ks_copy _).ks hc
            obtain ⟨sp2, hkk2, hsp2, hm2⟩ := ih _ (postInv_of_ks hPIx sp1 hks1) (hPush pc.1 (Or.inr hv1)) h0
            exact ⟨safePost_trans sp1 sp2, hkk2.trans hks1.1, hsp2.trans hks1.2, hm2⟩
        · simp only [hsz, ↓reduceIte, bm_run_bind, bm_run_pure] at h0
          exact ih _ hPIx (hPush _ (hSB_out i)) h0
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hr; exact hAux _ m0 hPIa hm0 hr
  have hWordPost : ∀ words k (msg : Array Bit) (frees : Array (ℕ × Array Val × Array Val × Array Val))
      {sa sb : St} {res : ForInStep (Array Bit × Array (ℕ × Array Val × Array Val × Array Val))},
      PostInv lo hi sa → (∀ i < msg.size, ∀ v, msg.getD i .zero = .v v → Outside lo hi v) →
      (claimWordBody g hashed bitSelf limbs words k (msg, frees)).run sa = .ok (res, sb) →
      ∃ st', res = .yield st' ∧ SafePost lo hi sa sb ∧ sb.keccaks = sa.keccaks ∧ sb.sponges = sa.sponges ∧
        ∀ i < st'.1.size, ∀ v, st'.1.getD i .zero = .v v → Outside lo hi v := by
    intro words k msg frees sa sb res hPIa hm hr
    have hFreeStep : ∀ id, (match limbs.getD id none with
        | some l => do
          let l ← pure l
          let p ← Builder.freeElement l id msg
          pure (ForInStep.yield (p.1, frees.push p.2))
        | none => do
          let l ← throw "a claim's element has limbs"
          let p ← Builder.freeElement l id msg
          pure (ForInStep.yield (p.1, frees.push p.2))).run sa = .ok (res, sb) →
        ∃ st', res = .yield st' ∧ SafePost lo hi sa sb ∧ sb.keccaks = sa.keccaks ∧ sb.sponges = sa.sponges ∧
          ∀ i < st'.1.size, ∀ v, st'.1.getD i .zero = .v v → Outside lo hi v := by
      intro id hf
      cases hl : limbs.getD id none with
      | none => rw [hl] at hf; dsimp only at hf; rw [bm_run_bind, bm_run_throw] at hf; cases hf
      | some l =>
        simp only [hl, bm_run_bind, bm_run_pure] at hf
        cases hfe : (Builder.freeElement l id msg).run sa with
        | error _ => rw [hfe] at hf; cases hf
        | ok pfe =>
          simp only [hfe, Except.ok.injEq, Prod.mk.injEq] at hf; rcases hf with ⟨rfl, rfl⟩
          obtain ⟨hsp, hmo⟩ := safePost_freeElement hPIa.logW hPIa.hiLe hPIa.pz (fun i _ => outside_of_getD_0 hlo (hLimbs id l hl) i) hm hfe
          obtain ⟨hkk, hspg⟩ := (ks_freeElement l id msg).ks hfe
          exact ⟨_, rfl, hsp, hkk, hspg, hmo⟩
    unfold claimWordBody at hr; dsimp only at hr
    split at hr
    · next at_ _ =>
      rw [bm_run_bind_need] at hr; split at hr
      · rw [bm_run_bind] at hr
        cases hc : (forIn (m := BM) [8 * at_:8 * (at_ + 32)] msg _).run sa with | error _ => rw [hc] at hr; cases hr | ok pc =>
        simp only [hc, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
        obtain ⟨sp, hk, hs, hmo⟩ := hCopyLoop _ _ msg hPIa hm hc; exact ⟨_, rfl, sp, hk, hs, hmo⟩
      · cases hr
    · simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩; exact ⟨_, rfl, safePost_refl lo hi sa, rfl, rfl, hAppendCB msg _ hm⟩
    · rw [bm_run_bind_need] at hr; split at hr
      · simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩; exact ⟨_, rfl, safePost_refl lo hi sa, rfl, rfl, hAppendCB msg _ hm⟩
      · cases hr
    · next _ id _ =>
      split at hr
      · simp only [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩; exact ⟨_, rfl, safePost_refl lo hi sa, rfl, rfl, hAppendCB msg _ hm⟩
      · next offset _ _ =>
        exact bm_ite_elim hr
          (fun hr => by
            rw [bm_run_bind] at hr
            cases hc : (forIn (m := BM) [8 * offset:8 * (offset + 24)] msg _).run sa with | error _ => rw [hc] at hr; cases hr | ok pc =>
            simp only [hc, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
            obtain ⟨sp, hk, hs, hmo⟩ := hCopyLoop _ _ msg hPIa hm hc; exact ⟨_, rfl, sp, hk, hs, hmo⟩)
          (hFreeStep id)
      · exact hFreeStep id hr
    · rw [bm_run_throw] at hr; cases hr
  obtain ⟨s2', h2, hI', hR'⟩ := (preserves_phaseClaims g hashed callWords hashedClaims bitSelf limbs).sim hI hR h1 hlt
  have hK' := (kpres_phaseClaims g hashed callWords hashedClaims bitSelf limbs).klive hI.toEmpty hK h1 hlt
  have hClaimPost : ∀ j cl {sa sb : St} {res : ForInStep (Array ClaimT)},
      PostInv lo hi sa → sb.producer.size < NONE →
      (claimBody g hashed callWords hashedClaims bitSelf limbs j cl).run sa = .ok (res, sb) →
      PostInv lo hi sb ∧ PostStep lo hi sa sb := by
    intro j cl sa sb res hPIa hltb hr
    unfold claimBody at hr; rw [bm_run_bind_need] at hr; split at hr
    · rw [bm_run_bind] at hr
      cases hw : (forIn (m := BM) [0:(callWords.getD (hashedClaims.getD j 0) []).length] _ _).run sa with
      | error _ => rw [hw] at hr; cases hr
      | ok pw =>
        rw [hw] at hr; dsimp only at hr
        have hWordsLoop : ∀ (ws : List Word) (xs : List ℕ) (m0 : Array Bit) (f0 : Array (ℕ × Array Val × Array Val × Array Val))
            {sx sy : St} {res' : Array Bit × Array (ℕ × Array Val × Array Val × Array Val)},
            PostInv lo hi sx → (∀ i < m0.size, ∀ v, m0.getD i .zero = .v v → Outside lo hi v) →
            (forIn (m := BM) xs (m0, f0) (claimWordBody g hashed bitSelf limbs ws)).run sx = .ok (res', sy) →
            SafePost lo hi sx sy ∧ sy.keccaks = sx.keccaks ∧ sy.sponges = sx.sponges ∧
            (∀ i < res'.1.size, ∀ v, res'.1.getD i .zero = .v v → Outside lo hi v) := by
          intro ws xs; induction xs with
          | nil => intro m0 f0 sx sy res' _ hm h0; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩; exact ⟨safePost_refl lo hi sx, rfl, rfl, hm⟩
          | cons k xs ih =>
            intro m0 f0 sx sy res' hPIx hm h0; rw [List.forIn_cons, bm_run_bind] at h0
            cases hst : (claimWordBody g hashed bitSelf limbs ws k (m0, f0)).run sx with
            | error _ => rw [hst] at h0; cases h0
            | ok pst =>
              rw [hst] at h0; dsimp only at h0
              obtain ⟨st', hy, sp1, hk1, hs1, hm1⟩ := hWordPost ws k m0 f0 hPIx hm hst
              rw [hy] at h0; dsimp only at h0
              obtain ⟨sp2, hk2, hs2, hm2⟩ := ih st'.1 st'.2 (postInv_of_ks hPIx sp1 ⟨hk1, hs1⟩) hm1 h0
              exact ⟨safePost_trans sp1 sp2, hk2.trans hk1, hs2.trans hs1, hm2⟩
        have hpm_w := (kpres_forIn_range _ _ _ (preserves_claimWordBody g hashed bitSelf limbs _) (kpres_claimWordBody g hashed bitSelf limbs _)).pmono hw
        have hpr_w := (preserves_forIn_range _ _ _ (preserves_claimWordBody g hashed bitSelf limbs _)).prodStable hw
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hw
        obtain ⟨sp_w, hk_w, hs_w, hm_w⟩ := hWordsLoop _ _ _ _ hPIa (fun i _ v hv => absurd hv (hCB_noV _ i v)) hw
        have hPI_w := postInv_of_ks hPIa sp_w ⟨hk_w, hs_w⟩
        have hSt_w := postStep_of_ks sp_w hpm_w hpr_w ⟨hk_w, hs_w⟩
        rw [bm_run_bind_need] at hr; split at hr
        · rw [bm_run_bind] at hr
          cases hk : (Builder.keccak256 pw.1.1).run pw.2 with | error _ => rw [hk] at hr; cases hr | ok pk =>
          rw [hk] at hr; dsimp only at hr; rw [bm_run_bind] at hr
          cases hl4 : (forIn (m := BM) [0:4] (#[] : Array Val) _).run pk.2 with | error _ => rw [hl4] at hr; cases hr | ok pl4 =>
          rw [hl4] at hr; dsimp only at hr; rw [bm_run_bind] at hr
          cases hpt : (Builder.portOf pl4.1 (.claimHash j)).run pl4.2 with | error _ => rw [hpt] at hr; cases hr | ok ppt =>
          simp only [hpt, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
          have hlt_pl4 : pl4.2.producer.size < NONE := Nat.lt_of_le_of_lt ((preserves_portOf _ _).mono hpt) hltb
          have hlt_pk : pk.2.producer.size < NONE := Nat.lt_of_le_of_lt ((preserves_forIn_range _ _ _ fun _ _ => preserves_bind (preserves_pack _) fun _ => preserves_pure _).mono hl4) hlt_pl4
          obtain ⟨hPI_k, hSt_k, hdigGe⟩ := postInv_keccak256Lanes hPI_w hm_w hk hlt_pk
          have hpm_l4 := (kpres_forIn_range _ _ _ (fun _ _ => preserves_bind (preserves_pack _) fun _ => preserves_pure _) (fun _ _ => kpres_bind (preserves_pack _) (kpres_pack _) fun _ => kpres_pure _)).pmono hl4
          have hpr_l4 := (preserves_forIn_range _ _ _ (fun _ _ => preserves_bind (preserves_pack _) fun _ => preserves_pure _)).prodStable hl4
          have hks_l4 := (ks_forIn_range fun _ _ => ks_bind (ks_pack _) fun _ => ks_pure _).ks hl4
          have hL4Post : ∀ (xs : List ℕ) (a0 : Array Val) {sx sy : St} {af : Array Val},
              PostInv lo hi sx → (∀ i < a0.size, hi ≤ a0.getD i NONE) →
              (forIn (m := BM) xs a0 fun l limbs4 => do let v ← Builder.pack (beBits (fun i => pk.1.getD i 0) (8 * l) 8); pure (ForInStep.yield (limbs4.push v))).run sx = .ok (af, sy) →
              SafePost lo hi sx sy ∧ ∀ i < af.size, hi ≤ af.getD i NONE := by
            intro xs; induction xs with
            | nil => intro a0 sx sy af _ ha h0; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩; exact ⟨safePost_refl lo hi sx, ha⟩
            | cons l xs ih =>
              intro a0 sx sy af hPIx ha h0; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h0
              cases hp : (Builder.pack _).run sx with | error _ => rw [hp] at h0; cases h0 | ok pp =>
              simp only [hp, bm_run_pure] at h0
              obtain ⟨sp1, hv1⟩ := safePost_pack hPIx.logW hPIx.hiLe hPIx.pz (outside_beBits (outside_of_getD_0 hlo (fun i hi' => Or.inr (hdigGe i hi'))) _ _) hp
              have ha1 : ∀ i < (a0.push pp.1).size, hi ≤ (a0.push pp.1).getD i NONE := by
                intro i hi'; rw [Array.size_push] at hi'
                by_cases hlt' : i < a0.size
                · rw [array_getD_push_lt _ _ _ _ hlt']; exact ha i hlt'
                · have : i = a0.size := (by omega); subst this; rw [array_getD_push_eq]; exact hv1
              obtain ⟨sp2, haf⟩ := ih _ (postInv_of_ks hPIx sp1 ((ks_pack _).ks hp)) ha1 h0; exact ⟨safePost_trans sp1 sp2, haf⟩
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hl4
          obtain ⟨sp_l4, hl4Ge⟩ := hL4Post _ #[] hPI_k (fun _ hi' => by simp at hi') hl4
          have hPI_l4 := postInv_of_ks hPI_k sp_l4 hks_l4
          have hSt_l4 := postStep_of_ks sp_l4 hpm_l4 hpr_l4 hks_l4
          have hsp_pt := safePost_portOf (fun l _ => outside_of_getD_0 hlo (fun i hi' => Or.inr (hl4Ge i hi')) l) hpt
          have hks_pt := (ks_portOf _ _).ks hpt
          exact ⟨postInv_of_ks hPI_l4 hsp_pt hks_pt,
            postStep_trans hSt_w (postStep_trans hSt_k (postStep_trans hSt_l4 (postStep_of_ks hsp_pt ((kpres_portOf _ _).pmono hpt) ((preserves_portOf _ _).prodStable hpt) hks_pt)))⟩
        · cases hr
    · cases hr
  have hAllPost : ∀ (xs : List ℕ) (a0 : Array ClaimT) {sa sb : St} {af : Array ClaimT},
      PostInv lo hi sa → sb.producer.size < NONE →
      (forIn (m := BM) xs a0 (claimBody g hashed callWords hashedClaims bitSelf limbs)).run sa = .ok (af, sb) →
      PostInv lo hi sb ∧ PostStep lo hi sa sb := by
    intro xs; induction xs with
    | nil => intro a0 sa sb af hPIa _ hr; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩; exact ⟨hPIa, postStep_refl lo hi sa⟩
    | cons j xs ih =>
      intro a0 sa sb af hPIa hltb hr; rw [List.forIn_cons, bm_run_bind] at hr
      cases h1' : (claimBody g hashed callWords hashedClaims bitSelf limbs j a0).run sa with
      | error _ => rw [h1'] at hr; cases hr
      | ok p1 =>
        rw [h1'] at hr; dsimp only at hr
        cases hp1 : p1.1 with
        | done _ => simp only [hp1, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨_, rfl⟩; exact hClaimPost j a0 hPIa hltb h1'
        | yield a1 =>
          rw [hp1] at hr
          have hlt1 : p1.2.producer.size < NONE :=
            Nat.lt_of_le_of_lt ((preserves_forIn_list xs a1 _ fun j' _ cl' => preserves_claimBody g hashed callWords hashedClaims bitSelf limbs j' cl').mono hr) hltb
          obtain ⟨hPI1, hSt1⟩ := hClaimPost j a0 hPIa hlt1 h1'
          obtain ⟨hPI2, hSt2⟩ := ih a1 hPI1 hltb hr
          exact ⟨hPI2, postStep_trans hSt1 hSt2⟩
  unfold phaseClaims at h1; rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1
  obtain ⟨hPI', hStep'⟩ := hAllPost _ #[] hPI hlt h1
  exact ⟨s2', h2, hI', hR', hK', hPI', hStep'⟩

private theorem claims_loop_sponges_ge {g : Array Node} {hashed : Array Bool}
    {callWords : List (List Word)} {hashedClaims : List ℕ}
    {bitSelf : Array (Option Val)} {limbs : Array (Option (Array Val))}
    {s0 s1 : St} {claims : Array ClaimT}
    (h1 : (phaseClaims g hashed callWords hashedClaims bitSelf limbs).run s0 = .ok (claims, s1)) :
    ∀ sp ∈ s1.sponges.toList, sp ∈ s0.sponges.toList ∨ 656 ≤ sp.message.size := by
  have hAux : ∀ (xs : List ℕ) (a0 : Array ClaimT) {sa sb : St} {af : Array ClaimT},
      (forIn (m := BM) xs a0 (claimBody g hashed callWords hashedClaims bitSelf limbs)).run sa = .ok (af, sb) →
      ∀ sp ∈ sb.sponges.toList, sp ∈ sa.sponges.toList ∨ 656 ≤ sp.message.size := by
    intro xs; induction xs with
    | nil => intro a0 sa sb af hr sp hsp; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩; exact Or.inl hsp
    | cons j xs ih =>
      intro a0 sa sb af hr; rw [List.forIn_cons, bm_run_bind] at hr; unfold claimBody at hr
      rw [bm_run_bind_need] at hr
      by_cases hlen : (3 ≤ (callWords.getD (hashedClaims.getD j 0) []).length && (callWords.getD (hashedClaims.getD j 0) []).length - 3 < 256) = true
      · rw [ite_eq_left hlen] at hr; rw [bm_run_bind] at hr
        cases hw : (forIn (m := BM) [0:(callWords.getD (hashedClaims.getD j 0) []).length] _ _).run sa with
        | error _ => rw [hw] at hr; cases hr
        | ok pw =>
          rw [hw] at hr; dsimp only at hr
          have hsp_w : pw.2.sponges = sa.sponges := ((ks_forIn_range (ks_claimWordBody g hashed bitSelf limbs _)).ks hw).2
          rw [bm_run_bind_need] at hr
          by_cases hmsz : (pw.1.1.size == 8 * (82 + 24 * ((callWords.getD (hashedClaims.getD j 0) []).length - 3))) = true
          · rw [ite_eq_left hmsz] at hr
            have h656 : 656 ≤ pw.1.1.size := by have := beq_iff_eq.mp hmsz; omega
            rw [bm_run_bind] at hr
            cases hk : (Builder.keccak256 pw.1.1).run pw.2 with | error _ => rw [hk] at hr; cases hr | ok pk =>
            rw [hk] at hr; dsimp only at hr; rw [bm_run_bind] at hr
            cases hl4 : (forIn (m := BM) [0:4] (#[] : Array Val) _).run pk.2 with | error _ => rw [hl4] at hr; cases hr | ok pl4 =>
            rw [hl4] at hr; dsimp only at hr; rw [bm_run_bind] at hr
            cases hpt : (Builder.portOf pl4.1 (.claimHash j)).run pl4.2 with | error _ => rw [hpt] at hr; cases hr | ok ppt =>
            simp only [hpt, bm_run_pure] at hr
            have hsp_tail : ppt.2.sponges = pk.2.sponges :=
              ((ks_portOf _ _).ks hpt).2.trans ((ks_forIn_range fun _ _ => ks_bind (ks_pack _) fun _ => ks_pure _).ks hl4).2
            obtain ⟨_, _, hspSz, hspEq, hspMsg, _, _⟩ := keccak256Lanes_keccaks_perms hk
            intro sp hsp
            rcases ih _ hr sp hsp with hin | hge
            · rw [hsp_tail, Array.mem_toList_iff, Array.mem_iff_getElem] at hin
              obtain ⟨idx, hidx, rfl⟩ := hin
              by_cases hlt' : idx < pw.2.sponges.size
              · left
                have heq := hspEq idx hlt'
                rw [array_getD_eq_getElem _ _ hidx, array_getD_eq_getElem _ _ hlt'] at heq
                rw [heq, ← hsp_w]; exact Array.getElem_mem_toList hlt'
              · right
                have : idx = pw.2.sponges.size := (by omega); subst this
                have hmeq : pk.2.sponges[pw.2.sponges.size].message = pw.1.1 := by simpa [Array.getD, hidx] using hspMsg
                rw [hmeq]; exact h656
            · exact Or.inr hge
          · rw [ite_eq_right hmsz] at hr; cases hr
      · rw [ite_eq_right hlen] at hr; cases hr
  unfold phaseClaims at h1; rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1
  exact hAux _ #[] h1

private theorem postSeed_ports_spec {g : Array Node} {hashed : Array Bool}
    {bitSelf : Array (Option Val)} {limbs : Array (Option (Array Val))}
    {statementLimb : Array Val} {zero rootsAt : List ℕ}
    {callWords : List (List Word)} {hashedClaims : List ℕ}
    {lo hi : ℕ} {Z : List ℕ}
    (hlo : 0 < lo) (hhi : hi < NONE)
    (hBS_lt : ∀ k v, bitSelf.getD k none = some v → v < lo)
    (hLimbs : ∀ id l, limbs.getD id none = some l → ∀ m < l.size, Outside lo hi (l.getD m NONE))
    (hSL : ∀ i < statementLimb.size, hi ≤ statementLimb.getD i NONE)
    {s1 s2 s1' : St} {rootLimbs : Array (Array Val)} {elementNodes : Array ℕ}
    (hI : Inv Z s1) (hR : StRel Z s1 s2) (hK : KLive s1) (hPI : PostInv lo hi s1)
    (h1 : (phasePorts g hashed bitSelf limbs statementLimb zero rootsAt callWords hashedClaims).run s1 = .ok ((rootLimbs, elementNodes), s1'))
    (hlt : s1'.producer.size < NONE) :
    ∃ s2', (phasePorts g hashed bitSelf limbs statementLimb zero rootsAt callWords hashedClaims).run s2 = .ok ((rootLimbs, elementNodes), s2') ∧
      Inv Z s1' ∧ StRel Z s1' s2' ∧ KLive s1' ∧ PostInv lo hi s1' ∧ PostStep lo hi s1 s1' := by
  have hSB_out : ∀ k, Outside lo hi ((bitSelf.getD k none).getD NONE) := fun k => by
    cases hk : bitSelf.getD k none with | none => exact outside_NONE hhi | some v => exact Or.inl (hBS_lt k v hk)
  have hL_out : ∀ id l, Outside lo hi (((limbs.getD id none).getD #[]).getD l 0) := fun id l => by
    cases hl : limbs.getD id none with | none => simp [Array.getD]; exact Or.inl hlo | some arr => exact outside_of_getD_0 hlo (hLimbs id arr hl) l
  obtain ⟨s2', h2, hI', hR'⟩ := (preserves_phasePorts g hashed bitSelf limbs statementLimb zero rootsAt callWords hashedClaims).sim hI hR h1 hlt
  have hK' := (kpres_phasePorts g hashed bitSelf limbs statementLimb zero rootsAt callWords hashedClaims).klive hI.toEmpty hK h1 hlt
  have hpm := (kpres_phasePorts g hashed bitSelf limbs statementLimb zero rootsAt callWords hashedClaims).pmono h1
  have hpr := (preserves_phasePorts g hashed bitSelf limbs statementLimb zero rootsAt callWords hashedClaims).prodStable h1
  have hks := (ks_phasePorts g hashed bitSelf limbs statementLimb zero rootsAt callWords hashedClaims).ks h1
  unfold phasePorts at h1; rw [bm_run_bind] at h1
  cases hzp : (forIn (m := BM) zero 0 _).run s1 with | error _ => rw [hzp] at h1; cases h1 | ok pzp =>
  rw [hzp] at h1; dsimp only at h1
  have hzp_sp : SafePost lo hi s1 pzp.2 := (safePost_forIn_list zero 0 _ (fun _ _ => True) (fun id _ _ sa sb res _ hr =>
    ⟨by
      cases hnd : g.getD id default <;> (rw [hnd] at hr; dsimp only at hr) <;>
        first
        | (rw [bm_run_bind_need] at hr; split at hr <;> ((try rw [bm_run_pure] at hr); cases hr <;> exact safePost_refl lo hi sa))
        | (rw [bm_run_bind] at hr; cases hp : (Builder.portOf _ _).run sa with | error _ => rw [hp] at hr; cases hr | ok pp => simp only [hp, bm_run_pure] at hr; cases hr; exact safePost_portOf (fun l _ => hL_out id l) hp),
     by cases res <;> trivial⟩) trivial hzp).1
  have hzp_ks := (ks_forIn_list fun id _ => by cases g.getD id default <;> first | exact ks_bind (ks_need _ _) fun _ => ks_pure _ | exact ks_bind (ks_portOf _ _) fun _ => ks_pure _).ks hzp
  have hPI1 := postInv_of_ks hPI hzp_sp hzp_ks
  have hAfterPad : ∀ {sStart : St}, PostInv lo hi sStart →
      (do
        Builder.portOf statementLimb .statement
        let encoded := (List.range callWords.length).filter fun ci => !hashedClaims.contains ci
        let mut rootOf : List (ℕ × ℕ) := []
        let mut nRoots := 0
        let mut rootLimbs : Array (Array Val) := #[]
        let streamBit := fun (i : ℕ) => (bitSelf.getD i none).getD NONE
        for at_ in rootsAt do
          need ((List.range 32).all fun i => hashed.getD (at_ + i) false) "a root is hashed"
          let mut rl : Array Val := #[]
          for first in [24, 16, 8, 0] do
            rl := rl.push (← Builder.pack (beBits streamBit (at_ + first) 8))
          rootOf := rootOf ++ [(at_, nRoots)]
          rootLimbs := rootLimbs.push rl
          Builder.portOf rl (.root nRoots)
          nRoots := nRoots + 1
        let mut elementNodes : Array ℕ := #[]
        let mut circuitCalls : List (List CallWord) := []
        for call in encoded.map fun ci => callWords.getD ci [] do
          let mut words : List CallWord := []
          let mut k := 0
          for w in call do
            let cw ← match w with
              | .const bytes => pure (CallWord.const bytes)
              | .stream at_ => match rootOf.lookup at_ with
                | some i => pure (CallWord.root i)
                | none => throw "a stream word that is no root"
              | .node id =>
                match g.getD id default, pairCoordinate g id with
                | .const c0 c1 c2, _ => pure (CallWord.const (elementWord (F192.new c0 c1 c2)))
                | _, some (z, coordinate) => do
                  let e ← match elementNodes.findIdx? (· == z) with
                    | some e => pure e
                    | none => do elementNodes := elementNodes.push z; pure (elementNodes.size - 1)
                  pure (CallWord.pair e coordinate)
                | _, none => do
                  let e ← match elementNodes.findIdx? (· == id) with
                    | some e => pure e
                    | none => do elementNodes := elementNodes.push id; pure (elementNodes.size - 1)
                  pure (CallWord.element e)
            words := words ++ [cw]
            k := k + 1
          circuitCalls := circuitCalls ++ [words]
        for e in [0:elementNodes.size] do
          Builder.portOf ((limbs.getD (elementNodes.getD e 0) none).getD #[]) (.element e)
        let narrow := (List.range elementNodes.size).filter fun e => match g.getD (elementNodes.getD e 0) default with
          | .narrow _ => true
          | _ => false
        modify fun (s : St) => { s with calls := circuitCalls, hashed := hashedClaims, narrow := narrow }
        return (rootLimbs, elementNodes)).run sStart = .ok ((rootLimbs, elementNodes), s1') →
      SafePost lo hi sStart s1' := by
    intro sStart hPI2 hRest
    rw [bm_run_bind] at hRest
    cases hstP : (Builder.portOf statementLimb .statement).run sStart with | error _ => rw [hstP] at hRest; cases hRest | ok pstP =>
    rw [hstP] at hRest; dsimp only at hRest
    have hstP_sp := safePost_portOf (fun l _ => outside_of_getD_0 hlo (fun i hi' => Or.inr (hSL i hi')) l) hstP
    have hPI3 := postInv_of_ks hPI2 hstP_sp ((ks_portOf _ _).ks hstP)
    rw [bm_run_bind] at hRest
    cases hrt : (forIn (m := BM) rootsAt _ _).run pstP.2 with | error _ => rw [hrt] at hRest; cases hRest | ok prt =>
    rw [hrt] at hRest; dsimp only at hRest
    have hrt_sp : SafePost lo hi pstP.2 prt.2 := by
      have hAux : ∀ (xs : List ℕ) (acc : List (ℕ × ℕ) × ℕ × Array (Array Val)) {sx sy : St} {af : List (ℕ × ℕ) × ℕ × Array (Array Val)},
          PostInv lo hi sx →
          (forIn (m := BM) xs acc fun at_ st => do
            need ((List.range 32).all fun i => hashed.getD (at_ + i) false) "a root is hashed"
            let rl ← forIn (m := BM) [24, 16, 8, 0] (#[] : Array Val) fun first rl => do
              let v ← Builder.pack (beBits (fun i => (bitSelf.getD i none).getD NONE) (at_ + first) 8)
              pure (ForInStep.yield (rl.push v))
            Builder.portOf rl (.root st.2.1)
            pure (ForInStep.yield (st.1 ++ [(at_, st.2.1)], st.2.1 + 1, st.2.2.push rl))).run sx = .ok (af, sy) →
          SafePost lo hi sx sy := by
        intro xs; induction xs with
        | nil => intro _ sx sy _ _ hr; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩; exact safePost_refl lo hi sx
        | cons at_ xs ih =>
          intro acc sx sy af hPIx hr; rw [List.forIn_cons, bm_run_bind, bm_run_bind_need] at hr
          by_cases hh : ((List.range 32).all fun i => hashed.getD (at_ + i) false) = true
          · rw [ite_eq_left hh] at hr; rw [bm_run_bind] at hr
            cases hrl : (forIn (m := BM) [24, 16, 8, 0] (#[] : Array Val) _).run sx with | error _ => rw [hrl] at hr; cases hr | ok prl =>
            rw [hrl] at hr; dsimp only at hr; rw [bm_run_bind] at hr
            cases hpt : (Builder.portOf prl.1 (.root acc.2.1)).run prl.2 with | error _ => rw [hpt] at hr; cases hr | ok ppt =>
            simp only [hpt, bm_run_pure] at hr
            have hIn : ∀ (fs : List ℕ) (a0 : Array Val) {su sv : St} {af' : Array Val},
                PostInv lo hi su → (∀ i < a0.size, hi ≤ a0.getD i NONE) →
                (forIn (m := BM) fs a0 fun first rl => do let v ← Builder.pack (beBits (fun i => (bitSelf.getD i none).getD NONE) (at_ + first) 8); pure (ForInStep.yield (rl.push v))).run su = .ok (af', sv) →
                SafePost lo hi su sv ∧ sv.keccaks = su.keccaks ∧ sv.sponges = su.sponges ∧ ∀ i < af'.size, hi ≤ af'.getD i NONE := by
              intro fs; induction fs with
              | nil => intro a0 su sv af' _ ha h0; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩; exact ⟨safePost_refl lo hi su, rfl, rfl, ha⟩
              | cons f fs ihf =>
                intro a0 su sv af' hPIu ha h0; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at h0
                cases hp : (Builder.pack _).run su with | error _ => rw [hp] at h0; cases h0 | ok pp =>
                simp only [hp, bm_run_pure] at h0
                obtain ⟨sp1, hv1⟩ := safePost_pack hPIu.logW hPIu.hiLe hPIu.pz (outside_beBits hSB_out _ _) hp
                have hks1 := (ks_pack _).ks hp
                have ha1 : ∀ i < (a0.push pp.1).size, hi ≤ (a0.push pp.1).getD i NONE := by
                  intro i hi'; rw [Array.size_push] at hi'
                  by_cases hlt' : i < a0.size
                  · rw [array_getD_push_lt _ _ _ _ hlt']; exact ha i hlt'
                  · have : i = a0.size := (by omega); subst this; rw [array_getD_push_eq]; exact hv1
                obtain ⟨sp2, hk2, hs2, haf⟩ := ihf _ (postInv_of_ks hPIu sp1 hks1) ha1 h0
                exact ⟨safePost_trans sp1 sp2, hk2.trans hks1.1, hs2.trans hks1.2, haf⟩
            obtain ⟨sp_rl, hk_rl, hs_rl, hrl_ge⟩ := hIn [24, 16, 8, 0] #[] hPIx (fun _ hi' => by simp at hi') hrl
            have hpt_sp := safePost_portOf (fun l _ => outside_of_getD_0 hlo (fun i hi' => Or.inr (hrl_ge i hi')) l) hpt
            have hpt_ks := (ks_portOf _ _).ks hpt
            have sp1 := safePost_trans sp_rl hpt_sp
            exact safePost_trans sp1 (ih _ (postInv_of_ks hPIx sp1 ⟨hpt_ks.1.trans hk_rl, hpt_ks.2.trans hs_rl⟩) hr)
          · rw [ite_eq_right hh] at hr; cases hr
      exact hAux rootsAt _ hPI3 hrt
    rw [bm_run_bind] at hRest
    cases hc : (forIn (m := BM) (((List.range callWords.length).filter fun ci => !hashedClaims.contains ci).map fun ci => callWords.getD ci []) ((#[] : Array ℕ), ([] : List (List CallWord))) _).run prt.2 with
    | error _ => rw [hc] at hRest; cases hRest
    | ok pc =>
      rw [hc] at hRest; dsimp only at hRest
      have hc_sp : SafePost lo hi prt.2 pc.2 :=
        (safePost_forIn_list _ _ _ (fun _ _ => True) (fun _ _ _ sa sb res _ hr =>
          ⟨by
            rw [bm_run_bind] at hr; cases hw : (forIn (m := BM) (_ : List Word) _ _).run sa with | error _ => rw [hw] at hr; cases hr | ok pw =>
            simp only [hw, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨_, rfl⟩
            exact (safePost_forIn_list _ _ _ (fun _ _ => True) (fun w _ _ sx sy res' _ hri =>
              ⟨by
                cases w with
                | const _ => simp only [bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hri; rcases hri with ⟨_, rfl⟩; exact safePost_refl lo hi sx
                | stream _ =>
                  dsimp only at hri; split at hri
                  · simp only [bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hri; rcases hri with ⟨_, rfl⟩; exact safePost_refl lo hi sx
                  · rw [bm_run_bind, bm_run_throw] at hri; cases hri
                | node _ =>
                  dsimp only at hri; split at hri
                  · simp only [bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hri; rcases hri with ⟨_, rfl⟩; exact safePost_refl lo hi sx
                  · split at hri <;> (simp only [bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hri; rcases hri with ⟨_, rfl⟩; exact safePost_refl lo hi sx)
                  · split at hri <;> (simp only [bm_run_bind, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hri; rcases hri with ⟨_, rfl⟩; exact safePost_refl lo hi sx),
               by cases res' <;> trivial⟩) trivial hw).1,
           by cases res <;> trivial⟩) trivial hc).1
      rw [bm_run_bind] at hRest
      cases hel : (forIn (m := BM) [0:pc.1.1.size] () _).run pc.2 with | error _ => rw [hel] at hRest; cases hRest | ok pel =>
      rw [hel] at hRest; dsimp only at hRest
      rw [bm_run_bind, bm_run_modify] at hRest; dsimp only at hRest
      rw [bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hRest
      rcases hRest with ⟨⟨rfl, rfl⟩, rfl⟩
      have hel_sp : SafePost lo hi pc.2 pel.2 := (safePost_forIn_range _ () _ (fun _ _ => True) (fun e _ sa sb res _ hr =>
        ⟨by
          rw [bm_run_bind] at hr; cases hp : (Builder.portOf _ _).run sa with | error _ => rw [hp] at hr; cases hr | ok pp =>
          simp only [hp, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨_, rfl⟩; exact safePost_portOf (fun l _ => hL_out _ l) hp,
         by cases res <;> trivial⟩) trivial hel).1
      exact safePost_trans hstP_sp (safePost_trans hrt_sp (safePost_trans hc_sp (safePost_trans hel_sp (safePost_of_eq rfl rfl rfl rfl rfl rfl))))
  have hRestSp : SafePost lo hi pzp.2 s1' := by
    by_cases hgt1 : pzp.1 > 1
    · simp only [hgt1, ↓reduceIte] at h1; rw [bm_run_bind] at h1
      cases hpad : (forIn (m := BM) [pzp.1:nextPow2 pzp.1] () _).run pzp.2 with | error _ => rw [hpad] at h1; cases h1 | ok ppad =>
      rw [hpad] at h1; dsimp only at h1
      have hks_p := (ks_forIn_range fun _ _ => ks_bind (ks_fresh 0) fun _ => ks_bind (ks_fresh 0) fun _ => ks_bind (ks_fresh 0) fun _ => ks_bind (ks_portOf _ _) fun _ => ks_pure _).ks hpad
      have hAux : ∀ (xs : List ℕ) {sx sy : St} {u : Unit}, sx.logWidth = 4 → hi ≤ sx.producer.size →
          (forIn (m := BM) xs () fun _ _ => do let a ← Builder.fresh 0; let b ← Builder.fresh 0; let c ← Builder.fresh 0; Builder.portOf #[a, b, c] .pad; pure (ForInStep.yield ())).run sx = .ok (u, sy) →
          SafePost lo hi sx sy := by
        intro xs; induction xs with
        | nil => intro sx sy u _ _ hr; simp only [List.forIn_nil, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨_, rfl⟩; exact safePost_refl lo hi sx
        | cons _ xs ih =>
          intro sx sy u hlogx hhix hr; rw [List.forIn_cons, bm_run_bind, bm_run_bind] at hr
          cases hf1 : (Builder.fresh 0).run sx with | error _ => rw [hf1] at hr; cases hr | ok pf1 =>
          rw [hf1] at hr; dsimp only at hr; rw [bm_run_bind] at hr
          cases hf2 : (Builder.fresh 0).run pf1.2 with | error _ => rw [hf2] at hr; cases hr | ok pf2 =>
          rw [hf2] at hr; dsimp only at hr; rw [bm_run_bind] at hr
          cases hf3 : (Builder.fresh 0).run pf2.2 with | error _ => rw [hf3] at hr; cases hr | ok pf3 =>
          rw [hf3] at hr; dsimp only at hr; rw [bm_run_bind] at hr
          cases hpt : (Builder.portOf #[pf1.1, pf2.1, pf3.1] .pad).run pf3.2 with | error _ => rw [hpt] at hr; cases hr | ok ppt =>
          simp only [hpt, bm_run_pure] at hr
          obtain ⟨sp1, hv1, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) hlogx hf1
          obtain ⟨sp2, hv2, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) (sp1.logEq.trans hlogx) hf2
          obtain ⟨sp3, hv3, _, _, _⟩ := safePost_fresh (lo := lo) (hi := hi) (sp2.logEq.trans (sp1.logEq.trans hlogx)) hf3
          have hv1' : hi ≤ pf1.1 := Nat.le_trans hhix hv1
          have hv2' : hi ≤ pf2.1 := Nat.le_trans (Nat.le_trans hhix sp1.prodLe) hv2
          have hv3' : hi ≤ pf3.1 := Nat.le_trans (Nat.le_trans (Nat.le_trans hhix sp1.prodLe) sp2.prodLe) hv3
          have hpt_sp := safePost_portOf (lo := lo) (fun l hl => by simp at hl; interval_cases l <;> simpa [Array.getD] using (by first | exact Or.inr hv1' | exact Or.inr hv2' | exact Or.inr hv3')) hpt
          have sp123 := safePost_trans sp1 (safePost_trans sp2 (safePost_trans sp3 hpt_sp))
          exact safePost_trans sp123 (ih (sp123.logEq.trans hlogx) (Nat.le_trans hhix sp123.prodLe) hr)
      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hpad
      have hpad_sp := hAux _ hPI1.logW hPI1.hiLe hpad
      exact safePost_trans hpad_sp (hAfterPad (postInv_of_ks hPI1 hpad_sp hks_p) h1)
    · simp only [hgt1, ↓reduceIte] at h1
      exact hAfterPad hPI1 h1
  have hsp_all := safePost_trans hzp_sp hRestSp
  exact ⟨s2', h2, hI', hR', hK', postInv_of_ks hPI hsp_all hks, postStep_of_ks hsp_all hpm hpr hks⟩

/-! ## Case 1 `kappa` filter helper -/

private theorem buildKappa_filter_of_ne_none {rows : ℕ} {fpos : ℕ → ℕ} {kap : Array K} {Z : List ℕ}
    {s : St} {c : Compiled}
    (hZnone : ∀ z ∈ Z, z = NONE)
    (hKL : ∀ p < rows * 16, kap.getD p 0 ≠ 0 → s.produced.getD p 0 ≠ NONE)
    (hK : KLive s) (hPSize : s.produced.size = rows * 16)
    (hVpf : c.view.producerF = s.producer.map (fun p => if p == NONE then NONE else fpos p))
    (hNoFree : ∀ e < c.freeReads.size, ∀ l < 3, ∀ q < s.produced.size, s.produced.getD q 0 ≠ (c.freeReads.getD e default).2.getD l NONE)
    (hCV : c.completeValues = true)
    (hInj : ∀ p1 p2, p1 < rows * 16 → p2 < rows * 16 → s.produced.getD p1 0 ≠ NONE → s.produced.getD p2 0 ≠ NONE → fpos p1 = fpos p2 → p1 = p2) :
    (buildKappa rows 16 fpos kap).filter (fun e => !Z.contains e.1) = buildKappa rows 16 fpos kap := by
  have hfpos_ne : ∀ p < rows * 16, s.produced.getD p 0 ≠ NONE → fpos p ≠ NONE := by
    intro p hp hne
    set v := s.produced.getD p 0
    obtain ⟨hv_lt, hv_prod⟩ := hK.prodBi p (hPSize ▸ hp) hne
    have hCV' := hCV; unfold Compiled.completeValues at hCV'; simp only [Bool.and_eq_true] at hCV'
    have hvOk := allBelow_true hCV'.2 v (by rw [hVpf, Array.size_map]; exact hv_lt)
    unfold Ctx.valueOk at hvOk
    have hprod_eq : c.ctx.prod v = if p == NONE then NONE else fpos p := by
      change c.view.producerF.getD v NONE = _
      rw [hVpf, array_getD_eq_getElem _ NONE (by rw [Array.size_map]; exact hv_lt), Array.getElem_map]
      have hp_eq : s.producer[v]'hv_lt = p := by rw [← array_getD_eq_getElem s.producer NONE hv_lt]; exact hv_prod
      rw [hp_eq]
    intro hfN
    have hpn : c.ctx.prod v = NONE := by rw [hprod_eq, hfN]; split_ifs <;> rfl
    have hpn' : (c.ctx.prod v == NONE) = true := beq_iff_eq.mpr hpn
    simp only [hpn', ↓reduceIte, Bool.and_eq_true] at hvOk
    cases hg : c.givenArr.getD v none with
    | none => simp [hg] at hvOk
    | some g =>
      cases g with
      | free e l =>
        have hF : e < c.freeReads.size ∧ l < 3 ∧ (c.freeReads.getD e default).2.getD l NONE = v := by
          unfold Compiled.givenArr at hg
          have hClSkip : ∀ (xs : List ClaimT) (a : Array (Option Compiled.Given)),
              (∀ w, a.getD w none = some (.free e l) → e < c.freeReads.size ∧ l < 3 ∧ (c.freeReads.getD e default).2.getD l NONE = w) →
              ∀ w, (Id.run (forIn xs a fun cl a => do
                let mut a := a
                for fr in cl.frees do
                  for k in [0:192] do a := a.set! ((fr.2.1).getD k NONE) (some (Compiled.freeBitGiven (c.limbsOf fr.1) k))
                pure (ForInStep.yield a))).getD w none = some (.free e l) →
                e < c.freeReads.size ∧ l < 3 ∧ (c.freeReads.getD e default).2.getD l NONE = w := by
            intro xs; induction xs with
            | nil => intro a ha w hw; exact ha w hw
            | cons cl xs ih =>
              intro a ha w hw; simp only [List.forIn_cons, Id.run_bind] at hw
              refine ih _ (fun u hu => ?_) w hw
              have hF1 : ∀ (ys : List (ℕ × Array Val × Array Val × Array Val)) (b : Array (Option Compiled.Given)),
                  (∀ w', b.getD w' none = some (.free e l) → e < c.freeReads.size ∧ l < 3 ∧ (c.freeReads.getD e default).2.getD l NONE = w') →
                  ∀ w', (Id.run (forIn ys b fun fr b => do
                    let mut b := b
                    for k in [0:192] do b := b.set! ((fr.2.1).getD k NONE) (some (Compiled.freeBitGiven (c.limbsOf fr.1) k))
                    pure (ForInStep.yield b))).getD w' none = some (.free e l) →
                    e < c.freeReads.size ∧ l < 3 ∧ (c.freeReads.getD e default).2.getD l NONE = w' := by
                intro ys; induction ys with
                | nil => intro b hb w' hw'; exact hb w' hw'
                | cons fr ys ihy =>
                  intro b hb w' hw'; simp only [List.forIn_cons, Id.run_bind] at hw'
                  refine ihy _ (fun u' hu' => ?_) w' hw'
                  have hK1 : ∀ (zs : List ℕ) (d : Array (Option Compiled.Given)),
                      (∀ w'', d.getD w'' none = some (.free e l) → e < c.freeReads.size ∧ l < 3 ∧ (c.freeReads.getD e default).2.getD l NONE = w'') →
                      ∀ w'', (Id.run (forIn zs d fun k d =>
                        pure (ForInStep.yield (d.set! (fr.2.1.getD k NONE) (some (Compiled.freeBitGiven (c.limbsOf fr.1) k)))))).getD w'' none = some (.free e l) →
                        e < c.freeReads.size ∧ l < 3 ∧ (c.freeReads.getD e default).2.getD l NONE = w'' := by
                    intro zs; induction zs with
                    | nil => intro d hd w'' hw''; exact hd w'' hw''
                    | cons k zs ihz =>
                      intro d hd w'' hw''; simp only [List.forIn_cons, Id.run_bind] at hw''
                      refine ihz _ (fun x hx => ?_) w'' hw''
                      by_cases hxe : x = fr.2.1.getD k NONE
                      · subst hxe; by_cases hlt' : fr.2.1.getD k NONE < d.size
                        · rw [array_getD_set!_eq _ _ _ _ hlt'] at hx; unfold Compiled.freeBitGiven at hx; cases hx
                        · rw [array_getD_set!_oob _ _ _ _ hlt'] at hx; cases hx
                      · rw [array_getD_set!_ne _ _ _ _ _ hxe] at hx; exact hd x hx
                  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hu'; exact hK1 _ b hb u' hu'
              rw [← Array.forIn_toList] at hu; exact hF1 _ a ha u hu
          have hFR1 : ∀ (xs : List ℕ) (a : Array (Option Compiled.Given)),
              (∀ e' ∈ xs, e' < c.freeReads.size) →
              (∀ w, a.getD w none = some (.free e l) → e < c.freeReads.size ∧ l < 3 ∧ (c.freeReads.getD e default).2.getD l NONE = w) →
              ∀ w, (Id.run (forIn xs a fun e' a => do
                let mut a := a
                for l' in [0:3] do a := a.set! ((c.freeReads.getD e' default).2.getD l' NONE) (some (.free e' l'))
                pure (ForInStep.yield a))).getD w none = some (.free e l) →
                e < c.freeReads.size ∧ l < 3 ∧ (c.freeReads.getD e default).2.getD l NONE = w := by
            intro xs; induction xs with
            | nil => intro a _ ha w hw; exact ha w hw
            | cons e' xs ih =>
              intro a hxs ha w hw; simp only [List.forIn_cons, Id.run_bind] at hw
              have he' : e' < c.freeReads.size := hxs e' List.mem_cons_self
              refine ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) (fun u hu => ?_) w hw
              have hL3 : ∀ (ys : List ℕ) (b : Array (Option Compiled.Given)),
                  (∀ l' ∈ ys, l' < 3) →
                  (∀ w', b.getD w' none = some (.free e l) → e < c.freeReads.size ∧ l < 3 ∧ (c.freeReads.getD e default).2.getD l NONE = w') →
                  ∀ w', (Id.run (forIn ys b fun l' b => pure (ForInStep.yield (b.set! ((c.freeReads.getD e' default).2.getD l' NONE) (some (.free e' l')))))).getD w' none = some (.free e l) →
                    e < c.freeReads.size ∧ l < 3 ∧ (c.freeReads.getD e default).2.getD l NONE = w' := by
                intro ys; induction ys with
                | nil => intro b _ hb w' hw'; exact hb w' hw'
                | cons l' ys ihy =>
                  intro b hys hb w' hw'; simp only [List.forIn_cons, Id.run_bind] at hw'
                  have hl' : l' < 3 := hys l' List.mem_cons_self
                  refine ihy _ (fun y hy => hys y (List.mem_cons_of_mem _ hy)) (fun x hx => ?_) w' hw'
                  by_cases hxe : x = (c.freeReads.getD e' default).2.getD l' NONE
                  · subst hxe; by_cases hlt' : (c.freeReads.getD e' default).2.getD l' NONE < b.size
                    · rw [array_getD_set!_eq _ _ _ _ hlt'] at hx; cases hx; exact ⟨he', hl', rfl⟩
                    · rw [array_getD_set!_oob _ _ _ _ hlt'] at hx; cases hx
                  · rw [array_getD_set!_ne _ _ _ _ _ hxe] at hx; exact hb x hx
              rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hu
              exact hL3 _ a (fun l' hl' => by rw [List.mem_range'] at hl'; simp [Std.Legacy.Range.size] at hl'; omega) ha u hu
          have hNoFree_pre : ∀ (xs : List ℕ) (a : Array (Option Compiled.Given)) (f : ℕ → Array (Option Compiled.Given) → Array (Option Compiled.Given)),
              (∀ x b w, (f x b).getD w none = some (.free e l) → b.getD w none = some (.free e l)) →
              (∀ w, a.getD w none ≠ some (.free e l)) →
              ∀ w, (Id.run (forIn xs a fun x b => pure (ForInStep.yield (f x b)))).getD w none ≠ some (.free e l) := by
            intro xs; induction xs with
            | nil => intro a _ _ ha w; exact ha w
            | cons x xs ih => intro a f hf ha w; simp only [List.forIn_cons, Id.run_bind]; exact ih (f x a) f hf (fun u hu => ha u (hf x a u hu)) w
          have hNoFree_bit : ∀ (xs : List ℕ) (a : Array (Option Compiled.Given)),
              (∀ w, a.getD w none ≠ some (.free e l)) →
              ∀ w, (Id.run (forIn xs a fun i b => match c.bitSelf.getD i none with | some u => pure (ForInStep.yield (b.set! u (some (.stream i)))) | none => pure (ForInStep.yield b))).getD w none ≠ some (.free e l) := by
            intro xs; induction xs with
            | nil => intro a ha w; exact ha w
            | cons i xs ih =>
              intro a ha w; simp only [List.forIn_cons, Id.run_bind]
              cases c.bitSelf.getD i none with
              | none => exact ih a ha w
              | some u =>
                exact ih (a.set! u (some (.stream i))) (fun x hx => by
                  by_cases hxu : x = u
                  · subst hxu; by_cases hlt' : x < a.size
                    · rw [array_getD_set!_eq _ _ _ _ hlt'] at hx; cases hx
                    · rw [array_getD_set!_oob _ _ _ _ hlt'] at hx; cases hx
                  · rw [array_getD_set!_ne _ _ _ _ _ hxu] at hx; exact ha x hx) w
          simp only [Id.run_bind, Id.run_pure] at hg
          rw [← Array.forIn_toList] at hg
          refine hClSkip _ _ (fun w0 hw0 => ?_) v hg
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hw0
          refine hFR1 _ _ (fun e' he' => by rw [List.mem_range'] at he'; simp [Std.Legacy.Range.size] at he'; omega) (fun w hw => absurd hw ?_) w0 hw0
          rw [Std.Legacy.Range.forIn_eq_forIn_range']
          refine hNoFree_bit _ _ (fun w1 => ?_) w
          rw [Std.Legacy.Range.forIn_eq_forIn_range']
          exact hNoFree_pre _ _ _ (fun k b w2 hw2 => by
            by_cases hwu : w2 = c.publicSelf.getD k NONE
            · subst hwu; by_cases hlt' : c.publicSelf.getD k NONE < b.size
              · rw [array_getD_set!_eq _ _ _ _ hlt'] at hw2; cases hw2
              · rw [array_getD_set!_oob _ _ _ _ hlt'] at hw2; cases hw2
            · rw [array_getD_set!_ne _ _ _ _ _ hwu] at hw2; exact hw2)
            (fun w2 hw2 => by simp [Array.getD] at hw2) w1
        exact absurd hF.2.2.symm (hNoFree e hF.1 l hF.2.1 p (hPSize ▸ hp))
      | _ => simp [hg] at hvOk
  have hRaw : ∀ (xs : List ℕ) (acc : Array (ℕ × K)),
      (∀ p ∈ xs, p < rows * 16) → xs.Nodup → (acc.toList.map Prod.fst).Nodup →
      (∀ e ∈ acc.toList, ∃ p < rows * 16, p ∉ xs ∧ s.produced.getD p 0 ≠ NONE ∧ e.1 = fpos p) →
      let r := Id.run (forIn xs acc fun p kAcc => let k := kap.getD p 0; if k != 0 then pure (ForInStep.yield (kAcc.push (fpos p, k))) else pure (ForInStep.yield kAcc))
      (r.toList.map Prod.fst).Nodup ∧ ∀ e ∈ r.toList, e.1 ≠ NONE := by
    intro xs; induction xs with
    | nil => intro acc _ _ hnd hmem; exact ⟨hnd, fun e he => by obtain ⟨p, hp, _, hne, he1⟩ := hmem e he; rw [he1]; exact hfpos_ne p hp hne⟩
    | cons p xs ih =>
      intro acc hlt hnd_xs hnd_a hmem; simp only [List.forIn_cons, Id.run_bind]
      have hp_lt : p < rows * 16 := hlt p List.mem_cons_self
      have hxs_lt : ∀ q ∈ xs, q < rows * 16 := fun q hq => hlt q (List.mem_cons_of_mem _ hq)
      rw [List.nodup_cons] at hnd_xs
      by_cases hk : (kap.getD p 0 != 0) = true
      · simp only [hk, ↓reduceIte]
        have hne_p : s.produced.getD p 0 ≠ NONE := hKL p hp_lt (by simpa [bne_iff_ne] using hk)
        have hfp_not : fpos p ∉ acc.toList.map Prod.fst := by
          intro hin; obtain ⟨e, he, hfe⟩ := List.mem_map.mp hin; obtain ⟨q, hqlt, hqnot, hqprod, hqeq⟩ := hmem e he
          exact hqnot (hInj q p hqlt hp_lt hqprod hne_p (hqeq.symm.trans hfe) ▸ List.mem_cons_self)
        refine ih (acc.push (fpos p, kap.getD p 0)) hxs_lt hnd_xs.2 ?_ ?_
        · simp only [Array.toList_push, List.map_append, List.map_singleton, List.nodup_append, List.nodup_singleton, List.mem_singleton, forall_eq]
          exact ⟨hnd_a, trivial, fun a ha heq' => hfp_not (heq' ▸ ha)⟩
        · intro e he; rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · obtain ⟨q, hq1, hq2, hq3, hq4⟩ := hmem e he; exact ⟨q, hq1, fun hqx => hq2 (List.mem_cons_of_mem _ hqx), hq3, hq4⟩
          · exact ⟨p, hp_lt, hnd_xs.1, hne_p, rfl⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        exact ih acc hxs_lt hnd_xs.2 hnd_a fun e he => by
          obtain ⟨q, hq1, hq2, hq3, hq4⟩ := hmem e he; exact ⟨q, hq1, fun hqx => hq2 (List.mem_cons_of_mem _ hqx), hq3, hq4⟩
  have hrg : List.range' ([0:rows * 16] : Std.Legacy.Range).start ([0:rows * 16] : Std.Legacy.Range).size ([0:rows * 16] : Std.Legacy.Range).step = List.range (rows * 16) := by
    simpa [Std.Legacy.Range.size] using range'_zero_one_eq_range (rows * 16)
  have h12 := hRaw (List.range (rows * 16)) #[] (fun _ hp => List.mem_range.mp hp) List.nodup_range List.nodup_nil (fun _ h => by cases h)
  have hRawNd : ((buildKappaRaw rows 16 fpos kap).toList.map Prod.fst).Nodup := by
    simpa only [buildKappaRaw, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', hrg] using h12.1
  have hRawNe : ∀ e ∈ (buildKappaRaw rows 16 fpos kap).toList, e.1 ≠ NONE := by
    simpa only [buildKappaRaw, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', hrg] using h12.2
  have hRawFilt : (buildKappaRaw rows 16 fpos kap).filter (fun e => !Z.contains e.1) = buildKappaRaw rows 16 fpos kap := by
    have htl : ((buildKappaRaw rows 16 fpos kap).filter (fun e => !Z.contains e.1)).toList = (buildKappaRaw rows 16 fpos kap).toList := by
      rw [Array.toList_filter, List.filter_eq_self]
      intro e he; rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro hin; exact hRawNe e he (hZnone e.1 (List.contains_iff_mem.mp hin))
    exact Array.toList_inj.mp htl
  unfold buildKappa
  rw [← qsort_filter_of_nodup Prod.fst (buildKappaRaw rows 16 fpos kap) (fun x => !Z.contains x) hRawNd, hRawFilt]

/-! ## Main Theorem: `RecCircuit.compile_iv_patch` -/

/-- **IV factorization of `RecCircuit.compile`**: for any `Recorded` graph `r` with `r.iv.length = 32`,
if compiling at the all-ones IV succeeds with `c1`, then compiling at `r.iv` succeeds with `c2` whose
circuit is `c1.circuit` with `κ` entries at `r.iv`'s zero-bit seed positions removed, and whose
`view`, `bitSelf`, and `freeReads` equal `c1`'s. -/
theorem compile_iv_patch (r : Recorded) (c1 : Compiled)
    (hiv : r.iv.length = 32)
    (h1 : RecCircuit.compile { r with iv := List.replicate 32 0xff } = .ok c1) :
    let P : List ℕ :=
      match c1.st.sponges.find? (fun s => decide (s.message = c1.seedMessage (List.replicate 32 0xff))) with
      | some s =>
        let a0 := (c1.st.keccaks.getD (s.perms.getD 0 0) default).a.getD 0 #[]
        (List.range 256).map fun j => c1.ctx.prod (a0.getD (128 + j) NONE)
      | none => []
    let Z : List ℕ :=
      ((List.range 256).filter fun j => !(r.iv.getD (j / 8) 0).toNat.testBit (j % 8)).map fun j => P.getD j NONE
    ∃ c2, RecCircuit.compile r = .ok c2 ∧
      c2.circuit = { c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Z.contains e.1 } ∧
      c2.view = c1.view ∧ c2.bitSelf = c1.bitSelf ∧ c2.freeReads = c1.freeReads := by
  set r1 : Recorded := { r with iv := List.replicate 32 0xff }
  unfold RecCircuit.compile at h1 ⊢
  rw [except_bind_eq_ok] at h1
  rcases h1 with ⟨c1', hRaw1, hChk1⟩
  cases hFind1 : (c1'.checks r1).find? (fun t => !t.2) with
  | some p => rw [hFind1] at hChk1; cases hChk1
  | none =>
    rw [hFind1] at hChk1; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hChk1; subst c1'
    unfold RecCircuit.compileRaw at hRaw1
    by_cases hTyped : r.graph.typed = true
    · simp only [r1, hTyped, Bool.not_true, Bool.false_eq_true, ↓reduceIte, except_bind_eq_ok] at hRaw1
      rcases hRaw1 with ⟨⟨g, map⟩, hExp, ⟨⟨cM1, sFin1⟩, hCM1, hc1_eq⟩⟩
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hc1_eq
      have hExpSeed := expand_unique_seed hExp
      have hCV1 : c1.completeValues = true := by
        have hAll1 := List.find?_eq_none.mp hFind1
        have hmem : ("complete values", c1.completeValues) ∈ c1.checks r1 := by simp [Compiled.checks]
        simpa using hAll1 _ hmem
      have hVpf_lt : c1.view.producerF.size < NONE := by
        unfold Compiled.completeValues at hCV1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hCV1; exact hCV1.1.2
      rw [compileM_eq_phases] at hCM1
      set streamLen := r.graph.streamLen
      set mapW : Word → Word := fun w => match w with | .node id => Word.node (map.getD id 0) | other => other
      set callWords := r.graph.calls.map (·.map mapW)
      set zero := r.graph.zero.map fun id => map.getD id 0
      set outputs := (callWords.flatten.filterMap fun w => match w with | .node id => some id | _ => none) ++ zero
      set live := RecCircuit.live g outputs
      set hashedClaims := r.hashed.filter (· < callWords.length)
      rw [bm_run_bind_need] at hCM1; split_ifs at hCM1 with hNZ
      rw [bm_run_bind_need] at hCM1; split_ifs at hCM1 with hHC
      rw [bm_run_bind] at hCM1
      cases hInit : phaseInit.run { logWidth := 4 } with | error _ => rw [hInit] at hCM1; cases hCM1 | ok pInit =>
      rw [hInit] at hCM1; dsimp only at hCM1
      set sInit := pInit.2
      obtain ⟨hI_init, hK_init, hRK_init, hpz_init, hsp_init, hkk_init, hcel_init⟩ := preSeed_init_spec hInit
      set hf := pureHashedFB g live streamLen
      set hashed := hf.1; set firstBlock := hf.2
      rw [bm_run_bind] at hCM1
      cases hBS : (phaseStreamBits streamLen hashed firstBlock).run sInit with | error _ => rw [hBS] at hCM1; cases hCM1 | ok pBS =>
      rw [hBS] at hCM1; dsimp only at hCM1
      set bitSelf := pBS.1.1; set bitCopy := pBS.1.2
      rw [bm_run_bind] at hCM1
      cases hPS : phasePubBits.run pBS.2 with | error _ => rw [hPS] at hCM1; cases hCM1 | ok pPS =>
      rw [hPS] at hCM1; dsimp only at hCM1
      set publicSelf := pPS.1.1; set publicCopy := pPS.1.2; set sPre := pPS.2
      set lanesOf := pureLanesOf g live
      rw [bm_run_bind] at hCM1
      cases hDig1 : (phaseDigests g live lanesOf bitSelf bitCopy publicCopy (List.replicate 32 0xff)).run sPre with | error _ => rw [hDig1] at hCM1; cases hCM1 | ok pDig1 =>
      rw [hDig1] at hCM1; dsimp only at hCM1
      set digests := pDig1.1.1; set rates := pDig1.1.2
      rw [bm_run_bind] at hCM1
      cases hSL1 : (phaseStatement publicSelf).run pDig1.2 with | error _ => rw [hSL1] at hCM1; cases hCM1 | ok pSL1 =>
      rw [hSL1] at hCM1; dsimp only at hCM1
      set statementLimb := pSL1.1; set uses0 := pureUses g live
      rw [bm_run_bind] at hCM1
      cases hLimbs1 : (phaseLimbs g live hashed bitSelf digests rates statementLimb uses0).run pSL1.2 with | error _ => rw [hLimbs1] at hCM1; cases hCM1 | ok pLimbs1 =>
      rw [hLimbs1] at hCM1; dsimp only at hCM1
      set limbs := pLimbs1.1.2.1; set freeReads := pLimbs1.1.2.2.2
      rw [bm_run_bind] at hCM1
      cases hClaims1 : (phaseClaims g hashed callWords hashedClaims bitSelf limbs).run pLimbs1.2 with | error _ => rw [hClaims1] at hCM1; cases hCM1 | ok pClaims1 =>
      rw [hClaims1] at hCM1; dsimp only at hCM1
      set claims := pClaims1.1
      set encoded := (List.range callWords.length).filter fun ci => !hashedClaims.contains ci
      set named := encoded.flatMap fun ci => (callWords.getD ci []).filterMap fun w => match w with | .stream at_ => some at_ | _ => none
      set rootsAt := r.rootsAt.filter named.contains
      rw [bm_run_bind] at hCM1
      cases hPorts1 : (phasePorts g hashed bitSelf limbs statementLimb zero rootsAt callWords hashedClaims).run pClaims1.2 with | error _ => rw [hPorts1] at hCM1; cases hCM1 | ok pPorts1 =>
      rw [hPorts1] at hCM1; dsimp only at hCM1
      set rootLimbs := pPorts1.1.1; set elementNodes := pPorts1.1.2; set sPreFin1 := pPorts1.2
      rw [bm_run_bind] at hCM1
      cases hFin1 : finish.run sPreFin1 with | error _ => rw [hFin1] at hCM1; cases hCM1 | ok pFin1 =>
      rcases pFin1 with ⟨⟨C1, V1⟩, sFin1'⟩
      rw [hFin1] at hCM1; dsimp only at hCM1
      rw [bm_run_bind_need] at hCM1; split_ifs at hCM1 with hFit1
      simp only [bm_run_bind, bm_run_get, bm_run_pure, Except.ok.injEq, Prod.mk.injEq] at hCM1
      rcases hCM1 with ⟨hcM1_eq, hsFin1_eq⟩
      subst sFin1'
      have hc1Def : c1 = Compiled.mk C1 V1 sFin1 g map live limbs digests bitSelf bitCopy publicSelf publicCopy freeReads
          statementLimb rootLimbs zero elementNodes rates claims rootsAt := by rw [← hc1_eq, ← hcM1_eq]
      obtain ⟨hFinPrLe, hVpfSz, hFinKK, hFinSp⟩ := finish_meta hFin1
      have hFinLt : sFin1.producer.size < NONE := by rw [hc1Def] at hVpf_lt; dsimp only at hVpf_lt; rw [hVpfSz] at hVpf_lt; exact hVpf_lt
      have hPreFinLt : sPreFin1.producer.size < NONE := Nat.lt_of_le_of_lt hFinPrLe hFinLt
      have hClaimsLt : pClaims1.2.producer.size < NONE := Nat.lt_of_le_of_lt ((preserves_phasePorts _ _ _ _ _ _ _ _ _).mono hPorts1) hPreFinLt
      have hLimbsLt : pLimbs1.2.producer.size < NONE := Nat.lt_of_le_of_lt ((preserves_phaseClaims _ _ _ _ _ _).mono hClaims1) hClaimsLt
      have hSLLt : pSL1.2.producer.size < NONE := Nat.lt_of_le_of_lt ((preserves_phaseLimbs _ _ _ _ _ _ _ _).mono hLimbs1) hLimbsLt
      have hDigLt : pDig1.2.producer.size < NONE := Nat.lt_of_le_of_lt ((preserves_phaseStatement _).mono hSL1) hSLLt
      have hPreLt : sPre.producer.size < NONE := Nat.lt_of_le_of_lt ((preserves_phaseDigests _ _ _ _ _ _ _).mono hDig1) hDigLt
      have hBSLt : pBS.2.producer.size < NONE := by
        have hP : Preserves phasePubBits := by unfold phasePubBits; exact preserves_bind (preserves_forIn_range _ _ _ fun _ _ => preserves_bind preserves_bitAndCopy fun _ => preserves_pure _) fun _ => preserves_pure _
        exact Nat.lt_of_le_of_lt (hP.mono hPS) hPreLt
      obtain ⟨hI_bs, hK_bs, hRK_bs, hpz_bs, hkk_bs, hsp_bs, hcel_bs, hbs_lt, hbc_lt⟩ :=
        preSeed_streamBits_spec streamLen hashed firstBlock hI_init hK_init hRK_init hpz_init hcel_init hBS hBSLt
      obtain ⟨hI_pre, hK_pre, hRK_pre, hpz_pre, hpre_le, hkk_pre, hsp_pre, hcel_pre, hps_sz, hpc_sz, hps_lt, hpc_lt⟩ :=
        preSeed_pubBits_spec hI_bs hK_bs hRK_bs hpz_bs hcel_bs hPS hPreLt
      have hsp_pre0 : sPre.sponges.size = 0 := by rw [hsp_pre, hsp_bs, hsp_init]
      -- Branch on `live[0]`!
      by_cases hLive0 : live.getD 0 false = true
      · -- ==================== CASE 2: `live[0] = true` ====================
        have hrg_split : List.range' ([0:g.size] : Std.Legacy.Range).start ([0:g.size] : Std.Legacy.Range).size ([0:g.size] : Std.Legacy.Range).step =
            0 :: List.range' 1 (g.size - 1) 1 := by
          simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
          have hpos := hExpSeed.1; conv_lhs => rw [show g.size = (g.size - 1) + 1 by omega]; rw [List.range'_succ]
        unfold phaseDigests at hDig1
        rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg_split, List.forIn_cons, bm_run_bind] at hDig1
        unfold digestBody at hDig1
        simp only [hLive0, ↓reduceIte, hExpSeed.2.1, bm_run_bind] at hDig1
        cases hSeed1 : (Builder.keccak256 (Builder.constantBits NAME ++ Builder.constantBits (List.replicate 32 0xff) ++ publicCopy.map Bit.v)).run sPre with
        | error _ => rw [hSeed1] at hDig1; cases hDig1
        | ok pSeed1 =>
          simp only [hSeed1, bm_run_pure] at hDig1
          set lo := pPS.2.producer.size + 128; set hi := pPS.2.producer.size + 384
          have hlo_def : lo = pPS.2.producer.size + 128 := rfl
          have hhi_def : hi = pPS.2.producer.size + 384 := rfl
          have hlo_pos : 0 < lo := by omega
          have hSeedLt : pSeed1.2.producer.size < NONE :=
            Nat.lt_of_le_of_lt ((preserves_forIn_list _ _ _ fun id _ st => preserves_digestBody g live lanesOf bitSelf bitCopy publicCopy _ id st).mono hDig1) hDigLt
          obtain ⟨sSeed2, hSeed2, hI_seed, hR_seed, hspSz_seed, hsp0M1_seed, hperm0_eq,
            ha0_lt, ha0_iv, ha0_ge, hhi_seed⟩ :=
            sim_keccak256_seed hpc_sz hiv hI_pre (stRel_nil_refl sPre) hsp_pre0 hSeed1 hSeedLt
          obtain ⟨hRK_seed, hpz_seed, _, hout_seed, huniq_seed⟩ :=
            seed_unique_fwd hI_pre hRK_pre hpz_pre hcel_pre hpc_sz hpc_lt hSeed1 hSeedLt
          have hK_seed := (kpres_keccak256 _).klive hI_pre hK_pre hSeed1 hSeedLt
          obtain ⟨_, _, _, _, _, hsp0Dig_seed, hsp0PermLt_seed⟩ := keccak256Lanes_keccaks_perms hSeed1
          rw [hsp_pre0] at hsp0Dig_seed hsp0PermLt_seed
          set a0 := (pSeed1.2.keccaks.getD pPS.2.keccaks.size default).a.getD 0 #[]
          set Z := ((List.range 256).filter fun j => !(r.iv.getD (j / 8) 0).toNat.testBit (j % 8)).map
            (fun j => pSeed1.2.producer.getD (a0.getD (128 + j) NONE) NONE)
          have hhi_lt_NONE : hi < NONE := Nat.lt_of_le_of_lt hhi_seed hSeedLt
          have hPI_seed : PostInv lo hi pSeed1.2 :=
            ⟨hI_seed.logW, hhi_seed, hpz_seed, hRK_seed, by omega, hsp0PermLt_seed, fun _ hkpos hklt => by omega⟩
          have hDig0_out : ∀ id d, ((Array.replicate g.size (none : Option (Array Val))).set! 0 (some pSeed1.1)).getD id none = some d →
              ∀ i < d.size, Outside lo hi (d.getD i NONE) := by
            intro id d hd i hi'
            by_cases h0 : id = 0
            · subst h0; rw [array_getD_set!_eq _ _ _ _ (by simp; exact hExpSeed.1)] at hd; cases hd; exact Or.inr (hout_seed i hi')
            · rw [array_getD_set!_ne _ _ _ _ _ h0] at hd; simp [Array.getD] at hd
          have hBS_lo : ∀ k v, bitSelf.getD k none = some v → v < lo := fun k v hk => Nat.lt_of_lt_of_le (hbs_lt k v hk) (Nat.le_trans hpre_le (by omega))
          have hBC_lo : ∀ k c, bitCopy.getD k none = some c → c < lo := fun k c hk => Nat.lt_of_lt_of_le (hbc_lt k c hk) (Nat.le_trans hpre_le (by omega))
          have hPS_lo : ∀ i < 256, publicSelf.getD i 0 < lo := fun i hi' => Nat.lt_of_lt_of_le (hps_lt i hi') (by omega)
          obtain ⟨sDig2, hDig2_tail, hI_dig, hR_dig, hK_dig, hPI_dig, hSt_dig, hDig0_eq, hDig_out, hRt_out⟩ :=
            postSeed_digestsTail_spec (iv2 := r.iv) hBS_lo hBC_lo hExpSeed.2.2 hI_seed hR_seed hK_seed hPI_seed hDig0_out
              (fun _ _ hrt => by simp [Array.getD] at hrt) hDig1 hDigLt
          obtain ⟨sSL2, hSL2, hI_sl, hR_sl, hK_sl, hPI_sl, hSt_sl, hSL_ge⟩ :=
            postSeed_statement_spec hPS_lo hI_dig hR_dig hK_dig hPI_dig hSL1 hSLLt
          obtain ⟨sLimbs2, hLimbs2, hI_lm, hR_lm, hK_lm, hPI_lm, hSt_lm, hLimbs_out, hConst_ge, hFR_nip⟩ :=
            postSeed_limbs_spec hlo_pos hhi_lt_NONE hBS_lo hDig_out hRt_out hSL_ge hI_sl hR_sl hK_sl hPI_sl hLimbs1 hLimbsLt
          obtain ⟨sClaims2, hClaims2, hI_cl, hR_cl, hK_cl, hPI_cl, hSt_cl⟩ :=
            postSeed_claims_spec hlo_pos hhi_lt_NONE hBS_lo hLimbs_out hI_lm hR_lm hK_lm hPI_lm hClaims1 hClaimsLt
          obtain ⟨sPreFin2, hPorts2, hI_pf, hR_pf, hK_pf, hPI_pf, hSt_pf⟩ :=
            postSeed_ports_spec hlo_pos hhi_lt_NONE hBS_lo hLimbs_out hSL_ge hI_cl hR_cl hK_cl hPI_cl hPorts1 hPreFinLt
          have hSt_seed_pf : PostStep lo hi pSeed1.2 sPreFin1 :=
            postStep_trans hSt_dig (postStep_trans hSt_sl (postStep_trans hSt_lm (postStep_trans hSt_cl hSt_pf)))
          obtain ⟨_, _, hI_fin_raw, _, hK_fin_raw, hpm_fin, _, _, hrr_fin, hreg_fin, hcel_fin, hpr_fin, hC1reg, hV1pf, _⟩ :=
            sim_finish_raw hI_pf hR_pf hK_pf hFin1 hFinLt
          have hNoFree : ∀ e < c1.freeReads.size, ∀ l < 3, ∀ q < c1.st.produced.size,
              c1.st.produced.getD q 0 ≠ (c1.freeReads.getD e default).2.getD l NONE := by
            rw [hc1Def]; intro e he l hl q hq
            exact (notInProduced_of_pmono (hFR_nip e he l hl) (producedMono_trans hSt_cl.pm (producedMono_trans hSt_pf.pm hpm_fin)) hFinLt).2 q hq
          have hInj := fpos_inj_of_completeValues (by rw [hc1Def]; exact hK_fin_raw)
            (by rw [hc1Def]; exact hI_fin_raw.pSize) (by rw [hc1Def]; exact hV1pf) hNoFree hCV1
          rw [hc1Def] at hInj; dsimp only at hInj
          have hZin : ∀ z ∈ Z, z < sFin1.rowRegion.size * 16 ∧ sFin1.produced.getD z 0 ≠ NONE := fun z hz => by
            obtain ⟨a1, a2, _⟩ := hI_fin_raw.zProt z hz; exact ⟨by rw [← hI_fin_raw.kSize]; exact a1, a2⟩
          obtain ⟨sFin2, hFin2, _, hR_fin, _, _, _, _, _, _, _, _, hCh3_fin⟩ :=
            sim_finish hI_pf hR_pf hK_pf hFin1 hFinLt hZin hInj
          set fpos := fun p => V1.rowMap.getD (p / 16) 0 * 16 + p % 16
          set Zf := ((List.range 256).filter fun j => !(r.iv.getD (j / 8) 0).toNat.testBit (j % 8)).map (fun j => c1.ctx.prod (lo + j))
          have hProd_stable : ∀ j < 256, sFin1.producer.getD (lo + j) NONE = pSeed1.2.producer.getD (lo + j) NONE := fun j hj =>
            (hpr_fin (lo + j) (Nat.lt_of_lt_of_le (by omega) hSt_seed_pf.sp.prodLe)).trans (hSt_seed_pf.prodEq (lo + j) (by omega))
          have hSp0_c1 : c1.st.sponges.getD 0 default = pSeed1.2.sponges.getD 0 default := by
            rw [hc1Def]; dsimp only; rw [hFinSp]; exact hSt_seed_pf.spEq 0 (by omega)
          have hSp0_msg1 : (c1.st.sponges.getD 0 default).message = c1.seedMessage (List.replicate 32 0xff) := by
            rw [hSp0_c1, hsp0M1_seed]; unfold Compiled.seedMessage; rw [hc1Def]
          have hSpPos_c1 : 0 < c1.st.sponges.size := by rw [hc1Def]; dsimp only; rw [hFinSp]; exact hPI_pf.spPos
          have hKk0_c1 : c1.st.keccaks.getD ((c1.st.sponges.getD 0 default).perms.getD 0 0) default =
              pSeed1.2.keccaks.getD ((pSeed1.2.sponges.getD 0 default).perms.getD 0 0) default := by
            rw [hSp0_c1]; rw [hc1Def]; dsimp only; rw [hFinKK]; exact hSt_seed_pf.kkEq _ hsp0PermLt_seed
          have hSp1_ok : c1.ctx.spongeOk c1.st.keccaks (c1.st.sponges.getD 0 default) = true := by
            have hAll1 := List.find?_eq_none.mp hFind1
            have hSpAll : c1.st.sponges.all (c1.ctx.spongeOk c1.st.keccaks) = true := by
              simpa using hAll1 _ (show ("sponge", c1.st.sponges.all (c1.ctx.spongeOk c1.st.keccaks)) ∈ c1.checks r1 by simp [Compiled.checks])
            rw [Array.all_eq_true_iff_forall_mem] at hSpAll
            exact hSpAll _ (by simp only [Array.getD, hSpPos_c1, ↓reduceDIte]; exact Array.getElem_mem hSpPos_c1)
          have hProdNe_iv : ∀ j < 256, c1.ctx.prod (lo + j) ≠ NONE := by
            intro j hj; have hsp := hSp1_ok; unfold Ctx.spongeOk at hsp; simp only [Bool.and_eq_true] at hsp
            have hbi := allBelow_true hsp.1.1.1.1.1.1.1.2 (128 + j) (by omega)
            have ha0_eq : ((c1.st.keccaks.getD ((c1.st.sponges.getD 0 default).perms.getD 0 0) default).a.getD 0 #[]).getD (128 + j) NONE = lo + j := by
              rw [hKk0_c1, hperm0_eq]; exact ha0_iv j hj
            rw [ha0_eq] at hbi
            have hNameLen : NAME.length = 16 := by decide +kernel
            have hcb_sz : ∀ (bs : List UInt8), (Builder.constantBits bs).size = 8 * bs.length := fun bs => by simp [Builder.constantBits]
            have hcb_get : ∀ (bs : List UInt8) (i : ℕ), i < 8 * bs.length → (Builder.constantBits bs).getD i .zero = if (bs.getD (i / 8) 0).toNat.testBit (i % 8) then .one else .zero := fun bs i hi' => by
              simp [Builder.constantBits, Array.getD, hi']
            have hpad : Ctx.padBitOf (c1.st.sponges.getD 0 default).message (128 + j) = .one := by
              rw [hSp0_msg1]; unfold Ctx.padBitOf Compiled.seedMessage
              have hsz640 : (Builder.constantBits NAME ++ Builder.constantBits (List.replicate 32 0xff) ++ c1.publicCopy.map Bit.v).size = 640 := by
                rw [hc1Def]; dsimp only; simp only [Array.size_append, Array.size_map, hcb_sz, hNameLen, List.length_replicate]; rw [hpc_sz]
              rw [hsz640]; simp only [show 128 + j < 640 by omega, ↓reduceIte]
              rw [array_getD_append_lt _ _ _ _ (by simp only [Array.size_append, hcb_sz, hNameLen, List.length_replicate]; omega),
                  array_getD_append_ge _ _ _ _ (by simp only [hcb_sz, hNameLen]; omega)]
              simp only [hcb_sz, hNameLen, show 128 + j - 8 * 16 = j by omega]
              rw [hcb_get (List.replicate 32 0xff) j (by simp; omega)]
              have hff : ((List.replicate 32 (0xff : UInt8)).getD (j / 8) 0).toNat.testBit (j % 8) = true := by
                have hrp : (List.replicate 32 (0xff : UInt8)).getD (j / 8) 0 = 0xff := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [show j / 8 < 32 by omega]
                rw [hrp]; have hm : j % 8 < 8 := Nat.mod_lt _ (by decide); interval_cases (j % 8) <;> decide
              rw [hff]; rfl
            simp only [show 128 + j < 1088 by omega, ↓reduceIte, hpad, Ctx.inOk, Ctx.constOk, Ctx.gate, Bool.and_eq_true, bne_iff_ne] at hbi
            exact hbi.1.1.1.1.1
          have hZmap_eq : Z.map fpos = Zf := by
            dsimp only [Z, Zf]; rw [List.map_map]; refine List.map_congr_left fun j hj => ?_
            rw [List.mem_filter, List.mem_range] at hj; dsimp only [Function.comp]
            rw [ha0_iv j hj.1, ← hProd_stable j hj.1]
            have hlt_j : lo + j < sFin1.producer.size := Nat.lt_of_lt_of_le (by omega) (Nat.le_trans hSt_seed_pf.sp.prodLe hFinPrLe)
            have hpf : c1.ctx.prod (lo + j) = if sFin1.producer.getD (lo + j) NONE == NONE then NONE else fpos (sFin1.producer.getD (lo + j) NONE) := by
              change c1.view.producerF.getD (lo + j) NONE = _
              rw [hc1Def]; dsimp only; rw [hV1pf]
              rw [array_getD_eq_getElem _ NONE (by rw [Array.size_map]; exact hlt_j), Array.getElem_map,
                ← array_getD_eq_getElem sFin1.producer NONE hlt_j]
            have hneN : sFin1.producer.getD (lo + j) NONE ≠ NONE := fun heq => hProdNe_iv j hj.1 (by rw [hpf, heq]; rfl)
            rw [hpf, beq_false_of_ne hneN]; rfl
          set C2 := { C1 with kappa := C1.kappa.filter fun e => !(Z.map fpos).contains e.1 }
          set c2 := Compiled.mk C2 V1 sFin2 g map live limbs digests bitSelf bitCopy publicSelf publicCopy freeReads
            statementLimb rootLimbs zero elementNodes rates claims rootsAt
          have hDig2 : (phaseDigests g live lanesOf bitSelf bitCopy publicCopy r.iv).run sPre = .ok ((digests, rates), sDig2) := by
            unfold phaseDigests; rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg_split, List.forIn_cons, bm_run_bind]
            unfold digestBody; simp only [hLive0, ↓reduceIte, hExpSeed.2.1]; rw [bm_run_bind, hSeed2]; simp only [bm_run_pure]; exact hDig2_tail
          have hCM2 : (Builder.compileM r g map).run { logWidth := 4 } = .ok (c2, sFin2) := by
            rw [compileM_eq_phases, bm_run_bind_need, ite_eq_left hNZ, bm_run_bind_need, ite_eq_left hHC,
              bm_run_bind, hInit]; dsimp only
            rw [bm_run_bind, hBS]; dsimp only
            rw [bm_run_bind, hPS]; dsimp only
            rw [bm_run_bind, hDig2]; dsimp only
            rw [bm_run_bind, hSL2]; dsimp only
            rw [bm_run_bind, hLimbs2]; dsimp only
            rw [bm_run_bind, hClaims2]; dsimp only
            rw [bm_run_bind, hPorts2]; dsimp only
            rw [bm_run_bind, hFin2]; dsimp only
            rw [bm_run_bind_need, ite_eq_left hFit1, bm_run_bind, bm_run_get]; dsimp only; rw [bm_run_pure]
          have hRaw2 : RecCircuit.compileRaw r = .ok c2 := by
            unfold RecCircuit.compileRaw; simp only [hTyped, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hExp, hCM2, bind, Except.bind, Pure.pure, Except.pure]; rfl
          have hSp0_c2 : (c2.st.sponges.getD 0 default).message = c2.seedMessage r.iv := by
            have hSp0_s2 : (sSeed2.sponges.getD 0 default).message = Builder.constantBits NAME ++ Builder.constantBits r.iv ++ publicCopy.map Bit.v := by
              have h0 := (keccak256Lanes_keccaks_perms hSeed2).2.2.2.2.1; rw [hsp_pre0] at h0; exact h0
            have hSp0_sz2 : 0 < sSeed2.sponges.size := by rw [← hR_seed.slen]; omega
            have hDig2_sp := (preserves_forIn_list _ _ _ fun id _ st => preserves_digestBody g live lanesOf bitSelf bitCopy publicCopy r.iv id st).spongeStable hDig2_tail
            have hSL2_sp := ((ks_phaseStatement publicSelf).ks hSL2).2
            have hLimbs2_sp := ((ks_phaseLimbs g live hashed bitSelf digests rates statementLimb uses0).ks hLimbs2).2
            have hClaims2_sp := (preserves_phaseClaims g hashed callWords hashedClaims bitSelf limbs).spongeStable hClaims2
            have hPorts2_sp := ((ks_phasePorts g hashed bitSelf limbs statementLimb zero rootsAt callWords hashedClaims).ks hPorts2).2
            have hFin2_sp := (finish_meta hFin2).2.2.2
            change (sFin2.sponges.getD 0 default).message = Builder.constantBits NAME ++ Builder.constantBits r.iv ++ publicCopy.map Bit.v
            rw [hFin2_sp, hPorts2_sp, hClaims2_sp.2 0 (by rw [hLimbs2_sp, hSL2_sp]; exact Nat.lt_of_lt_of_le hSp0_sz2 hDig2_sp.1),
              hLimbs2_sp, hSL2_sp, hDig2_sp.2 0 hSp0_sz2, hSp0_s2]
          have hChk2 : (c2.checks r).find? (fun t => !t.2) = none := by
            refine checks_iv_patch_seed (lo := lo) hiv ?_ hFind1
            intro Zf' hZf'; subst hZf'
            refine ⟨by dsimp only [c2, C2]; rw [hZmap_eq]; dsimp only [Zf]; rw [hc1Def],
              by rw [hc1Def], by rw [hc1Def], by rw [hc1Def], by rw [hc1Def], by rw [hc1Def],
              by rw [hc1Def], by rw [hc1Def], by rw [hc1Def], by rw [hc1Def], by rw [hc1Def],
              by rw [hc1Def], by rw [hc1Def], by rw [hc1Def], by rw [hc1Def], by rw [hc1Def],
              by rw [hc1Def], by rw [hc1Def], by rw [hc1Def],
              by rw [hc1Def]; exact (skel_keccaks hR_fin.skel).symm,
              by rw [hc1Def]; exact (skel_packs hR_fin.skel).symm,
              hSpPos_c1, by rw [hc1Def]; exact hR_fin.slen.symm,
              hSp0_msg1, hSp0_c2, ?_, ?_,
              by rw [hc1Def]; dsimp only; rw [RegionsKnown, hreg_fin]; exact hPI_pf.rk,
              by rw [hc1Def]; exact hC1reg, ?_, ?_, ?_,
              by rw [hc1Def]; exact hExpSeed.2.2, ?_⟩
            · rw [hc1Def]; dsimp only [c2]
              have h0_1 : 0 < sFin1.sponges.size := by rw [hFinSp]; exact hPI_pf.spPos
              have h0_2 : 0 < sFin2.sponges.size := by rw [← hR_fin.slen]; exact h0_1
              rw [array_getD_eq_getElem _ _ h0_1, array_getD_eq_getElem _ _ h0_2]
              rcases hR_fin.sval 0 h0_1 h0_2 with ⟨_, hsu⟩ | heq
              · exact hsu
              · rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩
            · intro i hipos hilt; rw [hc1Def] at hilt ⊢; dsimp only [c2] at hilt ⊢
              have hilt2 : i < sFin2.sponges.size := by rw [← hR_fin.slen]; exact hilt
              rw [array_getD_eq_getElem _ _ hilt, array_getD_eq_getElem _ _ hilt2]
              rcases hR_fin.sval i hilt hilt2 with ⟨h0, _⟩ | heq
              · omega
              · exact heq.symm
            · rw [hKk0_c1, hperm0_eq]
              refine ⟨ha0_lt, ha0_iv, ha0_ge, fun j hj => ?_⟩
              rw [hc1Def]; dsimp only
              have hj_lt : lo + j < sFin1.producer.size := Nat.lt_of_lt_of_le (by omega) (Nat.le_trans hSt_seed_pf.sp.prodLe hFinPrLe)
              have hj_neN : lo + j ≠ NONE := Nat.ne_of_lt (Nat.lt_trans hj_lt hFinLt)
              have hpr_ne : sFin1.producer.getD (lo + j) 0 ≠ NONE := by
                have hpf : c1.ctx.prod (lo + j) = if sFin1.producer.getD (lo + j) NONE == NONE then NONE else fpos (sFin1.producer.getD (lo + j) NONE) := by
                  change c1.view.producerF.getD (lo + j) NONE = _
                  rw [hc1Def]; dsimp only; rw [hV1pf]
                  rw [array_getD_eq_getElem _ NONE (by rw [Array.size_map]; exact hj_lt), Array.getElem_map,
                    ← array_getD_eq_getElem sFin1.producer NONE hj_lt]
                have hne1 : sFin1.producer.getD (lo + j) NONE ≠ NONE := fun heq => hProdNe_iv j hj (by rw [hpf, heq]; rfl)
                simpa [Array.getD, hj_lt] using hne1
              refine hCh3_fin (lo + j) hj_lt hpr_ne ?_
              obtain ⟨p0, hp0⟩ := huniq_seed j hj
              have huniq_pf := unique_fwd_of_safePost hlo_pos (by omega) (by omega) hj_neN
                (by rw [hI_seed.logW]; exact hI_seed.cSize) hI_seed.regSize hSt_seed_pf.sp
                (by rw [hI_seed.logW]; exact hp0)
              refine ⟨p0, fun p hp hcel hfm => ?_⟩
              rw [hrr_fin] at hp; rw [hcel_fin] at hcel
              have hfm' : sPreFin1.formulaAtRaw p = .forward := by
                unfold St.formulaAtRaw at hfm ⊢; rw [hI_fin_raw.logW] at hfm; rw [hI_pf.logW, ← hrr_fin, ← hreg_fin]; exact hfm
              exact huniq_pf p (by rw [hI_pf.logW]; exact hp) hcel hfm'
            · intro k hkpos hklt; rw [hc1Def] at hklt ⊢; dsimp only at hklt ⊢; rw [hFinSp] at hklt ⊢; rw [hFinKK]; exact (hPI_pf.nonSeed k hkpos hklt).2
            · intro id hid hlv c0 c1' c2' hnd m hm; rw [hc1Def] at hid hlv hnd ⊢; exact hConst_ge id hid hlv c0 c1' c2' hnd m hm
            · rw [hSp0_c1, hsp0Dig_seed, keccak256_extract_256 hSeed1, hc1Def]; dsimp only; rw [hDig0_eq, array_getD_set!_eq _ _ _ _ (by simp; exact hExpSeed.1)]
          have hFindSp0 : c1.st.sponges.find? (fun s => decide (s.message = c1.seedMessage (List.replicate 32 0xff))) = some (c1.st.sponges.getD 0 default) := by
            have h0 : c1.st.sponges[0]'hSpPos_c1 = c1.st.sponges.getD 0 default := (array_getD_eq_getElem _ _ hSpPos_c1).symm
            rw [← Array.find?_toList]
            cases htl : c1.st.sponges.toList with
            | nil =>
              exfalso; have hsz0 : c1.st.sponges.size = 0 := by simpa using congrArg List.length htl
              omega
            | cons sp0 rest =>
              have hsp0_eq : sp0 = c1.st.sponges.getD 0 default := by rw [← h0, ← Array.getElem_toList (i := 0) (h := hSpPos_c1)]; simp [htl]
              rw [List.find?_cons, hsp0_eq, hSp0_msg1]; simp
          dsimp only; rw [hFindSp0]; dsimp only; rw [hKk0_c1, hperm0_eq]
          have hZ_eq_Zf : (((List.range 256).filter fun j => !(r.iv.getD (j / 8) 0).toNat.testBit (j % 8)).map
              fun j => ((List.range 256).map fun j => c1.ctx.prod (a0.getD (128 + j) NONE)).getD j NONE) = Zf := by
            refine List.map_congr_left fun j hj => ?_; rw [List.mem_filter, List.mem_range] at hj
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj.1, Option.map_some, Option.getD_some]
            rw [ha0_iv j hj.1]
          rw [hZ_eq_Zf]
          refine ⟨c2, by rw [hRaw2]; simp [hChk2], by dsimp only [c2, C2]; rw [hZmap_eq]; dsimp only [Zf]; rw [hc1Def],
            by rw [hc1Def], by rw [hc1Def], by rw [hc1Def]⟩
      · -- ==================== CASE 1: `live[0] = false` ====================
        have hl0 : live.getD 0 false = false := Bool.eq_false_iff.mpr hLive0
        obtain ⟨hDig2, hDigSp⟩ := digests_loop_noSeed hl0 hExpSeed.2.2 hDig1
        have hCM2 : (Builder.compileM r g map).run { logWidth := 4 } = .ok (cM1, sFin1) := by
          rw [compileM_eq_phases, bm_run_bind_need, ite_eq_left hNZ, bm_run_bind_need, ite_eq_left hHC,
            bm_run_bind, hInit]; dsimp only
          rw [bm_run_bind, hBS]; dsimp only
          rw [bm_run_bind, hPS]; dsimp only
          rw [bm_run_bind, hDig2]; dsimp only
          rw [bm_run_bind, hSL1]; dsimp only
          rw [bm_run_bind, hLimbs1]; dsimp only
          rw [bm_run_bind, hClaims1]; dsimp only
          rw [bm_run_bind, hPorts1]; dsimp only
          rw [bm_run_bind, hFin1]; dsimp only
          rw [bm_run_bind_need, ite_eq_left hFit1, bm_run_bind, bm_run_get]; dsimp only; rw [bm_run_pure, ← hcM1_eq]
        have hRaw2 : RecCircuit.compileRaw r = .ok c1 := by
          unfold RecCircuit.compileRaw
          simp only [hTyped, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hExp, hCM2, bind, Except.bind, Pure.pure, Except.pure, hc1_eq]
        have hChk2 : (c1.checks r).find? (fun t => !t.2) = none :=
          checks_iv_patch_noSeed hiv (by rw [hc1Def]; exact hl0) (by rw [hc1Def]; exact hExpSeed.2.2) hFind1
        have hSL1_sp := ((ks_phaseStatement publicSelf).ks hSL1).2
        have hLimbs1_sp := ((ks_phaseLimbs g live hashed bitSelf digests rates statementLimb uses0).ks hLimbs1).2
        have hClaimsSp := claims_loop_sponges_ge hClaims1
        have hPorts1_sp := ((ks_phasePorts g hashed bitSelf limbs statementLimb zero rootsAt callWords hashedClaims).ks hPorts1).2
        have hFindNone : c1.st.sponges.find? (fun s => decide (s.message = c1.seedMessage (List.replicate 32 0xff))) = none := by
          rw [← Array.find?_toList, List.find?_eq_none]
          intro sp hsp; simp only [decide_eq_true_eq]; intro hmeq
          rw [hc1Def] at hsp; dsimp only at hsp; rw [hFinSp, hPorts1_sp] at hsp
          have hNameLen : NAME.length = 16 := by decide +kernel
          have hcb_sz : ∀ (bs : List UInt8), (Builder.constantBits bs).size = 8 * bs.length := fun bs => by simp [Builder.constantBits]
          have hSeedSz : (c1.seedMessage (List.replicate 32 0xff)).size = 640 := by
            unfold Compiled.seedMessage; rw [hc1Def]; dsimp only; simp only [Array.size_append, Array.size_map, hcb_sz, hNameLen, List.length_replicate]; rw [hpc_sz]
          rcases hClaimsSp sp hsp with hcl_old | h656
          · rw [hLimbs1_sp, hSL1_sp] at hcl_old
            rcases hDigSp sp hcl_old with hpre | hsz0 | ⟨v, hv⟩
            · have : sPre.sponges.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsp_pre0)
              rw [this] at hpre; cases hpre
            · rw [hmeq, hSeedSz] at hsz0; omega
            · rw [hmeq] at hv; unfold Compiled.seedMessage at hv
              rw [array_getD_append_lt _ _ _ _ (by simp only [Array.size_append, hcb_sz, hNameLen, List.length_replicate]; omega),
                  array_getD_append_lt _ _ _ _ (by simp only [hcb_sz, hNameLen]; omega)] at hv
              have hcb0 : (Builder.constantBits NAME).getD 0 .zero = .zero ∨ (Builder.constantBits NAME).getD 0 .zero = .one := by decide +kernel
              rcases hcb0 with h0 | h0 <;> rw [h0] at hv <;> cases hv
          · rw [hmeq, hSeedSz] at h656; omega
        dsimp only; rw [hFindNone]; dsimp only
        have hZ_all_none : ∀ z ∈ (((List.range 256).filter fun j => !(r.iv.getD (j / 8) 0).toNat.testBit (j % 8)).map fun j => ([] : List ℕ).getD j NONE), z = NONE := by
          intro z hz; simp only [List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; rfl
        have hI_dig1 := ((preserves_phaseDigests _ _ _ _ _ _ _).sim hI_pre (stRel_nil_refl _) hDig1 hDigLt).choose_spec.2.1
        have hK_dig1 := (kpres_phaseDigests _ _ _ _ _ _ _).klive hI_pre hK_pre hDig1 hDigLt
        have hI_sl1 := ((preserves_phaseStatement _).sim hI_dig1 (stRel_nil_refl _) hSL1 hSLLt).choose_spec.2.1
        have hK_sl1 := (kpres_phaseStatement _).klive hI_dig1 hK_dig1 hSL1 hSLLt
        obtain ⟨hI_lm1, hK_lm1, hFR_nip1⟩ := phaseLimbs_freeReads_notInProduced hI_sl1 hK_sl1 hLimbs1 hLimbsLt
        have hI_cl1 := ((preserves_phaseClaims _ _ _ _ _ _).sim hI_lm1 (stRel_nil_refl _) hClaims1 hClaimsLt).choose_spec.2.1
        have hK_cl1 := (kpres_phaseClaims _ _ _ _ _ _).klive hI_lm1 hK_lm1 hClaims1 hClaimsLt
        have hpm_cl1 := (kpres_phaseClaims _ _ _ _ _ _).pmono hClaims1
        have hI_pf1 := ((preserves_phasePorts _ _ _ _ _ _ _ _ _).sim hI_cl1 (stRel_nil_refl _) hPorts1 hPreFinLt).choose_spec.2.1
        have hK_pf1 := (kpres_phasePorts _ _ _ _ _ _ _ _ _).klive hI_cl1 hK_cl1 hPorts1 hPreFinLt
        have hpm_pf1 := (kpres_phasePorts _ _ _ _ _ _ _ _ _).pmono hPorts1
        obtain ⟨_, _, hI_fin1, _, hK_fin1, hpm_fin1, hKL1, hC1k1, _, _, _, _, _, hV1pf1, _⟩ :=
          sim_finish_raw hI_pf1 (stRel_nil_refl _) hK_pf1 hFin1 hFinLt
        have hNoFree1 : ∀ e < c1.freeReads.size, ∀ l < 3, ∀ q < sFin1.produced.size,
            sFin1.produced.getD q 0 ≠ (c1.freeReads.getD e default).2.getD l NONE := by
          rw [hc1Def]; intro e he l hl q hq
          exact (notInProduced_of_pmono (hFR_nip1 e he l hl) (producedMono_trans hpm_cl1 (producedMono_trans hpm_pf1 hpm_fin1)) hFinLt).2 q hq
        have hInj1 := fpos_inj_of_completeValues (by rw [hc1Def]; exact hK_fin1)
          (by rw [hc1Def]; exact hI_fin1.pSize) (by rw [hc1Def]; exact hV1pf1)
          (by have hst : c1.st = sFin1 := (by rw [hc1Def]); rw [hst]; exact hNoFree1) hCV1
        rw [hc1Def] at hInj1; dsimp only at hInj1
        have hFiltEq : c1.circuit.kappa.filter (fun e => !((((List.range 256).filter fun j => !(r.iv.getD (j / 8) 0).toNat.testBit (j % 8)).map fun j => ([] : List ℕ).getD j NONE)).contains e.1) = c1.circuit.kappa := by
          rw [hc1Def]; dsimp only; rw [hC1k1]
          exact buildKappa_filter_of_ne_none hZ_all_none hKL1 hK_fin1 hI_fin1.pSize
            (by rw [hc1Def]; exact hV1pf1) hNoFree1 hCV1 hInj1
        refine ⟨c1, by rw [hRaw2]; simp [hChk2], ?_, rfl, rfl, rfl⟩
        cases hC : c1.circuit; simp only [hC] at hFiltEq ⊢; congr; exact hFiltEq.symm
    · simp only [r1, Bool.eq_false_iff.mpr hTyped, Bool.not_false, ↓reduceIte] at hRaw1; cases hRaw1

end IvSim

export IvSim (compile_iv_patch)

end RecCircuit
