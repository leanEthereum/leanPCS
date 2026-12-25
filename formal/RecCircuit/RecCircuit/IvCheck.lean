-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCircuit.IvSimNoCell
import RecCircuit.Sat

/-!
# Transfer of `Compiled.checks` under IV `κ`-patching

Proves that all 20 checks in `Compiled.checks` transfer from `r1 = { r with iv := onesIv }` to
`r` (for any 32-byte `r.iv`) under the circuit/view/state relation established by `IvSimCompile`.
-/

namespace RecCircuit

open Primitives PcsCircuit.Builder LeanVM.Parameters

namespace IvSim

/-! ## Basic helpers on `allBelow`, `denseKappa`, and `Ctx` -/

theorem allBelow_of_forall {n : ℕ} {f : ℕ → Bool} (h : ∀ i < n, f i = true) : allBelow n f = true := by
  have hGo : ∀ (rem k : ℕ), n - k = rem → allBelow.go n f k = true := by
    intro rem; induction rem with
    | zero =>
      intro k hk; unfold allBelow.go
      have hnot : ¬ (k < n) := by omega
      simp [hnot]
    | succ rem ih =>
      intro k hk; unfold allBelow.go
      have hlt : k < n := by omega
      simp only [hlt, ↓reduceIte, Bool.and_eq_true]
      exact ⟨h k hlt, ih (k + 1) (by omega)⟩
  exact hGo n 0 (Nat.sub_zero n)

private theorem foldl_filter_kappa' (L : List (ℕ × K)) (keep : ℕ → Bool) (i : ℕ) (acc : K) :
    (L.filter fun e => keep e.1).foldl (fun acc e => if e.1 = i then e.2 else acc) acc =
      if keep i then L.foldl (fun acc e => if e.1 = i then e.2 else acc) acc else acc := by
  induction L generalizing acc with
  | nil => split <;> rfl
  | cons e L ih =>
    by_cases he : keep e.1 = true
    · rw [List.filter_cons_of_pos (p := fun e : ℕ × K => keep e.1) he, List.foldl_cons, List.foldl_cons, ih]
      by_cases hk : keep i = true
      · simp only [hk, ↓reduceIte]
      · have hne : e.1 ≠ i := fun h => hk (h ▸ he)
        simp only [hk, hne, ↓reduceIte, Bool.false_eq_true]
    · rw [List.filter_cons_of_neg (p := fun e : ℕ × K => keep e.1) he, ih, List.foldl_cons]
      by_cases hk : keep i = true
      · have hne : e.1 ≠ i := fun h => he (h ▸ hk)
        simp only [hk, hne, ↓reduceIte]
      · simp only [hk, ↓reduceIte, Bool.false_eq_true]

theorem kappaAt_filter (C : Circuit) (Z : List ℕ) (i : ℕ) :
    ({ C with kappa := C.kappa.filter fun e => !Z.contains e.1 } : Circuit).kappaAt i =
      if Z.contains i then 0 else C.kappaAt i := by
  unfold Circuit.kappaAt
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter,
    foldl_filter_kappa' _ (fun q => !Z.contains q)]
  by_cases hz : Z.contains i = true
  · simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · simp only [Bool.eq_false_iff.mpr hz, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

theorem denseKappa_size (C : Circuit) : (denseKappa C).size = C.n := by
  unfold denseKappa
  rw [← Array.foldl_toList]
  have hAux : ∀ (L : List (ℕ × K)) (a : Array K),
      (L.foldl (fun a e => a.set! e.1 e.2) a).size = a.size := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons e L ih => intro a; rw [List.foldl_cons, ih]; simp
  rw [hAux]; simp

/-- Under `completeValues = true`, `c.ctx.prod` is injective on all produced values (`prod v ≠ NONE`). -/
theorem prod_inj_of_completeValues {c : Compiled} (hCV : c.completeValues = true)
    {v1 v2 : ℕ} (hne : c.ctx.prod v1 ≠ NONE) (heq : c.ctx.prod v1 = c.ctx.prod v2) : v1 = v2 := by
  unfold Compiled.completeValues at hCV
  simp only [Bool.and_eq_true] at hCV
  have hall := allBelow_true hCV.2
  have hget : ∀ v, c.ctx.prod v ≠ NONE → c.prodArr.getD (c.ctx.prod v) NONE = v := by
    intro v hvne
    have hvlt : v < c.view.producerF.size := by
      by_contra hge; apply hvne; change c.view.producerF.getD v NONE = NONE; simp [Array.getD, hge]
    have hvOk := hall v hvlt
    unfold Ctx.valueOk at hvOk
    have hbf : (c.ctx.prod v == NONE) = false := beq_false_of_ne hvne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hvOk
    exact hvOk.1.2
  have h1 := hget v1 hne
  have h2 := hget v2 (heq ▸ hne)
  rw [← h1, heq, h2]

/-! ## `Ctx` gate transfer lemmas -/

private theorem ctx_kap_patch {C1 : Circuit} {V : View} {Zf : List ℕ} {q : ℕ} (hq : q < C1.n) :
    let C2 : Circuit := { C1 with kappa := C1.kappa.filter fun e => !Zf.contains e.1 }
    let X1 : Ctx := ⟨C1, V, denseKappa C1⟩
    let X2 : Ctx := ⟨C2, V, denseKappa C2⟩
    X2.kap q = if Zf.contains q then 0 else X1.kap q := by
  dsimp only [Ctx.kap]
  rw [denseKappa_getD { C1 with kappa := C1.kappa.filter fun e => !Zf.contains e.1 } q hq,
    denseKappa_getD C1 q hq, kappaAt_filter]

private theorem ctx_gate_transfer {C1 : Circuit} {V : View} {Zf : List ℕ}
    {v : ℕ} {p : Poly} {k : K} {cells : List (ℕ × ℕ)}
    (h1 : (⟨C1, V, denseKappa C1⟩ : Ctx).gate v p k cells = true)
    (hkap : (⟨{ C1 with kappa := C1.kappa.filter fun e => !Zf.contains e.1 }, V,
              denseKappa { C1 with kappa := C1.kappa.filter fun e => !Zf.contains e.1 }⟩ : Ctx).kap (V.producerF.getD v NONE) = k) :
    (⟨{ C1 with kappa := C1.kappa.filter fun e => !Zf.contains e.1 }, V,
      denseKappa { C1 with kappa := C1.kappa.filter fun e => !Zf.contains e.1 }⟩ : Ctx).gate v p k cells = true := by
  unfold Ctx.gate at h1 ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 ⊢
  refine ⟨⟨⟨⟨⟨h1.1.1.1.1.1, h1.1.1.1.1.2⟩, h1.1.1.1.2⟩, hkap⟩, h1.1.2⟩, h1.2⟩

private theorem ctx_gate_zero_transfer {C1 : Circuit} {V : View} {Zf : List ℕ}
    {v : ℕ} {p : Poly} {cells : List (ℕ × ℕ)}
    (h1 : (⟨C1, V, denseKappa C1⟩ : Ctx).gate v p 0 cells = true) :
    (⟨{ C1 with kappa := C1.kappa.filter fun e => !Zf.contains e.1 }, V,
      denseKappa { C1 with kappa := C1.kappa.filter fun e => !Zf.contains e.1 }⟩ : Ctx).gate v p 0 cells = true := by
  have hq : V.producerF.getD v NONE < C1.n := by
    unfold Ctx.gate at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1.1.1.1.2
  have hk0 : (⟨C1, V, denseKappa C1⟩ : Ctx).kap (V.producerF.getD v NONE) = 0 := by
    unfold Ctx.gate at h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1.1.2
  refine ctx_gate_transfer h1 ?_
  rw [ctx_kap_patch hq, hk0]; split_ifs <;> rfl

private theorem ctx_gate_ne_spare_transfer {C1 : Circuit} {V : View} {Zf : List ℕ}
    (hZspare : ∀ q ∈ Zf, C1.formulaAt q = .expr Ctx.sparePoly)
    {v : ℕ} {p : Poly} {k : K} {cells : List (ℕ × ℕ)} (hne : p ≠ Ctx.sparePoly)
    (h1 : (⟨C1, V, denseKappa C1⟩ : Ctx).gate v p k cells = true) :
    (⟨{ C1 with kappa := C1.kappa.filter fun e => !Zf.contains e.1 }, V,
      denseKappa { C1 with kappa := C1.kappa.filter fun e => !Zf.contains e.1 }⟩ : Ctx).gate v p k cells = true := by
  have hq : V.producerF.getD v NONE < C1.n := by
    unfold Ctx.gate at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1.1.1.1.2
  have hfm : C1.formulaAt (V.producerF.getD v NONE) = .expr p := by
    unfold Ctx.gate at h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1.1.1.2
  have hk : (⟨C1, V, denseKappa C1⟩ : Ctx).kap (V.producerF.getD v NONE) = k := by
    unfold Ctx.gate at h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1.1.2
  have hnot : Zf.contains (V.producerF.getD v NONE) = false := by
    rw [Bool.eq_false_iff]; intro hm
    have hsp := hZspare _ (List.contains_iff_mem.mp hm)
    rw [hfm] at hsp; cases hsp; exact hne rfl
  refine ctx_gate_transfer h1 ?_
  rw [ctx_kap_patch hq, hnot]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hk

private theorem ctx_gate_notMem_transfer {C1 : Circuit} {V : View} {Zf : List ℕ}
    {v : ℕ} {p : Poly} {k : K} {cells : List (ℕ × ℕ)}
    (hnot : V.producerF.getD v NONE ∉ Zf)
    (h1 : (⟨C1, V, denseKappa C1⟩ : Ctx).gate v p k cells = true) :
    (⟨{ C1 with kappa := C1.kappa.filter fun e => !Zf.contains e.1 }, V,
      denseKappa { C1 with kappa := C1.kappa.filter fun e => !Zf.contains e.1 }⟩ : Ctx).gate v p k cells = true := by
  have hq : V.producerF.getD v NONE < C1.n := by
    unfold Ctx.gate at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1.1.1.1.2
  have hk : (⟨C1, V, denseKappa C1⟩ : Ctx).kap (V.producerF.getD v NONE) = k := by
    unfold Ctx.gate at h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1.1.2
  have hbf : Zf.contains (V.producerF.getD v NONE) = false :=
    Bool.eq_false_iff.mpr (fun hm => hnot (List.contains_iff_mem.mp hm))
  refine ctx_gate_transfer h1 ?_
  rw [ctx_kap_patch hq, hbf]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hk

private theorem arithOk_transfer {C1 : Circuit} {V : View} {Zf : List ℕ}
    {op : Op} {out lx ly : Array ℕ}
    (ha : Compiled.arithOk ⟨C1, V, denseKappa C1⟩ op out lx ly = true) :
    Compiled.arithOk ⟨{ C1 with kappa := C1.kappa.filter fun e => !Zf.contains e.1 }, V,
      denseKappa { C1 with kappa := C1.kappa.filter fun e => !Zf.contains e.1 }⟩ op out lx ly = true := by
  unfold Compiled.arithOk at ha ⊢
  dsimp only at ha ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at ha ⊢
  refine ⟨ha.1, ?_⟩
  rcases ha.2 with h0 | h6
  · left
    exact ⟨h0.1, ⟨fun l hl => ⟨ctx_gate_zero_transfer (h0.2.1 l hl).1, (h0.2.1 l hl).2⟩, h0.2.2⟩⟩
  · right
    exact ⟨h6.1, ⟨fun l hl => ⟨ctx_gate_zero_transfer (h6.2.1 l hl).1, (h6.2.1 l hl).2⟩, h6.2.2⟩⟩

private theorem sumPolyL_ne_spare (b : ℕ) : Ctx.sumPolyL b ≠ Ctx.sparePoly := by
  intro h; have := congrArg Poly.linear h; simp [Ctx.sumPolyL, Ctx.sparePoly] at this

private theorem xorPolyL_ne_spare (r : ℕ) : Ctx.xorPolyL r ≠ Ctx.sparePoly := by
  intro h; have := congrArg Poly.linear h; simp [Ctx.xorPolyL, Ctx.sparePoly] at this

private theorem chiB_ne_spare (x : ℕ) (hx : x < 5) : (Builder.chiB x).build ≠ Ctx.sparePoly := by
  interval_cases x <;> decide +kernel

private theorem chiB_addLinear_ne_spare (x : ℕ) (hx : x < 5) :
    ((Builder.chiB x).addLinear (10 + x) 1).build ≠ Ctx.sparePoly := by
  interval_cases x <;> decide +kernel

private theorem piInv_PI_eq (l : ℕ) (hl : l < 25) : piInv (Builder.PI l) = l := by
  interval_cases l <;> decide +kernel

private theorem rho_lt_64 (l : ℕ) (hl : l < 25) : rho l < 64 := by
  interval_cases l <;> decide +kernel

/-! ## Pigeonhole exclusion of `lo + j` as the XOR-1 constant of a non-seed sponge block `b > 0` -/

private theorem row_has_knownRoles {C : Circuit} {s : St}
    (hRK : RegionsKnown s) (hReg : C.regions = s.regions) (hW : C.logWidth = 4)
    {q : ℕ} {p : Poly} (hfm : C.formulaAt q = .expr p) :
    ∃ roles, KnownRoles roles ∧
      ∀ r < 16, C.formulaAt (16 * (q / 16) + r) = roles.getD r .forward := by
  have hw : C.width = 16 := by unfold Circuit.width; rw [hW]; decide
  unfold Circuit.formulaAt at hfm
  rw [hw] at hfm
  cases hreg : C.regionOf (q / 16) with
  | none => rw [hreg] at hfm; cases hfm
  | some reg =>
    rw [hreg] at hfm
    have hlt : reg < s.regions.size := by
      by_contra hge
      have hge' : ¬ (reg < C.regions.size) := by rw [hReg]; exact hge
      have hdef : (default : Region).roles = #[] := rfl
      simp [Array.getD, hge', hdef] at hfm
    refine ⟨(C.regions.getD reg default).roles, by rw [hReg]; exact hRK reg hlt, fun r hr => ?_⟩
    unfold Circuit.formulaAt; rw [hw]
    have hdiv : (16 * (q / 16) + r) / 16 = q / 16 := by omega
    have hmod : (16 * (q / 16) + r) % 16 = r := by omega
    rw [hdiv, hmod, hreg]

private theorem xorOk_second_ne_seed_iv {c1 : Compiled} {lo j x prev : ℕ}
    (hj : j < 256)
    (hRK : RegionsKnown c1.st) (hReg : c1.circuit.regions = c1.st.regions)
    (hW : c1.circuit.logWidth = 4) (hLogN : c1.circuit.logWidth ≤ c1.circuit.logN)
    (hView : c1.ctx.viewOk = true) (hSlots : c1.completeSlots = true)
    (hKeccak0 : c1.ctx.keccakOk (c1.st.keccaks.getD ((c1.st.sponges.getD 0 default).perms.getD 0 0) default) = true)
    (ha0 : ((c1.st.keccaks.getD ((c1.st.sponges.getD 0 default).perms.getD 0 0) default).a.getD 0 #[]).getD (128 + j) NONE = lo + j)
    (hProdNe : c1.ctx.prod (lo + j) ≠ NONE)
    (hCh3 : (c1.view.chains.getD (lo + j) #[]).size ≤ 3)
    (hXor : c1.ctx.xorOk x prev (lo + j) = true) : False := by
  set X1 := c1.ctx
  have hw : X1.W = 16 := by change c1.circuit.width = 16; unfold Circuit.width; rw [hW]; decide
  have h16dvd : 16 ∣ X1.n := by
    change 16 ∣ 2 ^ c1.circuit.logN
    have : 2 ^ 4 ∣ 2 ^ c1.circuit.logN := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  have hrowLt : ∀ q c, q < X1.n → c < 16 → X1.rowStart q + c < X1.n := by
    intro q c hq hc
    change X1.W * (q / X1.W) + c < X1.n
    rw [hw]
    obtain ⟨m, hm⟩ := h16dvd
    rw [hm] at hq ⊢; omega
  -- Extract `placedOk` from `viewOk`
  have hPlaced : ∀ q < X1.n, X1.cellAt q = lo + j →
      1 ≤ X1.idx q ∧ X1.idx q < (X1.chain (lo + j)).size ∧ (X1.chain (lo + j)).getD (X1.idx q) 0 = q := by
    intro q hqn hcel
    unfold Ctx.viewOk at hView
    simp only [Bool.and_eq_true] at hView
    have hpOk := allBelow_true hView.2 q hqn
    unfold Ctx.placedOk at hpOk
    rw [hcel] at hpOk
    have hneN : (lo + j == NONE) = false := by
      have : lo + j ≠ NONE := by
        intro hEq
        unfold Ctx.xorOk Ctx.gate at hXor
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, bne_iff_ne] at hXor
        exact hXor.2.2.1 hEq
      exact beq_false_of_ne this
    simp only [hneN, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpOk
    have hpn : (X1.prod (lo + j) == NONE) = false := beq_false_of_ne hProdNe
    simp only [hpn, Bool.false_or] at hpOk
    exact ⟨of_decide_eq_true hpOk.2, hpOk.1.1, hpOk.1.2⟩
  -- 1. Extract `q_f` from `hXor` (`xorPolyL rx`, role `rx + 1 < 16`)
  have hXorG := hXor
  unfold Ctx.xorOk Ctx.gate at hXorG
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hXorG
  set qx := X1.prod x
  set rx := X1.role x
  have hqx_lt : qx < X1.n := hXorG.1.1.1.1.2
  have hqx_fm : c1.circuit.formulaAt qx = .expr (Ctx.xorPolyL rx) := hXorG.1.1.1.2
  have hrx_lt : rx < 16 := by change qx % X1.W < 16; rw [hw]; exact Nat.mod_lt _ (by decide)
  have hrx1_lt : rx + 1 < 16 := by
    unfold Compiled.completeSlots at hSlots
    have hsl := allBelow_true hSlots qx hqx_lt
    unfold Ctx.slotOk at hsl
    rw [show c1.ctx.C.formulaAt qx = .expr (Ctx.xorPolyL rx) from hqx_fm] at hsl
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsl
    have hmem : rx + 1 ∈ (Ctx.xorPolyL rx).reads := by simp [Ctx.xorPolyL, Poly.reads]
    have hltW : rx + 1 < X1.W := hsl.1 (rx + 1) hmem
    omega
  set qf := X1.rowStart qx + (rx + 1)
  have hqf_lt : qf < X1.n := hrowLt qx (rx + 1) hqx_lt hrx1_lt
  have hqf_cel : X1.cellAt qf = lo + j := hXorG.2.2.2
  -- 2. Extract `q1` from `C_0` in `hKeccak0` (`sumPolyL (rs - 5)`, role `rs - 5 + yc`)
  set t0 := c1.st.keccaks.getD ((c1.st.sponges.getD 0 default).perms.getD 0 0) default
  unfold Ctx.keccakOk at hKeccak0
  simp only [Bool.and_eq_true] at hKeccak0
  set i0 := 128 + j
  set xc := (i0 / 64) % 5
  set yc := (i0 / 64) / 5
  set zc := i0 % 64
  set u0 := 64 * xc + zc
  have hu0_lt : u0 < 320 := by dsimp only [u0, xc, zc, i0]; omega
  have hyc_lt : yc < 5 := by dsimp only [yc, i0]; omega
  have hC0 := allBelow_true hKeccak0.1.1.1.1.2 u0 hu0_lt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hC0
  set cv := (t0.c.getD 0 #[]).getD u0 NONE
  set qs := X1.prod cv
  set rs := X1.role cv
  have hrs5 : 5 ≤ rs := hC0.1
  have hrs_lt : rs < 16 := by change qs % X1.W < 16; rw [hw]; exact Nat.mod_lt _ (by decide)
  have hC0G := hC0.2
  unfold Ctx.gate at hC0G
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hC0G
  have hqs_lt : qs < X1.n := hC0G.1.1.1.1.2
  have hqs_fm : c1.circuit.formulaAt qs = .expr (Ctx.sumPolyL (rs - 5)) := hC0G.1.1.1.2
  set q1 := X1.rowStart qs + (rs - 5 + yc)
  have hq1_lt : q1 < X1.n := hrowLt qs (rs - 5 + yc) hqs_lt (by omega)
  have hq1_cel : X1.cellAt q1 = lo + j := by
    have hmem : (rs - 5 + yc, (t0.a.getD 0 #[]).getD (64 * (u0 / 64 + 5 * yc) + u0 % 64) NONE) ∈
        (List.range 5).map fun y => (rs - 5 + y, (t0.a.getD 0 #[]).getD (64 * (u0 / 64 + 5 * y) + u0 % 64) NONE) :=
      List.mem_map.mpr ⟨yc, List.mem_range.mpr hyc_lt, rfl⟩
    have hcell := (hC0G.2 _ hmem).2
    have hidx : 64 * (u0 / 64 + 5 * yc) + u0 % 64 = 128 + j := by dsimp only [u0, xc, yc, zc, i0]; omega
    rw [hidx, ha0] at hcell
    exact hcell
  -- 3. Extract `q2` from round 0 `χ` (`x = 0`) in `hKeccak0` (`chiB 0`, role `x' < 5`)
  set l0 := i0 / 64
  have hl0_lt : l0 < 25 := by dsimp only [l0, i0]; omega
  set x' := Builder.PI l0 % 5
  set yp := Builder.PI l0 / 5
  set zr := (i0 % 64 + rho l0) % 64
  have hx'_lt : x' < 5 := Nat.mod_lt _ (by decide)
  have hyp_lt : yp < 5 := by
    have hpi : Builder.PI l0 < 25 := by interval_cases l0 <;> decide +kernel
    omega
  have hzr_lt : zr < 64 := Nat.mod_lt _ (by decide)
  have hChi0 := allBelow_true (allBelow_true (allBelow_true hKeccak0.1.1.2 0 (by decide)) yp (by simp [Ctx.planesAt, hyp_lt])) zr (by omega)
  set a1 := (t0.a.getD 1 #[]).getD (64 * (zr / 64 + 5 * yp) + zr % 64) NONE
  set qc := X1.prod a1
  set rc := X1.role a1
  have hrc_lt : rc < 16 := by change qc % X1.W < 16; rw [hw]; exact Nat.mod_lt _ (by decide)
  have hzr0 : zr / 64 = 0 := Nat.div_eq_of_lt hzr_lt
  have hChiG := hChi0
  simp only [hzr0] at hChiG
  unfold Ctx.gate at hChiG
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hChiG
  have hqc_lt : qc < X1.n := hChiG.1.1.1.1.2
  have hqc_fm : c1.circuit.formulaAt qc = .expr (Builder.chiB 0).build := hChiG.1.1.1.2
  set q2 := X1.rowStart qc + x'
  have hq2_lt : q2 < X1.n := hrowLt qc x' hqc_lt (by omega)
  have hq2_cel : X1.cellAt q2 = lo + j := by
    have hmem : (x', (t0.a.getD 0 #[]).getD (64 * piInv (x' + 5 * yp) + (zr % 64 + 64 - rho (piInv (x' + 5 * yp))) % 64) NONE) ∈
        Ctx.chiCells (t0.a.getD 0 #[]) (t0.d.getD 0 #[]) yp (zr % 64) := by
      unfold Ctx.chiCells; rw [List.mem_flatMap]
      exact ⟨x', List.mem_range.mpr hx'_lt, List.mem_cons_self⟩
    have hcell := (hChiG.2 _ hmem).2
    have hpi_eq : piInv (x' + 5 * yp) = l0 := by
      have : x' + 5 * yp = Builder.PI l0 := by dsimp only [x', yp]; omega
      rw [this]; exact piInv_PI_eq l0 hl0_lt
    have hrho_lt := rho_lt_64 l0 hl0_lt
    have hz_eq : (zr % 64 + 64 - rho l0) % 64 = i0 % 64 := by
      rw [Nat.mod_eq_of_lt hzr_lt]; dsimp only [zr]; omega
    have hidx : 64 * piInv (x' + 5 * yp) + (zr % 64 + 64 - rho (piInv (x' + 5 * yp))) % 64 = 128 + j := by
      rw [hpi_eq, hz_eq]; dsimp only [l0, i0]; omega
    rw [hidx, ha0] at hcell
    exact hcell
  -- 4. Prove `qf`, `q1`, `q2` are pairwise distinct via `KnownRoles`!
  have hNe_f1 : qf ≠ q1 := by
    intro heq
    have hdiv : qf / 16 = q1 / 16 := congrArg (· / 16) heq
    have hmod : qf % 16 = q1 % 16 := congrArg (· % 16) heq
    have hrowEq : qx / 16 = qs / 16 := by
      change (X1.W * (qx / X1.W) + (rx + 1)) / 16 = (X1.W * (qs / X1.W) + (rs - 5 + yc)) / 16 at hdiv
      rw [hw] at hdiv; omega
    have hroleEq : rx + 1 = rs - 5 + yc := by
      change (X1.W * (qx / X1.W) + (rx + 1)) % 16 = (X1.W * (qs / X1.W) + (rs - 5 + yc)) % 16 at hmod
      rw [hw] at hmod; omega
    obtain ⟨roles, hKR, hrf⟩ := row_has_knownRoles hRK hReg hW hqx_fm
    have hfx : roles.getD rx .forward = .expr (Ctx.xorPolyL rx) := by
      have := hrf rx hrx_lt
      have h1 : 16 * (qx / 16) + rx = qx := by change 16 * (qx / 16) + qx % X1.W = qx; rw [hw]; omega
      rw [h1, hqx_fm] at this; exact this.symm
    have hfs : roles.getD rs .forward = .expr (Ctx.sumPolyL (rs - 5)) := by
      have := hrf rs hrs_lt
      have h1 : 16 * (qx / 16) + rs = qs := by rw [hrowEq]; change 16 * (qs / 16) + qs % X1.W = qs; rw [hw]; omega
      rw [h1, hqs_fm] at this; exact this.symm
    exact knownRoles_xor_sum_ne hKR hrx_lt hrs_lt hrs5 hyc_lt hfx hfs hroleEq
  have hNe_f2 : qf ≠ q2 := by
    intro heq
    have hdiv : qf / 16 = q2 / 16 := congrArg (· / 16) heq
    have hmod : qf % 16 = q2 % 16 := congrArg (· % 16) heq
    have hrowEq : qx / 16 = qc / 16 := by
      change (X1.W * (qx / X1.W) + (rx + 1)) / 16 = (X1.W * (qc / X1.W) + x') / 16 at hdiv
      rw [hw] at hdiv; omega
    have hroleEq : rx + 1 = x' := by
      change (X1.W * (qx / X1.W) + (rx + 1)) % 16 = (X1.W * (qc / X1.W) + x') % 16 at hmod
      rw [hw] at hmod; omega
    obtain ⟨roles, hKR, hrf⟩ := row_has_knownRoles hRK hReg hW hqx_fm
    have hfx : roles.getD rx .forward = .expr (Ctx.xorPolyL rx) := by
      have := hrf rx hrx_lt
      have h1 : 16 * (qx / 16) + rx = qx := by change 16 * (qx / 16) + qx % X1.W = qx; rw [hw]; omega
      rw [h1, hqx_fm] at this; exact this.symm
    have hfc : roles.getD rc .forward = .expr (Builder.chiB 0).build := by
      have := hrf rc hrc_lt
      have h1 : 16 * (qx / 16) + rc = qc := by rw [hrowEq]; change 16 * (qc / 16) + qc % X1.W = qc; rw [hw]; omega
      rw [h1, hqc_fm] at this; exact this.symm
    exact knownRoles_xor_chi_ne hKR hrx_lt hrc_lt hx'_lt hfx hfc hroleEq
  have hNe_12 : q1 ≠ q2 := by
    intro heq
    have hdiv : q1 / 16 = q2 / 16 := congrArg (· / 16) heq
    have hrowEq : qs / 16 = qc / 16 := by
      change (X1.W * (qs / X1.W) + (rs - 5 + yc)) / 16 = (X1.W * (qc / X1.W) + x') / 16 at hdiv
      rw [hw] at hdiv; omega
    obtain ⟨roles, hKR, hrf⟩ := row_has_knownRoles hRK hReg hW hqs_fm
    have hfs : roles.getD rs .forward = .expr (Ctx.sumPolyL (rs - 5)) := by
      have := hrf rs hrs_lt
      have h1 : 16 * (qs / 16) + rs = qs := by change 16 * (qs / 16) + qs % X1.W = qs; rw [hw]; omega
      rw [h1, hqs_fm] at this; exact this.symm
    have hfc : roles.getD rc .forward = .expr (Builder.chiB 0).build := by
      have := hrf rc hrc_lt
      have h1 : 16 * (qs / 16) + rc = qc := by rw [hrowEq]; change 16 * (qc / 16) + qc % X1.W = qc; rw [hw]; omega
      rw [h1, hqc_fm] at this; exact this.symm
    exact knownRoles_sum_chi_false hKR hrs_lt hrc_lt hrs5 hfs hfc
  -- 5. Pigeonhole on `{1, 2}`: three distinct `idx` values in `[1, (X1.chain (lo + j)).size)` contradicts `size ≤ 3`!
  obtain ⟨hif1, hif2, hif3⟩ := hPlaced qf hqf_lt hqf_cel
  obtain ⟨hi11, hi12, hi13⟩ := hPlaced q1 hq1_lt hq1_cel
  obtain ⟨hi21, hi22, hi23⟩ := hPlaced q2 hq2_lt hq2_cel
  have hne_f1 : X1.idx qf ≠ X1.idx q1 := fun h => hNe_f1 (by rw [← hif3, h, hi13])
  have hne_f2 : X1.idx qf ≠ X1.idx q2 := fun h => hNe_f2 (by rw [← hif3, h, hi23])
  have hne_12 : X1.idx q1 ≠ X1.idx q2 := fun h => hNe_12 (by rw [← hi13, h, hi23])
  change X1.idx qf < (c1.view.chains.getD (lo + j) #[]).size at hif2
  change X1.idx q1 < (c1.view.chains.getD (lo + j) #[]).size at hi12
  change X1.idx q2 < (c1.view.chains.getD (lo + j) #[]).size at hi22
  omega

/-! ## Case 1: `live[0] = false` (no seed sponge, `c2 = c1`) -/

theorem checks_iv_patch_noSeed {r : Recorded} {c1 : Compiled}
    (hiv : r.iv.length = 32)
    (hl0 : c1.live.getD 0 false = false)
    (hNoOther : ∀ id, 0 < id → id < c1.nodes.size → c1.nodes.getD id default ≠ .seed)
    (h1 : (c1.checks { r with iv := List.replicate 32 0xff }).find? (fun t => !t.2) = none) :
    (c1.checks r).find? (fun t => !t.2) = none := by
  have hAll1 : ∀ p ∈ c1.checks { r with iv := List.replicate 32 0xff }, p.2 = true := fun p hp => by
    have := (List.find?_eq_none.mp h1) p hp; simpa using this
  simp only [Compiled.checks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hAll1
  obtain ⟨h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_10, h1_11, h1_12, h1_13, h1_14, h1_15, h1_16, h1_17, h1_18, h1_19, h1_20⟩ := hAll1
  suffices hAll2 : ∀ p ∈ c1.checks r, p.2 = true by
    rw [List.find?_eq_none]; intro p hp; simp [hAll2 p hp]
  unfold Compiled.checks
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1_1
  · exact h1_2
  · exact h1_3
  · exact h1_4
  · exact h1_5
  · exact h1_6
  · exact h1_7
  · exact h1_8
  · unfold Compiled.graphOk at h1_9 ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at h1_9 ⊢
    exact ⟨h1_9.1, hiv⟩
  · refine allBelow_of_forall fun id hid => ?_
    have hi1 := allBelow_true h1_10 id hid
    by_cases hlv : c1.live.getD id false = true
    · simp only [hlv, Bool.not_true, Bool.false_or] at hi1 ⊢
      have hid_pos : 0 < id := Nat.pos_of_ne_zero fun h0 => by
        subst h0; rw [hl0] at hlv; exact Bool.false_ne_true hlv
      have hne_seed := hNoOther id hid_pos hid
      unfold Compiled.nodeOk at hi1 ⊢
      cases hnd : c1.nodes.getD id default with
      | seed => exact absurd hnd hne_seed
      | _ => simp only [hnd] at hi1 ⊢; exact hi1
    · simp [Bool.eq_false_iff.mpr hlv]
  · exact h1_11
  · exact h1_12
  · exact h1_13
  · exact h1_14
  · exact h1_15
  · exact h1_16
  · exact h1_17
  · exact h1_18
  · exact h1_19
  · exact h1_20

/-! ## Case 2: `live[0] = true` (full 20-check transfer under `κ`-patching) -/

theorem checks_iv_patch_seed {r : Recorded} {c1 c2 : Compiled} {lo : ℕ}
    (hiv : r.iv.length = 32)
    (letZf : ∀ Zf, Zf = ((List.range 256).filter fun j => !(r.iv.getD (j / 8) 0).toNat.testBit (j % 8)).map (fun j => c1.ctx.prod (lo + j)) →
      c2.circuit = { c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Zf.contains e.1 } ∧
      c2.view = c1.view ∧
      c2.nodes = c1.nodes ∧ c2.map = c1.map ∧ c2.live = c1.live ∧ c2.limbs = c1.limbs ∧
      c2.digests = c1.digests ∧ c2.bitSelf = c1.bitSelf ∧ c2.bitCopy = c1.bitCopy ∧
      c2.publicSelf = c1.publicSelf ∧ c2.publicCopy = c1.publicCopy ∧ c2.freeReads = c1.freeReads ∧
      c2.statementLimb = c1.statementLimb ∧ c2.rootLimbs = c1.rootLimbs ∧ c2.zero = c1.zero ∧
      c2.elementNodes = c1.elementNodes ∧ c2.rates = c1.rates ∧ c2.claims = c1.claims ∧ c2.rootsAt = c1.rootsAt ∧
      c2.st.keccaks = c1.st.keccaks ∧ c2.st.packs = c1.st.packs ∧
      0 < c1.st.sponges.size ∧ c2.st.sponges.size = c1.st.sponges.size ∧
      (c1.st.sponges.getD 0 default).message = c1.seedMessage (List.replicate 32 0xff) ∧
      (c2.st.sponges.getD 0 default).message = c2.seedMessage r.iv ∧
      SpongeEqUpToMsg (c1.st.sponges.getD 0 default) (c2.st.sponges.getD 0 default) ∧
      (∀ i, 0 < i → i < c1.st.sponges.size → c2.st.sponges.getD i default = c1.st.sponges.getD i default) ∧
      RegionsKnown c1.st ∧ c1.circuit.regions = c1.st.regions ∧
      (let a0 := (c1.st.keccaks.getD ((c1.st.sponges.getD 0 default).perms.getD 0 0) default).a.getD 0 #[]
       (∀ i < 128, a0.getD i NONE < lo) ∧
       (∀ j < 256, a0.getD (128 + j) NONE = lo + j) ∧
       (∀ i, 640 ≤ i → i < 1600 → lo + 256 ≤ a0.getD i NONE) ∧
       (∀ j < 256, (c1.view.chains.getD (lo + j) #[]).size ≤ 3)) ∧
      (∀ k, 0 < k → k < c1.st.sponges.size →
        let sp := c1.st.sponges.getD k default
        ∀ i < 1600, (if i < 1088 then Ctx.padBitOf sp.message i else .zero) = .one →
          lo + 256 ≤ ((c1.st.keccaks.getD (sp.perms.getD 0 0) default).a.getD 0 #[]).getD i NONE) ∧
      (∀ id < c1.nodes.size, c1.live.getD id false = true → ∀ c0 c1' c2', c1.nodes.getD id default = .const c0 c1' c2' →
        ∀ m < 3, lo + 256 ≤ (c1.limbsOf id).getD m NONE) ∧
      (∀ id, 0 < id → id < c1.nodes.size → c1.nodes.getD id default ≠ .seed) ∧
      c1.digests.getD 0 none = some (c1.st.sponges.getD 0 default).digest)
    (h1 : (c1.checks { r with iv := List.replicate 32 0xff }).find? (fun t => !t.2) = none) :
    (c2.checks r).find? (fun t => !t.2) = none := by
  set Zf := ((List.range 256).filter fun j => !(r.iv.getD (j / 8) 0).toNat.testBit (j % 8)).map (fun j => c1.ctx.prod (lo + j))
  obtain ⟨hC2, hV2, hNodes, hMap, hLive, hLimbs, hDig, hBS, hBC, hPS, hPC, hFR, hSL, hRL, hZ, hEN, hRt, hCl, hRA,
    hKek, hPks, hSpPos, hSpSz, hSp0M1, hSp0M2, hSp0Eq, hSpGt, hRK, hC1Reg,
    ⟨ha0_lt, ha0_iv, ha0_ge, hCh3⟩, hNonSeedB0, hConstGe, hNoOtherSeed, hDig0⟩ := letZf Zf rfl
  have hAll1 : ∀ p ∈ c1.checks { r with iv := List.replicate 32 0xff }, p.2 = true := fun p hp => by
    have := (List.find?_eq_none.mp h1) p hp; simpa using this
  simp only [Compiled.checks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hAll1
  obtain ⟨hView1, hKek1, hSp1, hPk1, hBits1, hStat1, hRoots1, hFR1, hGraph1, hNodes1, hPorts1, hSrc1, hCalls1, hClaims1, hZConst1, hSlots1, hCV1, hCG1, hCC1, hSizes1⟩ := hAll1
  have hLogW : c1.circuit.logWidth = 4 := by simp only [Bool.and_eq_true, beq_iff_eq] at hSizes1; exact hSizes1.1.2
  have hLogN : c1.circuit.logWidth ≤ c1.circuit.logN := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hSizes1; exact hSizes1.2
  have hPC_sz : c1.publicCopy.size = 256 := by unfold Compiled.bitsOk at hBits1; simp only [Bool.and_eq_true, beq_iff_eq] at hBits1; exact hBits1.1.2
  have hNameLen : NAME.length = 16 := by decide +kernel
  have hcb_sz : ∀ (bs : List UInt8), (Builder.constantBits bs).size = 8 * bs.length := fun bs => by simp [Builder.constantBits]
  have hcb_get : ∀ (bs : List UInt8) (i : ℕ), i < 8 * bs.length →
      (Builder.constantBits bs).getD i .zero = if (bs.getD (i / 8) 0).toNat.testBit (i % 8) then .one else .zero := by
    intro bs i hi'
    unfold Builder.constantBits
    simp [Array.getD, hi']
  have hSeed1Sz : (c1.seedMessage (List.replicate 32 0xff)).size = 640 := by
    unfold Compiled.seedMessage; simp [hcb_sz, hNameLen, hPC_sz]
  have hSeed2Sz : (c2.seedMessage r.iv).size = 640 := by
    unfold Compiled.seedMessage; rw [hPC]; simp [hcb_sz, hNameLen, hiv, hPC_sz]
  -- Extract `spongeOk` on sponge 0 -> gives `constOk (lo + j) 1` for all `j < 256`!
  have hSp0_ok : c1.ctx.spongeOk c1.st.keccaks (c1.st.sponges.getD 0 default) = true := by
    rw [Array.all_eq_true_iff_forall_mem] at hSp1
    have hmem : c1.st.sponges.getD 0 default ∈ c1.st.sponges := by
      simp only [Array.getD, hSpPos, ↓reduceDIte]; exact Array.getElem_mem hSpPos
    exact hSp1 _ hmem
  have hIV_const1 : ∀ j < 256, c1.ctx.constOk (lo + j) 1 = true := by
    intro j hj
    have hsp := hSp0_ok
    unfold Ctx.spongeOk at hsp
    simp only [Bool.and_eq_true] at hsp
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hB0⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hsp
    have hbi := allBelow_true hB0 (128 + j) (by omega)
    rw [ha0_iv j hj] at hbi
    have hpad : Ctx.padBitOf (c1.st.sponges.getD 0 default).message (128 + j) = .one := by
      rw [hSp0M1]; unfold Ctx.padBitOf; rw [hSeed1Sz]
      simp only [show 128 + j < 640 by omega, ↓reduceIte]
      unfold Compiled.seedMessage
      rw [array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen]; omega),
          array_getD_append_ge _ _ _ _ (by simp [hcb_sz, hNameLen])]
      simp only [hcb_sz, hNameLen, show 128 + j - 8 * 16 = j by omega]
      rw [hcb_get (List.replicate 32 0xff) j (by simp; omega)]
      have hff : ((List.replicate 32 (0xff : UInt8)).getD (j / 8) 0).toNat.testBit (j % 8) = true := by
        have hlt32 : j / 8 < 32 := by omega
        have hrp : (List.replicate 32 (0xff : UInt8)).getD (j / 8) 0 = 0xff := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hlt32]
        rw [hrp]; have hm : j % 8 < 8 := Nat.mod_lt _ (by decide); interval_cases (j % 8) <;> decide
      simp only [hff, ↓reduceIte]
    simp only [show 128 + j < 1088 by omega, ↓reduceIte] at hbi
    rw [hpad] at hbi; exact hbi
  have hIV_prodNe : ∀ j < 256, c1.ctx.prod (lo + j) ≠ NONE := by
    intro j hj
    have h := hIV_const1 j hj
    unfold Ctx.constOk Ctx.gate at h; simp only [Bool.and_eq_true, bne_iff_ne] at h; exact h.1.1.1.1.1
  have hZspare : ∀ q ∈ Zf, c1.circuit.formulaAt q = .expr Ctx.sparePoly := by
    intro q hq
    simp only [Zf, List.mem_map, List.mem_filter, List.mem_range] at hq
    rcases hq with ⟨j, ⟨hj, _⟩, rfl⟩
    have h := hIV_const1 j hj
    unfold Ctx.constOk Ctx.gate at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.2
  have hNotMemZf_of_out : ∀ v, (v < lo ∨ lo + 256 ≤ v) → c1.ctx.prod v ∉ Zf := by
    intro v hv hm
    simp only [Zf, List.mem_map, List.mem_filter, List.mem_range] at hm
    rcases hm with ⟨j, ⟨hj, _⟩, heq⟩
    have veq := prod_inj_of_completeValues hCV1 (hIV_prodNe j hj) heq
    omega
  -- Shorthand for `c2.ctx`
  have hCtx2 : c2.ctx = ⟨{ c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Zf.contains e.1 }, c1.view,
      denseKappa { c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Zf.contains e.1 }⟩ := by
    unfold Compiled.ctx; rw [hC2, hV2]
  have hPackOfEq : c2.packOf = c1.packOf := by unfold Compiled.packOf; rw [hV2, hPks]
  have hPullEq : c2.pullArr = c1.pullArr := by unfold Compiled.pullArr; rw [hV2]; simp [hC2, Circuit.n]
  have hProdArrEq : c2.prodArr = c1.prodArr := by unfold Compiled.prodArr; rw [hV2]; simp [hC2, Circuit.n]
  have hGivenEq : c2.givenArr = c1.givenArr := by
    unfold Compiled.givenArr; rw [hV2, hPS, hBS, hFR, hCl]
    have : c2.limbsOf = c1.limbsOf := by funext id; unfold Compiled.limbsOf; rw [hLimbs]
    rw [this]
  -- Helper: `seedMessage` bit 0 is `.zero` or `.one` (never `.v`), so `sponges[0]` never matches a `.hash` or `claim` message!
  have hSp0_bit0 : ∀ v, (c1.st.sponges.getD 0 default).message.getD 0 .zero ≠ .v v := by
    rw [hSp0M1]; unfold Compiled.seedMessage
    rw [array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen]),
        array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen]),
        hcb_get NAME 0 (by rw [hNameLen]; decide)]
    intro v; split_ifs <;> exact Bit.noConfusion
  -- Transfer all 20 checks!
  suffices hAll2 : ∀ p ∈ c2.checks r, p.2 = true by
    rw [List.find?_eq_none]; intro p hp; simp [hAll2 p hp]
  unfold Compiled.checks
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. view
    rw [hCtx2]
    unfold Ctx.viewOk at hView1 ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hView1 ⊢
    have hkd2 : (denseKappa { c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Zf.contains e.1 }).size = c1.circuit.n :=
      denseKappa_size _
    refine ⟨⟨⟨⟨hkd2, hView1.1.1.1.2⟩, hView1.1.1.2⟩, ?_⟩, hView1.2⟩
    refine allBelow_of_forall fun v hv => ?_
    have hch1 := allBelow_true hView1.1.2 v hv
    unfold Ctx.chainOk at hch1 ⊢
    simp only [Bool.and_eq_true] at hch1 ⊢
    refine ⟨hch1.1, ?_⟩
    have hFwd : ∀ a, a < c1.circuit.n → c1.ctx.fwd a = true →
        (⟨{ c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Zf.contains e.1 }, c1.view,
          denseKappa { c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Zf.contains e.1 }⟩ : Ctx).fwd a = true := by
      intro a ha hf
      unfold Ctx.fwd at hf ⊢; simp only [Bool.and_eq_true, beq_iff_eq] at hf ⊢
      have hf2 : (⟨c1.circuit, c1.view, denseKappa c1.circuit⟩ : Ctx).kap a = 0 := hf.2
      refine ⟨hf.1, ?_⟩; rw [ctx_kap_patch ha, hf2]; split_ifs <;> rfl
    have hlt_link : ∀ i, i < (c1.view.chains.getD v #[]).size - 1 → (c1.view.chains.getD v #[]).getD i 0 < c1.circuit.n := by
      intro i hi; have hl := allBelow_true hch1.1 i hi
      unfold Ctx.link at hl; simp only [Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1.1.1
    dsimp only [Ctx.prod, Compiled.ctx] at hch1 ⊢
    by_cases hpn : (c1.view.producerF.getD v NONE == NONE) = true
    · simp only [hpn, ↓reduceIte] at hch1 ⊢
      exact allBelow_of_forall fun i hi => hFwd _ (hlt_link i hi) (allBelow_true hch1.2 i hi)
    · simp only [hpn, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hch1 ⊢
      refine ⟨hch1.2.1, allBelow_of_forall fun i hi => ?_⟩
      have hi1 := allBelow_true hch1.2.2 i hi
      simp only [Bool.or_eq_true] at hi1 ⊢
      rcases hi1 with hz | hf
      · exact Or.inl hz
      · exact Or.inr (hFwd _ (hlt_link i hi) hf)
  · -- 2. keccak
    rw [hCtx2, hKek, Array.all_eq_true_iff_forall_mem]
    rw [Array.all_eq_true_iff_forall_mem] at hKek1
    intro t ht
    have hk := hKek1 t ht
    unfold Ctx.keccakOk at hk ⊢
    simp only [Bool.and_eq_true] at hk ⊢
    refine ⟨⟨⟨⟨⟨hk.1.1.1.1.1, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hk.2⟩
    · refine allBelow_of_forall fun u hu => ?_
      have hu1 := allBelow_true hk.1.1.1.1.2 u hu
      simp only [Bool.and_eq_true] at hu1 ⊢
      exact ⟨hu1.1, ctx_gate_ne_spare_transfer hZspare (sumPolyL_ne_spare _) hu1.2⟩
    · refine allBelow_of_forall fun j hj => allBelow_of_forall fun u hu => ?_
      exact ctx_gate_zero_transfer (allBelow_true (allBelow_true hk.1.1.1.2 j hj) u hu)
    · refine allBelow_of_forall fun j hj => allBelow_of_forall fun y hy => allBelow_of_forall fun u hu => ?_
      have hu1 := allBelow_true (allBelow_true (allBelow_true hk.1.1.2 j hj) y hy) u hu
      exact ctx_gate_ne_spare_transfer hZspare (chiB_ne_spare (u / 64) (by omega)) hu1
    · refine allBelow_of_forall fun j hj => allBelow_of_forall fun y hy => allBelow_of_forall fun u hu => ?_
      have hu1 := allBelow_true (allBelow_true (allBelow_true hk.1.2 j hj) y hy) u hu
      by_cases hy0 : (y == 0) = true
      · simp only [hy0, ↓reduceIte] at hu1 ⊢
        exact ctx_gate_ne_spare_transfer hZspare (chiB_ne_spare (u / 64) (by omega)) hu1
      · simp only [hy0, Bool.false_eq_true, ↓reduceIte] at hu1 ⊢
        exact ctx_gate_ne_spare_transfer hZspare (chiB_addLinear_ne_spare (u / 64) (by omega)) hu1
  · -- 3. sponge
    rw [hCtx2, hKek]
    rw [Array.all_eq_true_iff_forall_mem] at hSp1 ⊢
    intro sp hsp_mem
    obtain ⟨k, hk_lt, rfl⟩ := Array.mem_iff_getElem.mp hsp_mem
    have hk_lt1 : k < c1.st.sponges.size := hSpSz ▸ hk_lt
    have hsp_eq : c2.st.sponges[k]'hk_lt = c2.st.sponges.getD k default := by simp [Array.getD, hk_lt]
    rw [hsp_eq]
    by_cases hk0 : k = 0
    · -- Sponge 0 (the seed sponge, 1 block!)
      subst hk0
      have hsp1 := hSp0_ok
      unfold Ctx.spongeOk at hsp1 ⊢
      simp only [Bool.and_eq_true] at hsp1 ⊢
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩, hs8⟩, hs9⟩, hs10⟩ := hsp1
      have hm1_sz : (c1.st.sponges.getD 0 default).message.size = 640 := hSp0M1 ▸ hSeed1Sz
      have hm2_sz : (c2.st.sponges.getD 0 default).message.size = 640 := hSp0M2 ▸ hSeed2Sz
      have hbl1 : (c1.st.sponges.getD 0 default).message.size / 1088 + 1 = 1 := by rw [hm1_sz]
      have hbl2 : (c2.st.sponges.getD 0 default).message.size / 1088 + 1 = 1 := by rw [hm2_sz]
      obtain ⟨hpEq, hdEq, hlEq, hoEq⟩ := hSp0Eq
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [← hpEq, hbl2]; rw [hbl1] at hs1; exact hs1
      · rw [← hpEq]; exact hs2
      · -- Block 0 input bits `0..1599`
        refine allBelow_of_forall fun i hi => ?_
        have hi1 := allBelow_true hs3 i hi
        rw [← hpEq]
        set v := ((c1.st.keccaks.getD ((c1.st.sponges.getD 0 default).perms.getD 0 0) default).a.getD 0 #[]).getD i NONE
        by_cases hi128 : i < 128
        · have hbitEq : Ctx.padBitOf (c2.st.sponges.getD 0 default).message i = Ctx.padBitOf (c1.st.sponges.getD 0 default).message i := by
            unfold Ctx.padBitOf; rw [hm1_sz, hm2_sz, hSp0M1, hSp0M2]
            simp only [show i < 640 by omega, ↓reduceIte, Compiled.seedMessage]
            rw [array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen, hiv]; omega),
                array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen]; omega),
                array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen]; omega),
                array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen]; omega)]
          simp only [show i < 1088 by omega, ↓reduceIte] at hi1 ⊢
          rw [hbitEq]
          cases hbt : Ctx.padBitOf (c1.st.sponges.getD 0 default).message i with
          | v u => rw [hbt] at hi1; exact hi1
          | zero => rw [hbt] at hi1; exact ctx_gate_zero_transfer hi1
          | one => rw [hbt] at hi1; exact ctx_gate_notMem_transfer (hNotMemZf_of_out v (Or.inl (ha0_lt i hi128))) hi1
        · by_cases hi384 : i < 384
          · set j := i - 128
            have hj : j < 256 := by omega
            have hi_eq : i = 128 + j := by omega
            have hv_eq : v = lo + j := by dsimp only [v]; rw [hi_eq]; exact ha0_iv j hj
            have hpad2 : Ctx.padBitOf (c2.st.sponges.getD 0 default).message i =
                if (r.iv.getD (j / 8) 0).toNat.testBit (j % 8) then .one else .zero := by
              unfold Ctx.padBitOf; rw [hm2_sz, hSp0M2]
              simp only [show i < 640 by omega, ↓reduceIte, Compiled.seedMessage]
              rw [array_getD_append_lt _ _ _ _ (by simp [hcb_sz, hNameLen, hiv]; omega),
                  array_getD_append_ge _ _ _ _ (by simp [hcb_sz, hNameLen]; omega)]
              simp only [hcb_sz, hNameLen, show i - 8 * 16 = j by omega]
              exact hcb_get r.iv j (by rw [hiv]; omega)
            simp only [show i < 1088 by omega, ↓reduceIte, hpad2]
            have hconst1 := hIV_const1 j hj
            have hq_lt : c1.view.producerF.getD (lo + j) NONE < c1.circuit.n := by
              unfold Ctx.constOk Ctx.gate at hconst1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hconst1; exact hconst1.1.1.1.1.2
            rw [hv_eq]
            by_cases htb : (r.iv.getD (j / 8) 0).toNat.testBit (j % 8) = true
            · simp only [htb, ↓reduceIte, Ctx.inOk, Ctx.constOk]
              have hnot : c1.view.producerF.getD (lo + j) NONE ∉ Zf := by
                intro hm
                simp only [Zf, List.mem_map, List.mem_filter, List.mem_range] at hm
                rcases hm with ⟨j', ⟨hj', htb'⟩, heq⟩
                have hjj' := prod_inj_of_completeValues hCV1 (hIV_prodNe j' hj') heq
                have hjeq : j' = j := by omega
                rw [hjeq, htb] at htb'; exact Bool.false_ne_true htb'
              unfold Ctx.constOk Ctx.gate at hconst1
              simp only [Bool.and_eq_true, beq_iff_eq] at hconst1
              unfold Ctx.gate; simp only [Bool.and_eq_true, beq_iff_eq]
              refine ⟨⟨⟨⟨⟨hconst1.1.1.1.1.1, hconst1.1.1.1.1.2⟩, hconst1.1.1.1.2⟩, ?_⟩, hconst1.1.2⟩, hconst1.2⟩
              dsimp only [Ctx.prod]
              rw [ctx_kap_patch hq_lt, Bool.eq_false_iff.mpr (fun hm => hnot (List.contains_iff_mem.mp hm))]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hconst1.1.1.2
            · simp only [htb, Bool.false_eq_true, ↓reduceIte, Ctx.inOk, Ctx.constOk]
              have hmem : c1.view.producerF.getD (lo + j) NONE ∈ Zf := by
                simp only [Zf, List.mem_map, List.mem_filter, List.mem_range]
                exact ⟨j, ⟨hj, by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr htb⟩, rfl⟩
              unfold Ctx.constOk Ctx.gate at hconst1
              simp only [Bool.and_eq_true, beq_iff_eq] at hconst1
              unfold Ctx.gate; simp only [Bool.and_eq_true, beq_iff_eq]
              refine ⟨⟨⟨⟨⟨hconst1.1.1.1.1.1, hconst1.1.1.1.1.2⟩, hconst1.1.1.1.2⟩, ?_⟩, hconst1.1.2⟩, hconst1.2⟩
              dsimp only [Ctx.prod]
              rw [ctx_kap_patch hq_lt, List.contains_iff_mem.mpr hmem]; rfl
          · by_cases hi640 : i < 640
            · have hbitEq : Ctx.padBitOf (c2.st.sponges.getD 0 default).message i = .v (c1.publicCopy.getD (i - 384) 0) ∧
                  Ctx.padBitOf (c1.st.sponges.getD 0 default).message i = .v (c1.publicCopy.getD (i - 384) 0) := by
                constructor <;> (
                  unfold Ctx.padBitOf; first | rw [hm2_sz, hSp0M2] | rw [hm1_sz, hSp0M1]
                  simp only [hi640, ↓reduceIte, Compiled.seedMessage]
                  try rw [hPC]
                  rw [array_getD_append_ge _ _ _ _ (by simp [hcb_sz, hNameLen, hiv]; omega)]
                  simp [hcb_sz, hNameLen, hiv, Array.getD, show i - 384 < c1.publicCopy.size by omega])
              simp only [show i < 1088 by omega, ↓reduceIte, hbitEq.1, hbitEq.2] at hi1 ⊢; exact hi1
            · have hbitEq : (if i < 1088 then Ctx.padBitOf (c2.st.sponges.getD 0 default).message i else .zero) =
                  (if i < 1088 then Ctx.padBitOf (c1.st.sponges.getD 0 default).message i else .zero) := by
                by_cases h1088 : i < 1088
                · simp only [h1088, ↓reduceIte]
                  unfold Ctx.padBitOf; rw [hm1_sz, hm2_sz]; simp [hi640]
                · simp only [h1088, ↓reduceIte]
              rw [hbitEq]
              cases hbt : (if i < 1088 then Ctx.padBitOf (c1.st.sponges.getD 0 default).message i else .zero) with
              | v u => rw [hbt] at hi1; exact hi1
              | zero => rw [hbt] at hi1; exact ctx_gate_zero_transfer hi1
              | one => rw [hbt] at hi1; exact ctx_gate_notMem_transfer (hNotMemZf_of_out v (Or.inr (ha0_ge i (by omega) hi))) hi1
      · -- Block `b > 0`: vacuous since `blocks = 1`!
        rw [hbl2]; refine allBelow_of_forall fun b hb => ?_
        have : b = 0 := by omega
        subst this; simp
      · rw [← hdEq]; exact hs5
      · rw [← hdEq, ← hpEq, hbl2]; rw [hbl1] at hs6; exact hs6
      · rw [← hpEq, hbl2]; rw [hbl1] at hs7; exact hs7
      · rw [← hlEq, ← hpEq, hbl2]; rw [hbl1] at hs8; exact hs8
      · rw [← hoEq, ← hlEq]; exact hs9
      · rw [← hoEq, ← hlEq, ← hpEq, hbl2]; rw [hbl1] at hs10; exact hs10
    · -- Sponge `k > 0`: `c2.st.sponges[k] = c1.st.sponges[k]`!
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      rw [hSpGt k hkpos hk_lt1]
      set spk := c1.st.sponges.getD k default
      have hsp1 : c1.ctx.spongeOk c1.st.keccaks spk = true := by
        have hmem : spk ∈ c1.st.sponges := by
          dsimp only [spk]; simp only [Array.getD, hk_lt1, ↓reduceDIte]; exact Array.getElem_mem hk_lt1
        exact hSp1 _ hmem
      unfold Ctx.spongeOk at hsp1 ⊢
      simp only [Bool.and_eq_true] at hsp1 ⊢
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩, hs8⟩, hs9⟩, hs10⟩ := hsp1
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hs2⟩, ?_⟩, ?_⟩, hs5⟩, hs6⟩, hs7⟩, hs8⟩, hs9⟩, hs10⟩
      · -- Block 0 of sponge `k > 0`: `.one` bits have value `≥ lo + 256` by `hNonSeedB0`!
        refine allBelow_of_forall fun i hi => ?_
        have hi1 := allBelow_true hs3 i hi
        cases hbt : (if i < 1088 then Ctx.padBitOf spk.message i else .zero) with
        | v u => rw [hbt] at hi1; exact hi1
        | zero => rw [hbt] at hi1; exact ctx_gate_zero_transfer hi1
        | one =>
          rw [hbt] at hi1
          have hge := hNonSeedB0 k hkpos hk_lt1 i hi hbt
          exact ctx_gate_notMem_transfer (hNotMemZf_of_out _ (Or.inr hge)) hi1
      · -- Block `b > 0` of sponge `k > 0`: `.one` uses pigeonhole (`xorOk_second_ne_seed_iv`)!
        refine allBelow_of_forall fun b hb => ?_
        have hb1 := allBelow_true hs4 b hb
        by_cases hb0 : (b == 0) = true
        · simp [hb0]
        · simp only [hb0, Bool.false_or] at hb1 ⊢
          refine allBelow_of_forall fun i hi => ?_
          have hi1 := allBelow_true hb1 i hi
          split_ifs at hi1 ⊢ with h1088
          · exact hi1
          · cases hbt : Ctx.padBitOf spk.message (b * 1088 + i) with
            | zero => rw [hbt] at hi1; exact hi1
            | v u => rw [hbt] at hi1; exact ctx_gate_zero_transfer hi1
            | one =>
              rw [hbt] at hi1; simp only [Bool.and_eq_true] at hi1 ⊢
              refine ⟨ctx_gate_zero_transfer hi1.1, ?_⟩
              set x := ((c1.st.keccaks.getD (spk.perms.getD b 0) default).a.getD 0 #[]).getD i NONE
              set o := c1.ctx.cellAt (c1.ctx.rowStart (c1.ctx.prod x) + c1.ctx.role x + 1)
              have hnot : c1.view.producerF.getD o NONE ∉ Zf := by
                intro hm
                simp only [Zf, List.mem_map, List.mem_filter, List.mem_range] at hm
                rcases hm with ⟨j, ⟨hj, _⟩, heq⟩
                have hoeq : o = lo + j := (prod_inj_of_completeValues hCV1 (hIV_prodNe j hj) heq).symm
                have hKe0 : c1.ctx.keccakOk (c1.st.keccaks.getD ((c1.st.sponges.getD 0 default).perms.getD 0 0) default) = true := by
                  rw [Array.all_eq_true_iff_forall_mem] at hKek1
                  have hp_lt : (c1.st.sponges.getD 0 default).perms.getD 0 0 < c1.st.keccaks.size := by
                    have hsp0 := hSp0_ok; unfold Ctx.spongeOk at hsp0
                    simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, beq_iff_eq, decide_eq_true_eq] at hsp0
                    have hpsz : 0 < (c1.st.sponges.getD 0 default).perms.size := by rw [hsp0.1.1.1.1.1.1.1.1.1]; omega
                    have hm' : (c1.st.sponges.getD 0 default).perms.getD 0 0 ∈ (c1.st.sponges.getD 0 default).perms := by
                      simp only [Array.getD, hpsz, ↓reduceDIte]; exact Array.getElem_mem hpsz
                    exact hsp0.1.1.1.1.1.1.1.1.2 _ hm'
                  have hmem : c1.st.keccaks.getD ((c1.st.sponges.getD 0 default).perms.getD 0 0) default ∈ c1.st.keccaks := by
                    simp only [Array.getD, hp_lt, ↓reduceDIte]; exact Array.getElem_mem hp_lt
                  exact hKek1 _ hmem
                exact xorOk_second_ne_seed_iv hj hRK hC1Reg hLogW hLogN hView1 hSlots1 hKe0 (ha0_iv j hj) (hIV_prodNe j hj) (hCh3 j hj) (hoeq ▸ hi1.1)
              exact ctx_gate_notMem_transfer hnot hi1.2
  · -- 4. pack
    rw [hCtx2, hPks, Array.all_eq_true_iff_forall_mem]
    rw [Array.all_eq_true_iff_forall_mem] at hPk1
    intro pk hpk
    have hp := hPk1 pk hpk
    unfold Ctx.packOk at hp ⊢
    simp only [Bool.and_eq_true] at hp ⊢
    refine ⟨⟨⟨⟨hp.1.1.1.1, hp.1.1.1.2⟩, hp.1.1.2⟩, ?_⟩, hp.2⟩
    refine allBelow_of_forall fun t' ht' => ?_
    have hw1 := allBelow_true hp.1.2 t' ht'
    unfold Ctx.windowOk at hw1 ⊢
    dsimp only at hw1 ⊢
    simp only [Bool.and_eq_true] at hw1 ⊢
    refine ⟨⟨hw1.1.1, allBelow_of_forall fun i hi => ?_⟩, ?_⟩
    · have hi1 := allBelow_true hw1.1.2 i hi
      cases hlk : pk.bits.lookup (15 * (Ctx.packTopE pk / 15 - t') + i) with
      | some u => rw [hlk] at hi1; exact hi1
      | none => rw [hlk] at hi1; exact ctx_gate_zero_transfer hi1
    · by_cases ht0 : (t' == 0) = true ∧ (Ctx.packKOf (Ctx.packTopE pk) (Ctx.packTopE pk / 15 - t') == 4) = true
      · simp only [ht0, and_self, ↓reduceIte, Bool.and_eq_true] at hw1 ⊢
        exact ⟨hw1.2.1, ctx_gate_zero_transfer hw1.2.2⟩
      · simp only [ht0, ↓reduceIte] at hw1 ⊢
        cases hwa : (pk.windows.getD t' default).2.1 with
        | none => rw [hwa] at hw1; exact hw1.2
        | some a =>
          rw [hwa] at hw1; simp only [Bool.and_eq_true] at hw1 ⊢
          refine ⟨⟨?_, hw1.2.1.2⟩, ctx_gate_zero_transfer hw1.2.2⟩
          have h1a := hw1.2.1.1
          by_cases ht0' : (t' == 0) = true
          · simp only [ht0', ↓reduceIte] at h1a ⊢; exact ctx_gate_zero_transfer h1a
          · simp only [ht0', Bool.false_eq_true, ↓reduceIte] at h1a ⊢; exact h1a
  · -- 5. bits
    rw [hCtx2]; unfold Compiled.bitsOk at hBits1 ⊢
    rw [hBS, hBC, hPS, hPC]
    simp only [Bool.and_eq_true] at hBits1 ⊢
    refine ⟨⟨⟨⟨allBelow_of_forall fun k hk => ?_, hBits1.1.1.1.2⟩, hBits1.1.1.2⟩, hBits1.1.2⟩, allBelow_of_forall fun k hk => ?_⟩
    · have hk1 := allBelow_true hBits1.1.1.1.1 k hk
      cases h1' : c1.bitSelf.getD k none with
      | none => rw [h1'] at hk1; exact hk1
      | some v =>
        rw [h1'] at hk1; simp only [Bool.and_eq_true] at hk1 ⊢
        refine ⟨ctx_gate_zero_transfer hk1.1, ?_⟩
        cases h2' : c1.bitCopy.getD k none with
        | none => rfl
        | some cp =>
          rw [h2'] at hk1; unfold Ctx.copyOk at hk1 ⊢; simp only [Bool.and_eq_true] at hk1 ⊢
          exact ⟨hk1.2.1, ctx_gate_zero_transfer hk1.2.2⟩
    · have hk1 := allBelow_true hBits1.2 k hk
      simp only [Bool.and_eq_true] at hk1 ⊢
      refine ⟨ctx_gate_zero_transfer hk1.1, ?_⟩
      unfold Ctx.copyOk at hk1 ⊢; simp only [Bool.and_eq_true] at hk1 ⊢
      exact ⟨hk1.2.1, ctx_gate_zero_transfer hk1.2.2⟩
  · -- 6. statement
    unfold Compiled.statementOk Compiled.packIs at hStat1 ⊢; rw [hSL, hPS, hPackOfEq, hPks]; exact hStat1
  · -- 7. roots
    unfold Compiled.rootsOk Compiled.packIs Compiled.streamBit at hRoots1 ⊢; rw [hRA, hRL, hBS, hPackOfEq, hPks]; exact hRoots1
  · -- 8. free reads
    unfold Compiled.freeReadsOk at hFR1 ⊢; rw [hFR, hBS]; exact hFR1
  · -- 9. graph
    unfold Compiled.graphOk Compiled.zeroNodes at hGraph1 ⊢
    rw [hNodes, hLive, hZ, hMap, hEN]
    simp only [Bool.and_eq_true, beq_iff_eq] at hGraph1 ⊢
    exact ⟨hGraph1.1, hiv⟩
  · -- 10. nodes
    rw [hCtx2, hNodes, hLive, hPackOfEq]
    refine allBelow_of_forall fun id hid => ?_
    have hi1 := allBelow_true hNodes1 id hid
    by_cases hlv : c1.live.getD id false = true
    · simp only [hlv, Bool.not_true, Bool.false_or] at hi1 ⊢
      have hArith : ∀ op out lx ly, Compiled.arithOk c1.ctx op out lx ly = true →
          Compiled.arithOk ⟨{ c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Zf.contains e.1 }, c1.view,
            denseKappa { c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Zf.contains e.1 }⟩ op out lx ly = true :=
        fun _ _ _ _ ha => arithOk_transfer ha
      unfold Compiled.nodeOk at hi1 ⊢
      have hL2 : c2.limbsOf = c1.limbsOf := by funext x; unfold Compiled.limbsOf; rw [hLimbs]
      have hSB2 : c2.streamBit = c1.streamBit := by funext x; unfold Compiled.streamBit; rw [hBS]
      have hPI2 : ∀ u bs, c2.packIs c1.packOf u bs = c1.packIs c1.packOf u bs := fun u bs => by unfold Compiled.packIs; rw [hPks]
      rw [hNodes, hL2, hSB2]
      cases hnd : c1.nodes.getD id default with
      | const c0 c1' c2' =>
        rw [hnd] at hi1; simp only [Bool.and_eq_true] at hi1 ⊢
        refine ⟨⟨⟨hi1.1.1.1, ?_⟩, ?_⟩, ?_⟩
        · exact ctx_gate_notMem_transfer (hNotMemZf_of_out _ (Or.inr (hConstGe id hid hlv c0 c1' c2' hnd 0 (by decide)))) hi1.1.1.2
        · exact ctx_gate_notMem_transfer (hNotMemZf_of_out _ (Or.inr (hConstGe id hid hlv c0 c1' c2' hnd 1 (by decide)))) hi1.1.2
        · exact ctx_gate_notMem_transfer (hNotMemZf_of_out _ (Or.inr (hConstGe id hid hlv c0 c1' c2' hnd 2 (by decide)))) hi1.2
      | statement k =>
        rw [hnd] at hi1; rw [hSL]; simp only [Bool.and_eq_true] at hi1 ⊢
        exact ⟨⟨⟨hi1.1.1.1, hi1.1.1.2⟩, ctx_gate_zero_transfer hi1.1.2⟩, ctx_gate_zero_transfer hi1.2⟩
      | input off len =>
        rw [hnd] at hi1; rw [hFR, hBS]; simp only [Bool.and_eq_true] at hi1 ⊢
        refine ⟨hi1.1, ?_⟩
        by_cases hfr : (c1.freeReads.any fun e => e.1 == off && e.2 == c1.limbsOf id) = true
        · simp only [hfr, ↓reduceIte] at hi1 ⊢; exact hi1.2
        · simp only [hfr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi1 ⊢
          refine ⟨hi1.2.1, ?_⟩
          by_cases h24 : (len == 24) = true
          · simp only [h24, ↓reduceIte] at hi1 ⊢; simpa [hPI2] using hi1.2.2
          · simp only [h24, Bool.false_eq_true, ↓reduceIte] at hi1 ⊢
            by_cases h16 : (len == 16) = true
            · simp only [h16, ↓reduceIte, Bool.and_eq_true] at hi1 ⊢
              exact ⟨by simpa [hPI2] using hi1.2.2.1, ctx_gate_zero_transfer hi1.2.2.2⟩
            · simp only [h16, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi1 ⊢
              exact ⟨⟨by simpa [hPI2] using hi1.2.2.1.1, ctx_gate_zero_transfer hi1.2.2.1.2⟩, ctx_gate_zero_transfer hi1.2.2.2⟩
      | low h => rw [hnd] at hi1; rw [hDig]; simpa [hPI2] using hi1
      | narrow h => rw [hnd] at hi1; rw [hDig]; simpa [hPI2] using hi1
      | wide h k =>
        rw [hnd] at hi1; rw [hRt]; dsimp only at hi1 ⊢
        cases hr : c1.rates.getD h none with
        | none => rw [hr] at hi1; exact hi1
        | some rt => rw [hr] at hi1; simpa [hPI2] using hi1
      | bits v shift width =>
        rw [hnd] at hi1; rw [hBS]; dsimp only at hi1 ⊢
        cases hv : c1.nodes.getD v default with
        | input off len =>
          rw [hv] at hi1; simp only [Bool.and_eq_true] at hi1 ⊢
          refine ⟨⟨⟨⟨⟨hi1.1.1.1.1.1, hi1.1.1.1.1.2⟩, ctx_gate_zero_transfer hi1.1.1.1.2⟩, ctx_gate_zero_transfer hi1.1.1.2⟩, hi1.1.2⟩, ?_⟩
          cases hf : Compiled.bitField c1.streamBit off len shift width with
          | nil => rw [hf] at hi1; exact ctx_gate_zero_transfer hi1.2
          | cons a tl =>
            cases a with | mk e x =>
            cases tl with
            | nil => cases e <;> (rw [hf] at hi1; simpa [hPI2] using hi1.2)
            | cons _ _ => rw [hf] at hi1; simpa [hPI2] using hi1.2
        | _ => rw [hv] at hi1; exact hi1
      | add x y => rw [hnd] at hi1; exact hArith .add _ _ _ hi1
      | mul x y => rw [hnd] at hi1; exact hArith _ _ _ _ hi1
      | seed =>
        rw [hnd] at hi1; rw [hDig, hLimbs, hRt]
        have hid0 : id = 0 := by
          by_contra hne0; exact hNoOtherSeed id (Nat.pos_of_ne_zero hne0) hid hnd
        subst hid0
        cases hd : c1.digests.getD 0 none with
        | none => rw [hd] at hi1; exact hi1
        | some d =>
          rw [hd] at hi1; simp only [Bool.and_eq_true] at hi1 ⊢
          refine ⟨⟨⟨hi1.1.1.1, hi1.1.1.2⟩, ?_⟩, hi1.2⟩
          rw [hDig0] at hd; cases hd
          unfold Compiled.spongeIs
          rw [Array.any_eq_true]
          refine ⟨0, hSpSz ▸ hSpPos, ?_⟩
          have h0 : c2.st.sponges[0]'(hSpSz ▸ hSpPos) = c2.st.sponges.getD 0 default := by simp [Array.getD, hSpSz ▸ hSpPos]
          rw [h0]
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨hSp0Eq.2.1.symm, hSp0M2⟩
      | hash s f t =>
        rw [hnd] at hi1; rw [hDig, hLimbs, hBS, hRt]
        cases hd : c1.digests.getD id none with
        | none => rw [hd] at hi1; exact hi1
        | some d =>
          rw [hd] at hi1; simp only [Bool.and_eq_true] at hi1 ⊢
          refine ⟨hi1.1, ?_⟩
          have hsr := hi1.2
          have hhm : c2.hashMessage s f t = c1.hashMessage s f t := by
            unfold Compiled.hashMessage; rw [hDig, hBC, hSB2]
          rw [hhm]
          unfold Compiled.spongeRateIs at hsr ⊢
          rw [Array.any_eq_true] at hsr ⊢
          obtain ⟨idx, hidx, hmt⟩ := hsr
          simp only [Bool.and_eq_true, beq_iff_eq] at hmt
          have hidx_pos : 0 < idx := Nat.pos_of_ne_zero fun hze => by
            subst hze
            have hm0 : (c1.st.sponges.getD 0 default).message = c1.hashMessage s f t := by
              have h0 : c1.st.sponges.getD 0 default = c1.st.sponges[0]'hidx := by simp [Array.getD, hidx]
              rw [h0]; exact hmt.1.2
            by_cases hne0 : (c1.hashMessage s f t).size = 0
            · have : (c1.st.sponges.getD 0 default).message.size = 0 := by rw [hm0, hne0]
              rw [hSp0M1, hSeed1Sz] at this; omega
            · have hbit0 : ∃ v, (c1.hashMessage s f t).getD 0 .zero = .v v := by
                unfold Compiled.hashMessage at hne0 ⊢
                set ds := (c1.digests.getD s none).getD #[]
                by_cases hds : 0 < ds.size
                · rw [array_getD_append_lt _ _ _ _ (by simp; exact hds)]
                  exact ⟨ds.getD 0 0, by simp [Array.getD, hds]⟩
                · have hds0 : ds.size = 0 := by omega
                  rw [array_getD_append_ge _ _ _ _ (by simp [hds0])]
                  have hpos2 : 0 < 8 * (t - f) := by simp [hds0] at hne0; omega
                  refine ⟨(c1.bitCopy.getD (8 * f + 0) none).getD (c1.streamBit (8 * f + 0)), ?_⟩
                  simp only [Array.size_map, hds0, Nat.sub_zero, Array.getD]
                  simp [hpos2]
              obtain ⟨v, hv⟩ := hbit0
              exact hSp0_bit0 v (by rw [hm0, hv])
          refine ⟨idx, hSpSz ▸ hidx, ?_⟩
          have hget : c2.st.sponges[idx]'(hSpSz ▸ hidx) = c1.st.sponges[idx]'hidx := by
            have := hSpGt idx hidx_pos hidx
            simpa [Array.getD, hidx, hSpSz ▸ hidx] using this
          rw [hget]; simpa [Bool.and_eq_true, beq_iff_eq] using hmt
      | ringWeight _ _ => rw [hnd] at hi1; exact hi1
    · simp [Bool.eq_false_iff.mpr hlv]
  · -- 11. ports
    rw [hCtx2]; unfold Compiled.portsOk at hPorts1 ⊢
    have hZeq : c2.claimZeros = c1.claimZeros := by unfold Compiled.claimZeros Compiled.claimSums; rw [hCl]
    have hZNeq : c2.zeroNodes = c1.zeroNodes := by unfold Compiled.zeroNodes; rw [hZ, hNodes]
    have hZIeq : ∀ J, c2.zeroIndex J = c1.zeroIndex J := fun J => by unfold Compiled.zeroIndex; rw [hC2]
    have hPVeq : ∀ J, c2.portValues ⟨{ c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Zf.contains e.1 }, c1.view,
        denseKappa { c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Zf.contains e.1 }⟩ J = c1.portValues c1.ctx J := by
      intro J; unfold Compiled.portValues; rw [hC2]; dsimp only
      cases (c1.circuit.ports.getD J default).source with
      | statement => exact hSL
      | root i => rw [hRL]
      | element e => unfold Compiled.limbsOf; rw [hLimbs, hEN]
      | claimHash j => rw [hCl]
      | zero => rw [hZIeq, hZeq, hZNeq]; unfold Compiled.claimSums Compiled.limbsOf; rw [hCl, hLimbs]
      | pad => rfl
    rw [hC2, hZeq, hZNeq]
    simp only [Bool.and_eq_true] at hPorts1 ⊢
    refine ⟨hPorts1.1, allBelow_of_forall fun J hJ => ?_⟩
    have hJ1 := allBelow_true hPorts1.2 J hJ
    rw [hPVeq J]
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hJ1 ⊢
    refine ⟨hJ1.1, ?_⟩
    rcases hJ1.2 with hnp | hpad
    · exact Or.inl hnp
    · exact Or.inr (allBelow_of_forall fun l hl => ctx_gate_zero_transfer (allBelow_true hpad l hl))
  · -- 12. sources
    unfold Compiled.sourcesOk at hSrc1 ⊢
    have hZeq : c2.claimZeros = c1.claimZeros := by unfold Compiled.claimZeros Compiled.claimSums; rw [hCl]
    have hZNeq : c2.zeroNodes = c1.zeroNodes := by unfold Compiled.zeroNodes; rw [hZ, hNodes]
    have hZIeq : ∀ J, c2.zeroIndex J = c1.zeroIndex J := fun J => by unfold Compiled.zeroIndex; rw [hC2]
    rw [hC2, hEN, hCl, hZeq, hZNeq]; simpa [hZIeq] using hSrc1
  · -- 13. calls
    unfold Compiled.callsOk Compiled.wordOk Circuit.portOf at hCalls1 ⊢
    rw [hC2, hRA, hLive, hMap, hNodes, hEN]; exact hCalls1
  · -- 14. claims
    rw [hCtx2, hPackOfEq]; unfold Compiled.claimsOk at hClaims1 ⊢
    rw [hC2, hCl]
    simp only [Bool.and_eq_true] at hClaims1 ⊢
    refine ⟨hClaims1.1, allBelow_of_forall fun j hj => ?_⟩
    have hj1 := allBelow_true hClaims1.2 j hj
    simp only [Bool.and_eq_true] at hj1 ⊢
    refine ⟨hj1.1, ?_⟩
    have hck := hj1.2
    unfold Compiled.claimOk at hck ⊢
    have hCS2 : ∀ ws, c2.claimSpec ws = c1.claimSpec ws := by
      intro ws; unfold Compiled.claimSpec
      have hAux : ∀ k f l, c2.claimSpecAux k f l = c1.claimSpecAux k f l := by
        intro k f l; induction l generalizing k f with
        | nil => rfl
        | cons w ws ih =>
          unfold Compiled.claimSpecAux
          have hw' : c2.wordSpec k w f = c1.wordSpec k w f := by
            unfold Compiled.wordSpec Compiled.hashedRead; rw [hNodes, hBS]
          dsimp only; rw [hw', ih]
      rw [hAux]
    have hPI2 : ∀ u bs, c2.packIs c1.packOf u bs = c1.packIs c1.packOf u bs := fun u bs => by unfold Compiled.packIs; rw [hPks]
    have hArith2 : ∀ op out lx ly, Compiled.arithOk c1.ctx op out lx ly = true →
        Compiled.arithOk ⟨{ c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Zf.contains e.1 }, c1.view,
          denseKappa { c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Zf.contains e.1 }⟩ op out lx ly = true :=
      fun _ _ _ _ ha => arithOk_transfer ha
    have hSameBit2 : ∀ a b, c1.ctx.sameBit a b = true →
        (⟨{ c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Zf.contains e.1 }, c1.view,
          denseKappa { c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Zf.contains e.1 }⟩ : Ctx).sameBit a b = true := by
      intro a b hsb
      unfold Ctx.sameBit at hsb ⊢
      simp only [Bool.or_eq_true] at hsb ⊢
      rcases hsb with (h1 | h2) | h3
      · exact Or.inl (Or.inl h1)
      · unfold Ctx.copyOk at h2 ⊢; simp only [Bool.and_eq_true] at h2 ⊢
        exact Or.inl (Or.inr ⟨h2.1, ctx_gate_zero_transfer h2.2⟩)
      · unfold Ctx.copyFwdOk at h3 ⊢
        exact Or.inr (ctx_gate_zero_transfer h3)
    have hClaimLen : ∀ ws, 3 ≤ ws.length → Compiled.claimWordsOk ws = true → 656 ≤ (c1.claimSpec ws).1.length := by
      intro ws hlen hok
      cases ws with
      | nil => simp at hlen
      | cons w0 tl =>
        simp only [Compiled.claimWordsOk, Bool.and_eq_true, List.all_eq_true] at hok
        have hbe32 : ∀ x, (RecGraph.beBytes32 x).length = 32 := fun x => by
          unfold RecGraph.beBytes32; simp
        have hel32 : ∀ e, (UniStatement.elementWord e).length = 32 := fun e => by
          unfold UniStatement.elementWord UniStatement.be64; simp
        have hW0 : (c1.wordSpec 0 w0 0).1.length = 256 := by
          cases w0 with
          | stream _ => simp [Compiled.wordSpec]
          | const x => simp [Compiled.wordSpec, Compiled.constMBits, hbe32 x]
          | node _ => simp at hok
        have hRest : ∀ k f (l : List Word), (∀ w ∈ l, (match w with | .node _ => true | .const _ => true | _ => false) = true) →
            (c1.claimSpecAux (k + 1) f l).1.length = 192 * l.length := by
          intro k f l; induction l generalizing k f with
          | nil => intro _; simp [Compiled.claimSpecAux]
          | cons w l ihl =>
            intro hl; unfold Compiled.claimSpecAux
            have hw192 : (c1.wordSpec (k + 1) w f).1.length = 192 := by
              have hw := hl w List.mem_cons_self
              cases w with
              | stream _ => simp at hw
              | const x => simp [Compiled.wordSpec, Compiled.constMBits, hbe32 x]
              | node id =>
                unfold Compiled.wordSpec; dsimp only
                cases c1.nodes.getD id default with
                | const c0 c1' c2' => simp [Compiled.constMBits, hel32]
                | input off len =>
                  by_cases hhr : c1.hashedRead off len = true
                  · simp [hhr]
                  · simp [hhr]
                | _ => simp
            rw [List.length_append, hw192, ihl (k + 1) _ (fun u hu => hl u (List.mem_cons_of_mem _ hu))]
            simp; omega
        unfold Compiled.claimSpec Compiled.claimSpecAux
        rw [List.length_append, List.length_append, hW0, hRest 0 _ tl hok.2]
        have h16 : (Compiled.constMBits [1, ((w0 :: tl).length - 3).toUInt8]).length = 16 := by simp [Compiled.constMBits]
        rw [h16]; simp at hlen; omega
    rw [hCl, hMap, hLive]; dsimp only at hck ⊢; rw [hCS2]
    simp only [Bool.and_eq_true] at hck ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk1, hk2⟩, hk3⟩, hk4⟩, hk5⟩, hk6⟩, hk7⟩, hk8⟩, hk9⟩, hk10⟩, hk11⟩, hk12⟩ := hck
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk1, hk2⟩, hk3⟩, hk4⟩, hk5⟩, ?_⟩, hk7⟩, ?_⟩, hk9⟩, ?_⟩, hk11⟩, ?_⟩
    · refine allBelow_of_forall fun p hp => ?_
      have hp1 := allBelow_true hk6 p hp
      unfold Compiled.mbitOk at hp1 ⊢
      have hSB2 : c2.streamBit = c1.streamBit := by funext x; unfold Compiled.streamBit; rw [hBS]
      rw [hBS, hSB2]
      cases hm : (c1.claimSpec _).1.getD p (.const false) with
      | const _ => rw [hm] at hp1; exact hp1
      | stream i =>
        rw [hm] at hp1
        cases hb : (c1.claims.getD j default).message.getD p .zero with
        | v x => rw [hb] at hp1; simp only [Bool.and_eq_true] at hp1 ⊢; exact ⟨hp1.1, hSameBit2 _ _ hp1.2⟩
        | _ => rw [hb] at hp1; exact hp1
      | free f k =>
        rw [hm] at hp1
        cases hb : (c1.claims.getD j default).message.getD p .zero with
        | v x => rw [hb] at hp1; exact hSameBit2 _ _ hp1
        | _ => rw [hb] at hp1; exact hp1
    · refine allBelow_of_forall fun f hf => ?_
      have hf1 := allBelow_true hk8 f hf
      unfold Compiled.freeOk at hf1 ⊢
      have hL2 : c2.limbsOf = c1.limbsOf := by funext x; unfold Compiled.limbsOf; rw [hLimbs]
      rw [hLive, hNodes, hL2]
      simp only [Bool.and_eq_true] at hf1 ⊢
      obtain ⟨⟨⟨⟨⟨⟨⟨hf1a, hf1b⟩, hf1c⟩, hf1d⟩, hf1e⟩, hf1f⟩, hf1g⟩, hf1h⟩ := hf1
      refine ⟨⟨⟨⟨⟨⟨⟨hf1a, hf1b⟩, hf1c⟩, hf1d⟩, allBelow_of_forall fun k hk => ctx_gate_zero_transfer (allBelow_true hf1e k hk)⟩, hf1f⟩,
        allBelow_of_forall fun li hli => by simpa [hPI2] using allBelow_true hf1g li hli⟩, hArith2 _ _ _ _ hf1h⟩
    · unfold Compiled.spongeIs at hk10 ⊢
      rw [Array.any_eq_true] at hk10 ⊢
      obtain ⟨idx, hidx, hmt⟩ := hk10
      simp only [Bool.and_eq_true, beq_iff_eq] at hmt
      have hidx_pos : 0 < idx := by
        by_contra h0
        have hze : idx = 0 := by omega
        subst hze
        have hm0 : (c1.st.sponges.getD 0 default).message = (c1.claims.getD j default).message := by
          simpa [Array.getD, hidx] using hmt.2
        have hsz640 : (c1.claims.getD j default).message.size = 640 := by rw [← hm0, hSp0M1, hSeed1Sz]
        have hszGe : 656 ≤ (c1.claims.getD j default).message.size := by
          have heqSz := beq_iff_eq.mp hk5
          rw [heqSz]; exact hClaimLen _ (of_decide_eq_true hk1) hk3
        omega
      refine ⟨idx, hSpSz ▸ hidx, ?_⟩
      have hget : c2.st.sponges[idx]'(hSpSz ▸ hidx) = c1.st.sponges[idx]'hidx := by
        have := hSpGt idx hidx_pos hidx
        simpa [Array.getD, hidx, hSpSz ▸ hidx] using this
      rw [hget]; simpa [Bool.and_eq_true, beq_iff_eq] using hmt
    · exact allBelow_of_forall fun l hl => by simpa [hPI2] using allBelow_true hk12 l hl
  · -- 15. zero constants
    unfold Compiled.zeroConstOk at hZConst1 ⊢; rw [hNodes, hMap]; exact hZConst1
  · -- 16. complete slots
    unfold Compiled.completeSlots at hSlots1 ⊢
    rw [hCtx2, hPullEq, hProdArrEq, hGivenEq]
    refine allBelow_of_forall fun i hi => ?_
    have hi' : i < c1.circuit.n := hi
    have hi1 := allBelow_true hSlots1 i hi'
    have hfm_eq : (⟨{ c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Zf.contains e.1 }, c1.view,
        denseKappa { c1.circuit with kappa := c1.circuit.kappa.filter fun e => !Zf.contains e.1 }⟩ : Ctx).C.formulaAt i = c1.circuit.formulaAt i := rfl
    have hfm_eq1 : c1.ctx.C.formulaAt i = c1.circuit.formulaAt i := rfl
    unfold Ctx.slotOk at hi1 ⊢
    rw [hfm_eq]; rw [hfm_eq1] at hi1
    cases hfm : c1.circuit.formulaAt i with
    | port _ => rfl
    | forward =>
      rw [hfm] at hi1; simp only [Bool.and_eq_true, beq_iff_eq] at hi1 ⊢
      refine ⟨⟨?_, hi1.1.2⟩, hi1.2⟩
      have hk1 : (⟨c1.circuit, c1.view, denseKappa c1.circuit⟩ : Ctx).kap i = 0 := hi1.1.1
      rw [ctx_kap_patch hi', hk1]; split_ifs <;> rfl
    | expr p =>
      rw [hfm] at hi1; simp only [Bool.and_eq_true] at hi1 ⊢
      refine ⟨hi1.1, ?_⟩
      by_cases hq : (c1.prodArr.getD i NONE == NONE) = true
      · simp only [hq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hi1 ⊢
        refine ⟨⟨⟨hi1.2.1.1.1, hi1.2.1.1.2⟩, ?_⟩, hi1.2.2⟩
        have hk1 : (⟨c1.circuit, c1.view, denseKappa c1.circuit⟩ : Ctx).kap i = 0 := hi1.2.1.2
        rw [ctx_kap_patch hi', hk1]; split_ifs <;> rfl
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi1 ⊢
        refine ⟨hi1.2.1, ?_⟩
        cases hg : c1.givenArr.getD (c1.prodArr.getD i NONE) none with
        | none => rw [hg] at hi1; exact hi1.2.2
        | some g =>
          rw [hg] at hi1
          cases g with
          | free _ _ => exact hi1.2.2
          | bit _ _ =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hi1 ⊢
            refine ⟨⟨⟨hi1.2.2.1.1.1, hi1.2.2.1.1.2⟩, ?_⟩, hi1.2.2.2⟩
            have hk1 : (⟨c1.circuit, c1.view, denseKappa c1.circuit⟩ : Ctx).kap i = 0 := hi1.2.2.1.2
            rw [ctx_kap_patch hi', hk1]; split_ifs <;> rfl
          | pub _ | stream _ =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hi1 ⊢
            refine ⟨⟨hi1.2.2.1.1, ?_⟩, hi1.2.2.2⟩
            have hk1 : (⟨c1.circuit, c1.view, denseKappa c1.circuit⟩ : Ctx).kap i = 0 := hi1.2.2.1.2
            rw [ctx_kap_patch hi', hk1]; split_ifs <;> rfl
  · -- 17. complete values
    unfold Compiled.completeValues at hCV1 ⊢
    rw [hGivenEq, hV2, hCtx2, hPullEq, hProdArrEq]; exact hCV1
  · -- 18. complete given
    unfold Compiled.completeGiven at hCG1 ⊢
    have hL2 : c2.limbsOf = c1.limbsOf := by funext x; unfold Compiled.limbsOf; rw [hLimbs]
    rw [hPS, hBS, hFR, hCl, hGivenEq, hL2]; exact hCG1
  · -- 19. complete cover
    unfold Compiled.completeCover at hCC1 ⊢; rw [hBS, hFR]; exact hCC1
  · -- 20. sizes
    rw [hLive, hNodes, hLimbs, hDig, hBS, hC2]; exact hSizes1

end IvSim

end RecCircuit