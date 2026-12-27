-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Run.Main.Basic

/-!
# `run`'s NTT groups and pointwise check: `w ≡ w'_approx (mod q)`

The middle of `Spec.Mldsa.Circuit.Gb.run`: `zHat ← zInt.mapM ntt`, `cHat ← ntt cInt`, `wHat ← wInt.mapM ntt`, then
`pointwise key zHat cHat wHat`. From `Mldsa.Link.spec_ntt` (each NTT is `Mldsa.Ntt.LazyNtt`) and
`Mldsa.Link.spec_pointwise` (every slot `Mldsa.Ntt.PointwiseCheck`), and `Mldsa.Ntt.w_eq_wApprox`:

- `spec_ntt_forced`: `spec_ntt` with the input bounds forced (under every satisfying valuation, if `ok`) rather than
  static: where they fail, no valuation satisfies the state;
- `GSpecAt.mapM_array`: `Array.mapM` of a gadget, element by element;
- **`spec_nttPointwise`**: if `ok`, under every satisfying valuation, for any `z`, `c`, `w` the inputs hold modulo `q`,
  `w_i ≡ NTT⁻¹(Σ_j Â_ij ∘ NTT(z_j) − NTT(c) ∘ t̂_i) (mod q)` (`Mldsa.Ntt.wApprox`), row by row.
-/

@[expose] public section

namespace Mldsa.Run

open Spec.Field Spec.Membership Spec.Mldsa.Circuit Mldsa.Link

/-! ## One NTT, `Array.mapM` -/

/-- **An NTT's output** for the input `a`: if `ok`, `256` entries, and under every satisfying valuation input integers
`x0` extend to `Mldsa.Ntt.LazyNtt kb x` with `x 0 = x0`, the outputs holding `x 8`. -/
def NttOut (a out : Array ExpInt) (g : Gb) : Prop :=
  g.ok = true → out.size = 256 ∧ Forced g fun val => ∀ x0 : Fin 256 → ℤ,
    (∀ j : Fin 256, (toE val (a.getD j default)).Holds (x0 j)) →
      ∃ (kb : ℕ → ℕ → ℕ) (x : ℕ → Fin 256 → ℤ), x 0 = x0 ∧ Mldsa.Ntt.LazyNtt kb x ∧
        ∀ j : Fin 256, (toE val (out.getD j default)).Holds (x 8 j)

/-- Extensions keep an NTT's output. -/
theorem NttOut.mono (a : Array ExpInt) : Mono (NttOut a) := fun _ _ _ he h hok =>
  ⟨(h (he.ok hok)).1, (h (he.ok hok)).2.of_ext he⟩

/-- **`spec_ntt` with forced input bounds**: if `ok` forces every input's bounds `[lo₀, hi₀]`, `0 ≤ lo₀`,
`hi₀ ≤ 2^24`, the NTT's output is the lazy NTT of its input (`NttOut`). -/
theorem spec_ntt_forced (a : Array ExpInt) (ha : a.size = 256) (lo₀ hi₀ : ℤ) (hlo : 0 ≤ lo₀) (hhi : hi₀ ≤ 2 ^ 24)
    (g : Gb) (hb : g.ok = true → Forced g fun _ => Bounds1 a (lo₀, hi₀)) :
    GSpecAt (Gb.ntt a) g (NttOut a) := by
  by_cases hs : Bounds1 a (lo₀, hi₀)
  · exact (spec_ntt a ha lo₀ hi₀ (fun p hp => hs p hp) hlo hhi g).mono fun _ _ _ _ h hok =>
      ⟨(h hok).1, fun val hv => ((h hok).2 val hv).2⟩
  · exact (spec_ntt_layers a ha g).mono fun _ _ he _ ⟨_, _, h8, hsz, _⟩ hok =>
      ⟨h8 ▸ hsz 8 le_rfl, fun val hv => absurd (hb (he.ok hok) val (hv.of_ext he)) hs⟩

/-- An entry below the size is `getD`'s. -/
theorem getElem_eq_getD {α : Type} (a : Array α) {i : ℕ} (hi : i < a.size) (d : α) : a[i] = a.getD i d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]

/-- **`Array.mapM` of a gadget**: element `i`'s result satisfies `P i` (kept by extensions). -/
theorem GSpecAt.mapM_array {α δ : Type} (a : Array δ) (f : δ → GbM α) (P : ℕ → α → Gb → Prop)
    (hP : ∀ i, Mono (P i)) (g : Gb) (h : ∀ i (hi : i < a.size) g', Ext g g' → GSpecAt (f a[i]) g' (P i)) :
    GSpecAt (a.mapM f) g fun bs g' => bs.size = a.size ∧ ∀ i (hi : i < bs.size), P i bs[i] g' := by
  rw [Array.mapM_eq_mapM_toList]
  refine GSpecAt.map ((GSpecAt.mapM_list a.toList f P hP g fun i hi g' he => ?_).mono
    fun bs g' _ _ ⟨hlen, hbs⟩ => ⟨by simpa using hlen, fun i hi => by simpa using hbs i (by simpa using hi)⟩)
  rw [Array.getElem_toList]
  exact h i (by simpa using hi) g' he

/-- The `j`-th result of `Array.mapM`, by `getD`. -/
theorem mapM_getD {P : ℕ → Array ExpInt → Gb → Prop} {bs : Array (Array ExpInt)} {g : Gb} {m : ℕ}
    (hsz : bs.size = m) (h : ∀ i (hi : i < bs.size), P i bs[i] g) {j : ℕ} (hj : j < m) :
    P j (bs.getD j #[]) g := by
  rw [← getElem_eq_getD bs (hsz ▸ hj)]
  exact h j (hsz ▸ hj)

/-! ## The NTT groups and the pointwise check -/

/-- The three NTT groups and the pointwise check (`run`'s middle). -/
def nttPointwise (key : ExpandedKey) (zInt : Array (Array ExpInt)) (cInt : Array ExpInt)
    (wInt : Array (Array ExpInt)) : GbM Unit := do
  let zHat ← zInt.mapM Gb.ntt
  let cHat ← Gb.ntt cInt
  let wHat ← wInt.mapM Gb.ntt
  Gb.pointwise key zHat cHat wHat

/-- **`w ≡ w'_approx (mod q)`**, the conclusion of `run`'s middle under a valuation: for any `z`, `c`, `w` the inputs
hold modulo `q`, row `i` of `w` is `NTT⁻¹(Σ_j Â_ij ∘ NTT(z_j) − NTT(c) ∘ t̂_i)` modulo `q`. -/
def WApproxOk (key : ExpandedKey) (zInt : Array (Array ExpInt)) (cInt : Array ExpInt) (wInt : Array (Array ExpInt))
    (val : Src → K) : Prop :=
  ∀ (z : Fin 7 → Fin 256 → ℤ) (c : Fin 256 → ℤ) (w : Fin 8 → Fin 256 → ℤ),
    (∀ (j : Fin 7) (n : Fin 256), HoldsRep val ((zInt.getD j #[]).getD n default) (z j n)) →
    (∀ n : Fin 256, HoldsRep val (cInt.getD n default) (c n)) →
    (∀ (i : Fin 8) (n : Fin 256), HoldsRep val ((wInt.getD i #[]).getD n default) (w i n)) →
    ∀ i : Fin 8, Mldsa.Ntt.toZMod (w i) =
      Mldsa.Ntt.wApprox (fun (j : Fin 7) (s : Fin 256) => ((key.a i j s : ℤ) : ZMod Mldsa.Ntt.q))
        (fun s => ((key.t i s : ℤ) : ZMod Mldsa.Ntt.q)) (fun j => Mldsa.Ntt.toZMod (z j)) (Mldsa.Ntt.toZMod c)

/-- Integers congruent mod `q` have the same `toZMod`. -/
theorem toZMod_congr {x v : Fin 256 → ℤ} (h : ∀ n, (x n : ZMod Mldsa.Ntt.q) = (v n : ZMod Mldsa.Ntt.q)) :
    Mldsa.Ntt.toZMod x = Mldsa.Ntt.toZMod v :=
  funext h

/-- **The NTT groups and the pointwise check**: for inputs of `7 × 256`, `256` and `8 × 256` exponent integers whose
bounds `ok` forces to be `zIn`, `cIn`, `wIn`, and a key with `t̂ ≤ q`: if the final state is `ok`, every satisfying
valuation has `w ≡ w'_approx (mod q)` (`WApproxOk`). -/
theorem spec_nttPointwise (key : ExpandedKey) (hkey : ∀ i < kRows, ∀ s < nCoeffs, key.t i s ≤ qMod)
    (zInt : Array (Array ExpInt)) (cInt : Array ExpInt) (wInt : Array (Array ExpInt)) (g : Gb)
    (hz : Shape2 zInt 7) (hc : cInt.size = 256) (hw : Shape2 wInt 8)
    (hzb : g.ok = true → Forced g fun _ => Bounds2 zInt 7 Mldsa.Ntt.zIn)
    (hcb : g.ok = true → Forced g fun _ => Bounds1 cInt Mldsa.Ntt.cIn)
    (hwb : g.ok = true → Forced g fun _ => Bounds2 wInt 8 Mldsa.Ntt.wIn) :
    GSpecAt (nttPointwise key zInt cInt wInt) g fun _ g' =>
      g'.ok = true → Forced g' (WApproxOk key zInt cInt wInt) := by
  have hzi := Mldsa.Ntt.inputs_ok Mldsa.Ntt.zIn (by simp)
  have hci := Mldsa.Ntt.inputs_ok Mldsa.Ntt.cIn (by simp)
  have hwi := Mldsa.Ntt.inputs_ok Mldsa.Ntt.wIn (by simp)
  unfold nttPointwise
  refine (GSpecAt.mapM_array zInt Gb.ntt (fun j => NttOut (zInt.getD j #[])) (fun j => NttOut.mono _) g
    fun j hj g' he => ?_).bind fun zHat g1 he1 _ ⟨hzs, hzH⟩ => ?_
  · have hj7 : j < 7 := hz.1 ▸ hj
    rw [getElem_eq_getD zInt hj #[]]
    exact spec_ntt_forced _ (hz.2 j hj7) _ _ hzi.1 hzi.2 g'
      fun hok val hv n hn => hzb (he.ok hok) val (hv.of_ext he) j hj7 n hn
  refine (spec_ntt_forced cInt hc _ _ hci.1 hci.2 g1 fun hok val hv =>
    hcb (he1.ok hok) val (hv.of_ext he1)).bind fun cHat g2 he2 _ hcH => ?_
  refine (GSpecAt.mapM_array wInt Gb.ntt (fun i => NttOut (wInt.getD i #[])) (fun i => NttOut.mono _) g2
    fun i hi g' he => ?_).bind fun wHat g3 he3 _ ⟨hws, hwH⟩ => ?_
  · have hi8 : i < 8 := hw.1 ▸ hi
    have he' := (he1.trans he2).trans he
    rw [getElem_eq_getD wInt hi #[]]
    exact spec_ntt_forced _ (hw.2 i hi8) _ _ hwi.1 hwi.2 g'
      fun hok val hv n hn => hwb (he'.ok hok) val (hv.of_ext he') i hi8 n hn
  refine (spec_pointwise key zHat cHat wHat hkey g3).mono fun _ g4 he4 _ hpw hok val hv => ?_
  have ok3 := he4.ok hok
  have ok2 := he3.ok ok3
  have ok1 := he2.ok ok2
  have e1 : Ext g1 g4 := (he2.trans he3).trans he4
  have e2 : Ext g2 g4 := he3.trans he4
  have HZo : ∀ j < 7, NttOut (zInt.getD j #[]) (zHat.getD j #[]) g1 :=
    fun j hj => mapM_getD (hzs.trans hz.1) hzH hj
  have HWo : ∀ i < 8, NttOut (wInt.getD i #[]) (wHat.getD i #[]) g3 :=
    fun i hi => mapM_getD (hws.trans hw.1) hwH hi
  intro z c w hzr hcr hwr i
  choose zx hzx hzxq using hzr
  choose cx hcx hcxq using hcr
  choose wx hwx hwxq using hwr
  have HZ : ∀ j : Fin 7, ∃ (kb : ℕ → ℕ → ℕ) (x : ℕ → Fin 256 → ℤ), x 0 = zx j ∧ Mldsa.Ntt.LazyNtt kb x ∧
      ∀ s : Fin 256, (toE val ((zHat.getD j #[]).getD s default)).Holds (x 8 s) := fun j =>
    (HZo j j.isLt ok1).2 val (hv.of_ext e1) (zx j) (hzx j)
  have HW : ∀ i : Fin 8, ∃ (kb : ℕ → ℕ → ℕ) (x : ℕ → Fin 256 → ℤ), x 0 = wx i ∧ Mldsa.Ntt.LazyNtt kb x ∧
      ∀ s : Fin 256, (toE val ((wHat.getD i #[]).getD s default)).Holds (x 8 s) := fun i =>
    (HWo i i.isLt ok3).2 val (hv.of_ext he4) (wx i) (hwx i)
  choose kz Z hZ0 hZ hZ8 using HZ
  choose kw W hW0 hW hW8 using HW
  obtain ⟨kc, C, hC0, hC, hC8⟩ := (hcH ok2).2 val (hv.of_ext e2) cx hcx
  have hP : ∀ (i : Fin 8) (s : Fin 256), Mldsa.Ntt.PointwiseCheck (fun j : Fin 7 => (key.a i j s : ℤ))
      (key.t i s : ℤ) (fun j => Z j 8 s) (C 8 s) (W i 8 s)
      (((wHat.getD i #[]).getD s default).hi.tdiv qMod + 1) := fun i s =>
    hpw hok i i.isLt s s.isLt val hv (fun j => Z j 8 s) (C 8 s) (W i 8 s) (fun j => hZ8 j s) (hC8 s) (hW8 i s)
  have hres := Mldsa.Ntt.w_eq_wApprox (A := fun (i : Fin 8) (j : Fin 7) (s : Fin 256) => (key.a i j s : ℤ))
    (T := fun (i : Fin 8) (s : Fin 256) => (key.t i s : ℤ))
    (M := fun (i : Fin 8) (s : Fin 256) => ((wHat.getD i #[]).getD s default).hi.tdiv qMod + 1) hZ hC hW hP i
  rw [hW0, hC0, toZMod_congr (hwxq i), toZMod_congr hcxq] at hres
  simp only [hZ0, toZMod_congr (hzxq _)] at hres
  exact hres

end Mldsa.Run

end
