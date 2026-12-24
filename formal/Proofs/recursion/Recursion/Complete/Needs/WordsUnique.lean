module

public import Recursion.Complete.Needs.Stream
public import Pi2.Sound.CommitFacts
public import Pi2.Complete.Witness.Poly
public import LeanVM.Pcs.Complete.Levels
public import LeanVM.Pcs.Sound.PartialPoint

/-!
# A witness is the one under its honest commitment's root

leanPCS's honest commitment of `W`'s words, recomputed from hash answers `A` (`Pi2.Sound.honestCommitOf`), names one
witness when `A` answers no two tagged SHAKE256-320 messages alike (`ShakeInj`): two witnesses of `N` words whose
honest commitments have one root are equal (`witness_unique`). The root's tree gives the leaves (`levelsOf_inj`,
`rootOf_inj`), the leaves the level-`0` word's rows, the rows the words (`stackWordFast_inj`: each lane's additive
transform undone stage by stage on its first `2^κ` positions, `nttStage_inj`), and the words the witness
(`Pi2.Complete.valueAt_subsetSums`).
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanPcs (Digest320)
open LeanVM.Protocol.Compile (Word)

/-- **No two tagged SHAKE256-320 messages with one answer** among the answers `A`. -/
def ShakeInj (A : Bytes → Option Digest320) : Prop :=
  ∀ x y r, A (x ++ [LeanPcs.shakeTag]) = some r → A (y ++ [LeanPcs.shakeTag]) = some r → x = y

theorem getD_toArray_cons {α : Type} (a : α) (l : List α) (i : ℕ) (d : α) :
    (a :: l).toArray.getD (i + 1) d = l.toArray.getD i d := by
  simp [Array.getD_eq_getD_getElem?]

theorem array_ext_getD {α : Type} {a b : Array α} {n : ℕ} (ha : a.size = n) (hb : b.size = n) (d : α)
    (h : ∀ i < n, a.getD i d = b.getD i d) : a = b := by
  refine Array.ext (ha.trans hb.symm) fun i h1 h2 ↦ ?_
  have := h i (ha ▸ h1)
  simpa [Array.getD_eq_getD_getElem?, h1, h2] using this

/-! ## The tree -/

theorem digestBytes_len (d : Digest320) : (LeanPcs.digestBytes d).length = 40 := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [_, _, _, _, _], _ => rfl

theorem stackWordFast_len (μ R : ℕ) (stack : Array K) (x : ℕ) :
    (LeanVM.Prover.stackWordFast μ R stack x).length = 64 := by
  unfold LeanVM.Prover.stackWordFast LeanVM.Prover.stackWordFast.stackWordOf
  simp

theorem mapM_length {α β : Type} {f : α → Option β} {l : List α} {bs : List β} (h : l.mapM f = some bs) :
    bs.length = l.length :=
  ((Pi2.Sound.mapM_option_some_iff f l bs).mp h).length_eq.symm

section Tree

variable {A : Bytes → Option Digest320} (hA : ShakeInj A)
include hA

/-- **A tree's levels are the ones under its root.** -/
theorem levelsOf_inj : ∀ (k : ℕ) (L₁ L₂ : Array Digest320) (ls₁ ls₂ : List (Array Digest320)),
    L₁.size = 2 ^ k → L₂.size = 2 ^ k →
    Pi2.Sound.levelsOf A k L₁ = some ls₁ → Pi2.Sound.levelsOf A k L₂ = some ls₂ →
    (ls₁.toArray.getD k #[]).getD 0 default = (ls₂.toArray.getD k #[]).getD 0 default → L₁ = L₂
  | 0, L₁, L₂, ls₁, ls₂, h₁, h₂, e₁, e₂, hr => by
    simp only [Pi2.Sound.levelsOf, Option.some.injEq] at e₁ e₂
    subst e₁ e₂
    refine array_ext_getD h₁ h₂ default fun i hi ↦ ?_
    simp only [pow_zero, Nat.lt_one_iff] at hi
    subst hi
    simpa using hr
  | k + 1, L₁, L₂, ls₁, ls₂, h₁, h₂, e₁, e₂, hr => by
    simp only [Pi2.Sound.levelsOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e₁ e₂
    obtain ⟨ps₁, hps₁, rest₁, hrest₁, e₁⟩ := e₁
    obtain ⟨ps₂, hps₂, rest₂, hrest₂, e₂⟩ := e₂
    obtain rfl : L₁ :: rest₁ = ls₁ := Option.some.inj e₁
    obtain rfl : L₂ :: rest₂ = ls₂ := Option.some.inj e₂
    rw [getD_toArray_cons, getD_toArray_cons] at hr
    have hl₁ := mapM_length hps₁
    have hl₂ := mapM_length hps₂
    simp only [List.length_range] at hl₁ hl₂
    have hp : ps₁.toArray = ps₂.toArray :=
      levelsOf_inj k _ _ _ _ (by simpa using hl₁) (by simpa using hl₂) hrest₁ hrest₂ hr
    have hp' : ps₁ = ps₂ := by simpa using hp
    subst hp'
    have f₁ := (Pi2.Sound.mapM_option_some_iff _ _ _).mp hps₁
    have f₂ := (Pi2.Sound.mapM_option_some_iff _ _ _).mp hps₂
    have hmsg : ∀ j < 2 ^ k, L₁.getD (2 * j) default = L₂.getD (2 * j) default ∧
        L₁.getD (2 * j + 1) default = L₂.getD (2 * j + 1) default := by
      intro j hj
      have a₁ := List.forall₂_iff_get.mp f₁
      have a₂ := List.forall₂_iff_get.mp f₂
      have g₁ := a₁.2 j (by simpa using hj) (by rw [hl₁]; exact hj)
      have g₂ := a₂.2 j (by simpa using hj) (by rw [hl₁]; exact hj)
      simp only [List.get_eq_getElem, List.getElem_range] at g₁ g₂
      have he := hA _ _ _ g₁ g₂
      have hl : (LeanPcs.digestBytes (L₁.getD (2 * j) default)).length =
          (LeanPcs.digestBytes (L₂.getD (2 * j) default)).length := by
        rw [digestBytes_len, digestBytes_len]
      obtain ⟨e1, e2⟩ := List.append_inj he hl
      exact ⟨LeanPcs.digestBytes_injective e1, LeanPcs.digestBytes_injective e2⟩
    refine array_ext_getD h₁ h₂ default fun i hi ↦ ?_
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
    · exact (hmsg j (by rw [pow_succ] at hi; omega)).1
    · exact (hmsg j (by rw [pow_succ] at hi; omega)).2

/-- **A tree's leaves are the ones under its root.** -/
theorem rootOf_inj {h : ℕ} {word₁ word₂ : Word} {r : Digest320} (h₁ : Pi2.Sound.rootOf A h word₁ = some r)
    (h₂ : Pi2.Sound.rootOf A h word₂ = some r) {x : ℕ} (hx : x < 2 ^ h) :
    Pi2.Sound.leafBytes word₁ x = Pi2.Sound.leafBytes word₂ x := by
  simp only [Pi2.Sound.rootOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h₁ h₂
  obtain ⟨ls₁, hls₁, lv₁, hlv₁, e₁⟩ := h₁
  obtain ⟨ls₂, hls₂, lv₂, hlv₂, e₂⟩ := h₂
  have hl₁ := mapM_length hls₁
  have hl₂ := mapM_length hls₂
  simp only [List.length_range] at hl₁ hl₂
  have hL : ls₁.toArray = ls₂.toArray :=
    levelsOf_inj hA h _ _ _ _ (by simpa using hl₁) (by simpa using hl₂) hlv₁ hlv₂
      ((Option.some.inj e₁).trans (Option.some.inj e₂).symm)
  have hL' : ls₁ = ls₂ := by simpa using hL
  subst hL'
  have a₁ := List.forall₂_iff_get.mp ((Pi2.Sound.mapM_option_some_iff _ _ _).mp hls₁)
  have a₂ := List.forall₂_iff_get.mp ((Pi2.Sound.mapM_option_some_iff _ _ _).mp hls₂)
  have g₁ := a₁.2 x (by simpa using hx) (by rw [hl₁]; exact hx)
  have g₂ := a₂.2 x (by simpa using hx) (by rw [hl₁]; exact hx)
  simp only [List.get_eq_getElem, List.getElem_range] at g₁ g₂
  exact hA _ _ _ g₁ g₂

end Tree

/-! ## The level-`0` word -/

theorem toBytes_flatMap_inj : ∀ {a b : List K}, a.length = b.length →
    a.flatMap K.toBytes = b.flatMap K.toBytes → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, hl, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [K.toBytes, KeccakHash.wordBytes_length])
    have hxy : x = y := by
      cases x; cases y
      simpa [K.toBytes] using KeccakHash.wordBytes_injective h1
    rw [hxy, toBytes_flatMap_inj (by simpa using hl) h2]

/-- One stage of the additive transform, at a position. -/
theorem nttStage_getD (N pi : ℕ) (hpi : 0 < pi) (tw a : Array K) {p : ℕ} (hp : p < 2 ^ N) (hN : 2 * pi ≤ 2 ^ N)
    (hdvd : 2 * pi ∣ 2 ^ N) :
    (LeanVM.Prover.nttStage.nttStageAt N pi (2 * pi) tw a).getD p 0 =
      a.getD (p / (2 * pi) * (2 * pi) + p % (2 * pi) % pi) 0 +
        tw.getD (p / (2 * pi)) 0 * a.getD (p / (2 * pi) * (2 * pi) + pi + p % (2 * pi) % pi) 0 +
        (if p % (2 * pi) < pi then 0 else a.getD (p / (2 * pi) * (2 * pi) + p % (2 * pi) % pi + pi) 0) := by
  unfold LeanVM.Prover.nttStage.nttStageAt
  rw [Pi2.Sound.getD_ofFn _ hp]
  simp only
  have hq : p / (2 * pi) * pi + p % (2 * pi) % pi < 2 ^ (N - 1) := by
    obtain ⟨c, hc⟩ := hdvd
    have hN1 : 2 ^ N = 2 * 2 ^ (N - 1) := by
      rcases N with _ | N
      · simp at hN; omega
      · rw [pow_succ]; simp; ring
    have hb : p / (2 * pi) < c := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [hc] at hp; linarith
    have hj : p % (2 * pi) % pi < pi := Nat.mod_lt _ hpi
    have : 2 ^ (N - 1) = c * pi := by rw [hN1] at hc; nlinarith
    rw [this]
    calc p / (2 * pi) * pi + p % (2 * pi) % pi < p / (2 * pi) * pi + pi := by omega
      _ = (p / (2 * pi) + 1) * pi := by ring
      _ ≤ c * pi := Nat.mul_le_mul_right _ hb
  rw [Pi2.Sound.getD_ofFn _ hq]
  simp only
  have hd : (p / (2 * pi) * pi + p % (2 * pi) % pi) / pi = p / (2 * pi) := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpi, Nat.div_eq_of_lt (Nat.mod_lt _ hpi), zero_add]
  have hm : (p / (2 * pi) * pi + p % (2 * pi) % pi) % pi = p % (2 * pi) % pi := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
  rw [hd, hm]
  split <;> ring_nf

/-- **One stage undone on a prefix of whole blocks**: outputs agreeing below `M` (a multiple of the block `2 pi`)
come from inputs agreeing below `M`. -/
theorem nttStage_inj (N pi : ℕ) (hpi : 0 < pi) (tw a b : Array K) (M : ℕ) (hM : M ≤ 2 ^ N) (hMd : 2 * pi ∣ M)
    (hN : 2 * pi ≤ 2 ^ N) (hdvd : 2 * pi ∣ 2 ^ N)
    (h : ∀ p < M, (LeanVM.Prover.nttStage.nttStageAt N pi (2 * pi) tw a).getD p 0 =
      (LeanVM.Prover.nttStage.nttStageAt N pi (2 * pi) tw b).getD p 0) :
    ∀ p < M, a.getD p 0 = b.getD p 0 := by
  intro p0 hp0
  set B := p0 / (2 * pi) with hB
  set j := p0 % (2 * pi) % pi with hj
  have hjpi : j < pi := Nat.mod_lt _ hpi
  set lo := B * (2 * pi) + j with hlo
  have hlo_lt : lo + pi < M := by
    obtain ⟨c, hc⟩ := hMd
    have hb : B < c := by rw [hB, Nat.div_lt_iff_lt_mul (by omega)]; rw [hc] at hp0; linarith
    have : (B + 1) * (2 * pi) ≤ c * (2 * pi) := Nat.mul_le_mul_right _ hb
    rw [hc]; nlinarith
  -- The two positions `lo` and `lo + pi` of `p0`'s pair.
  have hdl : lo / (2 * pi) = B := by
    rw [hlo, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hml : lo % (2 * pi) = j := by
    rw [hlo, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdh : (lo + pi) / (2 * pi) = B := by
    rw [hlo, show B * (2 * pi) + j + pi = (j + pi) + B * (2 * pi) by ring, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (by omega), zero_add]
  have hmh : (lo + pi) % (2 * pi) = j + pi := by
    rw [hlo, show B * (2 * pi) + j + pi = (j + pi) + B * (2 * pi) by ring, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
  have hmh' : (j + pi) % pi = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hjpi]
  have hjj : j % pi = j := Nat.mod_eq_of_lt hjpi
  have sl := fun (x : Array K) ↦ nttStage_getD N pi hpi tw x (p := lo) (by omega) hN hdvd
  have sh := fun (x : Array K) ↦ nttStage_getD N pi hpi tw x (p := lo + pi) (by omega) hN hdvd
  rw [hdl, hml, hjj] at sl
  rw [hdh, hmh, hmh'] at sh
  simp only [hjpi, ite_true, add_zero] at sl
  simp only [show ¬ j + pi < pi by omega, ite_false] at sh
  have el := h lo (by omega)
  have eh := h (lo + pi) (by omega)
  rw [sl a, sl b] at el
  rw [sh a, sh b] at eh
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hhi : a.getD (lo + pi) 0 = b.getD (lo + pi) 0 := by
    have : B * (2 * pi) + j = lo := rfl
    rw [this] at el eh
    rw [show B * (2 * pi) + pi + j = lo + pi by omega] at el eh
    linear_combination eh - el
  have hlow : a.getD lo 0 = b.getD lo 0 := by
    have : B * (2 * pi) + j = lo := rfl
    rw [this, show B * (2 * pi) + pi + j = lo + pi by omega, hhi] at el
    linear_combination el
  have hp0' : p0 = lo ∨ p0 = lo + pi := by
    have h' : B * (2 * pi) + p0 % (2 * pi) = p0 := by rw [hB, mul_comm]; exact Nat.div_add_mod p0 (2 * pi)
    have hr2 : p0 % (2 * pi) < 2 * pi := Nat.mod_lt _ (by omega)
    rcases Nat.lt_or_ge (p0 % (2 * pi)) pi with hr | hr
    · left
      have : j = p0 % (2 * pi) := by rw [hj, Nat.mod_eq_of_lt hr]
      omega
    · right
      have : j = p0 % (2 * pi) - pi := by
        rw [hj, Nat.mod_eq_sub_mod hr, Nat.mod_eq_of_lt (by omega)]
      omega
  rcases hp0' with h0 | h0
  · rw [h0]; exact hlow
  · rw [h0]; exact hhi

/-- **The transform's stages undone below `2^κ`.** -/
theorem nttGo_inj (tws : Array (Array K)) (κ R : ℕ) : ∀ (i : ℕ), i ≤ κ → ∀ (a b : Array K),
    (∀ p < 2 ^ κ, (LeanVM.Prover.ntt.go tws κ R i a).getD p 0 = (LeanVM.Prover.ntt.go tws κ R i b).getD p 0) →
    ∀ p < 2 ^ κ, a.getD p 0 = b.getD p 0
  | 0, _, a, b, h => h
  | i + 1, hi, a, b, h => by
    simp only [LeanVM.Prover.ntt.go] at h
    have h' := nttGo_inj tws κ R i (by omega) _ _ h
    unfold LeanVM.Prover.nttStage at h'
    have hpi : (2 : ℕ) ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
    rw [hpi] at h'
    have hdk : 2 * 2 ^ i ∣ 2 ^ κ := by rw [← hpi]; exact Nat.pow_dvd_pow 2 hi
    have hdN : 2 * 2 ^ i ∣ 2 ^ (κ + R) := hdk.trans (Nat.pow_dvd_pow 2 (by omega))
    exact nttStage_inj (κ + R) (2 ^ i) (by positivity) _ a b (2 ^ κ)
      (Nat.pow_le_pow_right (by norm_num) (by omega)) hdk (Nat.le_of_dvd (by positivity) hdN) hdN h'

/-- **A lane's transform is one-to-one on its message.** -/
theorem ntt_inj (tws : Array (Array K)) (κ R : ℕ) (m₁ m₂ : Array K)
    (h : ∀ p < 2 ^ κ, (LeanVM.Prover.ntt tws κ R m₁).getD p 0 = (LeanVM.Prover.ntt tws κ R m₂).getD p 0) :
    ∀ v < 2 ^ κ, m₁.getD v 0 = m₂.getD v 0 := by
  intro v hv
  have := nttGo_inj tws κ R κ le_rfl _ _ h v hv
  have hv' : v < 2 ^ (κ + R) := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega))
  rwa [Pi2.Sound.getD_ofFn _ hv', Pi2.Sound.getD_ofFn _ hv', Nat.mod_eq_of_lt hv] at this

/-- **The level-`0` word is one-to-one on the words**, read at its first `2^(μ−6)` rows. -/
theorem stackWordFast_inj {μ : ℕ} (hμ : 6 ≤ μ) (R : ℕ) (s₁ s₂ : Array K)
    (h : ∀ p < 2 ^ (μ - 6), LeanVM.Prover.stackWordFast μ R s₁ p = LeanVM.Prover.stackWordFast μ R s₂ p) :
    ∀ i < 2 ^ μ, s₁.getD i 0 = s₂.getD i 0 := by
  have hcodes : ∀ u < 64, ∀ p < 2 ^ (μ - 6),
      ((LeanVM.Prover.stackCodes μ R s₁).getD u #[]).getD p 0 =
        ((LeanVM.Prover.stackCodes μ R s₂).getD u #[]).getD p 0 := by
    intro u hu p hp
    have e := h p hp
    simp only [LeanVM.Prover.stackWordFast, LeanVM.Prover.stackWordFast.stackWordOf, List.reverse_inj] at e
    have := congrArg (fun l ↦ l.getD u 0) e
    simpa [List.getD_eq_getElem?_getD, hu] using this
  intro i hi
  have hκ : 2 ^ μ = 2 ^ (μ - 6) * 64 := by
    rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_add, Nat.sub_add_cancel hμ]
  set v := i % 2 ^ (μ - 6)
  set u := i / 2 ^ (μ - 6)
  have hu : u < 64 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [hκ] at hi; linarith
  have hv : v < 2 ^ (μ - 6) := Nat.mod_lt _ (by positivity)
  have hm := ntt_inj (LeanVM.Prover.nttTwiddles (μ - 6 + R) (μ - 6)) (μ - 6) R _ _ (fun p hp ↦ by
    have := hcodes u hu p hp
    simpa [LeanVM.Prover.stackCodes, Array.getD_eq_getD_getElem?, hu] using this) v hv
  simp only [Pi2.Sound.getD_ofFn _ hv] at hm
  have hi' : v + 2 ^ (μ - 6) * u = i := Nat.mod_add_div i _
  rw [hi'] at hm
  simpa [Array.getD_eq_getD_getElem?] using hm

/-! ## The witness under the root -/

theorem subsetSums_size (m : ℕ) (a : Array K) : (subsetSums m a).size = a.size := by
  unfold subsetSums
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.size_ofFn, ih]

/-- **Two witnesses of `N` words whose honest commitments, recomputed from answers with no tagged SHAKE256-320
collision, have one root are equal.** -/
theorem witness_unique {c : Circuit} (h16 : minLogStack ≤ c.logN) (h36 : c.logN ≤ extBasis)
    (hv : c.witnessShape.Valid) {A : Bytes → Option Digest320} (hA : ShakeInj A) {w₁ w₂ : Array K}
    (hs₁ : w₁.size = 2 ^ c.logN) (hs₂ : w₂.size = 2 ^ c.logN) {c₁ c₂ : LeanPcs.Commitment}
    (hc₁ : Pi2.Sound.honestCommitOf A c.witnessShape (stackOf c.witnessShape.n (wWordsOf c w₁)) = some c₁)
    (hc₂ : Pi2.Sound.honestCommitOf A c.witnessShape (stackOf c.witnessShape.n (wWordsOf c w₂)) = some c₂)
    (hr : c₁.root = c₂.root) : w₁ = w₂ := by
  have hn : c.witnessShape.n = c.logN := by
    show (stackVars c.logN).1 = c.logN
    simp [stackVars, Nat.max_eq_left h16]
  obtain ⟨first, rest, hl, hf, hlr, -, -⟩ := LeanPcs.Complete.exists_ladder hv
  simp only [Pi2.Sound.honestCommitOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc₁ hc₂
  obtain ⟨⟨ht₁, wd₁⟩, htr₁, r₁, hr₁, z₁, -, e₁⟩ := hc₁
  obtain ⟨⟨ht₂, wd₂⟩, htr₂, r₂, hr₂, z₂, -, e₂⟩ := hc₂
  simp only [Pi2.Sound.treeOf, hl, Option.some.injEq, Prod.mk.injEq] at htr₁ htr₂
  obtain ⟨rfl, rfl⟩ := htr₁
  obtain ⟨rfl, rfl⟩ := htr₂
  have hr' : r₁ = r₂ := by
    have a := congrArg LeanPcs.Commitment.root (Option.some.inj e₁)
    have b := congrArg LeanPcs.Commitment.root (Option.some.inj e₂)
    simp only at a b
    exact a.trans (hr.trans b.symm)
  subst hr'
  have hheight : LeanVM.Protocol.Verifier.levelHeight c.witnessShape.n first.whir =
      c.witnessShape.n - 6 + c.witnessShape.logInvRate := by
    rw [LeanVM.Protocol.Verifier.levelHeight, hf, hlr]
  -- The leaves, then the rows, then the words.
  have hrows : ∀ p < 2 ^ (c.witnessShape.n - 6),
      LeanVM.Prover.stackWordFast c.witnessShape.n c.witnessShape.logInvRate
          (stackOf c.witnessShape.n (wWordsOf c w₁)).toArray p =
        LeanVM.Prover.stackWordFast c.witnessShape.n c.witnessShape.logInvRate
          (stackOf c.witnessShape.n (wWordsOf c w₂)).toArray p := by
    intro p hp
    have hp' : p < 2 ^ LeanVM.Protocol.Verifier.levelHeight c.witnessShape.n first.whir := by
      rw [hheight]; exact lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hb := rootOf_inj hA hr₁ hr₂ hp'
    exact toBytes_flatMap_inj (by rw [stackWordFast_len, stackWordFast_len]) hb
  have hn6 : 6 ≤ c.witnessShape.n := by rw [hn]; unfold minLogStack at h16; omega
  have hwords := stackWordFast_inj hn6 _ _ _ hrows
  -- The words are the witnesses' `B` coefficients; their values on `V_m` are the witnesses.
  have hval : ∀ i < 2 ^ c.logN, w₁.getD i 0 = w₂.getD i 0 := by
    intro i hi
    have e₁ := Pi2.Complete.valueAt_subsetSums c.logN h36 (Spec.Membership.padTo w₁ (2 ^ c.logN))
      (by rw [Spec.Membership.padTo, Array.size_ofFn]) hi
    have e₂ := Pi2.Complete.valueAt_subsetSums c.logN h36 (Spec.Membership.padTo w₂ (2 ^ c.logN))
      (by rw [Spec.Membership.padTo, Array.size_ofFn]) hi
    have hW : (wWordsOf c w₁).toList = (wWordsOf c w₂).toList := by
      have hsz : ∀ w : Array K, (wWordsOf c w).size = 2 ^ c.logN := fun w ↦ by
        rw [wWordsOf, subsetSums_size, Membership.Claims.Ntt.coefficients_size, Spec.Membership.padTo,
          Array.size_ofFn]
      refine congrArg Array.toList (array_ext_getD (hsz w₁) (hsz w₂) 0 fun k hk ↦ ?_)
      have := hwords k (by rw [hn]; exact hk)
      simpa [stackOf, Vector.getD, hn, hk] using this
    have := e₁.symm.trans ((congrArg (fun l ↦ Pi2.Sound.valueAt c.logN l i) hW).trans e₂)
    simpa [Spec.Membership.padTo, Pi2.Sound.getD_ofFn _ hi] using this
  exact array_ext_getD hs₁ hs₂ 0 hval

end Recursion.Complete

end

/-- info: 'Recursion.Complete.witness_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.witness_unique
