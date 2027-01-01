-- New here: the challenge drawn after a Merkle-lazy commitment's planted root is a fresh answer of the simulator.
module

public import Membership.Zk.Compose.EndClose.Shake
public import Membership.Zk.Compose.EndClose.PlantRoot

/-!
# A challenge after a planted root

The membership chain draws `α` (after `W`'s commitment) and `s` (after `T`'s) by the chain's hash of its state and the
commitment's root (`chalData`, `80` bytes): one call of `π`, at their padded block absorbed from the zero state
(`chalState`, `oneInput`). For a fixed chain state, the input determines the root (`chalState_root`) and it has the
zero capacity. So once a root is planted fresh, every such input is new (`ReadyF`: no edge from it and no answer at
its key, which for a block that unpads is `H` at its message).

* `ReadyF`: every input of a family is new; `readyF_step`: a new call outside the family keeps it so;
* `RootFamily`: a family of inputs of the zero capacity that determines the root (`chalFamily`,
  `chalFamily_rootFamily`); `commit_readyG_le`: a commitment plants a root whose family is new and avoids a list of
  inputs fixed by the commitment's first state (`prEvent_not_readyG_le`, `prEvent_avoid_le`, `plantRun_root_le`);
  `commit_readyF_le` for `s`;
* `prEvent_chal_le`: the challenge after a root whose family is new is a uniform coordinate.
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Rpm LeanVM.Parameters LeanVM.Semantics
  LeanVM.Arithmetization LeanPcs.Protocol LeanPcs.Field LeanPcs.Protocol.Compile
  LeanVM.Protocol.Compile LeanVM.Protocol LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- **Every input of a family is new.** -/
def ReadyF (s : RomSim) (c : RomCache) (F : Common.KState320 → Prop) : Prop := ∀ x, F x → FreshAt s c x

/-- **A new call outside a family keeps it new** when its key in the cache is no member's: its edge is not theirs,
their chains are unchanged as its answer is rooted, if at all, at another capacity than the family's. -/
theorem readyF_of_key {s : RomSim} {c : RomCache} {x : Common.KState320} {cap : Common.KCap}
    {F : Common.KState320 → Prop} (hxF : ¬ F x) (hcap : ∀ x', F x' → x'.2 = cap)
    (hkey : ∀ x', F x' → x ≠ x' → simKey s x' ≠ simKey s x)
    (hready : ReadyF s c F) {s' : RomSim} {c' : RomCache} {y : Common.KState320}
    (he : s'.edges = (x, y) :: s.edges)
    (hc : s'.chains = s.chains ∨ ∃ path, s'.chains = (y, path) :: s.chains)
    (hk : ∀ t, t ≠ simKey s x → c' t = c t) (hy1 : y.2 ≠ cap) : ReadyF s' c' F := by
  intro x' hx'
  have hne : x ≠ x' := fun e ↦ hxF (e ▸ hx')
  have hch : Common.chainOf s'.chains x' = Common.chainOf s.chains x' := by
    rcases hc with hc | ⟨path, hc⟩
    · rw [hc]
    · rw [hc]
      exact chainOf_cons_of_ne (by rw [hcap x' hx']; exact hy1)
  refine ⟨by rw [he, forwardLookup_cons_of_ne hne]; exact (hready x' hx').1, ?_⟩
  rw [simKey_congr hch, hk _ (hkey x' hx' hne)]
  exact (hready x' hx').2

/-- **A new call outside a family keeps it new**, whatever the call's capacity, when its answer is rooted, if at
all, at another capacity than the family's. -/
theorem readyF_step {s : RomSim} {c : RomCache} (hok : SimOk s c) {x : Common.KState320} {cap : Common.KCap}
    {F : Common.KState320 → Prop} (hxF : ¬ F x) (hcap : ∀ x', F x' → x'.2 = cap)
    (hready : ReadyF s c F) {s' : RomSim} {c' : RomCache} {y : Common.KState320}
    (he : s'.edges = (x, y) :: s.edges)
    (hc : s'.chains = s.chains ∨ ∃ path, s'.chains = (y, path) :: s.chains)
    (hk : ∀ t, t ≠ simKey s x → c' t = c t) (hy1 : y.2 ≠ cap) : ReadyF s' c' F :=
  readyF_of_key hxF hcap (fun _ _ hne e ↦ hne (simKey_injective hok e.symm)) hready he hc hk hy1

/-! ## The challenge's input -/

/-- **The bytes hashed for a challenge**: the chain's state, then a commitment's root, as the stream sends them
(`Chain.sampleWith` after `absorb`). -/
def chalData (st : Bytes) (root : Digest320) : Bytes :=
  st ++ Spec.LeanPcs.digestBytes root

/-- **The challenge's input**: the padded block of `chalData` absorbed from the zero state. -/
def chalState (st : Bytes) (root : Digest320) : Common.KState320 := oneInput (chalData st root)

/-- The challenge's hashed data is `80` bytes long, one block, for a chain's state of `40` bytes. -/
theorem chalData_length {st : Bytes} (hst : st.length = 40) (root : Digest320) :
    (chalData st root).length = 80 := by
  simp [chalData, hst, LeanPcs.digestBytes_length]

/-- **The challenge's input has the zero capacity.** -/
theorem chalState_cap (st : Bytes) (root : Digest320) :
    (chalState st root).2 = Common.KState320.zero.2 :=
  oneInput_cap _

/-- The chain's last block of `80` bytes has `136`. -/
theorem length_chainPad {d : Bytes} (hd : d.length = 80) : (chainPad d).length = 136 :=
  LeanPcs.Protocol.Rpm.length_padBlockWith _ d (by omega)

/-- **The challenge's input determines its data**, for chain states of `40` bytes. -/
theorem chalState_data {st st' : Bytes} (hst : st.length = 40) (hst' : st'.length = 40) {r r' : Digest320}
    (h : chalState st r = chalState st' r') : chalData st r = chalData st' r' := by
  rw [chalState, chalState, oneInput_eq, oneInput_eq] at h
  have hb := block320_inj (length_chainPad (chalData_length hst r)) (length_chainPad (chalData_length hst' r'))
    (Common.absorb_injective _ h)
  have e := congrArg (List.take 80) hb
  have ht : ∀ d : Bytes, d.length = 80 → (chainPad d).take 80 = d := fun d hd ↦ by
    refine List.ext_getElem (by simp [length_chainPad hd, hd]) fun i h1 h2 ↦ ?_
    have hi : i < 80 := by simp [length_chainPad hd] at h1; omega
    simp only [chainPad, Spec.Chain.spongePadBlock, List.getElem_take, List.getElem_modify, hd]
    simp [show 80 ≠ i by omega,
      show LeanVM.Protocol.KeccakHash.rate - 1 ≠ i by unfold LeanVM.Protocol.KeccakHash.rate; omega,
      List.getElem_append_left (by omega : i < d.length)]
  rwa [ht _ (chalData_length hst r), ht _ (chalData_length hst' r')] at e

/-- **A challenge's input determines the root**, the chain's state given. -/
theorem chalState_root {st : Bytes} (hst : st.length = 40) {r r' : Digest320}
    (h : chalState st r = chalState st r') : r = r' :=
  digestBytes_injective (List.append_cancel_left (chalState_data hst hst h))

/-! ## A planted root -/

/-- A predicate with at most one solution has the probability of one point. -/
theorem prEvent_subsingleton_le {α : Type} (μ : ProbComp α) {δ : ℝ≥0∞} (hμ : ∀ a, Pr{let x ← μ}[x = a] ≤ δ)
    (P : α → Prop) (hP : ∀ a b, P a → P b → a = b) : Pr{let x ← μ}[P x] ≤ δ := by
  by_cases h : ∃ a, P a
  · obtain ⟨a, ha⟩ := h
    exact (prEvent_mono _ _ _ fun x hx ↦ hP x a hx ha).trans (hμ a)
  · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun x _ hx ↦ h ⟨x, hx⟩).le.trans zero_le

/-- The family of the challenge's inputs after a root: its one input. -/
def chalFamily (st : Bytes) (root : Digest320) : Common.KState320 → Prop := fun x ↦ x = chalState st root

/-- **A family of inputs after a root**: of the zero capacity, and an input of it determines the root. -/
structure RootFamily (Fam : Digest320 → Common.KState320 → Prop) : Prop where
  cap : ∀ r x, Fam r x → x.2 = Common.KState320.zero.2
  root : ∀ r r' x, Fam r x → Fam r' x → r = r'

/-- The challenge's inputs after a root, for a chain's state of 40 bytes, are a family of the root. -/
theorem chalFamily_rootFamily {st : Bytes} (hst : st.length = 40) : RootFamily (chalFamily st) where
  cap _ _ h := by
    rw [h]
    exact chalState_cap _ _
  root _ _ _ h h' := chalState_root hst (h.symm.trans h')

/-- **The family of a fresh root is new**: for a root drawn uniformly and written in a cache of at most `M` answers,
beside a simulator of at most `N` edges, some input is an edge or is asked at a point that holds an answer with
probability at most `(N + M + 1) / 2^320`, so at most `(N + 2 M + 2) / 2^320`. -/
theorem prEvent_not_readyG_le {Fam : Digest320 → Common.KState320 → Prop} (hF : RootFamily Fam)
    (s : RomSim) {N M : Nat} (hs : s.edges.length ≤ N) (c2 : RomCache) (key : Bytes)
    (L2 : List HFS.Domain) (hL : KeysWithin c2 L2) (hM : L2.length ≤ M) :
    Pr{let d ← $ᵗ Common.DigestBytes320}[¬ ReadyF s (c2.cacheQuery (.inl key) d) (Fam (digest320Equiv.symm d))] ≤
      ((N + 2 * M + 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
  have hE : Pr{let d ← $ᵗ Common.DigestBytes320}[∃ e ∈ s.edges.map Prod.fst, Fam (digest320Equiv.symm d) e] ≤
      (s.edges.map Prod.fst).length * (1 / 2 ^ 320) :=
    Common.Interactive.prEvent_exists_mem_list_le ($ᵗ Common.DigestBytes320) (s.edges.map Prod.fst)
      (fun e d ↦ Fam (digest320Equiv.symm d) e) (ε := 1 / 2 ^ 320) fun e _ ↦
        prEvent_subsingleton_le _ prEvent_uniform_sDigest_eq _ fun a b ha hb ↦
          digest320Equiv.symm.injective (hF.root _ _ _ ha hb)
  have hK : Pr{let d ← $ᵗ Common.DigestBytes320}[∃ k ∈ Sum.inl key :: L2,
      ∃ x, Fam (digest320Equiv.symm d) x ∧ simKey s x = k] ≤ (Sum.inl key :: L2).length * (1 / 2 ^ 320) :=
    Common.Interactive.prEvent_exists_mem_list_le ($ᵗ Common.DigestBytes320) (Sum.inl key :: L2)
      (fun k d ↦ ∃ x, Fam (digest320Equiv.symm d) x ∧ simKey s x = k) (ε := 1 / 2 ^ 320) fun k _ ↦
        prEvent_subsingleton_le _ prEvent_uniform_sDigest_eq _ fun a b ⟨x, hx, ex⟩ ⟨x', hx', ex'⟩ ↦ by
          obtain rfl : x = x' :=
            simKey_inj (by rw [hF.cap _ _ hx, hF.cap _ _ hx']) (ex.trans ex'.symm)
          exact digest320Equiv.symm.injective (hF.root _ _ _ hx hx')
  refine (prEvent_mono _ _ _ fun d hd ↦ ?_).trans ((prEvent_or_le _ _ _).trans
    ((add_le_add hE hK).trans ?_))
  · by_contra hc
    simp only [not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    refine hd fun x hx ↦ ⟨?_, ?_⟩
    · exact Common.fwdLookup_eq_none_iff.mpr fun hm ↦ h1 ⟨x, hm, hx⟩
    · by_contra hk
      exact h2 ⟨_, (hL.cacheQuery (.inl key) d) _ hk, x, hx, rfl⟩
  · rw [one_div, ← add_mul, div_eq_mul_inv, List.length_map, List.length_cons]
    gcongr
    push_cast
    have : (s.edges.length : ℝ≥0∞) ≤ N := by exact_mod_cast hs
    have : ((L2.length : ℕ) : ℝ≥0∞) ≤ M := by exact_mod_cast hM
    calc (s.edges.length : ℝ≥0∞) + ((L2.length : ℝ≥0∞) + 1) ≤ N + (M + 1) := by gcongr
      _ ≤ N + 2 * M + 2 := by
        have : (0 : ℝ≥0∞) ≤ M + 1 := zero_le
        calc (N : ℝ≥0∞) + (M + 1) ≤ N + (M + 1) + (M + 1) := le_self_add
          _ = N + 2 * M + 2 := by ring

/-- **A fixed list avoids a fresh root's family**: each input of the list is in the family with probability at most
`2^-320`. -/
theorem prEvent_avoid_le {Fam : Digest320 → Common.KState320 → Prop} (hF : RootFamily Fam)
    (L : List Common.KState320) :
    Pr{let d ← $ᵗ Common.DigestBytes320}[∃ p ∈ L, Fam (digest320Equiv.symm d) p] ≤ L.length * (1 / 2 ^ 320) :=
  Common.Interactive.prEvent_exists_mem_list_le _ L _ fun _ _ ↦
    prEvent_subsingleton_le _ prEvent_uniform_sDigest_eq _ fun _ _ ha hb ↦
      digest320Equiv.symm.injective (hF.root _ _ _ ha hb)

/-- **The bound of a commitment keeping the challenge's inputs new**, a tree of height `h` from states of size at most
`N`: a level's last pair asked before, `h (N + 2^h + 1) / 2^320`, and the family not new, `(3 N + 2 · 2^h + 2) / 2^320`.
-/
noncomputable def commitBoundF (h N : Nat) : ℝ≥0∞ :=
  ((h : ℕ) : ℝ≥0∞) * (((N + 2 ^ h + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) + ((3 * N + 2 * 2 ^ h + 2 : ℕ) : ℝ≥0∞) / 2 ^ 320

/-- **The bound of a commitment keeping a family new and a list of `Kl` inputs out of it**: `commitBoundF`'s terms and
the list's `Kl / 2^320`. -/
noncomputable def commitBoundG (h N Kl : Nat) : ℝ≥0∞ :=
  commitBoundF h N + (Kl : ℝ≥0∞) * (1 / 2 ^ 320)

/-- **A commitment keeps a family new and a list out of it.** From states of size at most `N`, on an admitted layout,
the commitment is not made, or makes one whose root's family is not all new or meets the list of the state after it,
with probability at most `commitBoundG`. -/
theorem commit_readyG_le {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c)
    {n logInvRate : Nat} (hv : L.Valid n logInvRate) (pick : Pick n) (m : Vector K (2 ^ (n + 2)))
    {Fam : Digest320 → Common.KState320 → Prop} (hF : RootFamily Fam)
    (Lf : RomSim → List Common.KState320) {Kl : Nat} (hK : ∀ s, (Lf s).length ≤ Kl) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate m) s c}[
        w.1.1 = none ∨ ∃ C, w.1.1 = some C ∧ ¬ (ReadyF w.1.2 w.2 (Fam C.commitment.root) ∧
          ∀ p ∈ Lf w.1.2, ¬ Fam C.commitment.root p)] ≤
      commitBoundG (n - 4 + logInvRate) N Kl := by
  obtain ⟨hs, L, hLN, hL⟩ := h
  obtain ⟨⟨-, h2, -, -⟩, h5⟩ := hv.zk
  dsimp only at h2
  unfold Spec.LeanPcs.maxVariables at h2
  unfold Zk.minVariables at h5
  obtain ⟨k, hk⟩ : ∃ k, n - 4 + logInvRate = k + 1 := ⟨n - 5 + logInvRate, by omega⟩
  rw [runS_lazyCommit hv hk, prEvent_map, hk]
  have hroot := plantRun_root_le (N + 2 ^ (k + 1))
    (fun root c' ↦ ¬ (ReadyF s c' (Fam root) ∧ ∀ p ∈ Lf s, ¬ Fam root p))
    (((N + 2 * (N + 2 ^ (k + 1)) + 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 + (Kl : ℝ≥0∞) * (1 / 2 ^ 320))
    (fun c2 key L2 hL2 hM2 _ ↦ by
      refine (prEvent_mono _ _ _ fun d hd ↦ ?_).trans ((prEvent_or_le _ _ _).trans
        (add_le_add (prEvent_not_readyG_le hF s hs c2 key L2 hL2 hM2)
          ((prEvent_avoid_le hF (Lf s)).trans (by gcongr; exact_mod_cast hK s))))
      by_contra hc
      simp only [not_or, not_exists, not_and, not_not] at hc
      exact hd ⟨hc.1, fun p hp hFp ↦ hc.2 p hp hFp⟩)
    k c L hL (by omega)
  refine (prEvent_mono _ _ _ fun t ht ↦ ?_).trans (hroot.trans (le_of_eq ?_))
  · rcases ht with hn | ⟨C, hC, hnr⟩
    · exact absurd hn (Option.some_ne_none _)
    · simp only [Option.some.injEq] at hC
      subst hC
      exact hnr
  · rw [commitBoundG, commitBoundF, show N + 2 * (N + 2 ^ (k + 1)) + 2 = 3 * N + 2 * 2 ^ (k + 1) + 2 by omega]
    ring

/-- **A commitment gives one whose challenge's inputs are new**, from states of size at most `N`, except with
probability `commitBoundF`. -/
theorem commit_readyF_le {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c)
    {n logInvRate : Nat} (hv : L.Valid n logInvRate) (pick : Pick n)
    (m : Vector K (2 ^ (n + 2))) {st : Bytes} (hst : st.length = 40) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate m) s c}[
        w.1.1 = none ∨ ∃ C, w.1.1 = some C ∧ ¬ ReadyF w.1.2 w.2 (chalFamily st C.commitment.root)] ≤
      commitBoundF (n - 4 + logInvRate) N := by
  refine (prEvent_mono _ _ _ fun w hw ↦ ?_).trans ((commit_readyG_le h hv pick m
    (chalFamily_rootFamily hst) (fun _ ↦ []) (Kl := 0) fun _ ↦ le_rfl).trans (le_of_eq ?_))
  · rcases hw with hn | ⟨C, hC, hr⟩
    · exact Or.inl hn
    · exact Or.inr ⟨C, hC, fun hh ↦ hr hh.1⟩
  · simp [commitBoundG]

/-! ## The challenge -/

/-- **The challenge after a root is the chain's sponge of its data**, read as the chain's challenge and state. -/
theorem sampleWith_chal {M : Type → Type} [Monad M] [LawfulMonad M] (π : KeccakState → M KeccakState)
    (st : Bytes) (root : Digest320) :
    ((⟨st, []⟩ : Spec.Membership.Chain).absorb (Spec.LeanPcs.digestBytes root)).sampleWith π =
      (fun y ↦ (shakeCoord y, (⟨Spec.LeanPcs.digestBytes (digest320Of y), []⟩ : Spec.Membership.Chain))) <$>
        Spec.Chain.spongeStateWith π Spec.Chain.chainDomain (chalData st root) := by
  rw [sampleWith_chain]
  rfl

/-- **A challenge after a root whose input is new** falls in a set as a uniform state's does, but for
`(|edges| + 1) / 2^512`. -/
theorem prEvent_chal_le {st : Bytes} (hst : st.length = 40) {s : RomSim} {c : RomCache}
    (root : Digest320) (hr : ReadyF s c (chalFamily st root)) (B : E → Prop) :
    Pr{let w ← runS (((⟨st, []⟩ : Spec.Membership.Chain).absorb
        (Spec.LeanPcs.digestBytes root)).sampleWith lazyOps.perm) s c}[B w.1.1.1] ≤
      ((s.edges.length + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 +
        Pr{let y ← $ᵗ Common.KState320}[B (shakeCoord (state320Equiv.symm y))] := by
  rw [sampleWith_chal, runS_map, prEvent_map]
  exact (chainOneCall_le _ (by rw [chalData_length hst]; rfl) (hr _ rfl) B).trans le_add_self

end LeanPcs.Zk.Masked

end
