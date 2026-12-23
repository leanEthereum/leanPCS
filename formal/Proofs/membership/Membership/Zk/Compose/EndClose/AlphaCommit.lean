-- New here: `W`'s commitment plants a root whose challenge inputs are new and avoid the label's answered inputs.
module

public import Membership.Zk.Compose.EndClose.Label
public import Membership.Zk.Compose.EndClose.FreshSRun

/-!
# `α` after `W`'s commitment

`FreshS.lean`'s commitment lemmas for a family of inputs that determines the root (`RootFamily`: `alphaFamily`, the
chain's state any 32 bytes), with a list of inputs fixed by the attempt's first state (`Lf`: the label's inputs the
edges answer, `labelIns`) that the planted root's family and out-of-domain inputs avoid (`prEvent_avoid_le`). The
out-of-domain calls keep the edges' answers at that list (`prEvent_not_settledG_le`), so the list is the same after the
commitment, and still outside the family.

* `commit_readyG_le`: two attempts, `commitBoundG`;
* **`commit_alpha_le`**: the commitment, the label's hash and the challenge: a uniform coordinate's probability, but
  for `commitBoundG` and the label's `(blocks) (N + 2^33 + 1) / 2^512`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-- **A family of inputs after a root**: of the zero capacity, an input of it determines the root, and no input of
an out-of-domain point is in it. -/
structure RootFamily (Fam : Digest320 → Common.KState320 → Prop) : Prop where
  cap : ∀ r x, Fam r x → x.2 = Common.KState320.zero.2
  root : ∀ r r' x, Fam r x → Fam r' x → r = r'
  ood : ∀ r x, Fam r x → ∀ (shape : Shape) (r' : Digest320) (b : Nat), x ≠ oodState shape r' b

theorem alphaFamily_rootFamily : RootFamily alphaFamily where
  cap := alphaFamily_cap
  root _ _ _ h h' := alphaFamily_root h h'
  ood r _ h shape r' b := by
    obtain ⟨st, hst, v, rfl⟩ := h
    exact chalState_ne_ood hst r v shape r' b

/-- **The family of a fresh root is new**: for a root drawn uniformly and written in a cache of at most `M` answers,
beside a simulator of at most `N` edges, some input is an edge or is asked at a point that holds an answer with
probability at most `(N + M + 1) / 2^320`. -/
theorem prEvent_not_readyG_le {Fam : Digest320 → Common.KState320 → Prop} (hF : RootFamily Fam) (s : RomSim)
    {N M : Nat} (hs : s.edges.length ≤ N) (c2 : RomCache) (key : Bytes) (L2 : List HFS.Domain)
    (hL : KeysWithin c2 L2) (hM : L2.length ≤ M) :
    Pr{let d ← $ᵗ Common.DigestBytes320}[¬ ReadyF s (c2.cacheQuery (.inl key) d)
        (Fam (digest320Equiv.symm d))] ≤ ((N + M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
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
  refine (prEvent_mono _ _ _ fun d hd ↦ ?_).trans ((prEvent_or_le _ _ _).trans ((add_le_add hE hK).trans ?_))
  · by_contra hc
    rw [not_or] at hc
    refine hd fun x hx ↦ ⟨?_, ?_⟩
    · exact Common.fwdLookup_eq_none_iff.mpr fun hm ↦ hc.1 ⟨x, hm, hx⟩
    · by_contra hk
      exact hc.2 ⟨_, (hL.cacheQuery (.inl key) d) _ hk, x, hx, rfl⟩
  · rw [← add_mul, one_div, div_eq_mul_inv, List.length_map, List.length_cons]
    gcongr
    push_cast
    have : (s.edges.length : ℝ≥0∞) ≤ N := by exact_mod_cast hs
    have : ((L2.length : ℕ) : ℝ≥0∞) ≤ M := by exact_mod_cast hM
    calc (s.edges.length : ℝ≥0∞) + ((L2.length : ℝ≥0∞) + 1) ≤ N + (M + 1) := by gcongr
      _ = _ := by ring

/-- **A fixed list avoids a fresh root's family and out-of-domain inputs**: each input of the list is in the family
or an input of the point with probability at most `(n + 1) / 2^320`. -/
theorem prEvent_avoid_le {Fam : Digest320 → Common.KState320 → Prop} (hF : RootFamily Fam) (shape : Shape)
    (hn : shape.n ≤ 256) (L : List Common.KState320) :
    Pr{let d ← $ᵗ Common.DigestBytes320}[∃ p ∈ L, Fam (digest320Equiv.symm d) p ∨
        ∃ b ∈ List.range shape.n, p = oodState shape (digest320Equiv.symm d) b] ≤
      L.length * (((shape.n + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) := by
  refine Common.Interactive.prEvent_exists_mem_list_le _ L _ fun p _ ↦ (prEvent_or_le _ _ _).trans ?_
  have h1 : Pr{let d ← $ᵗ Common.DigestBytes320}[Fam (digest320Equiv.symm d) p] ≤ 1 / 2 ^ 320 :=
    prEvent_subsingleton_le _ prEvent_uniform_sDigest_eq _ fun a b ha hb ↦
      digest320Equiv.symm.injective (hF.root _ _ _ ha hb)
  have h2 : Pr{let d ← $ᵗ Common.DigestBytes320}[∃ b ∈ List.range shape.n,
      p = oodState shape (digest320Equiv.symm d) b] ≤ (List.range shape.n).length * (1 / 2 ^ 320) :=
    Common.Interactive.prEvent_exists_mem_list_le _ _ (fun b d ↦ p = oodState shape (digest320Equiv.symm d) b)
      fun b hb ↦ prEvent_subsingleton_le _ prEvent_uniform_sDigest_eq _ fun a a' ha ha' ↦
        have hb' : b < 256 := (List.mem_range.mp hb).trans_le hn
        digest320Equiv.symm.injective (oodState_inj hb' hb' (ha.symm.trans ha')).1
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [List.length_range, one_div, div_eq_mul_inv]
  push_cast
  ring

/-- **The calls of `π` at new inputs of one capacity settle them, keep a family of that capacity new, and keep the
edges' answers at a list they avoid**, except with probability `coordError` for each. -/
theorem prEvent_not_settledG_le {ι : Type} (u : ι → KeccakState) (cap : Common.KCap)
    (F : Common.KState320 → Prop) (hFcap : ∀ x, F x → x.2 = cap) (hF : ∀ b, ¬ F (state320Equiv (u b)))
    (L : List Common.KState320) :
    ∀ (bs : List ι) (done : List Common.KState320) (s : RomSim) (c : RomCache),
      (bs.map fun b ↦ state320Equiv (u b)).Nodup →
      (∀ x ∈ bs.map fun b ↦ state320Equiv (u b), x.2 = cap) → (∀ b ∈ bs, state320Equiv (u b) ∉ L) →
      Ready s c (bs.map fun b ↦ state320Equiv (u b)) → Settled s done → ReadyF s c F →
      Pr{let w ← runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c}[
          ¬ (Settled w.1.2 (done ++ bs.map fun b ↦ state320Equiv (u b)) ∧ ReadyF w.1.2 w.2 F ∧
            ∀ p ∈ L, Common.forwardLookup w.1.2.edges p = Common.forwardLookup s.edges p)] ≤
        bs.length * coordError := by
  intro bs
  induction bs with
  | nil =>
    intro done s c _ _ _ _ hd hr
    rw [List.mapM_nil, runS_pure]
    refine (prEvent_eq_zero_of_forall_mem_support _ _ fun a ha ↦ ?_).le.trans zero_le
    simp only [support_pure, Set.mem_singleton_iff] at ha
    subst ha
    simpa using And.intro hd hr
  | cons b bs ih =>
    intro done s c hnd hcap hL hready hsettled hrF
    simp only [List.map_cons] at hnd hcap hready ⊢
    obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
    have hx : FreshAt s c (state320Equiv (u b)) := hready _ List.mem_cons_self
    obtain ⟨next, hdist, hnext⟩ := simStep_fresh hx
    have hrun : runS ((b :: bs).mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c =
        simStep (.forward (state320Equiv (u b))) s c >>= fun w ↦
          (fun v ↦ ((oodCoord (state320Equiv.symm w.1.1) :: v.1.1, v.1.2), v.2)) <$>
            runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) w.1.2 w.2 := by
      rw [List.mapM_cons, runS_bind, runS_map, runS_perm]
      simp only [bind_map_left, bind_pure_comp, runS_map]
    rw [hrun, (hdist.bind_left _).prEvent_eq, bind_map_left]
    refine (prEvent_bind_le_prEvent_add _ _
      (fun y : Common.KState320 ↦ y.2 = cap ∨ inK (oodCoord (state320Equiv.symm y)) = true) _
      (ε := bs.length * coordError) fun y hy ↦ ?_).trans ?_
    · rw [prEvent_map]
      have hy1 : y.2 ≠ cap := fun h ↦ hy (Or.inl h)
      obtain ⟨hr, hs⟩ := ready_settled_next hx.1 (hcap _ List.mem_cons_self) hxn
        (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx'))
        (fun x' hx' ↦ hready x' (List.mem_cons_of_mem _ hx')) hsettled (hnext y).1 (hnext y).2.1
        (hnext y).2.2 hy1 (Bool.eq_false_iff.mpr fun h ↦ hy (Or.inr h))
      have hrF' := readyF_next (hF b) (hcap _ List.mem_cons_self) hFcap hrF (hnext y).1 (hnext y).2.1
        (hnext y).2.2 hy1
      have hb : ∀ p ∈ L, Common.forwardLookup (next y).1.edges p = Common.forwardLookup s.edges p :=
        fun p hp ↦ by
          rw [(hnext y).1, forwardLookup_cons_of_ne fun e ↦ hL b List.mem_cons_self (by rw [e]; exact hp)]
      have := ih (done ++ [state320Equiv (u b)]) (next y).1 (next y).2 hnd'
        (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx')) (fun b' hb' ↦ hL b' (List.mem_cons_of_mem _ hb'))
        hr hs hrF'
      refine (prEvent_mono _ _ _ fun w hw hn ↦ hw ?_).trans this
      simp only [List.append_assoc, List.singleton_append] at hn ⊢
      exact ⟨hn.1, hn.2.1, fun p hp ↦ (hn.2.2 p hp).trans (hb p hp)⟩
    · have hp : Pr{let y ← $ᵗ Common.KState320}[
          y.2 = cap ∨ inK (oodCoord (state320Equiv.symm y)) = true] ≤ coordError :=
        (prEvent_or_le _ _ _).trans (by
          rw [coordError, add_comm]
          exact add_le_add prEvent_oodCoord_inK (prEvent_cap_eq cap))
      calc _ ≤ coordError + bs.length * coordError := add_le_add hp le_rfl
        _ = ((b :: bs).length : ℝ≥0∞) * coordError := by
          rw [List.length_cons]
          push_cast
          ring

/-- **The bound of one attempt keeping a family new and a list of `Kl` inputs out of it**: `attemptBoundF`'s terms
and the list's `Kl (n + 3) / 2^320`. -/
noncomputable def attemptBoundG (n h N Kl : Nat) : ℝ≥0∞ :=
  attemptBoundF n h N + (Kl : ℝ≥0∞) * (((n + 2 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320)

/-- **One attempt keeps a family new and a list out of it.** From states of size at most `N`, on an admitted layout,
the first attempt of the commitment makes a commitment whose root's family is not all new, or meets the list of the
state after it, with probability at most `attemptBoundG`; the list depends only on the edges' answers at it. -/
theorem attempt_readyG_le {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c)
    {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate) (pick : Pick n) (m : Vector K (2 ^ (n + 2)))
    {Fam : Digest320 → Common.KState320 → Prop} (hF : RootFamily Fam) (Lf : RomSim → List Common.KState320)
    (hLf : ∀ s s' : RomSim, (∀ p ∈ Lf s, Common.forwardLookup s'.edges p = Common.forwardLookup s.edges p) →
      Lf s' = Lf s)
    {Kl : Nat} (hK : ∀ s, (Lf s).length ≤ Kl) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m]) s c}[
        ∃ C, w.1.1 = some C ∧ ¬ (ReadyF w.1.2 w.2 (Fam C.commitment.root) ∧
          ∀ p ∈ Lf w.1.2, ¬ Fam C.commitment.root p)] ≤
      attemptBoundG n (n - 4 + logInvRate) N Kl := by
  obtain ⟨hs, L, hLN, hL⟩ := h
  obtain ⟨first, rs, hl, -⟩ := ladder_zkValid hv.zk
  have hmin : ¬ n + 2 < LeanPcs.Zk.minVariables := not_lt.2 hv.zk.2
  have hh := levelHeight_first hv.zk hl
  obtain ⟨⟨-, h2, -, -⟩, h5⟩ := hv.zk
  dsimp only at h2
  unfold LeanPcs.maxVariables at h2
  unfold Zk.minVariables at h5
  obtain ⟨k, hk⟩ : ∃ k, n - 4 + logInvRate = k + 1 := ⟨n - 5 + logInvRate, by omega⟩
  rw [hk]
  rw [hk] at hh
  simp only [lazyCommit, hmin, hl, ite_false, hh, oodPointWith_eq]
  rw [runS_bind, runS_note, pure_bind, runS_bind, runS_plantLevels, bind_map_left]
  dsimp only
  refine (prEvent_bind_le_prEvent_add _ _
    (fun t : List (Array Digest320) × RomCache ↦ ¬ (Ready s t.2
      ((List.range (n + 2)).map fun b ↦ oodState ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1) b) ∧
        ReadyF s t.2 (Fam (rootAt (k + 1) t.1)) ∧ ¬ ∃ p ∈ Lf s, Fam (rootAt (k + 1) t.1) p ∨
          ∃ b ∈ List.range (n + 2), p = oodState ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1) b)) _
    (ε := ((n + 2 : ℕ) : ℝ≥0∞) * coordError) fun t ht ↦ ?_).trans ?_
  · obtain ⟨hready, hrF, hav⟩ := not_not.mp ht
    rw [runS_bind]
    refine (prEvent_bind_le_prEvent_add _ _
      (fun w ↦ ¬ (Settled w.1.2 ([] ++ (List.range (n + 2)).map fun b ↦
          state320Equiv (oodInput ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1) b)) ∧
        ReadyF w.1.2 w.2 (Fam (rootAt (k + 1) t.1)) ∧
          ∀ p ∈ Lf s, Common.forwardLookup w.1.2.edges p = Common.forwardLookup s.edges p)) _ (ε := 0)
      fun w hw ↦ ?_).trans ?_
    · obtain ⟨hset, hrw, hlk⟩ := not_not.mp hw
      rw [List.nil_append] at hset
      obtain ⟨ys, hrun, -⟩ := runS_settled (oodInput ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1))
        (List.range (n + 2)) w.1.2 w.2 hset
      have hra : rootAt (k + 1) t.1 = (t.1.toArray.getD (k + 1) #[]).getD 0 default := rfl
      rw [hra] at hrun
      rw [runS_bind, hrun, pure_bind]
      refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hzc ↦ ?_).le
      obtain ⟨C, hC, hnr⟩ := hzc
      split_ifs at hz with hok
      · rw [runS_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp only [Option.some.injEq] at hC
        subst hC
        refine hnr ⟨hrw, ?_⟩
        rw [hLf s w.1.2 hlk]
        exact fun p hp hFp ↦ hav ⟨p, hp, Or.inl hFp⟩
      · rw [runS_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp at hC
    · rw [add_zero]
      have := prEvent_not_settledG_le (oodInput ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1))
        Common.KState320.zero.2 (Fam (rootAt (k + 1) t.1)) (hF.cap _)
        (fun b hb ↦ hF.ood _ _ hb ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1) b rfl) (Lf s)
        (List.range (n + 2)) [] s t.2
        (List.nodup_range.map_on fun b hb b' hb' e ↦ (oodState_inj
          ((List.mem_range.mp hb).trans_le (by omega))
          ((List.mem_range.mp hb').trans_le (by omega)) e).2)
        (fun x hx ↦ by obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; exact oodState_cap _ _ _)
        (fun b hb hm ↦ hav ⟨_, hm, Or.inr ⟨b, hb, rfl⟩⟩) hready
        (fun _ h ↦ absurd h List.not_mem_nil) hrF
      rw [List.length_range] at this
      exact this
  · have hroot := plantRun_root_le (N + 2 ^ (k + 1))
      (fun root c' ↦ ¬ (Ready s c' ((List.range (n + 2)).map fun b ↦
        oodState ⟨n + 2, logInvRate⟩ root b) ∧ ReadyF s c' (Fam root) ∧ ¬ ∃ p ∈ Lf s, Fam root p ∨
          ∃ b ∈ List.range (n + 2), p = oodState ⟨n + 2, logInvRate⟩ root b))
      (((n + 2 : ℕ) : ℝ≥0∞) * (((N + (N + 2 ^ (k + 1)) + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) +
        ((N + (N + 2 ^ (k + 1)) + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 + (Kl : ℝ≥0∞) * (((n + 2 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320))
      (fun c2 key L2 hL2 hM2 _ ↦ by
        refine (prEvent_mono _ _ _ fun d hd ↦ ?_).trans ((prEvent_or_le _ _ _).trans
          (add_le_add ((prEvent_or_le _ _ _).trans
            (add_le_add (prEvent_not_ready_le ⟨n + 2, logInvRate⟩ (by
              show n + 2 ≤ 256
              omega) s hs c2 key L2 hL2 hM2) (prEvent_not_readyG_le hF s hs c2 key L2 hL2 hM2)))
            ((prEvent_avoid_le hF ⟨n + 2, logInvRate⟩ (by
              show n + 2 ≤ 256
              omega) (Lf s)).trans (by gcongr; exact_mod_cast hK s))))
        rcases not_and_or.mp hd with h1 | h1
        · exact Or.inl (Or.inl h1)
        rcases not_and_or.mp h1 with h1 | h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (not_not.mp h1))
      k c L hL (by omega)
    refine (add_le_add hroot le_rfl).trans (le_of_eq ?_)
    rw [attemptBoundG, attemptBoundF, show N + (N + 2 ^ (k + 1)) + 1 = 2 * N + 2 ^ (k + 1) + 1 by omega]
    ring

/-- **The bound of two attempts keeping a family new and a list out of it.** -/
noncomputable def commitBoundG (n h N Kl : Nat) : ℝ≥0∞ :=
  attemptBoundG n h N Kl + attemptBound n h N * (attemptBoundG n h (N + 2 ^ 32) Kl + attemptBound n h (N + 2 ^ 32))

/-- **Two attempts give a commitment whose root's family is new and avoids the list**, but for `commitBoundG`. -/
theorem commit_readyG_le {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c)
    {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate) (pick : Pick n) (m₁ m₂ : Vector K (2 ^ (n + 2)))
    {Fam : Digest320 → Common.KState320 → Prop} (hF : RootFamily Fam) (Lf : RomSim → List Common.KState320)
    (hLf : ∀ s s' : RomSim, (∀ p ∈ Lf s, Common.forwardLookup s'.edges p = Common.forwardLookup s.edges p) →
      Lf s' = Lf s)
    {Kl : Nat} (hK : ∀ s, (Lf s).length ≤ Kl) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m₁, m₂]) s c}[
        w.1.1 = none ∨ ∃ C, w.1.1 = some C ∧ ¬ (ReadyF w.1.2 w.2 (Fam C.commitment.root) ∧
          ∀ p ∈ Lf w.1.2, ¬ Fam C.commitment.root p)] ≤
      commitBoundG n (n - 4 + logInvRate) N Kl := by
  classical
  rw [lazyCommit_cons lazyOps pick hv m₁ [m₂], runS_bind]
  refine (pr_bind_le_two _ _ _
    (fun w ↦ ∃ C, w.1.1 = some C ∧ ¬ (ReadyF w.1.2 w.2 (Fam C.commitment.root) ∧
      ∀ p ∈ Lf w.1.2, ¬ Fam C.commitment.root p))
    (fun w ↦ w.1.1 = none) _ fun w hw ↦ ?_).trans (add_le_add (attempt_readyG_le h hv pick m₁ hF Lf hLf hK)
      (by gcongr; exact attempt_refused_le_exact h hv pick m₁))
  split_ifs with hA hB hB
  · exact (prEvent_le_one _).trans le_self_add
  · exact (prEvent_le_one _).trans (by rw [add_zero])
  · have hsz := sized_of_mem_support_runS _ (lazyCommit_callCost hv pick m₁) h w hw
    rw [zero_add, hB]
    refine (prEvent_or_le _ _ _).trans ?_
    rw [add_comm (attemptBoundG _ _ _ _)]
    exact add_le_add (attempt_refused_le_exact hsz hv pick m₂) (attempt_readyG_le hsz hv pick m₂ hF Lf hLf hK)
  · obtain ⟨C, hC⟩ := Option.ne_none_iff_exists'.mp hB
    rw [hC]
    simp only [runS_pure]
    refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hzq ↦ ?_).le.trans zero_le
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rcases hzq with hn | ⟨C', hC', hn⟩
    · exact Option.some_ne_none _ hn
    · simp only [Option.some.injEq] at hC'
      subst hC'
      exact hA ⟨C, hC, hn⟩

/-- **`α` after a commitment of two attempts and the label's hash**: from states of size at most `N`, `α` falls in a
set as a uniform coordinate does, but for `commitBoundG` and `(blocks) (N + 2^33 + 1) / 2^512`. -/
theorem commit_alpha_le {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c) (hok : SimOk s c)
    {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate) (pick : Pick n) (m₁ m₂ : Vector K (2 ^ (n + 2)))
    (lbl : Bytes) (Bad : E → Prop) {δ : ℝ≥0∞}
    (hB : Pr{let y ← $ᵗ Common.KState320}[Bad (oodCoord (state320Equiv.symm y))] ≤ δ) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m₁, m₂] >>= fun made ↦
        Spec.Membership.Chain.initWith lazyOps.perm lbl >>= fun ch ↦
          (ch.absorbAll
            [(Spec.Membership.rootHalves (LeanPcs.digestBytes (made.getD (LazyCommitted.none n)).commitment.root)).1,
              (Spec.Membership.rootHalves
                (LeanPcs.digestBytes (made.getD (LazyCommitted.none n)).commitment.root)).2,
              (made.getD (LazyCommitted.none n)).commitment.oodValue]).sampleWith lazyOps.perm) s c}[
        Bad w.1.1.1] ≤
      commitBoundG n (n - 4 + logInvRate) N (Calls.blocks lbl.length) +
        ((Calls.blocks lbl.length : ℕ) : ℝ≥0∞) * (((N + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) + δ := by
  rw [runS_bind, add_assoc]
  refine (prEvent_bind_le_prEvent_add _ _
    (fun w ↦ ¬ ((∃ C, w.1.1 = some C ∧ ReadyF w.1.2 w.2 (alphaFamily C.commitment.root) ∧
      ∀ p ∈ labelIns w.1.2.edges lbl, ¬ alphaFamily C.commitment.root p) ∧ SimOk w.1.2 w.2 ∧
        Sized (N + 2 ^ 33) w.1.2 w.2)) _
    (ε := ((Calls.blocks lbl.length : ℕ) : ℝ≥0∞) * (((N + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) + δ)
    fun w hw ↦ ?_).trans (add_le_add ?_ le_rfl)
  · obtain ⟨⟨C, hC, hr, hpre⟩, hok', hsz⟩ := not_not.mp hw
    rw [hC, Option.getD_some]
    refine (alpha_chal_le hok' lbl C.commitment.root C.commitment.oodValue hr hpre Bad hB).trans ?_
    gcongr
    · exact le_rfl
    · exact hsz.1
  · refine (prEvent_le_of_support _ _ _ fun w hws hn ↦ ?_).trans
      (commit_readyG_le h hv pick m₁ m₂ alphaFamily_rootFamily (fun s ↦ labelIns s.edges lbl)
        (fun s s' hl ↦ preIns_congr _ _ _ hl) (fun s ↦ length_preIns_le _ _ _ _))
    by_contra hg
    refine hn ⟨?_, simOk_of_mem_support_runS _ hok w hws,
      sized_of_mem_support_runS _ (Membership.Zk.Compose.lazyCommit_two_cost hv pick m₁ m₂) h w hws⟩
    rcases hC : w.1.1 with _ | C
    · exact absurd (Or.inl hC) hg
    · refine ⟨C, rfl, ?_⟩
      by_contra hn'
      exact hg (Or.inr ⟨C, hC, hn'⟩)

/-- info: 'LeanPcs.Zk.Masked.commit_alpha_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms commit_alpha_le

end LeanPcs.Zk.Masked

end
