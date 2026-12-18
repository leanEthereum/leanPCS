-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): `IdealPreFacts` (`SimCoinsGrind.lean`), the three facts of the
-- simulated commitment's ideal run, from `PhaseGoodTree`'s tree (`treeF`), `PhaseGoodIdeal`'s out-of-domain block
-- (`prEvent_oodF_ideal`) and `PlainZkTable/CoinsAltZ.lean`'s claim bytes (`root_of_firstBlock`,
-- `firstBlock_ne_oodX`, here for claims of any length).
import ZK5End.SimCoinsGrind
import PlainZkTable.CoinsAltZ

/-!
# The simulated commitment's ideal run: `IdealPreFacts`

In the ideal run of `simPreF μ` (`interpI`: tracked queries answered by independent uniform states) from
`(E₀, [])`, the level-0 chain answers are coins (no edge), the tree's levels add `2^height μ − 1` edges, the
out-of-domain point `μ` (`Adds`), and no edge is programmed. The root is the digest of the tree's top answer `y`,
a uniform state drawn after every input of the run but the out-of-domain ones (`topRoot`, `prEvent_treeF_root`).

* **The claim's first block** (`RootIn`): its bytes `2 … 33` are the root's (`rootIn_unique`), its byte `0` the
  version `1`, never an out-of-domain input's `108` (`not_rootIn_oodX`), for claims of any length (one block,
  padded, under `136` bytes; else the first `136` bytes). So for a fixed input `x`,
  `Pr_y[RootIn x (digestOf y)] ≤ pmax = 2^-192` (`prEvent_rootIn`).
* **`idealPreFacts`**: `IdealPreFacts μ (εrootPre μ)` for `1 ≤ height μ`,
  **`εrootPre μ Qpre = (Qpre + 2^height μ) · pmax`**: at most `Qpre` edges of `E₀`, `2^height μ − 1` of the tree and
  the top call's own input are fixed before `y`; the out-of-domain point is `iidE μ` (`expect_iidE_zf`: uniform
  points of `Fin 1 → Fin μ → E`, so `E[avgL g z] = avgZL g`).
* At `W` and `T`: **`idealPreFacts_W`** (`εrootPre 26 Qpre = (Qpre + 2^21) · 2^-192`), **`idealPreFacts_T`**
  (`(Qpre + 2^23) · 2^-192`); **`coreGrind_of_rest`**: `coreGrind_of` with the facts discharged.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore PcsQuotient.EndToEnd
open PcsQuotient.EndToEnd.FProg (interpWith interpWith_bind)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### The first block of a claim -/

theorem elementBytes_len' (x : E) : (elementBytes x).length = 24 := by
  simp [elementBytes, Transcript.beBytes, LeanVM.Rpm.wordBytes_len]

theorem claimBytes_len_ge (c : Commitment) (claim : Claim) : 82 ≤ (pcsClaimBytes c claim).length := by
  simp only [pcsClaimBytes, List.length_append, List.length_cons, List.length_nil, digestBytes_len,
    elementBytes_len']
  omega

/-- **The first block's byte `k`** (`k < 136`) is the message's. -/
theorem firstBlock_bytes (d : List UInt8) (k : ℕ) (hk : k < d.length) (hk' : k < 136) :
    ∃ b : List UInt8, Zk5FS.firstBlock d = blockIn zeroSt b ∧ b.getD k 0 = d.getD k 0 := by
  unfold Zk5FS.firstBlock
  split_ifs with h0
  · refine ⟨padBlock d, rfl, padBlock_getD d k hk ?_⟩
    simp [rate] at h0
    omega
  · refine ⟨d.take rate, rfl, ?_⟩
    simp [List.getD_eq_getElem?_getD, rate, hk']

theorem firstBlock_eq_getD {d d' : List UInt8} (h : Zk5FS.firstBlock d = Zk5FS.firstBlock d') (k : ℕ)
    (hk : k < d.length) (hk' : k < d'.length) (h136 : k < 136) : d.getD k 0 = d'.getD k 0 := by
  obtain ⟨b, hb, hbk⟩ := firstBlock_bytes d k hk h136
  obtain ⟨b', hb', hbk'⟩ := firstBlock_bytes d' k hk' h136
  rw [← hbk, ← hbk']
  exact blockIn_zero_bytes (hb.symm.trans (h.trans hb')) k h136

/-- **A first block of a claim determines the root.** -/
theorem rootIn_unique {x : KeccakState} {r r' : Digest} (h : RootIn x r) (h' : RootIn x r') : r = r' := by
  obtain ⟨a, claim, ha⟩ := h
  obtain ⟨a', claim', ha'⟩ := h'
  have he := ha.trans ha'.symm
  apply digestBytes_injective
  refine list_ext_getD (by rw [digestBytes_len, digestBytes_len]) fun k hk ↦ ?_
  rw [digestBytes_len] at hk
  have h1 := claimBytes_len_ge ⟨r, a⟩ claim
  have h2 := claimBytes_len_ge ⟨r', a'⟩ claim'
  have hb := firstBlock_eq_getD he (k + 2) (by omega) (by omega) (by omega)
  simpa [pcsClaimBytes, List.getElem?_append_right, List.getElem?_append_left, digestBytes_len, hk,
    List.getD_eq_getElem?_getD] using hb

/-- **An out-of-domain input is no first block of a claim.** -/
theorem not_rootIn_oodX (n : ℕ) (r : Digest) (j : ℕ) (root : Digest) : ¬ RootIn (oodX n r j) root := by
  rintro ⟨a, claim, he⟩
  have hl := claimBytes_len_ge ⟨root, a⟩ claim
  obtain ⟨b, hb, hbk⟩ := firstBlock_bytes (pcsClaimBytes ⟨root, a⟩ claim) 0 (by omega) (by norm_num)
  rw [hb, oodX] at he
  have h0 := blockIn_zero_bytes he 0 (by norm_num)
  rw [padBlock_getD _ 0 (by rw [oodInput_len]; norm_num) (by rw [oodInput_len]; norm_num), hbk] at h0
  have hO : oodTag.getD 0 0 = 108 := by decide +kernel
  have hL : 0 < oodTag.length := by decide +kernel
  have h1 : (oodInput n r j).getD 0 0 = 108 := by
    rw [← hO]; unfold oodInput
    simp only [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left hL]
  rw [h1] at h0
  simp [pcsClaimBytes, pcsVersion] at h0

/-- **A fixed input is a first block of a claim on the digest of a uniform state** with probability at most
`pmax`. -/
theorem prEvent_rootIn (x : KeccakState) : Pr{let y ← uState}[RootIn x (digestOf y)] ≤ pmax := by
  by_cases hx : ∃ r, RootIn x r
  · obtain ⟨r, hr⟩ := hx
    exact (prEvent_mono _ _ _ fun y hy ↦ rootIn_unique hy hr).trans
      (V5zCore.PlainZkTable.CoinsAlt.prEvent_digestOf r)
  · rw [(prEvent_eq_zero_iff _ _).2 fun y _ h ↦ hx ⟨_, h⟩]
    exact zero_le

/-! ### Runs that add few edges -/

section Adds

variable {A : Type}

/-- **`m` keeps the extra component and adds at most `n` edges, each new one's input in `I`.** -/
def Adds {γ : Type} (m : StateT (Edges × A) ProbComp γ) (I : KeccakState → Prop) (n : ℕ) : Prop :=
  ∀ s, ∀ p ∈ support (m.run s), p.2.2 = s.2 ∧ p.2.1.length ≤ s.1.length + n ∧ ∀ e ∈ p.2.1, e ∈ s.1 ∨ I e.1

variable {γ δ : Type} {I : KeccakState → Prop}

theorem adds_pure (b : γ) : Adds (A := A) (pure b) I 0 := fun s p hp ↦ by
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  exact ⟨rfl, by simp, fun e he ↦ Or.inl he⟩

theorem adds_fix {m : StateT (Edges × A) ProbComp γ} (h : ∀ s, ∀ p ∈ support (m.run s), p.2 = s) :
    Adds m I 0 := fun s p hp ↦ by
  have := h s p hp
  rw [this]
  exact ⟨rfl, by simp, fun e he ↦ Or.inl he⟩

theorem Adds.mono {m : StateT (Edges × A) ProbComp γ} {I' : KeccakState → Prop} {n n' : ℕ} (h : Adds m I n)
    (hI : ∀ x, I x → I' x) (hn : n ≤ n') : Adds m I' n' := fun s p hp ↦ by
  obtain ⟨h1, h2, h3⟩ := h s p hp
  refine ⟨h1, by omega, fun e he ↦ ?_⟩
  rcases h3 e he with h | h
  · exact Or.inl h
  · exact Or.inr (hI _ h)

theorem Adds.bind {m : StateT (Edges × A) ProbComp γ} {k : γ → StateT (Edges × A) ProbComp δ} {a c : ℕ}
    (hm : Adds m I a) (hk : ∀ b, Adds (k b) I c) : Adds (m >>= k) I (a + c) := fun s p hp ↦ by
  rw [StateT.run_bind, mem_support_bind_iff] at hp
  obtain ⟨q, hq, hp⟩ := hp
  obtain ⟨h1, l1, e1⟩ := hm s q hq
  obtain ⟨h2, l2, e2⟩ := hk q.1 q.2 p hp
  refine ⟨h2.trans h1, by omega, fun e he ↦ ?_⟩
  rcases e2 e he with h | h
  · exact e1 e h
  · exact Or.inr h

theorem adds_edgePerm (x : KeccakState) : Adds (A := A) (edgePerm x) (· = x) 1 := fun s p hp ↦ by
  rw [edgePerm_run] at hp
  cases h : forwardLookup s.1 x with
  | some y =>
    simp only [lazy_run_some h, map_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨rfl, by simp, fun e he ↦ Or.inl he⟩
  | none =>
    simp only [lazy_run_none h, Functor.map_map, support_map, Set.mem_image] at hp
    obtain ⟨y, -, rfl⟩ := hp
    refine ⟨rfl, by simp, fun e he ↦ ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact Or.inr rfl
    · exact Or.inl he

theorem idealPerm_run (x : KeccakState) (s : Edges × A) :
    (idealPerm x).run s = (fun y ↦ (y, ((x, y) :: s.1, s.2))) <$> uState := rfl

theorem adds_idealPerm (x : KeccakState) : Adds (A := A) (idealPerm x) (· = x) 1 := fun s p hp ↦ by
  rw [idealPerm_run, support_map] at hp
  obtain ⟨y, -, rfl⟩ := hp
  refine ⟨rfl, by simp, fun e he ↦ ?_⟩
  rcases List.mem_cons.1 he with rfl | he
  · exact Or.inr rfl
  · exact Or.inl he

/-- **The first `n` parents add at most `n` edges.** -/
theorem adds_parentsM (level : Array Digest) : ∀ n : ℕ,
    Adds (A := A) (parentsM edgePerm level n) (fun _ ↦ True) n
  | 0 => by
    rw [parentsM_zero]
    exact adds_pure _
  | n + 1 => by
    rw [parentsM_succ, keccak_pair_edge]
    refine ((adds_parentsM level n).bind fun up ↦
      (((adds_edgePerm _).mono (fun _ _ ↦ trivial) le_rfl).bind fun y ↦ adds_pure _).bind fun d ↦
        adds_pure _).mono (fun _ h ↦ h) (by omega)

theorem interpI_treeF_succ (k : ℕ) (level : Array Digest) :
    interpI (treeF (A := A) (k + 1) level) = parentsM edgePerm level (2 ^ k - 1) >>= fun up ↦
      idealPerm (pairX level (2 ^ k - 1)) >>= fun y ↦
        interpI (treeF k (up.push (digestOf y))) >>= fun rest ↦ pure (level :: rest) := by
  simp only [treeF, interpWith, interpWith_bind]

theorem interpI_treeF_zero (level : Array Digest) : interpI (treeF (A := A) 0 level) = pure [level] := rfl

/-- **The tree from a level of `2^k` nodes adds at most `2^k − 1` edges.** -/
theorem adds_treeF : ∀ (k : ℕ) (level : Array Digest),
    Adds (A := A) (interpI (treeF k level)) (fun _ ↦ True) (2 ^ k - 1)
  | 0, level => by
    rw [interpI_treeF_zero]
    exact (adds_pure _).mono (fun _ h ↦ h) (Nat.zero_le _)
  | k + 1, level => by
    rw [interpI_treeF_succ]
    have hk := Nat.one_le_two_pow (n := k)
    refine ((adds_parentsM level _).bind fun up ↦
      ((adds_idealPerm _).mono (fun _ _ ↦ trivial) le_rfl).bind fun y ↦
        (adds_treeF k _).bind fun rest ↦ adds_pure _).mono (fun _ h ↦ h) ?_
    rw [pow_succ]
    omega

/-- **The ideal run of tracked one-query coordinates** adds one edge a coordinate, at its input. -/
theorem adds_listF {β : Type} (X : ℕ → KeccakState) (G : KeccakState → β) : ∀ l : List ℕ,
    Adds (A := A) (interpI (listF l fun j ↦ FProg.q (X j) fun y ↦ .ret (G y))) (fun x ↦ ∃ j, x = X j) l.length
  | [] => adds_pure _
  | j :: l => by
    have he : interpI (A := A) (listF (j :: l) fun j ↦ FProg.q (X j) fun y ↦ .ret (G y)) =
        (idealPerm (X j) >>= fun y ↦ pure (G y)) >>= fun c ↦
          interpI (listF l fun j ↦ FProg.q (X j) fun y ↦ .ret (G y)) >>= fun cs ↦ pure (c :: cs) := by
      simp only [listF, interpWith_bind, interpWith]
    rw [he]
    refine ((((adds_idealPerm _).mono (fun x hx ↦ ⟨j, hx⟩) le_rfl).bind fun y ↦ adds_pure _).bind fun c ↦
      (adds_listF X G l).bind fun cs ↦ adds_pure _).mono (fun _ h ↦ h) ?_
    simp only [List.length_cons]
    omega

/-- **The out-of-domain block adds at most `n` edges, at its inputs.** -/
theorem adds_oodF (n : ℕ) (r : Digest) :
    Adds (A := A) (interpI (oodF n r)) (fun x ↦ ∃ j, x = oodX n r j) n := by
  rw [oodF_eq]
  have := adds_listF (A := A) (oodX n r) (fun y ↦ laneE (digestOf y)) (List.range n)
  rwa [List.length_range] at this

end Adds

/-! ### Events and expectations through a run -/

section Run

variable {σ β γ : Type}

theorem prEvent_runBind_le (m : StateT σ ProbComp β) (g : β → StateT σ ProbComp γ) (s : σ) (Q : γ × σ → Prop)
    (ε : ℝ≥0∞) (h : ∀ p ∈ support (m.run s), Pr{let o ← (g p.1).run p.2}[Q o] ≤ ε) :
    Pr{let o ← (m >>= g).run s}[Q o] ≤ ε := by
  rw [StateT.run_bind, prEvent_bind_eq_tsum]
  exact wavg_le _ _ _ h

/-- **An event after a prefix, paid by the prefix's output and state.** -/
theorem prEvent_runBind_pull (m : StateT σ ProbComp β) (g : β → StateT σ ProbComp γ) (s : σ)
    (Q : γ × σ → Prop) (R : β × σ → Prop)
    (h : ∀ p ∈ support (m.run s), ∀ o ∈ support ((g p.1).run p.2), Q o → R p) :
    Pr{let o ← (m >>= g).run s}[Q o] ≤ Pr{let p ← m.run s}[R p] := by
  classical
  rw [StateT.run_bind, prEvent_bind_eq_tsum, ← tsum_ind (m.run s) R]
  refine ENNReal.tsum_le_tsum fun p ↦ ?_
  by_cases hp : p ∈ support (m.run s)
  · refine mul_le_mul' le_rfl ?_
    split_ifs with hr
    · exact prEvent_le_one _
    · exact le_of_eq ((prEvent_eq_zero_iff _ _).2 fun o ho hq ↦ hr (h p hp o ho hq))
  · rw [prEvent_eq_zero_of_not_mem_support _ hp, zero_mul, zero_mul]

theorem expect_runBind_le (m : StateT σ ProbComp β) (k : β → StateT σ ProbComp γ) (F : γ × σ → ℝ≥0∞)
    (c : ℝ≥0∞) (s : σ) (h : ∀ p ∈ support (m.run s), expect ((k p.1).run p.2) F ≤ c) :
    expect ((m >>= k).run s) F ≤ c := by
  rw [StateT.run_bind]
  exact expect_bind_le_const _ _ _ _ h

end Run

/-! ### The root is fresh -/

section Root

variable {A : Type}

/-- The node of level `k` at position `0` (`rootOf μ = topRoot (height μ)`). -/
def topRoot (k : ℕ) (levels : List (Array Digest)) : Digest := (levels.toArray.getD k #[]).getD 0 default

theorem topRoot_cons (k : ℕ) (a : Array Digest) (l : List (Array Digest)) :
    topRoot (k + 1) (a :: l) = topRoot k l := by
  simp [topRoot, Array.getD_eq_getD_getElem?]

theorem prEvent_idealPerm_le (x : KeccakState) (s : Edges × A) :
    Pr{let q ← (idealPerm x).run s}[∃ e ∈ q.2.1, RootIn e.1 (digestOf q.1)] ≤ ((s.1.length + 1 : ℕ) : ℝ≥0∞) * pmax := by
  rw [idealPerm_run, prEvent_map]
  have hmono : ∀ y : KeccakState, (∃ e ∈ (x, y) :: s.1, RootIn e.1 (digestOf y)) →
      ∃ z ∈ x :: s.1.map Prod.fst, RootIn z (digestOf y) := by
    intro y hy
    obtain ⟨e, he, hr⟩ := hy
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨x, List.mem_cons_self, hr⟩
    · exact ⟨e.1, List.mem_cons_of_mem _ (List.mem_map_of_mem he), hr⟩
  refine (prEvent_mono _ _ _ fun y hy ↦ hmono y hy).trans ?_
  refine (V5zCore.PlainZkTable.CoinsAlt.prEvent_exists_mem_le uState (fun y z ↦ RootIn z (digestOf y)) pmax
    prEvent_rootIn _).trans (le_of_eq ?_)
  simp

/-- The tree from a level of two nodes: its root is the top answer's digest. -/
theorem prEvent_treeF_root_one (level : Array Digest) (s : Edges × A) :
    Pr{let o ← (interpI (treeF (A := A) 1 level)).run s}[∃ e ∈ o.2.1, RootIn e.1 (topRoot 1 o.1)] ≤
      ((s.1.length + 2 : ℕ) : ℝ≥0∞) * pmax := by
  rw [interpI_treeF_succ]
  refine prEvent_runBind_le _ _ _ _ _ fun p hp ↦ ?_
  have hsz : p.1.size = 2 ^ 0 - 1 := size_parentsM level _ s p hp
  have h0 : p.1 = #[] := Array.eq_empty_of_size_eq_zero (by rw [hsz]; rfl)
  obtain ⟨-, hl, -⟩ := adds_parentsM (A := A) level _ s p hp
  have hpull := prEvent_runBind_pull (idealPerm (A := A) (pairX level (2 ^ 0 - 1)))
    (fun y ↦ interpI (treeF (A := A) 0 (p.1.push (digestOf y))) >>= fun rest ↦ pure (level :: rest)) p.2
    (fun o ↦ ∃ e ∈ o.2.1, RootIn e.1 (topRoot 1 o.1)) (fun q ↦ ∃ e ∈ q.2.1, RootIn e.1 (digestOf q.1))
    (fun q _ o ho hQ ↦ by
      rw [interpI_treeF_zero, pure_bind, StateT.run_pure, support_pure, Set.mem_singleton_iff] at ho
      subst ho
      obtain ⟨e, he, hr⟩ := hQ
      refine ⟨e, he, ?_⟩
      rw [topRoot_cons, h0] at hr
      simpa [topRoot, Array.getD_eq_getD_getElem?] using hr)
  refine hpull.trans ?_
  have h2 := prEvent_idealPerm_le (A := A) (pairX level (2 ^ 0 - 1)) p.2
  refine h2.trans ?_
  have hl' : p.2.1.length ≤ s.1.length := by
    have : 2 ^ 0 - 1 = 0 := rfl
    omega
  exact mul_le_mul' (by exact_mod_cast (by omega : p.2.1.length + 1 ≤ s.1.length + 2)) le_rfl

/-- One level more. -/
theorem prEvent_treeF_root_succ (k : ℕ) (level : Array Digest) (s : Edges × A)
    (ih : ∀ (level' : Array Digest) (s' : Edges × A),
      Pr{let o ← (interpI (treeF (A := A) (k + 1) level')).run s'}[∃ e ∈ o.2.1, RootIn e.1 (topRoot (k + 1) o.1)] ≤
        ((s'.1.length + 2 ^ (k + 1) : ℕ) : ℝ≥0∞) * pmax) :
    Pr{let o ← (interpI (treeF (A := A) (k + 2) level)).run s}[∃ e ∈ o.2.1, RootIn e.1 (topRoot (k + 2) o.1)] ≤
      ((s.1.length + 2 ^ (k + 2) : ℕ) : ℝ≥0∞) * pmax := by
  rw [interpI_treeF_succ]
  refine prEvent_runBind_le _ _ _ _ _ fun p hp ↦ ?_
  obtain ⟨-, hl, -⟩ := adds_parentsM (A := A) level _ s p hp
  refine prEvent_runBind_le _ _ _ _ _ fun q hq ↦ ?_
  obtain ⟨-, hl', -⟩ := adds_idealPerm (A := A) _ p.2 q hq
  refine (prEvent_runBind_pull _ _ _ _ (fun o ↦ ∃ e ∈ o.2.1, RootIn e.1 (topRoot (k + 1) o.1))
    fun r _ o ho hQ ↦ ?_).trans ((ih _ q.2).trans ?_)
  · rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    obtain ⟨e, he, hr⟩ := hQ
    exact ⟨e, he, by rwa [topRoot_cons] at hr⟩
  · have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
    have h1 := Nat.one_le_two_pow (n := k + 1)
    exact mul_le_mul' (by exact_mod_cast (by omega : q.2.1.length + 2 ^ (k + 1) ≤ s.1.length + 2 ^ (k + 2)))
      le_rfl

/-- **The tree's root is fresh in the tree's run**: no edge's input, of the edges before nor of the tree's, is a
first block of a claim on it, but with probability `(|s| + 2^(k+1)) · pmax`. -/
theorem prEvent_treeF_root : ∀ (k : ℕ) (level : Array Digest) (s : Edges × A),
    Pr{let o ← (interpI (treeF (A := A) (k + 1) level)).run s}[∃ e ∈ o.2.1, RootIn e.1 (topRoot (k + 1) o.1)] ≤
      ((s.1.length + 2 ^ (k + 1) : ℕ) : ℝ≥0∞) * pmax
  | 0, level, s => prEvent_treeF_root_one level s
  | k + 1, level, s => prEvent_treeF_root_succ k level s (prEvent_treeF_root k)

end Root

/-! ### The out-of-domain point is uniform -/

theorem κE_eq : κE = ((2 : ℝ≥0∞) ^ 192)⁻¹ := pmax_eq

theorem inv_card_zl (n : ℕ) : ((Fintype.card (Fin 1 → Fin n → E) : ℕ) : ℝ≥0∞)⁻¹ = κE ^ n := by
  have hE : Fintype.card E = 2 ^ 192 := by convert LeanVM.Protocol.card_E
  have hE' : ((Fintype.card E : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 192 := by
    rw [hE, Nat.cast_pow, Nat.cast_ofNat]
  have hc : ((Fintype.card (Fin 1 → Fin n → E) : ℕ) : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ 192) ^ n := by
    simp only [Fintype.card_fun, Fintype.card_fin, pow_one, Nat.cast_pow, hE']
  rw [hc, κE_eq, ENNReal.inv_pow]

/-- **`n` uniform elements as a point of `Fin 1 → Fin n → E`**: the average over all points. -/
theorem expect_iidE_zf {n : ℕ} (G : (Fin 1 → Fin n → E) → ℝ≥0∞) :
    expect (iidE n) (fun z ↦ G (zf z)) = (∑ w, G w) * ((Fintype.card (Fin 1 → Fin n → E) : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [show (fun z ↦ G (zf z)) = G ∘ zf from rfl, ← expect_map, expect_def, tsum_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [inv_card_zl, mul_comm]
  congr 1
  rw [prEvent_map]
  have key : ∀ f : Fin n → E, zf (n := n) (List.ofFn f) = w ↔ f = w 0 := by
    intro f
    have hz : zf (n := n) (List.ofFn f) = fun _ ↦ f := by
      funext _ i
      simp [zf, List.getD_eq_getElem?_getD]
    rw [hz]
    constructor
    · rintro rfl
      rfl
    · rintro rfl
      funext a
      rw [Subsingleton.elim a 0]
  rw [show iidE n = (List.range n).mapM fun _ ↦ eDist from rfl,
    V5z.MaskUniform.prEvent_mapM_card eDist κE prEvent_eDist n]
  simp only [key, Finset.filter_eq', Finset.mem_univ, ite_true, Finset.card_singleton, Nat.cast_one, mul_one]

/-- **The average of `avgL g` at uniform points is `avgZL g`.** -/
theorem expect_iidE_avgL {n : ℕ} (g : (Fin 1 → Fin n → E) → E → ℝ≥0∞) :
    expect (iidE n) (avgL g) = avgZL g := by
  have h := expect_iidE_zf (n := n) fun w ↦ (∑ lam, g w lam) / Fintype.card E
  rw [show (fun z ↦ (fun w ↦ (∑ lam, g w lam) / (Fintype.card E : ℝ≥0∞)) (zf z)) = avgL g from rfl] at h
  rw [h, avgZL]
  simp only [div_eq_mul_inv]
  have hZ : ((Fintype.card (Fin 1 → Fin n → E) : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hE : ((Fintype.card E : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  rw [ENNReal.mul_inv (Or.inl hZ) (Or.inr hE), ← Finset.sum_mul]
  ring

theorem expect_oodF_bind {A β : Type} (n : ℕ) (r : Digest) (s : Edges × A) (f : List E → β) (F : β → ℝ≥0∞) :
    expect ((interpI (oodF (A := A) n r) >>= fun z ↦ pure (f z)).run s) (fun p ↦ F p.1) =
      expect (iidE n) (fun z ↦ F (f z)) := by
  have hm : (interpI (oodF (A := A) n r) >>= fun z ↦ pure (f z) : StateT (Edges × A) ProbComp β) =
      f <$> interpI (oodF n r) := by
    rw [map_eq_bind_pure_comp]
    rfl
  rw [hm, StateT.run_map, expect_map,
    show (fun p : β × (Edges × A) ↦ F p.1) ∘ (fun a : List E × (Edges × A) ↦ (f a.1, a.2)) =
      (fun z ↦ F (f z)) ∘ Prod.fst from rfl, ← expect_map]
  unfold expect
  refine tsum_congr fun z ↦ ?_
  have h := prEvent_oodF_ideal (A := A) n r s (fun w ↦ w = z)
  rw [prEvent_map, h]

/-! ### The three facts -/

/-- **The root's cost**: `(Qpre + 2^height μ) · pmax`. -/
def εrootPre (μ Qpre : ℕ) : ℝ≥0∞ := ((Qpre + 2 ^ height μ : ℕ) : ℝ≥0∞) * pmax

theorem interpI_simPreF (μ : ℕ) :
    interpI (simPreF (A := PermutationEdges KeccakState) μ) =
      simulateQ edgeOracle (leafList (2 ^ height μ - 1)) >>= fun pre ↦
        simulateQ edgeOracle leafStates >>= fun u ↦
          interpI (treeF (height μ) (V5z.digestsOf ((pre ++ [u]).map List.toArray).toArray)) >>= fun levels ↦
            interpI (oodF μ (V5z.rootOf μ levels)) >>= fun z ↦
              pure (⟨((pre ++ [u]).map List.toArray).toArray, levels, V5z.rootOf μ levels, z⟩ : SimPre) := by
  simp only [simPreF, interpWith, interpWith_bind]

/-- **(i)** The ideal run adds at most `2^height μ + μ` edges and programs none. -/
theorem idealPre_support (μ : ℕ) (E₀ : Edges) :
    ∀ p ∈ support (idealPre μ E₀), p.2.1.length ≤ E₀.length + 2 ^ height μ + μ ∧ p.2.2 = [] := by
  intro p hp
  have hA : Adds (interpI (simPreF (A := PermutationEdges KeccakState) μ)) (fun _ ↦ True)
      (0 + (0 + (2 ^ height μ - 1 + (μ + 0)))) := by
    rw [interpI_simPreF]
    exact (adds_fix fun s p hp ↦ (mem_leafList hp).1).bind fun pre ↦
      (adds_fix fun s p hp ↦ mem_indep indep_leafStates hp).bind fun u ↦
        (adds_treeF _ _).bind fun levels ↦
          ((adds_oodF μ _).mono (fun _ _ ↦ trivial) le_rfl).bind fun z ↦ adds_pure _
  obtain ⟨h2, hl, -⟩ := hA _ p hp
  have h1 := Nat.one_le_two_pow (n := height μ)
  change p.2.1.length ≤ E₀.length + _ at hl
  exact ⟨by omega, h2⟩

/-- **(ii)** The root is fresh but with probability `(|E₀| + 2^height μ) · pmax`. -/
theorem prEvent_idealPre_root (μ : ℕ) (hh : 1 ≤ height μ) (E₀ : Edges) :
    Pr{let p ← idealPre μ E₀}[¬ RootFresh p.2.1 p.1.root] ≤ εrootPre μ E₀.length := by
  obtain ⟨h', hh'⟩ : ∃ h', height μ = h' + 1 := ⟨height μ - 1, by omega⟩
  unfold idealPre
  rw [interpI_simPreF]
  refine prEvent_runBind_le _ _ _ _ _ fun pp hpp ↦ ?_
  have hs0 := (mem_leafList hpp).1
  refine prEvent_runBind_le _ _ _ _ _ fun pu hpu ↦ ?_
  have hs1 := mem_indep indep_leafStates hpu
  refine (prEvent_runBind_pull _ _ _ _ (fun q ↦ ∃ e ∈ q.2.1, RootIn e.1 (V5z.rootOf μ q.1))
    fun q _ o ho hQ ↦ ?_).trans ?_
  · rw [StateT.run_bind, mem_support_bind_iff] at ho
    obtain ⟨r, hr, ho⟩ := ho
    rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    obtain ⟨-, -, he⟩ := adds_oodF μ _ q.2 r hr
    simp only [RootFresh, not_forall, not_not] at hQ
    obtain ⟨e, hmem, hroot⟩ := hQ
    rcases he e hmem with h | ⟨j, hj⟩
    · exact ⟨e, h, hroot⟩
    · rw [hj] at hroot
      exact absurd hroot (not_rootIn_oodX _ _ _ _)
  · have ht := prEvent_treeF_root (A := PermutationEdges KeccakState) h'
      (V5z.digestsOf ((pp.1 ++ [pu.1]).map List.toArray).toArray) pu.2
    rw [← hh'] at ht
    refine ht.trans ?_
    rw [hs1, hs0, εrootPre]

/-- **(iii)** The out-of-domain point's average of `avgL g` is `avgZL g`. -/
theorem expect_idealPre_avgL (μ : ℕ) (E₀ : Edges) (g : (Fin 1 → Fin μ → E) → E → ℝ≥0∞) :
    expect (idealPre μ E₀) (fun p ↦ avgL g p.1.z) ≤ avgZL g := by
  unfold idealPre
  rw [interpI_simPreF]
  refine expect_runBind_le _ _ _ _ _ fun pp _ ↦ ?_
  refine expect_runBind_le _ _ _ _ _ fun pu _ ↦ ?_
  refine expect_runBind_le _ _ _ _ _ fun q _ ↦ ?_
  refine le_of_eq ((expect_oodF_bind μ _ q.2 _ (fun w : SimPre ↦ avgL g w.z)).trans ?_)
  exact expect_iidE_avgL g

/-- **`IdealPreFacts`**, with `εroot Qpre = (Qpre + 2^height μ) · pmax`. -/
theorem idealPreFacts (μ : ℕ) (hh : 1 ≤ height μ) : IdealPreFacts μ (εrootPre μ) := by
  refine ⟨fun E₀ ↦ idealPre_support μ E₀, fun Qpre E₀ hE ↦ (prEvent_idealPre_root μ hh E₀).trans ?_,
    fun E₀ g _ ↦ expect_idealPre_avgL μ E₀ g⟩
  unfold εrootPre
  gcongr

theorem εrootPre_W (Qpre : ℕ) : εrootPre wLayout.n Qpre = ((Qpre + 2 ^ 21 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 192)⁻¹ := by
  rw [εrootPre, show wLayout.n = 26 from rfl, height_26, pmax_eq]

theorem εrootPre_T (Qpre : ℕ) : εrootPre tLayout.n Qpre = ((Qpre + 2 ^ 23 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 192)⁻¹ := by
  rw [εrootPre, show tLayout.n = 28 from rfl, height_28, pmax_eq]

/-- **`W`'s facts** (`μ = 26`, `height 21`). -/
theorem idealPreFacts_W : IdealPreFacts wLayout.n (εrootPre wLayout.n) :=
  idealPreFacts _ (by rw [show wLayout.n = 26 from rfl, height_26]; omega)

/-- **`T`'s facts** (`μ = 28`, `height 23`). -/
theorem idealPreFacts_T : IdealPreFacts tLayout.n (εrootPre tLayout.n) :=
  idealPreFacts _ (by rw [show tLayout.n = 28 from rfl, height_28]; omega)

/-- **The grinding core from the run after the commitment alone.** -/
theorem coreGrind_of_rest (L : V5zCore.Layout) (hh : 1 ≤ height L.n) (hn : L.n ≤ 256) {εr : ℕ → ℕ → ℝ≥0∞}
    (hR : RestGrind L εr) :
    CoreGrind L (fun Q Qpre ↦ εz L.n Qpre + εrootPre L.n Qpre + εr Q (Qpre + 2 ^ height L.n + L.n)) :=
  coreGrind_of L hh hn hR (idealPreFacts L.n hh)

end

end V5z.StepWT

/-- info: 'V5z.StepWT.idealPreFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.idealPreFacts

/-- info: 'V5z.StepWT.idealPreFacts_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.idealPreFacts_W

/-- info: 'V5z.StepWT.idealPreFacts_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.idealPreFacts_T

/-- info: 'V5z.StepWT.coreGrind_of_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.coreGrind_of_rest
