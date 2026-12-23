-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsCore`). The edge counts follow
-- `formal/EndToEnd/ZK/PcsAdds.lean`'s `AddsS`; the rows' widths are `E2ECompleteness`'s `WordsLE`.
import PlainZkTable.CoinsAltFront

/-!
# Sizes and queues along the runs of `coinsC`

* **`HI P a Q`**: every ideal run of `P` adds at most `a` edges and returns a value with `Q` (`HS` for a step, run
  for real). Through `ret`, binds, steps, tracked queries (`idealPerm` records one edge), absorbs.
* **`hI_midC`**: the ideal run of `midC` adds at most `Mmid n m` edges (`m` the claim point's length), leaves two
  scalars waiting after the lane rounds, and returns `n − 7` lower levels of level 1's tree; `Mmid_le`:
  `Mmid n m ≤ 2^26` at `n, m ≤ 28`.
* **`hS_pre`**: level 0's leaf digests then its lower levels, from no edge, run for real: `n − 6` lower levels and at
  most `2^(n−3) + 2^(n−5)` edges.
* **`postC_eq`**: with two scalars waiting, `postC` is `tailC` from the sponge with the root's halves appended
  (absorbs are pure); **`prEvent_postInput`**: that sponge's first input has mass at most `2^-192` in level 1's top
  answer (`tree1_root`: the root is its digest; the halves sit in lanes `8 … 15`).
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open E2ECompleteness.Pcs.Cost (OWordsLE oWordsLE_afterSend oWordsLE_afterSample length_wordOf_le
  wordsLE_pcsOpeningScript length_flatMap_kBytes)
open FProg CProg
open scoped ENNReal

set_option autoImplicit false

noncomputable section

variable {A α β γ : Type}

/-! ## Ideal runs: sizes and outputs -/

/-- **Every ideal run of `P` adds at most `a` edges and returns a value with `Q`.** -/
def HI (P : CProg A α) (a : ℕ) (Q : α → Prop) : Prop :=
  ∀ s, ∀ p ∈ support ((interpI P.erase).run s), p.2.1.length ≤ s.1.length + a ∧ Q p.1

/-- **Every run of `m` adds at most `a` edges and returns a value with `R`.** -/
def HS (m : StateT (Edges × A) ProbComp γ) (a : ℕ) (R : γ → Prop) : Prop :=
  ∀ s, ∀ p ∈ support (m.run s), p.2.1.length ≤ s.1.length + a ∧ R p.1

theorem HS.of_addsS {m : StateT (Edges × A) ProbComp γ} {a : ℕ} (h : AddsS m a) : HS m a fun _ ↦ True :=
  fun s p hp ↦ ⟨h s p hp, trivial⟩

theorem HI.mono {P : CProg A α} {a b : ℕ} {Q Q' : α → Prop} (h : HI P a Q) (hab : a ≤ b)
    (hQ : ∀ x, Q x → Q' x) : HI P b Q' := fun s p hp ↦
  ⟨(h s p hp).1.trans (by omega), hQ _ (h s p hp).2⟩

theorem hI_ret {a : α} {Q : α → Prop} (h : Q a) : HI (CProg.ret (A := A) a) 0 Q := by
  intro s p hp
  simp only [erase, FProg.interpWith, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  exact ⟨le_rfl, h⟩

theorem hI_bind {P : CProg A α} {f : α → CProg A β} {a b : ℕ} {Q : α → Prop} {R : β → Prop} (hP : HI P a Q)
    (hf : ∀ x, Q x → HI (f x) b R) : HI (P.bind f) (a + b) R := by
  intro s p hp
  rw [erase_bind] at hp
  change p ∈ support ((interpWith idealPerm (P.erase.bind fun a ↦ (f a).erase)).run s) at hp
  rw [interpWith_bind, StateT.run_bind, mem_support_bind_iff] at hp
  obtain ⟨q, hq, hp⟩ := hp
  obtain ⟨h1, hQ⟩ := hP s q hq
  obtain ⟨h2, hR⟩ := hf q.1 hQ q.2 p hp
  exact ⟨by omega, hR⟩

theorem hI_step {m : StateT (Edges × A) ProbComp γ} {k : γ → CProg A α} {a c : ℕ} {R : γ → Prop}
    {Q : α → Prop} (hm : HS m a R) (hk : ∀ b, R b → HI (k b) c Q) : HI (CProg.step m k) (a + c) Q := by
  intro s p hp
  change p ∈ support ((m >>= fun b ↦ interpI (k b).erase).run s) at hp
  rw [StateT.run_bind, mem_support_bind_iff] at hp
  obtain ⟨q, hq, hp⟩ := hp
  obtain ⟨h1, hR⟩ := hm s q hq
  obtain ⟨h2, hQ⟩ := hk q.1 hR q.2 p hp
  exact ⟨by omega, hQ⟩

theorem hI_q {x : KeccakState} {k : KeccakState → CProg A α} {a : ℕ} {Q : α → Prop}
    (hk : ∀ y, HI (k y) a Q) :
    ∀ s, ∀ p ∈ support ((interpI (FProg.q x fun y ↦ (k y).erase)).run s),
      p.2.1.length ≤ s.1.length + (a + 1) ∧ Q p.1 := by
  intro s p hp
  change p ∈ support ((idealPerm x >>= fun y ↦ interpI (k y).erase).run s) at hp
  rw [StateT.run_bind, mem_support_bind_iff] at hp
  obtain ⟨q, hq, hp⟩ := hp
  rw [idealPerm_run, support_map] at hq
  obtain ⟨y, -, rfl⟩ := hq
  obtain ⟨h2, hQ⟩ := hk y _ p hp
  simp only [List.length_cons] at h2
  exact ⟨by omega, hQ⟩

theorem hI_qn {x : KeccakState} {k : KeccakState → CProg A α} {a : ℕ} {Q : α → Prop}
    (hk : ∀ y, HI (k y) a Q) : HI (CProg.qn x k) (a + 1) Q := hI_q hk

theorem hI_qc {x : KeccakState} {k : KeccakState → CProg A α} {a : ℕ} {Q : α → Prop}
    (hk : ∀ y, HI (k y) a Q) : HI (CProg.qc x k) (a + 1) Q := hI_q hk

theorem hI_absorbC {sp : Sponge} {x : E} {tag : ℕ} {k : Sponge → CProg A α} {a : ℕ} {Q : α → Prop}
    (hk : ∀ sp', HI (k sp') a Q) : HI (absorbC sp x tag k) (a + 1) Q := by
  unfold absorbC
  split_ifs
  · exact hI_qn fun y ↦ hk _
  · exact (hk _).mono (by omega) fun _ h ↦ h

theorem absorbC_short {sp : Sponge} {x : E} {tag : ℕ} {k : Sponge → CProg A α}
    (h : sp.pending.length ≠ rateScalars) :
    absorbC sp x tag k = k { sp with pending := sp.pending ++ [(x, tag)] } := by
  unfold absorbC
  simp only [h, ↓reduceIte]

/-! ## The pieces -/

theorem hI_sampleC (c : Bool) (sp : Sponge) (S : Option (Script Unit)) :
    HI (sampleC (A := A) c sp S) 1 fun r ↦ r.2.1.pending = [] ∧ r.2.2 = Script.afterSample r.1 S := by
  unfold sampleC qAt
  have : ∀ y, HI (CProg.ret (A := A) (challengeOf y, (⟨y, []⟩ : Sponge), Script.afterSample (challengeOf y) S)) 0
      fun r ↦ r.2.1.pending = [] ∧ r.2.2 = Script.afterSample r.1 S := fun y ↦ hI_ret ⟨rfl, rfl⟩
  split
  · exact hI_qc this
  · exact hI_qn this

/-- Reads from a short queue: no permutation call, the messages waiting. -/
theorem hI_readsC (I : Option (Script Unit) → Prop) (hI : ∀ S, I S → I (Script.afterSend S)) :
    ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)), I S → sp.pending.length + k ≤ 4 →
      HI (readsC (A := A) k sp S) 0 fun r ↦ r.1.pending.length = sp.pending.length + k ∧ I r.2
  | 0, sp, S, hS, _ => hI_ret ⟨rfl, hS⟩
  | k + 1, sp, S, hS, hk => by
    unfold readsC
    rw [absorbC_short (by simp only [rateScalars]; omega)]
    refine (hI_readsC I hI k _ _ (hI S hS) (by simp; omega)).mono le_rfl fun r ⟨h1, h2⟩ ↦ ⟨?_, h2⟩
    rw [h1]
    simp only [List.length_append, List.length_singleton]
    omega

theorem laneRoundsC_succ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)) :
    laneRoundsC (A := A) (k + 1) sp S =
      (sampleC true sp S).bind fun r ↦
        (readsC 2 r.2.1 r.2.2).bind fun r' ↦
          (laneRoundsC k r'.1 r'.2).bind fun r'' ↦ .ret (r.1 :: r''.1, r''.2.1, r''.2.2) := by
  rw [laneRoundsC]

/-- **The lane rounds**: one call a round; two scalars waiting after the last; the script's invariant kept. -/
theorem hI_laneRoundsC (I : Option (Script Unit) → Prop) (hIs : ∀ S, I S → I (Script.afterSend S))
    (hIc : ∀ c S, I S → I (Script.afterSample c S)) :
    ∀ (k : ℕ) (sp : Sponge) (S : Option (Script Unit)), I S →
      HI (laneRoundsC (A := A) (k + 1) sp S) (k + 1) fun r ↦ r.2.1.pending.length = 2 ∧ I r.2.2 := by
  intro k
  induction k with
  | zero =>
    intro sp S hS
    rw [laneRoundsC_succ]
    refine (hI_bind (b := 0) (hI_sampleC true sp S) fun r hr ↦ ?_).mono le_rfl fun _ h ↦ h
    refine (hI_bind (a := 0) (b := 0) (hI_readsC I hIs 2 r.2.1 r.2.2 (by rw [hr.2]; exact hIc _ _ hS)
      (by rw [hr.1]; norm_num)) fun r' hr' ↦ ?_).mono le_rfl fun _ h ↦ h
    show HI ((CProg.ret ([], r'.1, r'.2)).bind _) 0 _
    exact hI_ret ⟨by rw [hr'.1, hr.1]; rfl, hr'.2⟩
  | succ k ih =>
    intro sp S hS
    rw [laneRoundsC_succ (k + 1)]
    have key : HI (A := A) ((sampleC true sp S).bind fun r ↦
        (readsC 2 r.2.1 r.2.2).bind fun r' ↦
          (laneRoundsC (k + 1) r'.1 r'.2).bind fun r'' ↦ CProg.ret (r.1 :: r''.1, r''.2.1, r''.2.2))
        (1 + (0 + ((k + 1) + 0))) fun r ↦ r.2.1.pending.length = 2 ∧ I r.2.2 :=
      hI_bind (hI_sampleC true sp S) fun r hr ↦
        hI_bind (hI_readsC I hIs 2 r.2.1 r.2.2 (by rw [hr.2]; exact hIc _ _ hS) (by rw [hr.1]; norm_num))
          fun r' hr' ↦ hI_bind (ih r'.1 r'.2 hr'.2) fun r'' hr'' ↦
            hI_ret (Q := fun r : List E × Sponge × Option (Script Unit) ↦ r.2.1.pending.length = 2 ∧ I r.2.2) hr''
    exact key.mono (by omega) fun _ h ↦ h

theorem hI_oodC (n : ℕ) (r : Digest) : ∀ l : List ℕ, HI (oodC (A := A) n r l) l.length fun _ ↦ True
  | [] => hI_ret trivial
  | j :: l => by
    simp only [oodC]
    refine (hI_qc (a := l.length) fun y ↦ (hI_bind (a := l.length) (b := 0) (hI_oodC n r l) fun cs _ ↦
      hI_ret (Q := fun _ ↦ True) trivial).mono (by simp) fun _ h ↦ h).mono (by simp) fun _ h ↦ h

theorem hI_ofF_absorbF : ∀ (b : ℕ) (st : KeccakState) (d : List UInt8),
    HI (ofF (A := A) (absorbF b st d)) (b + 1) fun _ ↦ True
  | 0, st, d => by
    simp only [absorbF, ofF]
    exact hI_qn fun y ↦ hI_ret (Q := fun _ ↦ True) trivial
  | b + 1, st, d => by
    simp only [absorbF, ofF]
    exact hI_qn fun y ↦ hI_ofF_absorbF b _ _

/-- **The claim's sponge**: its blocks and the seed. -/
theorem hI_ofF_spongeF (c : Commitment) (claim : Claim) :
    HI (ofF (A := A) (Zk5FS.spongeF c claim)) ((pcsClaimBytes c claim).length / rate + 2) fun _ ↦ True := by
  unfold Zk5FS.spongeF PcsQuotient.EndToEnd.keccakF
  rw [FProg.bind_assoc, ofF_bind]
  refine (hI_bind (b := 1) (hI_ofF_absorbF _ _ _) fun st _ ↦ ?_).mono (by omega) fun _ h ↦ h
  simp only [FProg.bind, ofF]
  exact hI_qn fun y ↦ hI_ret (Q := fun _ ↦ True) trivial

theorem pcsClaimBytes_len (c : Commitment) (claim : Claim) :
    (pcsClaimBytes c claim).length = 82 + 24 * claim.point.length := by
  simp only [pcsClaimBytes, List.length_append, List.length_cons, List.length_nil, digestBytes_len]
  have he : ∀ x : E, (elementBytes x).length = 24 := fun x ↦ by
    simp [elementBytes, Transcript.beBytes, LeanVM.Rpm.wordBytes_len]
  rw [he, he, List.length_flatMap]
  simp only [he, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

/-! ## Steps, run for real -/

/-- Level 1's leaf digests: `2^h` rows of at most `192` words, twelve calls each. -/
theorem hS_leafDigestsM (h : ℕ) (w : Word) (hw : ∀ i, (w i).length ≤ 192) :
    HS (A := A) (leafDigestsM edgePerm h w) (2 ^ h * 12) fun _ ↦ True := by
  refine HS.of_addsS ?_
  unfold leafDigestsM
  refine (AddsS.arrayMapM _ 12 (fun i ↦ addsS_keccak_le _ 12 ?_) _).mono (by simp)
  rw [length_flatMap_kBytes]
  have := hw i
  simp only [rate]
  omega

theorem addsS_parentsM (lv : Array Digest) (k : ℕ) : AddsS (A := A) (parentsM edgePerm lv k) k := by
  unfold parentsM
  exact (AddsS.arrayMapM _ 1 (fun j ↦ addsS_keccak_le _ 1 (by simp [digestBytes_len, rate])) _).mono (by simp)

/-- **The lower levels**: `j` levels, at most `2^(j+1)` calls. -/
theorem hS_lowM : ∀ (j : ℕ) (lv : Array Digest),
    HS (A := A) (Coins.lowM edgePerm j lv) (2 ^ (j + 1)) fun r ↦ r.1.length = j
  | 0, lv => by
    intro s p hp
    simp only [Coins.lowM, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨by simp, rfl⟩
  | j + 1, lv => by
    intro s p hp
    simp only [Coins.lowM, StateT.run_bind, mem_support_bind_iff] at hp
    obtain ⟨q, hq, q', hq', hp⟩ := hp
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    have h1 := addsS_parentsM lv (2 ^ (j + 1)) s q hq
    obtain ⟨h2, h3⟩ := hS_lowM j q.1 q.2 q' hq'
    refine ⟨?_, by simp [h3]⟩
    simp only [pow_succ] at h1 h2 ⊢
    omega

/-! ## The middle -/

/-- **The middle's edges**: the out-of-domain point (`n`), the claim's sponge, two absorbs, `λ`, the lane rounds
(`6`), level 1's leaf digests (`12 · 2^(n−6)`) and lower levels (`2^(n−6)`). -/
def Mmid (n m : ℕ) : ℕ := n + (82 + 24 * m) / 136 + 11 + 13 * 2 ^ (n - 6)

theorem Mmid_le {n m : ℕ} (hn : n ≤ 28) (hm : m ≤ 28) : Mmid n m ≤ 2 ^ 26 := by
  unfold Mmid
  have h1 : 2 ^ (n - 6) ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : (82 + 24 * m) / 136 ≤ 6 := by omega
  omega

/-- **The ideal run of `midC`**: at most `Mmid n m` edges, two scalars waiting after the lane rounds, `n − 7` lower
levels of level 1's tree. -/
theorem hI_midC (n : ℕ) (hn : 7 ≤ n) (t : Array K) (point : List E) (r0 : List (Array Digest) × Array Digest)
    (yT : KeccakState) :
    HI (midC (A := A) n t point r0 yT) (Mmid n point.length)
      fun o ↦ o.2.2.1.2.1.pending.length = 2 ∧ o.2.2.2.1.length = n - 7 := by
  have hIs : ∀ S : Option (Script Unit), OWordsLE 192 S → OWordsLE 192 (Script.afterSend S) :=
    fun _ h ↦ oWordsLE_afterSend h
  have hIc : ∀ c (S : Option (Script Unit)), OWordsLE 192 S → OWordsLE 192 (Script.afterSample c S) :=
    fun c _ h ↦ oWordsLE_afterSample c h
  set c1 := (82 + 24 * point.length) / 136 + 2 with hc1
  have key : HI (midC (A := A) n t point r0 yT)
      ((List.range n).length + (c1 + ((1 + (0 + ((5 + 1) + (2 ^ (n - 7 + 1) * 12 + (2 ^ (n - 7 + 1) + 0))))) +
        1 + 1)))
      fun o ↦ o.2.2.1.2.1.pending.length = 2 ∧ o.2.2.2.1.length = n - 7 := by
    unfold midC
    refine hI_bind (hI_oodC n _ (List.range n)) fun zo _ ↦ ?_
    refine hI_bind (hI_ofF_spongeF _ _ |>.mono (by rw [pcsClaimBytes_len]; simp [hc1, rate])
      fun _ h ↦ h) fun sp _ ↦ ?_
    refine hI_absorbC fun sp ↦ hI_absorbC fun sp ↦ ?_
    refine hI_bind (hI_sampleC true sp _) fun r1 hr1 ↦ ?_
    refine hI_bind (hI_readsC (OWordsLE 192) hIs 2 r1.2.1 r1.2.2
      (by rw [hr1.2]; exact hIc _ _ (wordsLE_pcsOpeningScript _ _ _ _ _)) (by rw [hr1.1]; norm_num))
      fun r2 hr2 ↦ ?_
    refine hI_bind (hI_laneRoundsC (OWordsLE 192) hIs hIc 5 r2.1 r2.2 hr2.2) fun r3 hr3 ↦ ?_
    refine hI_step (hS_leafDigestsM (n - 7 + 1) _ fun i ↦ length_wordOf_le hr3.2 i) fun leaves₁ _ ↦ ?_
    refine hI_step (hS_lowM (n - 7) leaves₁) fun r₁ hr₁ ↦ ?_
    exact hI_ret (Q := fun o : MidOut ↦ o.2.2.1.2.1.pending.length = 2 ∧ o.2.2.2.1.length = n - 7)
      ⟨hr3.1, hr₁⟩
  refine key.mono ?_ fun _ h ↦ h
  simp only [List.length_range, Mmid, show n - 7 + 1 = n - 6 by omega, hc1]
  omega

/-! ## Level 0's prefix, run for real -/

theorem hS_leafDigs (L : Layout) (hn : 6 ≤ L.n) (t : Table L.n) :
    HS (A := A) (Coins.leafDigs edgePerm L.n t) (2 ^ (L.n - 3)) fun _ ↦ True := by
  refine HS.of_addsS ?_
  unfold Coins.leafDigs
  refine (AddsS.arrayMapM _ 4 (fun i ↦ addsS_keccak_le _ 4 ?_) _).mono ?_
  · rw [length_flatMap_kBytes]
    simp [Coins.rowsOf, rate]
  · simp only [Array.size_range]
    have h : 2 ^ (L.n - 3) = 2 ^ (L.n - 6 + 1) * 4 := by
      rw [show L.n - 3 = (L.n - 6 + 1) + 2 by omega, pow_add]; norm_num
    rw [h]

/-- **Level 0's leaf digests then lower levels**, from any state of `e` edges: `n − 6` lower levels, at most
`e + 2^(n−3) + 2^(n−5)` edges. -/
theorem hS_pre (L : Layout) (hn : 6 ≤ L.n) (t : Table L.n) (s : Edges × A)
    (p : Array Digest × (Edges × A)) (hp : p ∈ support ((Coins.leafDigs edgePerm L.n t).run s))
    (q : (List (Array Digest) × Array Digest) × (Edges × A))
    (hq : q ∈ support ((Coins.lowM edgePerm (L.n - 6) p.1).run p.2)) :
    q.1.1.length = L.n - 6 ∧ q.2.1.length ≤ s.1.length + (2 ^ (L.n - 3) + 2 ^ (L.n - 5)) := by
  have h1 := (hS_leafDigs (A := A) L hn t s p hp).1
  obtain ⟨h2, h3⟩ := hS_lowM (A := A) (L.n - 6) p.1 p.2 q hq
  refine ⟨h3, ?_⟩
  rw [show L.n - 6 + 1 = L.n - 5 by omega] at h2
  omega

/-! ## The end -/

/-- **With two scalars waiting, `postC` is `tailC`** from the sponge with level 1's root halves appended. -/
theorem postC_eq (n : ℕ) (o : MidOut) (y₁ : KeccakState) (h : o.2.2.1.2.1.pending.length = 2) :
    postC (A := A) n o y₁ = tailC n ⟨o.2.2.1.2.1.state, o.2.2.1.2.1.pending ++
      [((digestScalars (tree1 n o y₁).root).1, dsObserve), ((digestScalars (tree1 n o y₁).root).2, dsObserve)]⟩
      (Script.afterCommit o.2.2.1.2.2) o.1 o.2.1.1 o.2.2.1.1 := by
  unfold postC
  rw [absorbC_short (by rw [h]; decide), absorbC_short (by simp [h, rateScalars])]
  simp only [List.append_assoc, List.singleton_append]

theorem tree1_root (n : ℕ) (o : MidOut) (y₁ : KeccakState) (ho : o.2.2.2.1.length = n - 7) :
    (tree1 n o y₁).root = PcsQuotient.EndToEnd.digestOf y₁ := by
  unfold tree1 Tree.root
  rw [show n - 7 + 1 = o.2.2.2.1.length + 1 by omega]
  simp [Array.getD, List.getElem_append_right]

theorem pendingLanes_append (l l' : List (E × ℕ)) :
    pendingLanes (l ++ l') = pendingLanes l ++ pendingLanes l' := by
  simp [pendingLanes, List.flatMap_append]

/-- The root's halves, after two waiting scalars, are lanes `8 … 15` of the next input. -/
theorem duplexInput_halves_inj (st : KeccakState) (pend : List (E × ℕ)) (hp : pend.length = 2) :
    Function.Injective fun d : Digest ↦
      duplexInput ⟨st, pend ++ [((digestScalars d).1, 1), ((digestScalars d).2, 1)]⟩ := by
  intro d d' h
  have hl : ∀ (x0 x1 : E) (i : ℕ), i < 8 →
      (pendingLanes (pend ++ [(x0, 1), (x1, 1)])).getD (8 + i) 0 =
        [(x0.limb 0).lane, (x0.limb 1).lane, (x0.limb 2).lane, (1 : ℕ).toUInt64,
          (x1.limb 0).lane, (x1.limb 1).lane, (x1.limb 2).lane, (1 : ℕ).toUInt64].getD i 0 := by
    intro x0 x1 i hi
    rw [pendingLanes_append, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [pendingLanes_length, hp]; omega), pendingLanes_length, hp]
    simp [pendingLanes]
  have hlane : ∀ i, i < 8 →
      (pendingLanes (pend ++ [((digestScalars d).1, 1), ((digestScalars d).2, 1)])).getD (8 + i) 0 =
        (pendingLanes (pend ++ [((digestScalars d').1, 1), ((digestScalars d').2, 1)])).getD (8 + i) 0 := by
    intro i hi
    have := congrArg (fun v : KeccakState ↦ v[8 + i]'(by omega)) h
    simpa only [duplexInput, Vector.getElem_ofFn, show 8 + i < 16 by omega, ↓reduceIte] using this
  have hE : ∀ (x x' : E) (j : ℕ), (∀ k (hk : k < 3), (x.limb ⟨k, hk⟩).lane = (x'.limb ⟨k, hk⟩).lane) →
      x = x' := fun x x' _ hk ↦ E.ext fun k ↦ K.lane_injective (hk k.val k.isLt)
  have h0 : (digestScalars d).1 = (digestScalars d').1 := hE _ _ 0 fun k hk ↦ by
    have := hlane k (by omega)
    rw [hl _ _ k (by omega), hl _ _ k (by omega)] at this
    interval_cases k <;> simpa using this
  have h1 : (digestScalars d).2 = (digestScalars d').2 := hE _ _ 0 fun k hk ↦ by
    have := hlane (4 + k) (by omega)
    rw [hl _ _ (4 + k) (by omega), hl _ _ (4 + k) (by omega)] at this
    interval_cases k <;> simpa using this
  have := digestOfScalars_digestScalars d
  rw [show digestScalars d = digestScalars d' from Prod.ext h0 h1, digestOfScalars_digestScalars] at this
  exact (Option.some.inj this).symm

/-- **The first input after level 1's top answer** has mass at most `2^-192` in that answer. -/
theorem prEvent_postInput (n : ℕ) (o : MidOut) (ho : o.2.2.2.1.length = n - 7) (sp : Sponge)
    (hsp : sp.pending.length = 2) (z : KeccakState) :
    Pr{let y ← uState}[duplexInput ⟨sp.state, sp.pending ++ [((digestScalars (tree1 n o y).root).1, 1),
      ((digestScalars (tree1 n o y).root).2, 1)]⟩ = z] ≤ pmax := by
  have h := prEvent_uState_digest (fun d : Digest ↦
    duplexInput ⟨sp.state, sp.pending ++ [((digestScalars d).1, 1), ((digestScalars d).2, 1)]⟩)
    (duplexInput_halves_inj sp.state sp.pending hsp) z
  refine le_trans (le_of_eq (prEvent_congr_of_support _ _ _ fun y _ ↦ ?_)) h
  rw [tree1_root n o y ho]

end

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.hI_midC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hI_midC

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.Mmid_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mmid_le

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.hS_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hS_pre

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.postC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms postC_eq

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.prEvent_postInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prEvent_postInput

end V5zCore.PlainZkTable.CoinsAlt
