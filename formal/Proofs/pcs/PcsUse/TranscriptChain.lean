-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The chain counterpart of `PcsUse/Chain.lean` (runs,
-- states, challenges, bad states, births).
module

public import PcsUse.Chain

/-!
# The transcripts' Fiat–Shamir chain

The PIOPs' chain (`Spec.Chain`): every hash is one sponge with the domain byte `0x02`, read to its first 40 bytes or
further: the state is the hash's first 40 bytes (`stateOf`), a challenge a 24-byte window of the sponge's rate read as
a scalar. In the random-oracle model a chain hash is the hash oracle's query on its input with the suffix byte
`LeanPcs.chainTag` (`LeanPcs.pcsHashWith_chain`): never a SHAKE256 or Keccak-256 query, whose suffix bytes differ. A
chain hash computed in a game is a run of its transcript (`ChainRun`, `always_recorded_chainStateWith`, and the whole
state, `always_recorded_spongeStateWith`), so its answer is a fresh digest of `2^320` (`PcsUse.fresh_le`).

* **Counting, generic in the draw** (`card_chalsAt_le`, `card_take_eq_le`): over any answers read as `n` bytes
  injectively, the answers whose `c` challenges at byte `o` (windows `o + 24k`, any reader injective on 24 bytes) fall
  in a set of `s` tuples are at most `s · 2^(8 (n − 24 c))`, and those with a given first `p` bytes at most
  `2^(8 (n − p))`.
* On digests (`n = 40`, one challenge at byte 16): `card_chalOf_eq_le` (`2^128`; `card_chalOf_mem_le`, `2^128` a
  challenge of a set), a state is one digest (`stateOf_injective`), and **a state used before it is drawn or an answer
  repeated** (`stateBad`) is at most `2|H| + 1` digests (`card_stateBad_le`).
* Off a bad set holding `stateBad`: two messages of one answer are one (`eq_of_answer`), the chain's messages are born
  in order (`born_before`), and a state finds the message it is the answer of (`prevOf_eq`).
-/

@[expose] public section

open Security

namespace PcsUse.TranscriptChain

open Spec LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol
open Security.Frame (recorded)
open PcsUse (Always Evals BadSet FreshBad answersOf)
open LeanVM (PermutationTranscript)
open Spec.LeanPcs (Digest320)

/-! ## Chain runs -/

/-- **A chain run of the transcript**: the sponge run of `x` with the suffix byte `LeanPcs.chainTag`, its answer
`d`. -/
def ChainRun (T : PermutationTranscript) (x : Bytes) (d : Digest320) : Prop :=
  ∃ t, PcsUse.RunIn (PcsUse.FwdIn T) LeanPcs.pcsKit.iv (LeanPcs.pcsKit.pad.pad (x ++ [LeanPcs.chainTag])) t ∧
    d = LeanPcs.pcsKit.digest.symm t.1.1

theorem ChainRun.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {x : Bytes} {d : Digest320}
    (hr : ChainRun T x d) : ChainRun T' x d :=
  let ⟨t, ht, he⟩ := hr
  ⟨t, ht.mono fun _ hp ↦ PcsUse.FwdIn.mono h hp, he⟩

/-- **The chain state of an answer**: its 40 bytes. -/
def stateOf (d : Digest320) : Bytes := Spec.LeanPcs.digestBytes d

/-- **The chain's state computed in a game is a run of its transcript** (`Spec.Chain.chainStateWith`), the answer's
state. -/
theorem always_recorded_chainStateWith (x : Bytes) :
    Always (recorded (Spec.Chain.chainStateWith Rpm.queryPermutation x)) fun p ↦
      ∃ d, ChainRun (LeanPcs.commitQueries p.2) x d ∧ p.1 = stateOf d := by
  rw [LeanPcs.chainStateWith_eq_pcsHashWith, PcsUse.recorded_map]
  exact PcsUse.always_map ((PcsUse.always_recorded_pcsHashWith _).mono fun _ ⟨t, ht, he⟩ ↦
    ⟨_, ⟨t, ht, rfl⟩, by rw [he]; rfl⟩)

section Sponge

open LeanPcs LeanPcs.Protocol.Rpm Spec.LeanPcs

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **The sponge of a hash's suffix byte over a permutation of the lanes** (`Spec.Chain.spongeStateWith`) is
`Common`'s sponge of the padding `Common.padding320` of `x ++ [d]`, read back on lanes. -/
theorem spongeStateWith_lanePerm (π₀ : Common.KState → m Common.KState) {d : UInt8}
    (hd : Common.isHashSuffix d = true) (x : Bytes) :
    Spec.Chain.spongeStateWith (LeanVM.RpmVcv.lanePerm π₀) d x =
      (fun y ↦ LeanVM.RpmVcv.KState.ofRpm (Common.stateRegroup.symm y)) <$>
        Common.absorbAll (fun y ↦ Common.stateRegroup <$> π₀ (Common.stateRegroup.symm y))
          Common.KState320.zero (Common.padding320.pad (x ++ [d])) := by
  have h := absorbSuffixWith_lanePerm π₀ d (x.length / LeanVM.Protocol.KeccakHash.rate) (Vector.replicate 25 0) x rfl
  rw [Spec.Chain.spongeStateWith, spongeAbsorbWith_eq, h, LeanVM.RpmVcv.toRpm_zero, Common.padding320_pad,
    Common.tagPadBytes,
    Common.tagSplit_concat hd, ← Common.stateRegroup_zero,
    Common.absorbAll_mapRate Common.regroup Common.regroup_rxor π₀, Functor.map_map]
  simp only [Equiv.symm_apply_apply]

/-- **The sponge of a hash's suffix byte over a permutation is the kit's sponge** of `x ++ [d]`, read back on
lanes. -/
theorem spongeStateWith_eq_kit (π : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) {d : UInt8}
    (hd : Common.isHashSuffix d = true) (x : Bytes) :
    Spec.Chain.spongeStateWith π d x = pcsKit.state.symm <$>
      Common.absorbAll (fun y ↦ pcsKit.state <$> π (pcsKit.state.symm y)) pcsKit.iv
        (pcsKit.pad.pad (x ++ [d])) := by
  have hπ : π = LeanVM.RpmVcv.lanePerm (fun y ↦ LeanVM.KState.toRpm <$> π (LeanVM.RpmVcv.KState.ofRpm y)) := by
    funext s
    simp only [LeanVM.RpmVcv.lanePerm, Functor.map_map, LeanVM.RpmVcv.ofRpm_toRpm, id_map']
  conv_lhs => rw [hπ]
  rw [spongeStateWith_lanePerm _ hd]
  simp only [Functor.map_map]
  rfl

end Sponge

/-- **The chain's sponge computed in a game is a sponge run of its transcript**: the run of its input with the suffix
byte `LeanPcs.chainTag`, its result the run's end on lanes (its rate holds every challenge of a wide draw). -/
theorem always_recorded_spongeStateWith (x : Bytes) :
    Always (recorded (Spec.Chain.spongeStateWith Rpm.queryPermutation Spec.Chain.chainDomain x)) fun p ↦
      ∃ t, PcsUse.RunIn (PcsUse.FwdIn (LeanPcs.commitQueries p.2)) LeanPcs.pcsKit.iv
        (LeanPcs.pcsKit.pad.pad (x ++ [LeanPcs.chainTag])) t ∧ p.1 = LeanPcs.pcsKit.state.symm t := by
  rw [spongeStateWith_eq_kit _ (d := Spec.Chain.chainDomain) (by decide), PcsUse.recorded_map]
  exact PcsUse.always_map ((PcsUse.always_recorded_absorbAll _ _).mono fun p hp ↦ ⟨p.1, hp, rfl⟩)

/-! ## Counting answers by their bytes -/

section Count

/-- The 24-byte window of `L` at byte `o`. -/
def window (L : Bytes) (o : ℕ) : Bytes := (L.drop o).take 24

/-- **The `c` challenges of a draw at byte `o`**: the windows at `o + 24 k`, `k < c`, each read by `rd`. -/
def chalsAt (rd : Bytes → E) (o c : ℕ) (L : Bytes) : List E :=
  (List.range c).map fun k ↦ rd (window L (o + 24 * k))

/-- The bytes of `n` outside the windows of `c` challenges at byte `o`: bytes `0 … o − 1`, then from `o + 24 c`. -/
def restAt (o c n : ℕ) (L : Bytes) : Vector UInt8 (n - 24 * c) :=
  Vector.ofFn fun j ↦ (L[if j.val < o then j.val else j.val + 24 * c]?).getD 0

theorem length_window {L : Bytes} {n o : ℕ} (hL : L.length = n) (ho : o + 24 ≤ n) : (window L o).length = 24 := by
  simp only [window, List.length_take, List.length_drop, hL]
  omega

/-- **A list is its bytes before byte `o`, its windows and its bytes past them.** -/
theorem eq_of_windows {o c : ℕ} {L L' : Bytes} (h0 : ∀ i < o, L[i]? = L'[i]?)
    (h1 : ∀ i, o + 24 * c ≤ i → L[i]? = L'[i]?) (hw : ∀ k < c, window L (o + 24 * k) = window L' (o + 24 * k)) :
    L = L' := by
  refine List.ext_getElem? fun i ↦ ?_
  by_cases ha : i < o
  · exact h0 i ha
  by_cases hb : o + 24 * c ≤ i
  · exact h1 i hb
  have hk : (i - o) / 24 < c := by omega
  have e := congrArg (·[(i - o) % 24]?) (hw _ hk)
  simp only [window, List.getElem?_take, List.getElem?_drop, show (i - o) % 24 < 24 from Nat.mod_lt _ (by omega),
    ↓reduceIte] at e
  have hi : o + 24 * ((i - o) / 24) + (i - o) % 24 = i := by omega
  rwa [hi] at e

variable {rd : Bytes → E} (hrd : ∀ L L' : Bytes, L.length = 24 → L'.length = 24 → rd L = rd L' → L = L')
include hrd

/-- **Lists of `n` bytes with the same challenges and other bytes are equal.** -/
theorem eq_of_chalsAt {o c n : ℕ} (hoc : o + 24 * c ≤ n) {L L' : Bytes} (hL : L.length = n) (hL' : L'.length = n)
    (hch : chalsAt rd o c L = chalsAt rd o c L') (hr : restAt o c n L = restAt o c n L') : L = L' := by
  have hr' : ∀ j < n - 24 * c, (L[if j < o then j else j + 24 * c]?).getD 0 =
      (L'[if j < o then j else j + 24 * c]?).getD 0 := fun j hj ↦ by
    have := congrArg (·[j]'hj) hr
    simpa [restAt] using this
  have hidx : ∀ i < n, (L[i]?).getD 0 = (L'[i]?).getD 0 → L[i]? = L'[i]? := fun i hi he ↦ by
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at he ⊢
    simpa using he
  refine eq_of_windows (o := o) (c := c) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun k hk ↦ ?_)
  · refine hidx i (by omega) ?_
    have := hr' i (by omega)
    simpa [hi] using this
  · by_cases hi' : i < n
    · refine hidx i hi' ?_
      have := hr' (i - 24 * c) (by omega)
      simpa only [show ¬ (i - 24 * c < o) from by omega, ↓reduceIte,
        show i - 24 * c + 24 * c = i from by omega] using this
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · have e : rd (window L (o + 24 * k)) = rd (window L' (o + 24 * k)) := by
      have := congrArg (·[k]?) hch
      simpa [chalsAt, List.getElem?_map, List.getElem?_range hk] using this
    exact hrd _ _ (length_window hL (by nlinarith)) (length_window hL' (by nlinarith)) e

open Classical in
/-- **The answers whose `c` challenges at byte `o` fall in a set of `s` tuples are at most
`s · 2^(8 (n − 24 c))`**, the answers read as `n` bytes injectively. -/
theorem card_chalsAt_le {A : Type} [Fintype A] {enc : A → Bytes} (henc : Function.Injective enc) {n : ℕ}
    (hn : ∀ a, (enc a).length = n) {o c : ℕ} (hoc : o + 24 * c ≤ n) (S : Finset (List E)) :
    (Finset.univ.filter fun a ↦ chalsAt rd o c (enc a) ∈ S).card ≤ S.card * 2 ^ (8 * (n - 24 * c)) := by
  calc _ ≤ (S ×ˢ (Finset.univ : Finset (Vector UInt8 (n - 24 * c)))).card :=
        Finset.card_le_card_of_injOn (fun a ↦ (chalsAt rd o c (enc a), restAt o c n (enc a)))
          (fun a ha ↦ Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2, Finset.mem_univ _⟩))
          (fun a _ a' _ h ↦ henc (eq_of_chalsAt hrd hoc (hn a) (hn a') (Prod.mk.inj h).1 (Prod.mk.inj h).2))
    _ = S.card * 2 ^ (8 * (n - 24 * c)) := by
        rw [Finset.card_product, Finset.card_univ, Common.card_vector_uInt8,
          show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]

omit hrd

open Classical in
/-- **The answers with given first `p` bytes are at most `2^(8 (n − p))`**, the answers read as `n` bytes
injectively. -/
theorem card_take_eq_le {A : Type} [Fintype A] {enc : A → Bytes} (henc : Function.Injective enc) {n : ℕ}
    (hn : ∀ a, (enc a).length = n) (p : ℕ) (s : Bytes) :
    (Finset.univ.filter fun a ↦ (enc a).take p = s).card ≤ 2 ^ (8 * (n - p)) := by
  let rest : A → Vector UInt8 (n - p) := fun a ↦ Vector.ofFn fun j ↦ ((enc a)[p + j.val]?).getD 0
  calc _ ≤ (Finset.univ : Finset (Vector UInt8 (n - p))).card :=
        Finset.card_le_card_of_injOn rest (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) fun a ha a' ha' h ↦ by
          have hs := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.trans
            (Finset.mem_filter.mp (Finset.mem_coe.mp ha')).2.symm
          refine henc (List.ext_getElem? fun i ↦ ?_)
          by_cases hi : i < p
          · have := congrArg (·[i]?) hs
            simpa [List.getElem?_take, hi] using this
          by_cases hin : i < n
          · have := congrArg (·[i - p]'(by omega)) h
            simp only [rest, Vector.getElem_ofFn, show p + (i - p) = i from by omega] at this
            rw [List.getElem?_eq_getElem (by rw [hn]; omega), List.getElem?_eq_getElem (by rw [hn]; omega)] at this ⊢
            simpa using this
          · rw [List.getElem?_eq_none (by rw [hn]; omega), List.getElem?_eq_none (by rw [hn]; omega)]
    _ = 2 ^ (8 * (n - p)) := by
        rw [Finset.card_univ, Common.card_vector_uInt8, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]

end Count

/-! ## States and challenges of digests -/

section Digest
attribute [local irreducible] LeanPcs.Protocol.Compile.instFintypeDigest instFintypeVector

/-- A chain state has 40 bytes. -/
theorem length_stateOf (d : Digest320) : (stateOf d).length = 40 := LeanPcs.digestBytes_length d

/-- **A state is one answer.** -/
theorem stateOf_injective : Function.Injective stateOf := LeanPcs.digestBytes_injective

/-- **The challenge of an answer**: its state's last 24 bytes (`Spec.Membership.Chain.sampleWith`). -/
def chalOf (d : Digest320) : E := elementOfBytes ((stateOf d).drop 16)

/-- `elementOfBytes` reads 24 bytes injectively. -/
theorem elementOfBytes_inj (L L' : Bytes) (hL : L.length = 24) (hL' : L'.length = 24)
    (h : elementOfBytes L = elementOfBytes L') : L = L' := by
  rw [← Base.Keccak.elementBytes_elementOfBytes hL, ← Base.Keccak.elementBytes_elementOfBytes hL', h]

/-- The challenge of an answer is its one challenge at byte 16. -/
theorem chalsAt_stateOf (d : Digest320) : chalsAt elementOfBytes 16 1 (stateOf d) = [chalOf d] := by
  simp only [chalsAt, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, Nat.add_zero, window, chalOf]
  rw [List.take_of_length_le (by rw [List.length_drop, length_stateOf])]

open Classical in
/-- **The answers of one challenge**: at most `2^128`, their first 16 bytes free. -/
theorem card_chalOf_eq_le (e : E) : (Finset.univ.filter fun d : Digest320 ↦ chalOf d = e).card ≤ 2 ^ 128 := by
  have h := card_chalsAt_le elementOfBytes_inj stateOf_injective length_stateOf (o := 16) (c := 1)
    (by norm_num) {[e]}
  rw [Finset.card_singleton, one_mul] at h
  refine (Chain.card_filter_mono fun d hd ↦ ?_).trans h
  rw [chalsAt_stateOf, hd, Finset.mem_singleton]

open Classical in
/-- **The answers of challenges in a set**: `2^128` a challenge. -/
theorem card_chalOf_mem_le (S : E → Prop) :
    (Finset.univ.filter fun d : Digest320 ↦ S (chalOf d)).card ≤ (Finset.univ.filter S).card * 2 ^ 128 := by
  have h := card_chalsAt_le elementOfBytes_inj stateOf_injective length_stateOf (o := 16) (c := 1)
    (by norm_num) ((Finset.univ.filter S).image fun e ↦ [e])
  refine (Chain.card_filter_mono fun d hd ↦ ?_).trans (h.trans (Nat.mul_le_mul_right _ Finset.card_image_le))
  rw [chalsAt_stateOf]
  exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩

open Classical in
/-- **The answers of one state**: one. -/
theorem card_stateOf_eq_le (s : Bytes) : (Finset.univ.filter fun d : Digest320 ↦ stateOf d = s).card ≤ 1 :=
  (Chain.card_filter_mono fun d (hd : stateOf d = s) ↦ by
      rw [List.take_of_length_le (length_stateOf d).le]; exact hd).trans
    (card_take_eq_le stateOf_injective length_stateOf 40 s)

/-- One answer is one. -/
theorem card_eq_le_one (d₀ : Digest320) : (Finset.univ.filter fun d : Digest320 ↦ d₀ = d).card ≤ 1 :=
  Finset.card_le_one.mpr fun _ ha _ hb ↦ (Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2

/-- **A state used before it is drawn, or an answer repeated**: an earlier message or the message starts with the
answer's state, or an earlier message has the answer. -/
def stateBad : BadSet := fun H m d ↦ (∃ p ∈ H, p.1.take 40 = stateOf d ∨ p.2 = d) ∨ m.take 40 = stateOf d

open Classical in
/-- **At most `2 |H| + 1` answers are bad**: one a state, one an earlier answer. -/
theorem card_stateBad_le (H : Evals) (m : Bytes) :
    (Finset.univ.filter (stateBad H m)).card ≤ 2 * H.length + 1 := by
  let S : List Bytes := m.take 40 :: H.map fun p ↦ p.1.take 40
  have hncard : ∀ {β : Type} (L : List β), {x | x ∈ L}.ncard ≤ L.length := fun L ↦ by
    have hset : {x | x ∈ L} = (L.toFinset : Set _) := by
      ext x
      simp
    rw [hset, Set.ncard_coe_finset]
    exact List.toFinset_card_le _
  calc _ ≤ (Finset.univ.filter fun d : Digest320 ↦
          (∃ s ∈ {s | s ∈ S}, stateOf d = s) ∨ ∃ p ∈ {p | p ∈ H}, p.2 = d).card :=
        Chain.card_filter_mono fun d hd ↦ by
          rcases hd with ⟨p, hp, he | he⟩ | he
          · exact Or.inl ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩), he.symm⟩
          · exact Or.inr ⟨p, hp, he⟩
          · exact Or.inl ⟨_, List.mem_cons_self, he.symm⟩
    _ ≤ _ := Chain.card_filter_or _ _
    _ ≤ S.length * 1 + H.length * 1 := Nat.add_le_add
        (Chain.card_exists_le _ S.finite_toSet (hncard S) _ fun s ↦ by convert card_stateOf_eq_le s)
        (Chain.card_exists_le _ H.finite_toSet (hncard H) (fun p d ↦ p.2 = d) fun p ↦ by
          convert card_eq_le_one p.2)
    _ = 2 * H.length + 1 := by simp only [S, List.length_cons, List.length_map]; ring

end Digest

/-! ## Births off a bad set holding `stateBad` -/

section Born

open LeanPcs.Protocol LeanVM.Protocol

/-- **The chain evaluation of `H` whose chain state is `st`**, the first found. -/
def prevOf (H : Evals) (st : Bytes) : Option (Bytes × Digest320) :=
  H.find? fun p ↦ p.1.getLast? == some LeanPcs.chainTag && stateOf p.2 == st

variable {Bad : BadSet} {T : PermutationTranscript} (hf : ¬ FreshBad Bad T)
  (hS : ∀ H m d, stateBad H m d → Bad H m d)
include hf hS

/-- **Two messages of one answer are one.** -/
theorem eq_of_answer {m m' : Bytes} {d : Digest320} (h : answersOf T m = some d) (h' : answersOf T m' = some d) :
    m = m' := by
  obtain ⟨k, hb⟩ := Chain.born_of_answer hf h
  obtain ⟨k', hb'⟩ := Chain.born_of_answer hf h'
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact (Chain.not_bad_of_born hf hb' (hS _ _ _ (Or.inl ⟨_, Chain.born_mem hf hb hlt, Or.inr rfl⟩))).elim
  · subst heq
    exact PcsUse.eq_of_born_same hb.lt hb.before (by rw [hb.after]; simp) hb'.before (by rw [hb'.after]; simp)
  · exact (Chain.not_bad_of_born hf hb (hS _ _ _ (Or.inl ⟨_, Chain.born_mem hf hb' hgt, Or.inr rfl⟩))).elim

/-- **A chain message is born after the message whose state it starts with.** -/
theorem born_before {xp xn : Bytes} {dp dn : Digest320} {kp kn : ℕ}
    (hp : Chain.Born T (xp ++ [LeanPcs.chainTag]) dp kp) (hn : Chain.Born T (xn ++ [LeanPcs.chainTag]) dn kn)
    (hxn : 40 ≤ xn.length) (hs : xn.take 40 = stateOf dp) : kp < kn := by
  by_contra hle
  push Not at hle
  apply Chain.not_bad_of_born hf hp
  refine hS _ _ _ ?_
  have htake : (xn ++ [LeanPcs.chainTag]).take 40 = stateOf dp := by
    rw [List.take_append_of_le_length hxn, hs]
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl ⟨_, Chain.born_mem hf hn hlt, Or.inl htake⟩
  · subst heq
    have e := PcsUse.eq_of_born_same hp.lt hn.before (by rw [hn.after]; simp) hp.before (by rw [hp.after]; simp)
    exact Or.inr (e ▸ htake)

/-- **The message a state finds** is the one whose answer it is. -/
theorem prevOf_eq {xp : Bytes} {dp : Digest320} {kp : ℕ} (hp : Chain.Born T (xp ++ [LeanPcs.chainTag]) dp kp)
    {j : ℕ} (hj : kp < j) :
    prevOf (LeanPcs.pcsEvaluations (T.take j)) (stateOf dp) = some (xp ++ [LeanPcs.chainTag], dp) := by
  have hmem := Chain.born_mem hf hp hj
  unfold prevOf
  rcases hq : List.find? (fun p ↦ p.1.getLast? == some LeanPcs.chainTag && stateOf p.2 == stateOf dp)
    (LeanPcs.pcsEvaluations (T.take j)) with _ | q
  · rw [List.find?_eq_none] at hq
    exact (hq _ hmem (by simp)).elim
  · have hP := List.find?_some hq
    have hqm := List.mem_of_find?_eq_some hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hP
    have h2 : q.2 = dp := stateOf_injective hP.2
    have hqT : answersOf T q.1 = some q.2 :=
      PcsUse.answersOf_take_end hf (PcsUse.answersOf_of_mem (fun h ↦ hf (Chain.freshBad_of_take h)) hqm)
    have h1 : q.1 = xp ++ [LeanPcs.chainTag] := eq_of_answer hf hS hqT (by rw [h2]; exact Chain.born_answer hf hp)
    rw [hq]
    exact congrArg some (Prod.ext h1 h2)

end Born

end PcsUse.TranscriptChain

end
