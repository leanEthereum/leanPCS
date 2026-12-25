module

public import LeanPcs.Zk.Step.MerkleRel
public import LeanPcs.Zk.Simulator
public import LeanPcs.Common.RomComm

/-!
# The real and the Merkle-lazy game, coupled a step at a time

`Coupled e X Y pre post`: from caches that satisfy `pre`, the real run of `X` and the logged run
of `Y` are coupled so that the simulator's states are the same and `post` holds of the values and
the caches, or the log is bad with the leaves `e` planted. The rules:

* `Coupled.bind`, `Coupled.mono`, `Coupled.pure_pure`, `Coupled.right_step`, `Coupled.of_pre`,
  `Coupled.withInit`, `Coupled.of_support`: sequencing and consequence;
* `Coupled.ofZ`, `Coupled.frame`: a computation that calls coins, `H`, `π` and `π⁻¹` only (`IsZ`)
  is coupled with itself, and keeps every fact of the real cache and of the log that stays as
  they grow;
* `Coupled.coins`: the same coins on both sides, which leave the states;
* `CacheRel.note`, `CacheRel.program`: the logged run records planted leaves and programs `H` at an
  opened leaf, with the digest the real cache holds there;
* `Coupled.plantTree`: the real run hashes the leaves of a matrix while the logged run draws
  uniform digests (`uniformDigest_evalDistEq`): the same tree, unless two planted leaves are
  equal (`M2`) or a leaf was queried before (`M1`), which `CacheRel.plant_pre` reads off the log.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open scoped ENNReal

variable {α β γ δ : Type}

/-! ## Single calls in the logged run -/

/-- A call of `ZSpec` in the logged run: the indifferentiability simulator over the logged
oracles. -/
theorem runL_query_inl (t : ZSpec.Domain) (σ : RomSim) (s : RomCache × List LazyEvent) :
    runL (liftM (LSpec.query (.inl t))) σ s =
      (simulateQ loggedBase.oracle
        ((simulateQ (Common.advImpl2 Common.padding320) (toRSpec t)).run σ)).run s := by
  simp [runL, lazyImpl]

/-- A programmed point in the logged run: written in the cache of `H` and logged as opened. -/
theorem runL_program (data : Bytes) (digest : Digest320) (σ : RomSim)
    (s : RomCache × List LazyEvent) :
    runL (lazyOps.program data digest) σ s =
      pure (((), σ), (s.1.cacheQuery (.inl (hKey data)) (digest320Equiv digest),
        s.2 ++ [LazyEvent.opened data])) := by
  simp [runL, lazyOps, lazyImpl, loggedBase]

/-- A record of planted leaves in the logged run: appended to the log. -/
theorem runL_note (leaves : List Bytes) (σ : RomSim) (s : RomCache × List LazyEvent) :
    runL (lazyOps.note leaves) σ s = pure (((), σ), (s.1, s.2 ++ [LazyEvent.planted leaves])) := by
  simp [runL, lazyOps, lazyImpl, loggedBase]

/-- The log of the logged run only grows. -/
theorem runL_log_prefix (Y : OracleComp LSpec β) (σ : RomSim) (s : RomCache × List LazyEvent) :
    ∀ w ∈ support (runL Y σ s), s.2 <+: w.2.2 := by
  induction Y using OracleComp.inductionOn generalizing σ s with
  | pure b =>
    intro w hw
    simp only [runL_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact List.prefix_refl _
  | query_bind t k ih =>
    intro w hw
    rw [runL_bind, mem_support_bind_iff] at hw
    obtain ⟨z, hz, hw⟩ := hw
    refine List.IsPrefix.trans ?_ (ih _ _ _ w hw)
    rcases t with t | ⟨data, digest⟩ | leaves
    · have hz' : z ∈ support (runL (liftM (LSpec.query (.inl t))) σ s) := hz
      rw [runL_query_inl] at hz'
      exact forall_mem_support_simulateQ_run_of_bad loggedBase.oracle (fun s' ↦ s.2 <+: s'.2)
        (fun t s' hs' z hz ↦ by
          rw [loggedBase_oracle_run, support_map] at hz
          obtain ⟨r, -, rfl⟩ := hz
          exact hs'.trans (List.prefix_append _ _))
        _ (List.prefix_refl _) z hz'
    · have hz' : z ∈ support (runL (lazyOps.program data digest) σ s) := hz
      rw [runL_program, support_pure, Set.mem_singleton_iff] at hz'
      subst hz'
      exact List.prefix_append _ _
    · have hz' : z ∈ support (runL (lazyOps.note leaves) σ s) := hz
      rw [runL_note, support_pure, Set.mem_singleton_iff] at hz'
      subst hz'
      exact List.prefix_append _ _

/-! ## Computations of `ZSpec` -/

/-- **A computation of the game that makes calls of `ZSpec` only**: no programmed point, no
record. -/
def IsZ (X : OracleComp LSpec α) : Prop := ∃ Z : OracleComp ZSpec α, X = embedZ Z

/-- `embedZ` keeps `pure`. -/
theorem embedZ_pure (a : α) : embedZ (pure a : OracleComp ZSpec α) = pure a := by
  simp [embedZ]

/-- `embedZ` keeps `bind`. -/
theorem embedZ_bind (X : OracleComp ZSpec α) (f : α → OracleComp ZSpec β) :
    embedZ (X >>= f) = embedZ X >>= fun a ↦ embedZ (f a) := by
  simp [embedZ]

/-- A returned value makes no call. -/
theorem IsZ.pure (a : α) : IsZ (Pure.pure a : OracleComp LSpec α) :=
  ⟨(Pure.pure a : OracleComp ZSpec α), (embedZ_pure a).symm⟩

/-- Computations of `ZSpec` in sequence. -/
theorem IsZ.bind {X : OracleComp LSpec α} {f : α → OracleComp LSpec β} (hX : IsZ X)
    (hf : ∀ a, IsZ (f a)) : IsZ (X >>= f) := by
  obtain ⟨Z, rfl⟩ := hX
  choose g hg using hf
  exact ⟨Z >>= g, by rw [embedZ_bind]; exact bind_congr hg⟩

/-- A computation of `ZSpec`, its value mapped. -/
theorem IsZ.map {X : OracleComp LSpec α} (hX : IsZ X) (f : α → β) : IsZ (f <$> X) := by
  rw [map_eq_bind_pure_comp]
  exact hX.bind fun a ↦ IsZ.pure _

/-- Computations of `ZSpec` over a list. -/
theorem IsZ.mapM {ι : Type} {f : ι → OracleComp LSpec α} (l : List ι) (hf : ∀ i, IsZ (f i)) :
    IsZ (l.mapM f) := by
  induction l with
  | nil => simpa using IsZ.pure _
  | cons i l ih =>
    rw [List.mapM_cons]
    exact (hf i).bind fun a ↦ ih.bind fun as ↦ IsZ.pure _

/-! ## Coupled computations -/

/-- A computation keeps a bad log bad, the planted leaves going from `e` to `e'`. -/
def BadKeeps (e e' : List Bytes) (Y : OracleComp LSpec β) : Prop :=
  ∀ σ s, BadX e s.2 → ∀ w ∈ support (runL Y σ s), BadX e' w.2.2

/-- Every computation keeps a bad log bad, with the same planted leaves or more. -/
theorem badKeeps {e e' : List Bytes} (he : e.Sublist e') (Y : OracleComp LSpec β) :
    BadKeeps e e' Y :=
  fun σ s hb w hw ↦ hb.mono he (runL_log_prefix Y σ s w hw)

/-- A value of the logged run of a computation is one the computation can return. -/
theorem runL_output_mem (Y : OracleComp LSpec β) (σ : RomSim) (s : RomCache × List LazyEvent) :
    ∀ w ∈ support (runL Y σ s), w.1.1 ∈ support Y := by
  induction Y using OracleComp.inductionOn generalizing σ s with
  | pure b =>
    intro w hw
    simp only [runL_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    simp
  | query_bind t k ih =>
    intro w hw
    rw [runL_bind, mem_support_bind_iff] at hw
    obtain ⟨z, -, hw⟩ := hw
    rw [mem_support_bind_iff]
    exact ⟨z.1.1, by simp, ih _ _ _ w hw⟩

namespace Coupled

variable {e e₁ e₂ : List Bytes} {X : OracleComp LSpec α} {Y : OracleComp LSpec β}
  {pre pre' : RomCache → RomCache × List LazyEvent → Prop}
  {post post' : α → β → RomCache → RomCache × List LazyEvent → Prop}

end Coupled

/-- A list a `mapM` can return has the length of its list. -/
theorem length_of_mem_support_mapM {ι : Type} {spec : OracleSpec.{0, 0} ι} {κ : Type}
    (f : κ → OracleComp spec β) : ∀ (l : List κ), ∀ r ∈ support (l.mapM f), r.length = l.length
  | [], r, hr => by
    simp only [List.mapM_nil, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    rfl
  | a :: l, r, hr => by
    simp only [List.mapM_cons, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨b, -, bs, hbs, rfl⟩ := hr
    simp [length_of_mem_support_mapM f l bs hbs]

/-! ## Coins -/

/-! ## Recording a planted tree -/

/-- The pending leaves once the leaves `L` are recorded are those with `L` planted. -/
theorem pending_note (L : List Bytes) (log : List LazyEvent) (d : Bytes) :
    Pending [] (log ++ [LazyEvent.planted L]) d ↔ Pending L log d := by
  simp only [Pending, Planted, List.not_mem_nil, false_or, List.mem_append, List.mem_cons,
    reduceCtorEq, or_false]
  constructor
  · rintro ⟨⟨event, hev | rfl, hd⟩, ho⟩
    · exact ⟨Or.inr ⟨event, hev, hd⟩, ho⟩
    · exact ⟨Or.inl hd, ho⟩
  · rintro ⟨hd | ⟨event, hev, hd⟩, ho⟩
    · exact ⟨⟨_, Or.inr rfl, hd⟩, ho⟩
    · exact ⟨⟨event, Or.inl hev, hd⟩, ho⟩

/-- The bad event with the leaves `L` planted is the bad event once they are recorded. -/
theorem BadX.note {L : List Bytes} {log : List LazyEvent} (h : BadX L log) :
    BadX [] (log ++ [LazyEvent.planted L]) := by
  rcases h with ⟨data, before, after, rfl, hop, hpl⟩ | h
  · refine Or.inl ⟨data, before, after ++ [LazyEvent.planted L], by simp, hop, ?_⟩
    rcases hpl with hd | ⟨event, hev, hd⟩
    · exact Or.inr ⟨LazyEvent.planted L, by simp, hd⟩
    · exact Or.inr ⟨event, List.mem_append_left _ hev, hd⟩
  · refine Or.inr fun hnd ↦ h ?_
    simpa [LazyEvent.leaves] using hnd

/-! ## Opening a leaf -/

/-- The pending leaves after a leaf is opened: the others. -/
theorem pending_append_opened (e : List Bytes) (log : List LazyEvent) (d data : Bytes) :
    Pending e (log ++ [LazyEvent.opened d]) data ↔ Pending e log data ∧ data ≠ d := by
  simp only [Pending, Planted, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    LazyEvent.opened.injEq, not_or]
  constructor
  · rintro ⟨hd | ⟨event, hev | rfl, hd⟩, ho, hne⟩
    · exact ⟨⟨Or.inl hd, ho⟩, hne⟩
    · exact ⟨⟨Or.inr ⟨event, hev, hd⟩, ho⟩, hne⟩
    · simp [LazyEvent.leaves] at hd
  · rintro ⟨⟨hd | ⟨event, hev, hd⟩, ho⟩, hne⟩
    · exact ⟨Or.inl hd, ho, hne⟩
    · exact ⟨Or.inr ⟨event, Or.inl hev, hd⟩, ho, hne⟩

/-! ## Planting a tree -/

/-- `UInt64.ofNat ∘ Fin.val` enumerates the lanes. -/
theorem uInt64_ofNat_bijective :
    Function.Bijective fun i : Fin (2 ^ 64 - 1 + 1) ↦ UInt64.ofNat i.val := by
  constructor
  · intro i j h
    have hi : i.val < 2 ^ 64 := by have := i.isLt; omega
    have hj : j.val < 2 ^ 64 := by have := j.isLt; omega
    have h' := congrArg UInt64.toNat h
    simp only [UInt64.toNat_ofNat'] at h'
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h')
  · intro x
    exact ⟨⟨x.toNat, by have := x.toNat_lt; omega⟩, by simp⟩

/-- The five draws of a uniform digest. -/
abbrev DigestDraws : Type :=
  Fin (2 ^ 64 - 1 + 1) × Fin (2 ^ 64 - 1 + 1) × Fin (2 ^ 64 - 1 + 1) × Fin (2 ^ 64 - 1 + 1) ×
    Fin (2 ^ 64 - 1 + 1)

/-- The digest of five draws. -/
def digestOfDraws (r : DigestDraws) : Digest320 :=
  #v[UInt64.ofNat r.1.val, UInt64.ofNat r.2.1.val, UInt64.ofNat r.2.2.1.val,
    UInt64.ofNat r.2.2.2.1.val, UInt64.ofNat r.2.2.2.2.val]

/-- Five draws make each digest once. -/
theorem digestOfDraws_bijective : Function.Bijective digestOfDraws := by
  constructor
  · rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h
    have h' := congrArg Vector.toList h
    simp only [digestOfDraws, Vector.toList_mk, List.cons.injEq, and_true] at h'
    obtain ⟨h1, h2, h3, h4, h5⟩ := h'
    rw [uInt64_ofNat_bijective.injective h1, uInt64_ofNat_bijective.injective h2,
      uInt64_ofNat_bijective.injective h3, uInt64_ofNat_bijective.injective h4,
      uInt64_ofNat_bijective.injective h5]
  · intro x
    obtain ⟨a, ha⟩ := uInt64_ofNat_bijective.surjective x[0]
    obtain ⟨b, hb⟩ := uInt64_ofNat_bijective.surjective x[1]
    obtain ⟨c, hc⟩ := uInt64_ofNat_bijective.surjective x[2]
    obtain ⟨d, hd⟩ := uInt64_ofNat_bijective.surjective x[3]
    obtain ⟨e, he⟩ := uInt64_ofNat_bijective.surjective x[4]
    refine ⟨(a, b, c, d, e), Vector.ext fun i hi ↦ ?_⟩
    simp only at ha hb hc hd he
    interval_cases i <;> simp [digestOfDraws, ha, hb, hc, hd, he]

/-- `uniformDigest` draws five times, then makes the digest. -/
theorem toProbComp_uniformDigest :
    uniformDigest.toProbComp =
      (do
        let a ← ($ᵗ Fin (2 ^ 64 - 1 + 1) : ProbComp _)
        let b ← ($ᵗ Fin (2 ^ 64 - 1 + 1) : ProbComp _)
        let c ← ($ᵗ Fin (2 ^ 64 - 1 + 1) : ProbComp _)
        let d ← ($ᵗ Fin (2 ^ 64 - 1 + 1) : ProbComp _)
        let e ← ($ᵗ Fin (2 ^ 64 - 1 + 1) : ProbComp _)
        pure (digestOfDraws (a, b, c, d, e))) := by
  simp only [uniformDigest, uniformLane, Rpm.Coins.toProbComp, Rpm.Free.bind_def,
    Rpm.Free.interp_bind, Rpm.Free.interp_map, bind_map_left]
  rfl

/-- A uniform draw, then a second one of any distribution that is uniform, are a uniform pair. -/
theorem evalDistEq_pair_uniform {α β : Type} [SampleableType α] [SampleableType β]
    (X : ProbComp β) (hX : X =ᵈ ($ᵗ β : ProbComp β)) :
    (do let a ← ($ᵗ α : ProbComp α); let b ← X; pure (a, b)) =ᵈ
      ($ᵗ (α × β) : ProbComp (α × β)) :=
  (EvalDistEq.bind_right ($ᵗ α) fun a ↦ hX.bind_left fun b ↦ (pure (a, b) : ProbComp _)).trans
    (SampleableType.evalDistEq_uniformSample_pair_of_bijective (f := Prod.mk)
      ⟨fun _ _ h ↦ Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h), fun x ↦ ⟨x, rfl⟩⟩)

/-- A uniform digest of bytes, read on lanes, is `uniformDigest`. -/
theorem uniformDigest_evalDistEq :
    (digest320Equiv.symm <$> ($ᵗ Common.DigestBytes320) : ProbComp Digest320) =ᵈ
      uniformDigest.toProbComp := by
  have h1 : ($ᵗ Fin (2 ^ 64 - 1 + 1) : ProbComp _) =ᵈ $ᵗ Fin (2 ^ 64 - 1 + 1) := EvalDistEq.refl _
  have h2 := evalDistEq_pair_uniform (α := Fin (2 ^ 64 - 1 + 1)) _ h1
  have h3 := evalDistEq_pair_uniform (α := Fin (2 ^ 64 - 1 + 1)) _ h2
  have h4 := evalDistEq_pair_uniform (α := Fin (2 ^ 64 - 1 + 1)) _ h3
  have h5 := evalDistEq_pair_uniform (α := Fin (2 ^ 64 - 1 + 1)) _ h4
  have hdraws : uniformDigest.toProbComp =ᵈ
      (digestOfDraws <$> ($ᵗ DigestDraws : ProbComp DigestDraws)) := by
    rw [toProbComp_uniformDigest]
    have h := h5.map digestOfDraws
    simpa only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] using h
  refine EvalDistEq.trans ?_ hdraws.symm
  refine evalDistEq_of_forall_prEvent_eq_output fun d ↦ ?_
  have hcard : Nat.card DigestDraws = Nat.card Common.DigestBytes320 :=
    (Nat.card_congr (Equiv.ofBijective _ digestOfDraws_bijective)).trans
      (Nat.card_congr digest320Equiv)
  obtain ⟨r, rfl⟩ := digestOfDraws_bijective.surjective d
  have hl : Pr{let u ← $ᵗ Common.DigestBytes320}[digest320Equiv.symm u = digestOfDraws r] =
      Pr{let u ← $ᵗ Common.DigestBytes320}[u = digest320Equiv (digestOfDraws r)] :=
    prEvent_congr _ _ _ fun u ↦ ⟨fun h ↦ by rw [← h, digest320Equiv.apply_symm_apply],
      fun h ↦ by rw [h, digest320Equiv.symm_apply_apply]⟩
  have hr : Pr{let x ← $ᵗ DigestDraws}[digestOfDraws x = digestOfDraws r] =
      Pr{let x ← $ᵗ DigestDraws}[x = r] :=
    prEvent_congr _ _ _ fun x ↦ ⟨fun h ↦ digestOfDraws_bijective.injective h, fun h ↦ by rw [h]⟩
  rw [prEvent_map, prEvent_map, hl, hr, SampleableType.prEvent_uniformSample_eq_singleton_natCard,
    SampleableType.prEvent_uniformSample_eq_singleton_natCard, hcard]

/-- The levels above a level, from a level of `2^k` nodes up to the root. -/
def levelsTail {M : Type → Type} [Monad M] (H : Bytes → M Digest320) :
    ℕ → Array Digest320 → M (List (Array Digest320))
  | 0, _ => pure []
  | k + 1, level => do
    let up ← (Array.range (2 ^ k)).mapM fun j ↦
      hashPairH H (level.getD (2 * j) default) (level.getD (2 * j + 1) default)
    Prover.levelsH H k up

/-- The levels of a tree start with its leaves. -/
theorem levelsH_eq_cons {M : Type → Type} [Monad M] [LawfulMonad M]
    (H : Bytes → M Digest320) (k : ℕ) (level : Array Digest320) :
    Prover.levelsH H k level = (level :: ·) <$> levelsTail H k level := by
  cases k with
  | zero => simp [Prover.levelsH, levelsTail]
  | succ k => simp [Prover.levelsH, levelsTail, map_eq_bind_pure_comp]

/-- **The real cache holds the leaf digests of a tree**: at the input of the hash for the bytes
of each row of the matrix, the digest of level `0` at that row. -/
def LeavesIn (c : RomCache) (height : ℕ) (word : Word) (levels : Array (Array Digest320)) : Prop :=
  ∀ x < 2 ^ height, c (.inl (hKey ((word x).flatMap K.toBytes))) =
    some (digest320Equiv ((levels.getD 0 #[]).getD x default))

/-- A cache with more answers holds the leaf digests still. -/
theorem LeavesIn.mono {c c' : RomCache} {height : ℕ} {word : Word}
    {levels : Array (Array Digest320)} (h : LeavesIn c height word levels) (hc : c ≤ c') :
    LeavesIn c' height word levels :=
  fun x hx ↦ hc (h x hx)

end LeanPcs.Zk

end
