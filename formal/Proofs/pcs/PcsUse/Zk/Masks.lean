module

public import LeanVM.Pcs.Zk.Masks
public import PcsUse.Zk.Hybrids

/-!
# The law of the honest prover's masks

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Masks.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

The masks of the zero-knowledge layout (`draws zkAttempts (uniformTable m)`) are uniform on the
lists of `zkAttempts` tables, so a bijection of these lists keeps their law, as VCVio's.
-/

@[expose] public section

-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp

/-! ## The masks are uniform -/

omit [ZkLayout] in
theorem forall₂_replicate {A : Type} {S : Set A} (c : Rpm.Coins A) :
    ∀ (n : Nat) (r : List A), List.Forall₂ (fun a (_ : Rpm.Coins A) ↦ a ∈ S) r (List.replicate n c) ↔
      r.length = n ∧ ∀ x ∈ r, x ∈ S
  | 0, r => by cases r <;> simp
  | n + 1, r => by
    cases r with
    | nil => simp
    | cons a r =>
      rw [List.replicate_succ, List.forall₂_cons, forall₂_replicate c n r]
      simp only [List.length_cons, List.mem_cons, forall_eq_or_imp]
      grind

omit [ZkLayout] in
/-- `n` independent draws are uniform on the lists of `n` entries of `S`. -/
theorem draws_zUniformOn {A : Type} {c : Rpm.Coins A} {S : Set A} (h : c.ZUniformOn S) (n : Nat) :
    (draws n c).ZUniformOn {l | l.length = n ∧ ∀ x ∈ l, x ∈ S} := by
  have := Rpm.zUniformOn_mapM (α := A) (ι := Rpm.Coins A) id (fun _ ↦ S) (List.replicate n c)
    (fun x hx ↦ by rw [List.eq_of_mem_replicate hx]; exact h)
  have hs : {l : List A | l.length = n ∧ ∀ x ∈ l, x ∈ S} = {r | List.Forall₂
      (fun a (_ : Rpm.Coins A) ↦ a ∈ S) r (List.replicate n c)} :=
    Set.ext fun r ↦ (forall₂_replicate c n r).symm
  rw [hs]
  exact this

omit [ZkLayout] in
/-- `K.ofBits ∘ Fin.val` enumerates `K`. -/
theorem ofBits_bijective' : Function.Bijective fun i : Fin (2 ^ 64) ↦ K.ofBits i.val := by
  refine ⟨fun i j h ↦ Fin.ext ?_, fun x ↦ ⟨⟨x.1.toNat, x.1.toNat_lt⟩, ?_⟩⟩
  · have := congrArg (fun x : K ↦ x.1.toNat) h
    simpa [K.ofBits, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using this
  · cases x with | ofLane v => simp [K.ofBits]

omit [ZkLayout] in
/-- **`uniformWord` is uniform on `K`.** -/
theorem uniformWord_zUniformOn : uniformWord.ZUniformOn Set.univ := by
  have hb : Function.Bijective fun i : Fin (2 ^ 64 - 1 + 1) ↦ K.ofBits i.val :=
    ofBits_bijective'.comp (finCongr (by norm_num)).bijective
  have := Rpm.zUniformOn_map (Rpm.zUniformOn_coin (2 ^ 64 - 1)) hb.injective.injOn
  rwa [Set.image_univ, hb.surjective.range_eq] at this

omit [ZkLayout] in
/-- **A table of uniform words is uniform on the tables.** -/
theorem uniformTable_zUniformOn (m : Nat) : (uniformTable m).ZUniformOn Set.univ := by
  let F : List K → Vector K (2 ^ m) := fun words ↦ Vector.ofFn fun i ↦ words.getD i.val 0
  have hD := draws_zUniformOn uniformWord_zUniformOn (2 ^ m)
  have hinj : Set.InjOn F {l | l.length = 2 ^ m ∧ ∀ x ∈ l, x ∈ (Set.univ : Set K)} := by
    intro l₁ h₁ l₂ h₂ h
    refine List.ext_getElem (h₁.1.trans h₂.1.symm) fun i hi₁ hi₂ ↦ ?_
    have := congrArg (fun v : Vector K (2 ^ m) ↦ v[i]'(h₁.1 ▸ hi₁)) h
    simpa [F, hi₁, hi₂] using this
  have := Rpm.zUniformOn_map hD hinj
  have himg : F '' {l | l.length = 2 ^ m ∧ ∀ x ∈ l, x ∈ (Set.univ : Set K)} = Set.univ := by
    refine Set.eq_univ_of_forall fun v ↦ ⟨v.toList, ⟨by simp, fun _ _ ↦ trivial⟩, ?_⟩
    ext i hi
    simp [F]
  rwa [himg] at this

omit [ZkLayout] in
/-- **The masks are uniform on the lists of `zkAttempts` tables.** -/
theorem draws_zkAttempts_zUniformOn (m : Nat) :
    (draws zkAttempts (uniformTable m)).ZUniformOn {l | l.length = zkAttempts} := by
  have := draws_zUniformOn (uniformTable_zUniformOn m) zkAttempts
  simpa using this

/-- The masks' law, in VCVio. -/
noncomputable def masksLaw (m : Nat) : ProbComp (List (Vector K (2 ^ m))) :=
  (draws zkAttempts (uniformTable m)).toProbComp

omit [ZkLayout] in
/-- Every draw of the masks has `zkAttempts` tables. -/
theorem length_of_mem_support_masksLaw {m : Nat} {masks : List (Vector K (2 ^ m))}
    (h : masks ∈ support (masksLaw m)) : masks.length = zkAttempts := by
  by_contra hne
  have h0 : Rpm.Pr (draws zkAttempts (uniformTable m)) (· = masks) = 0 := by
    classical
    rw [(draws_zkAttempts_zUniformOn m).2.2 masks]
    simp [hne]
  have := Rpm.prEvent_toProbComp (draws zkAttempts (uniformTable m)) (· = masks)
  rw [h0] at this
  simp only [Rat.cast_zero, ENNReal.ofReal_zero] at this
  exact ((OracleComp.prEvent_eq_zero_iff _ _).mp this) masks h rfl

omit [ZkLayout] in
/-- **A bijection of the lists of `zkAttempts` tables keeps the masks' law.** -/
theorem masksLaw_map_evalDistEq {m : Nat} (f : List (Vector K (2 ^ m)) → List (Vector K (2 ^ m)))
    (hf : Set.BijOn f {l | l.length = zkAttempts} {l | l.length = zkAttempts}) :
    f <$> masksLaw m =ᵈ masksLaw m := by
  have hU := draws_zkAttempts_zUniformOn m
  have hmap := Rpm.zUniformOn_map_self hU hf.mapsTo hf.injOn
  have hsame := Rpm.Coins.ZSameLaw.of_uniformOn hmap hU
  rw [masksLaw, ← Rpm.Coins.toProbComp_map]
  refine evalDistEq_of_forall_prEvent_eq_output fun x ↦ ?_
  rw [Rpm.prEvent_toProbComp, Rpm.prEvent_toProbComp, hsame]

omit [ZkLayout] in
/-- **Replacing one table of the masks by a bijective image keeps their law.** -/
theorem masksLaw_modify_evalDistEq {m : Nat} (i : Nat) {g : Vector K (2 ^ m) → Vector K (2 ^ m)}
    (hg : Function.Bijective g) : (fun masks ↦ masks.modify i g) <$> masksLaw m =ᵈ masksLaw m := by
  classical
  refine masksLaw_map_evalDistEq _ ⟨fun l hl ↦ by simpa using hl, fun l₁ h₁ l₂ h₂ h ↦ ?_,
    fun l hl ↦ ⟨l.modify i (Function.invFun g), by simpa using hl, ?_⟩⟩
  · refine List.ext_getElem (h₁.trans h₂.symm) fun j hj₁ hj₂ ↦ ?_
    have := congrArg (fun l ↦ l[j]?) h
    simp only [List.getElem?_modify] at this
    simp only [Set.mem_ofPred_eq] at h₁ h₂
    by_cases hij : i = j
    · subst hij
      simpa [hj₁, hj₂, hg.injective.eq_iff] using this
    · simpa [hij, hj₁, hj₂] using this
  · refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [Function.rightInverse_invFun hg.surjective _]
    · simp [hij]

end LeanPcs.Zk.Masked
