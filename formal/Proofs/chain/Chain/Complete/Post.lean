module

public import Chain.Complete.Trace
import Pi2.Sound.Chan
public import Chain.Natural

/-!
# What every result of a channel computation satisfies

`Post x P`: every successful run of the channel computation `x` (in `Id`) ends with a value satisfying `P`. With it:
the stream's reads hand back their bytes' counts (`post_take`, `post_readPublic`: each claim hash `40` bytes), D8t's
reduction after `t` keeps the head's hashes (`post_tailWith`); the honest
stream's tables are leanPCS's commitments at the permutation (`streamWith_commits`); the traced verifier's head is
`Pi2.Complete.headOf`'s (`headOf_of_verifyT`).
-/

@[expose] public section

namespace Chain.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization Chain.Natural
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization
  Recursion.Natural

/-- **Every successful run of `x` ends in `P`.** -/
def Post {α : Type} (x : ChanM Id α) (P : α → Prop) : Prop :=
  ∀ s r s', (x.run s).run = some (r, s') → P r

theorem post_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Post (pure a : ChanM Id α) P := by
  intro s r s' hr
  cases hr
  exact h

theorem post_failure {α : Type} (P : α → Prop) : Post (failure : ChanM Id α) P := by
  intro s r s' hr
  rw [StateT.run_failure, OptionT.run_failure] at hr
  cases hr

theorem post_mono {α : Type} {x : ChanM Id α} {P Q : α → Prop} (h : Post x P) (hPQ : ∀ a, P a → Q a) : Post x Q :=
  fun s r s' hr ↦ hPQ r (h s r s' hr)

theorem post_true {α : Type} (x : ChanM Id α) : Post x fun _ ↦ True := fun _ _ _ _ ↦ trivial

/-- A run of a sequence: the first's, then the second's from where it left the channel. -/
theorem run_bind_some {α β : Type} {x : ChanM Id α} {f : α → ChanM Id β} {s s' : Chan} {r : β}
    (h : ((x >>= f).run s).run = some (r, s')) :
    ∃ a s₁, (x.run s).run = some (a, s₁) ∧ ((f a).run s₁).run = some (r, s') := by
  have e := bind_run x f s
  change ((x >>= f) s).run = some (r, s') at h
  rw [e] at h
  change Option.elim ((x s).run) none (fun p ↦ ((f p.1) p.2).run) = some (r, s') at h
  rcases hx : (x s).run with _ | ⟨a, s₁⟩
  · rw [hx] at h; cases h
  · rw [hx] at h
    exact ⟨a, s₁, hx, h⟩

theorem post_bind {α β : Type} {x : ChanM Id α} {f : α → ChanM Id β} {Q : α → Prop} {P : β → Prop}
    (hx : Post x Q) (hf : ∀ a, Q a → Post (f a) P) : Post (x >>= f) P := by
  intro s r s' hr
  obtain ⟨a, s₁, h1, h2⟩ := run_bind_some hr
  exact hf a (hx s a s₁ h1) s₁ r s' h2

theorem post_bind_true {α β : Type} {x : ChanM Id α} {f : α → ChanM Id β} {P : β → Prop}
    (hf : ∀ a, Post (f a) P) : Post (x >>= f) P :=
  post_bind (post_true x) fun a _ ↦ hf a

/-- `take n` gives `n` bytes. -/
theorem post_take (n : ℕ) : Post (take (m := Id) n) fun b ↦ b.length = n := by
  intro s r s' hr
  have e := Pi2.Sound.runC_take (m := Id) n s
  unfold Pi2.Sound.runC at e
  rw [e] at hr
  split at hr
  next hle =>
    cases hr
    simp only [slice, List.length_take, List.length_drop]
    omega
  · cases hr

/-- The hashes `readPublic` reads: one a hash read, each `40` bytes. -/
theorem post_readPublic (reads : List Read) (acc : List E × List Bytes × List Bytes) :
    Post (reads.foldlM (fun (scalars, hashes, roots) r ↦ match r with
      | .integer b => do return (scalars ++ [← nextInteger (m := Id) b], hashes, roots)
      | .root => do
        let ((head, scalar), bytes) ← nextRoot (m := Id)
        return (scalars ++ [head, scalar], hashes, roots ++ [bytes])
      | .scalar => do return (scalars ++ [← nextScalar (m := Id)], hashes, roots)
      | .hash => do
        let b ← take (m := Id) 40
        return (scalars ++ (List.range 5).map (fun k ↦ ofK (beK (slice b (8 * k) (8 * k + 8)))), hashes ++ [b],
          roots)) acc)
      fun res ↦ res.2.1.length = acc.2.1.length + (reads.filter (· == .hash)).length ∧
        ((∀ h ∈ acc.2.1, h.length = 40) → ∀ h ∈ res.2.1, h.length = 40) := by
  induction reads generalizing acc with
  | nil => exact post_pure ⟨by simp, fun h ↦ h⟩
  | cons r rs ih =>
    obtain ⟨scalars, hashes, roots⟩ := acc
    rw [List.foldlM_cons]
    cases r with
    | hash =>
      refine post_bind (Q := fun (res : List E × List Bytes × List Bytes) ↦
          ∃ b : Bytes, res.2.1 = hashes ++ [b] ∧ b.length = 40)
        (post_bind (post_take 40) fun b hb ↦ post_pure ⟨b, rfl, hb⟩) fun res ⟨b, hres, hb⟩ ↦ ?_
      refine post_mono (ih res) fun res' ⟨h1, h2⟩ ↦ ⟨?_, fun h0 ↦ h2 ?_⟩
      · rw [h1, hres]; simp; omega
      · intro h hh
        rw [hres] at hh
        rcases List.mem_append.mp hh with hh | hh
        · exact h0 h hh
        · rw [List.mem_singleton.mp hh]; exact hb
    | _ =>
      refine post_bind (Q := fun (res : List E × List Bytes × List Bytes) ↦ res.2.1 = hashes) ?_ fun res hres ↦ ?_
      all_goals first
        | exact post_bind_true fun _ ↦ post_pure rfl
        | (refine post_mono (ih res) fun res' ⟨h1, h2⟩ ↦ ⟨?_, fun h0 ↦ h2 ?_⟩
           · rw [h1, hres]; simp
           · rw [hres]; exact h0)

/-- **`readPublic`'s hashes**: one a hash read, each `40` bytes. -/
theorem post_readPublic' (reads : List Read) (statement : List E) :
    Post (readPublic (m := Id) reads statement) fun res ↦
      res.2.1.length = (reads.filter (· == .hash)).length ∧ ∀ h ∈ res.2.1, h.length = 40 :=
  post_mono (post_readPublic reads (statement, [], [])) fun (res : List E × List Bytes × List Bytes) h ↦
    ⟨by simpa using h.1, h.2 fun _ hh ↦ by simp at hh⟩

section Id

variable (π : KeccakState → Id KeccakState)

/-- **The head's hashes**: one a hash read, each `40` bytes. -/
theorem post_headWith (spec : VerifierSpec) (statement : List E) :
    Post (headWith π spec statement) fun h ↦
      h.hashes.length = (spec.reads.filter (· == .hash)).length ∧ ∀ x ∈ h.hashes, x.length = 40 := by
  unfold headWith
  exact post_bind (post_readPublic' spec.reads statement) fun p hp ↦
    post_bind_true fun _ ↦ post_bind_true fun _ ↦ post_bind_true fun _ ↦ post_bind_true fun _ ↦ post_pure hp

/-- **The reduction after `t`** keeps the head's hashes, with either fold. -/
theorem post_tailWith (spec : VerifierSpec) (head : Head) :
    Post (tailWith π spec head) fun r ↦ r.hashes = head.hashes := by
  unfold tailWith
  split
  · rw [Pi2.Piop.reduceValuesWith_eq]
    refine post_bind_true fun _ ↦ post_bind_true fun _ ↦ post_bind_true fun _ ↦ ?_
    split
    · exact post_failure _
    · exact post_pure rfl
  · rw [Pi2.Piop.reduceBlockWith_eq]
    refine post_bind_true fun c ↦ post_bind_true fun x ↦ post_bind_true fun b ↦ post_bind_true fun rho ↦ ?_
    rcases h : Pi2.Piop.blockTail spec head c x b.toArray rho with _ | r
    · exact post_failure _
    · refine post_pure ?_
      simp only [Pi2.Piop.blockTail] at h
      split_ifs at h
      unfold Pi2.Piop.blockFinish at h
      obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl

/-- **The traced verifier's runs**: the head from the seed's channel, then the tail. -/
theorem verifyT_parts {inst : Instance} {claim stream : Bytes} {head : Head} {r : Reduced}
    (h : Id.run (verifyTWith π inst claim stream) = some (head, r)) :
    ∃ publicInput s₁ s₂, Spec.Pi2.publicInputOf claim = some publicInput ∧
      ((headWith π inst.spec (statementWords publicInput)).run
          (Chan.init (Id.run (Spec.Chain.chainStateWith π (inst.spec.fold.name ++ inst.iv ++ claim))) stream)).run =
        some (head, s₁) ∧ ((tailWith π inst.spec head).run s₁).run = some (r, s₂) := by
  unfold verifyTWith at h
  rcases hp : Spec.Pi2.publicInputOf claim with _ | publicInput
  · rw [hp] at h; cases h
  · rw [hp] at h
    simp only [Id.run_bind] at h
    set seed := Id.run (Spec.Chain.chainStateWith π (inst.spec.fold.name ++ inst.iv ++ claim))
    rcases hrun : ((do
        let head ← headWith π inst.spec (statementWords publicInput)
        let reduced ← tailWith π inst.spec head
        finish
        return (head, reduced) : ChanM Id (Head × Reduced)).run (Chan.init seed stream)).run with _ | ⟨⟨hd, rd⟩, s₃⟩
    · rw [hrun] at h; cases h
    · rw [hrun] at h
      cases h
      obtain ⟨hd', s₁, h1, h2⟩ := run_bind_some hrun
      obtain ⟨rd', s₂, h3, h4⟩ := run_bind_some h2
      obtain ⟨_, s₄, _, h6⟩ := run_bind_some h4
      cases h6
      exact ⟨publicInput, s₁, s₂, rfl, h1, h3⟩

/-- **The traced verifier's head is the stream's head** (`Pi2.Complete.headOf`). -/
theorem headOf_of_verifyT {inst : Instance} {claim stream : Bytes} {head : Head} {r : Reduced}
    (h : Id.run (verifyTWith π inst claim stream) = some (head, r)) :
    Pi2.Complete.headOf π inst claim stream = some head := by
  obtain ⟨publicInput, s₁, -, hp, h1, -⟩ := verifyT_parts π h
  unfold Pi2.Complete.headOf
  rw [hp]
  simp only
  change Option.map Prod.fst (((headWith π inst.spec (statementWords publicInput)).run
    (Chan.init (Id.run (Spec.Chain.chainStateWith π (inst.spec.fold.name ++ inst.iv ++ claim))) stream)).run) =
      some head
  rw [h1]
  rfl

/-- A computation of `Id` lifted into the channel gives its value. -/
theorem post_liftChan {α : Type} (x : Id α) : Post (liftChan x) fun a ↦ a = Id.run x := by
  intro s r s' hr
  have h2 : some (r, s') = some (Id.run x, s) := hr.symm.trans (lift_run x s)
  cases h2
  rfl

/-- **The honest stream's tables are commitments at the permutation.** -/
theorem streamWith_commits {inst : Instance} {claim reads : Bytes} {w : Array K} {stream : Bytes}
    {wCom : Spec.LeanPcs.Prover.Committed inst.circuit.witnessShape}
    {qCom : Spec.LeanPcs.Prover.Committed ⟨(stackVars inst.circuit.logN).2.1⟩}
    (h : Id.run (streamWith π inst claim reads w) = some (stream, wCom, qCom)) :
    (∃ words, Id.run (Spec.LeanPcs.Prover.commit π inst.circuit.witnessShape words) = some wCom) ∧
      ∃ words, Id.run (Spec.LeanPcs.Prover.commit π ⟨(stackVars inst.circuit.logN).2.1⟩ words) =
        some qCom := by
  unfold streamWith at h
  simp only [Id.run_bind] at h
  generalize hrun : (StateT.run _ (Chan.init _ []) : OptionT Id _).run = o at h
  rcases o with _ | ⟨⟨wc, qc⟩, c⟩
  · cases h
  · cases h
    have key : ∀ {β : Type} {P : β → Prop} (x : ChanM Id β) (s : Chan) (b : β) (c' : Chan),
        (x.run s).run = some (b, c') → Post x P → P b := fun x s b c' h hp ↦ hp s b c' h
    refine key (P := fun p : Spec.LeanPcs.Prover.Committed inst.circuit.witnessShape ×
        Spec.LeanPcs.Prover.Committed ⟨(stackVars inst.circuit.logN).2.1⟩ ↦
        (∃ words, Id.run (Spec.LeanPcs.Prover.commit π inst.circuit.witnessShape words) = some p.1) ∧
          ∃ words, Id.run (Spec.LeanPcs.Prover.commit π ⟨(stackVars inst.circuit.logN).2.1⟩ words) =
            some p.2) _ _ _ _ hrun ?_
    refine post_bind_true fun _ ↦ post_bind (post_liftChan _) fun o ho ↦ ?_
    rcases o with _ | wc
    · exact post_failure _
    · refine post_bind_true fun _ ↦ post_bind_true fun _ ↦ post_bind (post_liftChan _) fun o' ho' ↦ ?_
      rcases o' with _ | qc
      · exact post_failure _
      · exact post_bind_true fun _ ↦ post_bind_true fun _ ↦ post_bind_true fun _ ↦
          post_pure ⟨⟨_, ho.symm⟩, ⟨_, ho'.symm⟩⟩

end Id

end Chain.Complete

end
