module

public import VerifierCircuit.Proof.WhirLevelUForwardSteps
public import VerifierCircuit.Proof.WhirLevelUKeptEnd
public import VerifierCircuit.Proof.WhirAlgebra

/-! # The end of a level from an accepting stock run

After the opening of its tree, a level only lifts build steps: the coordinates of the queries, the glued claim, the
residual and the sums of the values and coordinates of the queries (`levelEnd`). Such a walk keeps the transcript and
records honestly (`LiftedRun`), so it replays the empty stock program.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- A run of `f` from `t` that keeps the transcript and records honestly. -/
def LiftedRun {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (P : α → Builder → Prop) : Prop :=
  Replay s ((f.run t).run) (fun r b => r.2 = t ∧ P r.1 b)

namespace LiftedRun

variable {α β : Type} {s : Builder} {t : Transcript} {P : α → Builder → Prop} {Q : β → Builder → Prop}

theorem pure (hs : Allocated s) {a : α} (h : P a s) : LiftedRun s t (Pure.pure a) P :=
  Replay.pure hs ⟨rfl, h⟩

theorem lift {f : Build α} (h : Replay s f P) : LiftedRun s t (liftM f) P := by
  unfold LiftedRun
  change Replay s (f >>= fun a => Pure.pure (a, t)) _
  exact h.bind fun a b hb _ ha => Replay.pure hb ⟨rfl, ha⟩

theorem bind {f : Walk α} {g : α → Walk β} (hf : LiftedRun s t f P)
    (hg : ∀ a b, Allocated b → Extends s b → P a b → LiftedRun b t (g a) Q) : LiftedRun s t (f >>= g) Q := by
  unfold LiftedRun at *
  rw [StateT.run_bind]
  exact hf.bind fun ⟨a, u⟩ b hb e ⟨hu, ha⟩ => by
    subst hu
    exact (hg a b hb e ha).imp fun _ _ _ _ h => h

/-- A map of steps that keep the transcript, each from an extension of `s`. -/
theorem mapM {γ : Type} {f : γ → Walk α} {B : α → Builder → Prop}
    (grow : ∀ {y b c}, B y b → b.values.size ≤ c.values.size → B y c) :
    ∀ (xs : List γ) {s : Builder}, Allocated s → (∀ x ∈ xs, ∀ q, Allocated q → s.values.size ≤ q.values.size →
      LiftedRun q t (f x) B) → LiftedRun s t (xs.mapM f) (fun ys b => ys.length = xs.length ∧ ∀ y ∈ ys, B y b)
  | [], _, hs, _ => LiftedRun.pure hs ⟨rfl, fun _ h => nomatch h⟩
  | x :: xs, s, hs, each => by
    rw [List.mapM_cons]
    refine (each x (by simp) s hs le_rfl).bind fun y b hb e hy => ?_
    refine (LiftedRun.mapM (B := B) grow xs hb fun z hz q hq sq => each z (by simp [hz]) q hq (e.size.trans sq)).bind
      fun ys c hc e' ⟨hl, hys⟩ => LiftedRun.pure hc ⟨by simp [hl], fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact grow hy e'.size
    · exact hys z hz

/-- A loop whose body keeps the transcript and an invariant `I` of the processed elements. -/
theorem forIn {γ : Type} (xs : List γ) (init : β) (body : γ → β → Walk (ForInStep β))
    (I : List γ → β → Builder → Prop) (hs : Allocated s) (h0 : I [] init s)
    (step : ∀ pre x rest b q, xs = pre ++ x :: rest → Allocated q → s.values.size ≤ q.values.size → I pre b q →
      LiftedRun q t (body x b) (fun r q' => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b' q')) :
    LiftedRun s t (ForIn.forIn xs init body) (I xs) := by
  suffices h : ∀ ys pre b q, xs = pre ++ ys → Allocated q → s.values.size ≤ q.values.size → I pre b q →
      LiftedRun q t (ForIn.forIn ys b body) (I (pre ++ ys)) by
    simpa using h xs [] init s rfl hs le_rfl h0
  intro ys
  induction ys with
  | nil => intro pre b q _ hq _ hb; simpa using LiftedRun.pure hq hb
  | cons x ys ih =>
    intro pre b q hxs hq sq hb
    rw [List.forIn_cons]
    refine (step pre x ys b q hxs hq sq hb).bind fun r c hc e ⟨b', hr, hb'⟩ => ?_
    subst hr
    simpa using ih (pre ++ [x]) b' c (by simp [hxs]) hc (sq.trans e.size) hb'

/-- A walk that keeps the transcript replays the empty stock program. -/
theorem forwardU {f : Walk α} {y : β} {R : (Word → UInt64) → α → β → Prop} (h : Allocated s → LiftedRun s t f P)
    (names : ∀ a b, P a b → ∀ w, Agrees w b → R w a y) : ForwardU s t f (Pure.pure y) P R := by
  constructor
  intro q q' z sync run
  cases run
  obtain ⟨⟨a, u⟩, b, re, hb, e, hu, ha⟩ := h sync.allocated
  subst hu
  obtain ⟨hon, rd⟩ := And.intro (e.honest sync.honest) (sync.ready.lift e)
  refine ⟨a, u, b, re, ⟨e.size, fun w hw => e.agrees hw, rfl, [], [], by simp, by simp, by simp,
    fun w hw => by simp [frontBytes, activeWords]⟩, ⟨hb, rd, hon, sync.proof, sync.live,
    fun w hw => sync.sponge w (e.agrees hw)⟩, ha, names a b ha⟩

end LiftedRun

/-- The sums of a level after its opening: the residual, and the values and coordinates of the queries, each added to
the sums over the levels at the last bit `last` of the level. -/
def levelSums (state : FoldState) (last claim : Val) (root : Digest) (folds : List Val)
    (glued : List Spec.VerifierCircuit.Whir.Glued) (residual values : List Val) (normalized : List (List Val))
    (pool : Universal.Merkle.Pool) : Walk (FoldState × Universal.Merkle.Pool) := do
  let sums ← List.mapM (fun x => liftM (x.1.add x.2)) (state.residual.zip residual)
  let acc ← forIn (state.values.zip state.normalized).zipIdx #[] fun x acc => do
    let v ← liftM values[if x.2 < values.length then x.2 else 0]?
    let v ← liftM (last.mul v)
    let sum ← liftM (x.1.1.add v)
    let xs ← liftM normalized[if x.2 < values.length then x.2 else 0]?
    let coords ← List.mapM (fun y => do
        let v ← liftM (last.mul y.2)
        liftM (y.1.add v)) (x.1.2.zip xs)
    pure (ForInStep.yield (acc.push (sum, coords ++ List.drop xs.length x.1.2)))
  pure (⟨claim, root, folds, glued, sums ++ List.drop residual.length state.residual, acc.toList.map (·.1),
    acc.toList.map (·.2)⟩, pool)

/-- `levelEnd` with its sums named and the coordinates at `mu` variables. -/
theorem levelEnd_split (state : FoldState) (slot : Level) (logN : Nat) (claim : Val) (folds residual : List Val)
    (root : Digest) (ood : List Val) (value lambda : Val) (positions values : List Val)
    (pool : Universal.Merkle.Pool) :
    levelEnd state slot logN claim folds residual root ood value lambda positions values pool =
      liftM (Spec.VerifierCircuit.Whir.coordinates (logN - folds.length) positions) >>= fun normalized =>
      if lambda ≠ Val.constant 0 then do
        let ps ← liftM (powers lambda positions.length)
        let weights ← List.mapM (fun x => liftM (x.1.mul x.2)) (ps.zip slot.queries)
        let d ← liftM (dot weights values)
        let e ← liftM (lambda.mul d)
        let f ← liftM (value.add e)
        let g ← liftM (lambda.mul f)
        let claim' ← liftM (claim.add g)
        levelSums state slot.last claim' root folds (state.glued ++ [⟨folds.length, lambda, ood, normalized, weights⟩])
          residual values normalized pool
      else levelSums state slot.last claim root folds state.glued residual values normalized pool := by
  rfl

theorem levelSums_lifted {s : Builder} {t : Transcript} (hs : Allocated s) (state : FoldState) {last claim : Val}
    (root : Digest) (folds : List Val) (glued : List Spec.VerifierCircuit.Whir.Glued) {residual values : List Val}
    {normalized : List (List Val)} (pool : Universal.Merkle.Pool) (hlast : ValBound last s)
    (hres : ListBound state.residual s) (hvals : ListBound state.values s)
    (hnorm : ∀ cs ∈ state.normalized, ListBound cs s) (hr : ListBound residual s) (hv : ListBound values s)
    (hne : values ≠ []) (hn : normalized.length = values.length ∧ ∀ cs ∈ normalized, ListBound cs s) :
    LiftedRun s t (levelSums state last claim root folds glued residual values normalized pool)
      (fun r _ => r.2 = pool) := by
  unfold levelSums
  refine (LiftedRun.mapM (B := ValBound) (fun h size => valBound_grow h size) _ hs fun x hx q hq sq => ?_).bind
    fun sums b₁ hb₁ e₁ _ => ?_
  · have mem := List.of_mem_zip hx
    exact LiftedRun.lift (add_replay hq _ _ (valBound_grow (hres _ mem.1) sq) (valBound_grow (hr _ mem.2) sq))
  refine (LiftedRun.forIn _ _ _ (fun _ _ _ => True) hb₁ trivial
    fun pre x rest acc q hxs hq sq _ => ?_).bind fun _ b₂ hb₂ _ _ => LiftedRun.pure hb₂ rfl
  have mem : x.1 ∈ state.values.zip state.normalized := by
    have : x ∈ (state.values.zip state.normalized).zipIdx := hxs ▸ List.mem_append_right _ List.mem_cons_self
    exact List.fst_mem_of_mem_zipIdx this
  have hm := List.of_mem_zip mem
  have q₀ := e₁.size.trans sq
  have hj : (if x.2 < values.length then x.2 else 0) < values.length := by
    split
    · assumption
    · exact List.length_pos_of_ne_nil hne
  have hjn : (if x.2 < values.length then x.2 else 0) < normalized.length := hn.1 ▸ hj
  simp only [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjn]
  refine (LiftedRun.lift (P := fun v b => v = values[_]) (Replay.pure hq rfl)).bind fun v c₀ hc₀ e₀ hv₀ => ?_
  subst hv₀
  refine (LiftedRun.lift (mul_replay hc₀ last _ (valBound_grow hlast (q₀.trans e₀.size))
    (valBound_grow (hv _ (List.getElem_mem hj)) (q₀.trans e₀.size)))).bind fun m c₁ hc₁ e₁' hm₁ => ?_
  have q₁ := q₀.trans (e₀.size.trans e₁'.size)
  refine (LiftedRun.lift (add_replay hc₁ _ _ (valBound_grow (hvals _ hm.1) q₁) hm₁)).bind
    fun sum c₂ hc₂ e₂ _ => ?_
  refine (LiftedRun.lift (P := fun xs b => xs = normalized[_]) (Replay.pure hc₂ rfl)).bind
    fun xs c₃ hc₃ e₃ hxs₃ => ?_
  subst hxs₃
  have q₃ := q₁.trans (e₂.size.trans e₃.size)
  refine (LiftedRun.mapM (B := ValBound) (fun h size => valBound_grow h size) _ hc₃ fun y hy q' hq' sq' => ?_).bind
    fun coords c₄ hc₄ _ _ => LiftedRun.pure hc₄ ⟨_, rfl, trivial⟩
  have my := List.of_mem_zip hy
  have big := q₃.trans sq'
  refine (LiftedRun.lift (mul_replay hq' last y.2 (valBound_grow hlast big)
    (valBound_grow (hn.2 _ (List.getElem_mem hjn) _ my.2) big))).bind fun m' c d e' hm' => ?_
  exact LiftedRun.lift (add_replay d _ _ (valBound_grow (hnorm _ hm.2 _ my.1) (big.trans e'.size)) hm')

theorem levelEnd_lifted {s : Builder} {t : Transcript} (hs : Allocated s) (state : FoldState) (slot : Level)
    (logN : Nat) {claim value lambda : Val} (root : Digest) (folds ood : List Val) {positions residual : List Val}
    (values : List Val) (pool : Universal.Merkle.Pool) (hclaim : ValBound claim s) (hvalue : ValBound value s)
    (hlambda : ValBound lambda s) (hlast : ValBound slot.last s) (hqs : ListBound slot.queries s)
    (hpos : ListBound positions s) (hlen : positions.length = slot.queries.length)
    (hres : ListBound state.residual s) (hvals : ListBound state.values s)
    (hnorm : ∀ cs ∈ state.normalized, ListBound cs s) (hr : ListBound residual s) (hv : ListBound values s)
    (hvl : values.length = positions.length) (hne : values ≠ []) :
    LiftedRun s t (levelEnd state slot logN claim folds residual root ood value lambda positions values pool)
      (fun r _ => r.2 = pool) := by
  rw [levelEnd_split]
  refine (LiftedRun.lift (coordinates_replay hs (logN - folds.length) positions hpos)).bind
    fun normalized b₁ hb₁ e₁ ⟨hnl, hnb⟩ => ?_
  have sums (c : Builder) (hc : Allocated c) (sc : b₁.values.size ≤ c.values.size) (claim' : Val)
      (glued : List Spec.VerifierCircuit.Whir.Glued) :
      LiftedRun c t (levelSums state slot.last claim' root folds glued residual values normalized pool)
        (fun r _ => r.2 = pool) :=
    have size := e₁.size.trans sc
    levelSums_lifted hc state root folds glued pool (valBound_grow hlast size) (listBound_grow hres size)
      (listBound_grow hvals size) (fun cs hcs => listBound_grow (hnorm cs hcs) size) (listBound_grow hr size)
      (listBound_grow hv size) hne ⟨hnl.trans hvl.symm, fun cs hcs => listBound_grow (hnb cs hcs) sc⟩
  split
  · refine (LiftedRun.lift (powers_sized_replay hb₁ lambda (valBound_grow hlambda e₁.size) positions.length)).bind
      fun ps b₂ hb₂ e₂ ⟨hps, hpl⟩ => ?_
    have s₂ := e₁.size.trans e₂.size
    refine (LiftedRun.mapM (B := ValBound) (fun h size => valBound_grow h size) _ hb₂ fun x hx q hq sq => ?_).bind
      fun weights b₃ hb₃ e₃ ⟨hwl, hw⟩ => ?_
    · have mem := List.of_mem_zip hx
      exact LiftedRun.lift (mul_replay hq _ _ (valBound_grow (hps _ mem.1) sq)
        (valBound_grow (hqs _ mem.2) (s₂.trans sq)))
    have s₃ := s₂.trans e₃.size
    refine (LiftedRun.lift (dot_replay hb₃ weights values hw (listBound_grow hv s₃)
      (by rw [hwl, List.length_zip, hpl, ← hlen, Nat.min_self, hvl]))).bind fun d b₄ hb₄ e₄ hd => ?_
    have s₄ := s₃.trans e₄.size
    refine (LiftedRun.lift (mul_replay hb₄ lambda d (valBound_grow hlambda s₄) hd)).bind
      fun x₁ b₅ hb₅ e₅ h₁ => ?_
    refine (LiftedRun.lift (add_replay hb₅ value x₁ (valBound_grow hvalue (s₄.trans e₅.size)) h₁)).bind
      fun x₂ b₆ hb₆ e₆ h₂ => ?_
    have s₆ := s₄.trans (e₅.size.trans e₆.size)
    refine (LiftedRun.lift (mul_replay hb₆ lambda x₂ (valBound_grow hlambda s₆) h₂)).bind
      fun x₃ b₇ hb₇ e₇ h₃ => ?_
    refine (LiftedRun.lift (add_replay hb₇ claim x₃ (valBound_grow hclaim (s₆.trans e₇.size)) h₃)).bind
      fun claim' b₈ hb₈ e₈ _ => sums b₈ hb₈ ?_ claim' _
    exact e₂.size.trans (e₃.size.trans (e₄.size.trans (e₅.size.trans (e₆.size.trans (e₇.size.trans e₈.size)))))
  · exact sums b₁ hb₁ le_rfl claim _

end VerifierCircuit.Proof
