module

public import VerifierCircuit.Proof.BusGkrUForwardEmpty
public import VerifierCircuit.Proof.BusGkrUWalk
public import VerifierCircuit.Proof.BusGkrUStock
public import VerifierCircuit.Proof.BusForwardGkrStep

/-! # The children of a GKR step of the universal circuit

Where the transcript reads proof bytes, the children of a step replay the stock children (`childrenU_forward`). Inside
an inactive step the children of each tree are its value, then ones, so their products are the values and the check
against a claim that combines the values holds (`children_padding`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Scalar reads with padding replay `readScalars` where the transcript reads proof bytes. -/
private theorem scalarsOr_forward (pads : List E) :
    ∀ (s : Builder) {t : Transcript}, t.reads = true →
      ForwardU s t (pads.mapM Transcript.nextScalarOr) (VerifierProgram.readScalars pads.length)
        (fun xs b => ListBound xs b ∧ xs.length = pads.length) (fun w xs ys => xs.map (eval w) = ys) := by
  induction pads with
  | nil => exact fun s _ _ => ForwardU.pure [] [] ⟨fun _ h => by simp at h, rfl⟩ fun _ _ => rfl
  | cons pad pads ih =>
    intro s t reads
    rw [List.mapM_cons, List.length_cons]
    refine (nextScalarOr_forward s reads pad).bind fun a u b z pre ha ea => ?_
    refine (ih b (pre.reads.trans reads)).bind fun as v c zs pre' has eas => ?_
    refine ForwardU.pure (a :: as) (z :: zs) ⟨fun y hy => ?_, by simp [has.2]⟩ fun w hw => ?_
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact valBound_grow ha pre'.size
      · exact has.1 y hy
    · simp [ea w (pre'.agrees w hw), eas w hw]

/-- Where the transcript reads proof bytes, the children of a tree replay `readScalars`. -/
theorem paddedTree_forward (s : Builder) {t : Transcript} (reads : t.reads = true) (value : Val) (n : Nat) :
    ForwardU s t (paddedTree value n) (VerifierProgram.readScalars n) (fun xs b => ListBound xs b ∧ xs.length = n)
      (fun w xs ys => xs.map (eval w) = ys) := by
  have hint (b : Builder) (hb : Allocated b) : Replay b value.value (fun _ _ => True) :=
    ⟨_, b, rfl, hb, ⟨le_rfl, fun _ _ => rfl, fun _ => Iff.rfl, fun _ _ => id⟩, trivial⟩
  have quiet (w : Word → UInt64) : Reads w value.value (fun _ => True) :=
    ⟨fun run raw => by cases run; exact ⟨raw, trivial⟩⟩
  unfold paddedTree
  show ForwardU s t _ (Pure.pure () >>= fun _ => VerifierProgram.readScalars n) _ _
  refine (ForwardU.lift value.value () (R := fun _ _ _ => True) (hint s) fun w _ _ => quiet w).bind
    fun v u b _ pre _ _ => ?_
  have trees := scalarsOr_forward ((List.range n).map fun k => if k = 0 then v else 1) b (pre.reads.trans reads)
  rw [List.mapM_map, List.length_map, List.length_range] at trees
  exact trees

private theorem rows_products {s : Builder} (hs : Allocated s) (rows : List (List Val))
    (hr : ∀ row ∈ rows, ListBound row s) : Replay s (rows.mapM product) ListBound :=
  Replay.listMap rows hs (fun h e => h.lift e) fun row mem _ hb sb => product_replay hb row (listBound_grow
    (hr row mem) sb)

private theorem rows_products_reads (w : Word → UInt64) (base : BaseWords w) (rows : List (List Val)) :
    Reads w (rows.mapM product) (fun ps => ps.map (eval w) = rows.map fun row =>
      LeanVM.Protocol.Verifier.prodE (row.map (eval w))) :=
  Reads.mapList _ _ (product_reads w base) rows

private theorem rows_mles {s : Builder} (hs : Allocated s) (rows : List (List Val)) (y : List Val) (hy : ListBound y s)
    (hr : ∀ row ∈ rows, ListBound row s ∧ row.length = 2 ^ y.length) :
    Replay s (rows.mapM (multilinearEval · y)) ListBound :=
  Replay.listMap rows hs (fun h e => h.lift e) fun row mem _ hb sb =>
    multilinearEval_replay hb row y (listBound_grow (hr row mem).1 sb) (listBound_grow hy sb) (hr row mem).2

private theorem rows_mles_reads (w : Word → UInt64) (base : BaseWords w) (rows : List (List Val)) (y : List Val) :
    Reads w (rows.mapM (multilinearEval · y)) (fun vs => vs.map (eval w) =
      rows.map fun row => LeanVM.Protocol.Verifier.multilinearEval (row.map (eval w)) (y.map (eval w))) :=
  Reads.mapList _ _ (fun row => multilinearEval_reads w base.oneExt base.zeroExt row y) rows

/-- The state after the children has three values and the challenges padded to two coordinates. -/
private theorem children_bound {vs y : List Val} {b : Builder} {step : Nat} (two : step ≤ 2) (hvs : ListBound vs b)
    (len : vs.length = 3) (hy : ListBound y b) (leny : y.length = step) :
    GkrStateBound 3 2 (vs, y ++ List.replicate (2 - step) (.constant 0)) b :=
  ⟨⟨len, hvs⟩, by simp [leny]; omega, fun x mem => (List.mem_append.mp mem).elim (hy x) fun mem => by
    obtain rfl := List.eq_of_mem_replicate mem
    exact constant_bound 0 b⟩

/-- Where the transcript reads proof bytes, the children of a step replay the stock children. -/
theorem childrenU_forward {s : Builder} {t : Transcript} (reads : t.reads = true) {values : List Val}
    (hv : values.length = 3) {claim combiner : Val} (hc : ValBound claim s) (hr : ValBound combiner s) {x r : E}
    (ec : NamedValue s eval claim x) (er : NamedValue s eval combiner r) {step : Nat} (two : step ≤ 2) :
    ForwardU s t (Universal.children values claim combiner step) (childrenStock step x r) (GkrStateBound 3 2)
      (fun w a y => readGkrState w a = y) := by
  obtain ⟨v₀, v₁, v₂, rfl⟩ : ∃ v₀ v₁ v₂, values = [v₀, v₁, v₂] := by
    match values, hv with | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  rw [children_trees]
  unfold childrenStock
  refine (paddedTree_forward s reads v₀ _).bind fun x₀ u₀ b₀ z₀ pre₀ h₀ e₀ => ?_
  refine (paddedTree_forward b₀ (pre₀.reads.trans reads) v₁ _).bind fun x₁ u₁ b₁ z₁ pre₁ h₁ e₁ => ?_
  refine (paddedTree_forward b₁ (pre₁.reads.trans (pre₀.reads.trans reads)) v₂ _).bind
    fun x₂ u₂ b₂ z₂ pre₂ h₂ e₂ => ?_
  have pre := (pre₀.trans pre₁).trans pre₂
  have rows (row : List Val) (mem : row ∈ [x₀, x₁, x₂]) : ListBound row b₂ ∧ row.length = 2 ^ step := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨listBound_grow h₀.1 (pre₁.size.trans pre₂.size), h₀.2⟩
    · exact ⟨listBound_grow h₁.1 pre₂.size, h₁.2⟩
    · exact h₂
  have named (w : Word → UInt64) (hw : Agrees w b₂) : [x₀, x₁, x₂].map (List.map (eval w)) = [z₀, z₁, z₂] := by
    simp [e₀ w (pre₁.agrees w (pre₂.agrees w hw)), e₁ w (pre₂.agrees w hw), e₂ w hw]
  refine ForwardU.recordValue (value := fun w ps => ps.map (eval w)) (ForwardU.lift _ ([z₀, z₁, z₂].map
    LeanVM.Protocol.Verifier.prodE) (fun hb => rows_products hb _ fun row mem => (rows row mem).1) fun w base hw =>
      (rows_products_reads w base _).imp fun ps h => by rw [h, ← named w hw]; simp)
    fun ps u₃ b₃ pre₃ hps eps => ?_
  refine ForwardU.recordValue ((polyEval_forward u₃ hps (valBound_grow hr (pre.size.trans pre₃.size)) eps
    fun w hw => er w (pre.agrees w (pre₃.agrees w hw))).toU (KeepsUnits.lift _)) fun p u₄ b₄ pre₄ hp ep => ?_
  have early := pre.size.trans (pre₃.size.trans pre₄.size)
  refine ((assertEq_forward u₄ (valBound_grow hc early) hp (fun w hw => ec w (pre.agrees w (pre₃.agrees w
    (pre₄.agrees w hw)))) ep).toU (KeepsUnits.lift _)).bind fun _ u₅ b₅ _ pre₅ _ _ => ?_
  refine ((challengeList_forward b₅ u₅ step).toU (KeepsUnits.samples step)).bind fun y u₆ b₆ ys pre₆ hy ey => ?_
  have later := pre₃.size.trans (pre₄.size.trans (pre₅.size.trans pre₆.size))
  refine ForwardU.recordValue (value := fun w vs => vs.map (eval w)) (ForwardU.lift _ ([z₀, z₁, z₂].map
    (LeanVM.Protocol.Verifier.multilinearEval · ys)) (fun hb => rows_mles hb _ y hy.1 fun row mem =>
      ⟨listBound_grow (rows row mem).1 later, by rw [(rows row mem).2, hy.2]⟩) fun w base hw =>
      (rows_mles_reads w base _ y).imp fun vs h => by
        rw [h, ← named w (pre₃.agrees w (pre₄.agrees w (pre₅.agrees w (pre₆.agrees w hw)))), ← ey w hw]
        simp)
    fun vs u₇ b₇ pre₇ hvs evs => ?_
  have len : vs.length = 3 := by simpa using congrArg List.length (evs (hints b₇) fun _ _ => rfl)
  refine ForwardU.pure _ _ (children_bound two hvs len (listBound_grow hy.1 pre₇.size) hy.2) fun w hw => ?_
  simp [readGkrState, evs w hw, ey w (pre₇.agrees w hw)]

private theorem prodE_padded (x : E) (n : Nat) (pos : 1 ≤ n) :
    LeanVM.Protocol.Verifier.prodE ((List.range n).map fun k => if k = 0 then x else 1) = x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · simp [LeanVM.Protocol.Verifier.prodE]
    · rw [List.range_succ, List.map_append, LeanVM.Protocol.Verifier.prodE, List.foldl_append, ←
           LeanVM.Protocol.Verifier.prodE, ih pos]
      simp [show n ≠ 0 by omega]

/-- Inside an inactive step the children of a step check against a claim that combines the values, so they run
honestly. -/
theorem children_padding {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (honest : Honest s)
    (reads : t.reads = false) {values : List Val} (hv : values.length = 3 ∧ ∀ x ∈ values, ValBound x s)
    {claim combiner : Val} (hc : ValBound claim s) (hr : ValBound combiner s)
    (named : eval (hints s) claim = LeanVM.Protocol.Verifier.polyEval (values.map (eval (hints s))) (eval (hints s)
                                                                                                      combiner))
    {step : Nat} (two : step ≤ 2) :
    HonestRun s t (Universal.children values claim combiner step) (fun r b => Ready r.2 b
      ∧ GkrStateBound 3 2 r.1 b) := by
  obtain ⟨v₀, v₁, v₂, rfl⟩ : ∃ v₀ v₁ v₂, values = [v₀, v₁, v₂] := by
    match values, hv.1 with | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  rw [children_trees]
  have tree (v : Val) (mem : v ∈ [v₀, v₁, v₂]) {b : Builder} {u : Transcript} (hb : Allocated b) (hon : Honest b)
      (hu : Ready u b) (ru : u.reads = false) (agrees : ∀ w, Agrees w b → Agrees w s) :
      HonestRun b u (paddedTree v (2 ^ step)) (fun r c => Ready r.2 c ∧ r.2.reads = false ∧ ListBound r.1 c ∧
        ∀ w, Agrees w c → r.1.map (eval w) = (List.range (2 ^ step)).map fun k =>
          if k = 0 then eval (hints s) v else 1) :=
    (HonestRun.ofReplay hon (paddedTree_padding hb hu ru v (2 ^ step))).imp fun _ c h =>
      ⟨h.1, h.2.1, h.2.2.1, fun w hw => by rw [h.2.2.2 w hw, eval_agrees (hv.2 v mem) (agrees _ fun _ _ => rfl)]⟩
  refine (tree v₀ (by simp) hs honest ht reads fun _ h => h).bind
    fun x₀ u₀ b₀ hb₀ hon₀ s₀ a₀ ⟨hu₀, r₀, h₀, e₀⟩ => ?_
  refine (tree v₁ (by simp) hb₀ hon₀ hu₀ r₀ a₀).bind fun x₁ u₁ b₁ hb₁ hon₁ s₁ a₁ ⟨hu₁, r₁, h₁, e₁⟩ => ?_
  refine (tree v₂ (by simp) hb₁ hon₁ hu₁ r₁ fun w hw => a₀ w (a₁ w hw)).bind
    fun x₂ u₂ b₂ hb₂ hon₂ s₂ a₂ ⟨hu₂, r₂, h₂, e₂⟩ => ?_
  have padded (w : Word → UInt64) (hw : Agrees w b₂) : [x₀, x₁, x₂].map (List.map (eval w)) =
      [v₀, v₁, v₂].map fun v => (List.range (2 ^ step)).map fun k => if k = 0 then eval (hints s) v else 1 := by
    simp [e₀ w (a₁ w (a₂ w hw)), e₁ w (a₂ w hw), e₂ w hw]
  have rows (row : List Val) (mem : row ∈ [x₀, x₁, x₂]) : ListBound row b₂ ∧ row.length = 2 ^ step := by
    have lens := congrArg (List.map List.length) (padded (hints b₂) fun _ _ => rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    simp only [List.map_cons, List.map_nil, List.length_map, List.length_range, List.cons.injEq] at lens
    rcases mem with rfl | rfl | rfl
    · exact ⟨listBound_grow h₀ (s₁.trans s₂), lens.1⟩
    · exact ⟨listBound_grow h₁ s₂, lens.2.1⟩
    · exact ⟨h₂, lens.2.2.1⟩
  refine (HonestRun.lift hon₂ hu₂ (rows_products hb₂ _ fun row mem => (rows row mem).1) fun w base _ =>
    rows_products_reads w base _).bind fun ps u₃ b₃ hb₃ hon₃ s₃ a₃ ⟨eu₃, hu₃, hps, eps⟩ => ?_
  obtain rfl : u₃ = u₂ := eu₃
  have size := s₀.trans (s₁.trans (s₂.trans s₃))
  refine (HonestRun.lift hon₃ hu₃ (polyEval_replay hb₃ ps hps combiner (valBound_grow hr size)) fun w base _ =>
    polyEval_reads w base ps combiner).bind fun p u₄ b₄ hb₄ hon₄ s₄ a₄ ⟨eu₄, hu₄, hp, ep⟩ => ?_
  obtain rfl : u₄ = u₃ := eu₄
  have back (w : Word → UInt64) (hw : Agrees w b₄) : Agrees w s := a₀ w (a₁ w (a₂ w (a₃ w (a₄ w hw))))
  have check : eval (hints b₄) claim = eval (hints b₄) p := by
    have hw : Agrees (hints b₄) b₄ := fun _ _ => rfl
    have rowsMap : [x₀, x₁, x₂].map (fun row => LeanVM.Protocol.Verifier.prodE (row.map (eval (hints b₄)))) = ([x₀, x₁,
                                                                                                                 x₂].map (List.map (eval (hints b₄)))).map LeanVM.Protocol.Verifier.prodE := by simp
    rw [ep _ hw, eps _ (a₄ _ hw), rowsMap, padded _ (a₃ _ (a₄ _ hw)), eval_agrees hr (back _ hw),
      eval_agrees hc (back _ hw), named]
    simp [prodE_padded _ _ Nat.one_le_two_pow]
  refine (HonestRun.assertEq hb₄ hon₄ hu₄ (valBound_grow hc (size.trans s₄)) hp check).bind
    fun _ u₅ b₅ hb₅ hon₅ s₅ a₅ ⟨eu₅, hu₅⟩ => ?_
  obtain rfl : u₅ = u₄ := eu₅
  refine ((HonestRun.ofReplay hon₅ (samples_stage hb₅ hu₅ step)).withRun fun r _ re =>
    walkMapM_length (fun _ => Transcript.sample) (List.range step) _ _ re).bind
    fun y u₆ b₆ hb₆ hon₆ s₆ a₆ ⟨⟨hu₆, hy⟩, leny⟩ => ?_
  rw [List.length_range] at leny
  have later := s₃.trans (s₄.trans (s₅.trans s₆))
  refine (HonestRun.lift hon₆ hu₆ (rows_mles hb₆ _ y hy fun row mem =>
    ⟨listBound_grow (rows row mem).1 later, by rw [(rows row mem).2, leny]⟩) fun w base _ =>
      rows_mles_reads w base _ y).bind fun vs u₇ b₇ hb₇ hon₇ s₇ a₇ ⟨eu₇, hu₇, hvs, evs⟩ => ?_
  obtain rfl : u₇ = u₆ := eu₇
  have len : vs.length = 3 := by simpa using congrArg List.length (evs (hints b₇) fun _ _ => rfl)
  exact HonestRun.pure hb₇ hon₇ _ ⟨hu₇, children_bound two hvs len (listBound_grow hy s₇) leny⟩

end VerifierCircuit.Proof
