module

public import Pi1.Graph.Reduce
public import Pi1.Graph.Bytes

/-!
# The recorded graph = the verifier

`record shape setup` is the recorder's run of the verifier (`topR`: the seed's node, the public input's four nodes,
`reduce`). The paired run (`topP`) is the same with each node's value attached and `same` decided by value, and
it simulates the verifier on `E` (`sim_top`). The two runs differ only where `same` does, on two nodes of equal
values (`combine`'s merge of equal points): `NoMergeHazard` asks that they do not, on the stream at hand. Under it,
the graph's run is the verifier's (`graph_eq_verifier`).
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics

/-- The recorder's start (`record`'s). -/
def start0 : Recorder := ⟨#[], {}, #[], #[], 0, 0, 0, #[]⟩

/-- **The recorder's run** (`record`'s `run`). -/
def topR (shape : Shape) : RecordM (Reduced Nat) := do
  let seed ← Record.node .seed
  modify fun r ↦ { r with state := seed }
  let words ← (List.range 4).mapM fun k ↦ Record.node (.statement k)
  reduce shape words

theorem record_eq {shape : Shape} {setup : LeanPcs.Commitment} {red : Reduced Nat} {r : Recorder}
    (h : runR (topR shape) start0 = (.ok red, r)) :
    record shape setup = ⟨r.nodes, r.zero.toList, [], r.kernels, callWords setup r.roots.toList red, r.cursor⟩ := by
  unfold record
  dsimp only
  split
  rename_i result r' heq
  have h' : ((Except.ok red, r) : Except Error (Reduced Nat) × Recorder) = (result, r') := h.symm.trans heq
  cases h'
  rfl

/-- **The paired run** of `topR`. -/
def topP (env : Env) (shape : Shape) : PM env (Reduced (Nat × E)) := do
  let seed ← PM.lift (Record.node .seed)
  PM.lift (modify fun r ↦ { r with state := seed } : RecordM Unit)
  let words ← (List.range 4).mapM fun k ↦ PM.scalar (Record.node (.statement k))
  reduce shape words

/-- A paired reduction's nodes. -/
def fstR (red : Reduced (Nat × E)) : Reduced Nat :=
  ⟨((red.roots.1.1.1, red.roots.1.2.1), (red.roots.2.1.1, red.roots.2.2.1)), (red.oods.1.1, red.oods.2.1),
    red.openings.map (fun o ↦ (o.1, o.2.1.map (·.1), o.2.2.1)), red.relations, red.stackVars⟩

/-- **No merge hazard on a stream**: the paired run completes, and the recorder alone makes the same nodes and
reduction (where `same` compares two nodes, by node in the recorder, by value in the paired run, they agree). -/
def NoMergeHazard (env : Env) (shape : Shape) : Prop :=
  ∃ red rF, runP (topP env shape) start0 = (.ok red, rF) ∧ runR (topR shape) start0 = (.ok (fstR red), rF)

/-! ## The seed -/

/-- The recorder after the seed's node. -/
def r0 : Recorder := ⟨#[.seed], (∅ : Std.HashMap Node Nat).insert .seed 0, #[], #[], 0, 0, 0, #[]⟩

theorem good_r0 : Good r0 := by
  refine ⟨fun n i h ↦ ?_, fun i n h a ha ↦ ?_, fun i k n h ↦ ?_, by decide, by simp [r0], rfl⟩
  · simp only [r0, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty] at h
    split at h
    · rename_i he
      cases Option.some.inj h
      cases (beq_iff_eq.mp he)
      rfl
    · cases h
  · have hi : i = 0 ∧ n = .seed := by
      simp only [r0, List.getElem?_toArray] at h
      rcases i with _ | i
      · exact ⟨rfl, (Option.some.inj h).symm⟩
      · simp at h
    rw [hi.2] at ha
    simp [nodeArgs] at ha
  · have hi : i = 0 ∧ Node.ringWeight k n = .seed := by
      simp only [r0, List.getElem?_toArray] at h
      rcases i with _ | i
      · exact ⟨rfl, (Option.some.inj h).symm⟩
      · simp at h
    cases hi.2

theorem runP_topP (env : Env) (shape : Shape) : runP (topP env shape) start0 =
    runP ((List.range 4).mapM (fun k ↦ PM.scalar (env := env) (Record.node (.statement k))) >>= reduce shape) r0 := by
  unfold topP
  rw [runP_bind, runP_lift, runR_node]
  have h : start0.index.get? Node.seed = none := by
    simp only [start0, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty]
  simp only [h, Except.mapError]
  rw [runP_bind, runP_lift]
  rfl

/-! ## The paired run simulates the verifier -/

variable {env : Env}

theorem sim_statement {w : Val} (k : Nat) :
    SimAt env w (PM.scalar (Record.node (.statement k)))
      (pure (publicWords env.publicInput).toArray[k]! : ChannelM Id E) :=
  sim_scalar fun _ hg _ ↦ makes_node hg ⟨by simp [nodeArgs], by simp⟩ rfl

theorem publicWords_map (pub : Bytes) :
    (List.range 4).map (fun k ↦ (publicWords pub).toArray[k]!) = publicWords pub := by
  simp [publicWords, List.range_succ]

theorem sim_top (shape : Shape) (hvalid : shape.validate = true) :
    SimG env (valOf env r0)
      ((List.range 4).mapM (fun k ↦ PM.scalar (env := env) (Record.node (.statement k))) >>= reduce shape)
      (reduce (M := ChannelM Id) shape (publicWords env.publicInput)) (· <+: ·) RootsRead := by
  have hE : reduce (M := ChannelM Id) shape (publicWords env.publicInput) =
      (List.range 4).mapM (fun k ↦ (pure (publicWords env.publicInput).toArray[k]! : ChannelM Id E)) >>=
        reduce shape := by
    rw [List.mapM_pure, publicWords_map, pure_bind]
  rw [hE]
  refine SimG.bind (fun l ↦ List.prefix_refl l)
    (SimAt.mapM (fun _ x x' _ hx ↦ ?_) (rel_data_list (List.range 4))) fun w' a b hw hab ↦ ?_
  · cases Rel.Data.eq hx
    exact sim_statement x
  · refine sim_reduce shape hvalid hab ?_
    rw [← hw.2.2]
    rfl

end Pi1.Graph

end
