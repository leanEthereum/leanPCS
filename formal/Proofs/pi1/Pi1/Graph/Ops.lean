module

public import Pi1.Graph.Node

/-!
# The paired run's channel operations simulate the verifier's

Each operation of `Channel` the verifier's code calls, on the paired scalar (`PM env`) against `E` with the Keccak-256
chain (`ChannelM Id`): the bits of an integer, the ring switch's weight, an identity required, a rejection, the
stream's reads (scalars, integers) and the challenges (one, narrow, a wide draw). The roots are read by `reduce`
alone (`Reduce.lean`).
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

variable {env : Env} {w : Val}

/-! ## Values of a recorder whose nodes are another's -/

theorem vals_of_nodes {r r' : Recorder} (hn : r'.nodes = r.nodes) (hk : r'.kernels = r.kernels) :
    vals env r' = vals env r := by
  unfold vals
  rw [hn, evalList_graph env (g' := graphOf r) r.nodes.toList (fun _ _ k _ _ ↦ by simp [graphOf, hk])]

theorem valE_of_nodes {r r' : Recorder} (hn : r'.nodes = r.nodes) (hk : r'.kernels = r.kernels) (i : Nat) :
    valE env r' i = valE env r i := by
  unfold valE valueAt; rw [vals_of_nodes hn hk]

theorem Value.toE_elem (x : E) : (Value.elem x).toE = x := rfl

/-! ## Bits -/

theorem eBits_min (x : E) (shift width : Nat) : eBits x shift (min width 255) = eBits x shift width := by
  unfold eBits
  by_cases h : 64 ≤ width
  · have h' : 64 ≤ min width 255 := Nat.le_min.mpr ⟨h, by omega⟩
    simp only [ge_iff_le, h, h', ↓reduceIte]
  · rw [Nat.min_eq_left (by omega)]

theorem bits_spec {r : Recorder} (hg : Good r) {v : Nat} (hv : v < r.nodes.size) (shift width : Nat) :
    ScalarSpec env (Channel.bits (S := Nat) (M := RecordM) v shift width) r (eBits (valE env r v) shift width) := by
  show Makes env r _ (runR (do
    match ← Record.value v with
    | some x => Record.const (eBits x shift width)
    | none => Record.node (.bits v shift (min width 255))) r)
  rw [runR_bind, runR_value]
  dsimp only
  rcases hc : constOf r v with _ | x <;> dsimp only
  · refine makes_node hg ⟨fun a ha ↦ ?_, fun k m h ↦ by cases h⟩ ?_
    · simp only [nodeArgs, List.mem_singleton] at ha; omega
    · simp only [nodeVal, Node.evalWith, eBits_min]; rfl
  · exact makes_const hg (by rw [valE_of_constOf hg hc])

theorem sim_bits {a : Nat × E} {a' : E} (ha : Rel.R w a a') (shift width : Nat) :
    SimAt env w (Channel.bits (S := Nat × E) (M := PM env) a shift width)
      (Channel.bits (S := E) (M := ChannelM Id) a' shift width) :=
  sim_scalar fun _ hg hr ↦ by
    obtain ⟨ha1, ha2⟩ := rel_scalar hg hr ha
    have := bits_spec (env := env) hg ha1 shift width
    rwa [ha2] at this

/-! ## Lists of scalars -/

theorem rel_scalars {r : Recorder} (hg : Good r) (hr : w.Le (valOf env r)) :
    ∀ {l : List (Nat × E)} {l' : List E}, Rel.R w l l' →
      (∀ a ∈ l.map (·.1), a < r.nodes.size) ∧ (l.map (·.1)).map (valE env r) = l'
  | [], [], _ => ⟨by simp, rfl⟩
  | a :: l, a' :: l', h => by
    cases h with
    | cons h1 h2 =>
      obtain ⟨ha1, ha2⟩ := rel_scalar hg hr h1
      obtain ⟨hl1, hl2⟩ := rel_scalars hg hr h2
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ha1
        · exact hl1 x hx
      · simp only [List.map_cons, ha2, hl2]

theorem rel_length {α β : Type} [Rel α β] : ∀ {l : List α} {l' : List β}, Rel.R w l l' → l.length = l'.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    cases h with
    | cons _ h2 => simp only [List.length_cons, rel_length h2]

/-! ## The ring switch's weight -/

theorem ringWeightE_split (point onePlusR map : List E) (h : onePlusR.length = point.length) :
    Tower.ringWeightE ((point ++ onePlusR ++ map).take point.length)
        (((point ++ onePlusR ++ map).drop point.length).take point.length)
        ((point ++ onePlusR ++ map).drop (2 * point.length)) =
      Tower.ringWeightE point onePlusR map := by
  rw [List.append_assoc, List.take_left' rfl, List.drop_left' rfl, List.take_left' h,
    show 2 * point.length = point.length + onePlusR.length by omega, ← List.drop_drop, List.drop_left' rfl,
    List.drop_left' rfl]

theorem ringWeight_spec {r : Recorder} (hg : Good r) {point onePlusR map : List Nat}
    (hp : ∀ a ∈ point, a < r.nodes.size) (ho : ∀ a ∈ onePlusR, a < r.nodes.size)
    (hm : ∀ a ∈ map, a < r.nodes.size) (hlen : onePlusR.length = point.length) :
    ScalarSpec env (Channel.ringWeight (S := Nat) (M := RecordM) point onePlusR map) r
      (Tower.ringWeightE (point.map (valE env r)) (onePlusR.map (valE env r)) (map.map (valE env r))) := by
  let K := point ++ onePlusR ++ map
  let r1 : Recorder := { r with kernels := r.kernels.push K }
  have hK : ∀ a ∈ K, a < r.nodes.size := by
    intro a ha
    simp only [K, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    exacts [hp a ha, ho a ha, hm a ha]
  have hker : ∀ k, k < r.kernels.size → r1.kernels[k]! = r.kernels[k]! := by
    intro k hk
    simp only [r1, getElem!_def, Array.getElem?_push, Nat.ne_of_lt hk, ↓reduceIte]
  have hg1 : Good r1 := by
    refine ⟨hg.index, ?_, ?_, hg.state, hg.zero, hg.seed⟩
    · intro i n hn a ha
      have hargs : nodeArgs r1.kernels n = nodeArgs r.kernels n := by
        cases n with
        | ringWeight k m => simp only [nodeArgs]; exact hker k (hg.kernels i k m hn)
        | _ => rfl
      rw [hargs] at ha
      exact hg.args i n hn a ha
    · intro i k m hn
      have := hg.kernels i k m hn
      simp only [r1, Array.size_push]; omega
  have hle1 : Le r r1 := ⟨List.prefix_refl _, by simp [r1], List.prefix_refl _⟩
  have hvals : vals env r1 = vals env r := by
    unfold vals
    rw [evalList_graph env (g' := graphOf r) r.nodes.toList]
    intro n hn k m hnk
    subst hnk
    obtain ⟨j, hj, hjn⟩ := List.getElem_of_mem hn
    have hk : k < r.kernels.size := hg.kernels j k m (by rw [← Array.getElem?_toList, List.getElem?_eq_getElem hj, hjn])
    simpa [graphOf] using hker k hk
  have hrun : runR (Channel.ringWeight (S := Nat) (M := RecordM) point onePlusR map) r =
      runR (Record.node (.ringWeight r.kernels.size point.length)) r1 := by
    show runR (do
      modify fun r ↦ { r with kernels := r.kernels.push (point ++ onePlusR ++ map) }
      Record.node (.ringWeight ((← get).kernels.size - 1) point.length)) r = _
    rw [runR_bind]
    show runR (do Record.node (.ringWeight ((← get).kernels.size - 1) point.length)) r1 = _
    rw [runR_bind]
    show runR (Record.node (.ringWeight (r1.kernels.size - 1) point.length)) r1 = _
    rw [show r1.kernels.size - 1 = r.kernels.size by simp [r1]]
  unfold ScalarSpec
  rw [hrun]
  have hn : NodeOk r1 (.ringWeight r.kernels.size point.length) := by
    refine ⟨fun a ha ↦ ?_, fun k m h ↦ ?_⟩
    · simp only [nodeArgs, r1, getElem!_def, Array.getElem?_push] at ha
      exact hK a ha
    · cases h; simp [r1]
  obtain ⟨i, r', hx, hg', hle, hfix, hi, hv⟩ := makes_node (env := env) (y := (nodeVal env r1
    (.ringWeight r.kernels.size point.length)).toE) hg1 hn rfl
  refine ⟨i, r', hx, hg', hle1.trans hle, ⟨hfix.zero, hfix.state, hfix.cursor, hfix.absorbed, hfix.roots⟩, hi, ?_⟩
  rw [hv]
  have hk : r1.kernels[r.kernels.size]! = K := by simp [r1]
  have hops : ((r1.kernels[r.kernels.size]!).map fun i ↦ (vals env r1)[i]!.toE) =
      point.map (valE env r) ++ onePlusR.map (valE env r) ++ map.map (valE env r) := by
    rw [hk, hvals]
    simp only [K, List.map_append]
    rfl
  simp only [nodeVal, Node.evalWith, graphOf]
  rw [hops]
  have := ringWeightE_split (point.map (valE env r)) (onePlusR.map (valE env r)) (map.map (valE env r))
    (by simp [hlen])
  rw [List.length_map] at this
  exact this

theorem sim_ringWeight {point onePlusR map : List (Nat × E)} {point' onePlusR' map' : List E}
    (hp : Rel.R w point point') (ho : Rel.R w onePlusR onePlusR') (hm : Rel.R w map map') :
    SimAt env w (Channel.ringWeight (S := Nat × E) (M := PM env) point onePlusR map)
      (Channel.ringWeight (S := E) (M := ChannelM Id) point' onePlusR' map') := by
  have hP : Channel.ringWeight (S := Nat × E) (M := PM env) point onePlusR map =
      if onePlusR.length = point.length then
        PM.scalar (Channel.ringWeight (S := Nat) (M := RecordM) (point.map (·.1)) (onePlusR.map (·.1))
          (map.map (·.1))) else PM.hazard := rfl
  have hE : Channel.ringWeight (S := E) (M := ChannelM Id) point' onePlusR' map' =
      pure (Tower.ringWeightE point' onePlusR' map') := rfl
  rw [hP, hE]
  split
  · rename_i hlen
    exact sim_scalar fun _ hg hr ↦ by
      obtain ⟨hp1, hp2⟩ := rel_scalars hg hr hp
      obtain ⟨ho1, ho2⟩ := rel_scalars hg hr ho
      obtain ⟨hm1, hm2⟩ := rel_scalars hg hr hm
      have := ringWeight_spec (env := env) hg hp1 ho1 hm1 (by simp [hlen])
      rwa [hp2, ho2, hm2] at this
  · exact SimAt.hazard

/-! ## Identities and rejections -/

theorem sim_requireZero {a : Nat × E} {a' : E} (ha : Rel.R w a a') :
    SimAt env w (Channel.requireZero (S := Nat × E) (M := PM env) a)
      (Channel.requireZero (S := E) (M := ChannelM Id) a') := by
  intro r hg hr hc
  obtain ⟨ha1, ha2⟩ := rel_scalar hg hr ha
  let r' : Recorder := { r with zero := r.zero.push a.1 }
  have hrun : runP (Channel.requireZero (S := Nat × E) (M := PM env) a) r = (.ok (), r') := rfl
  have hg' : Good r' := by
    refine ⟨hg.index, hg.args, hg.kernels, hg.state, ?_, hg.seed⟩
    intro i hi
    simp only [r', Array.toList_push, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact hg.zero i hi
    · exact ha1
  have hval : ∀ i, valE env r' i = valE env r i := valE_of_nodes rfl rfl
  rw [hrun]
  refine ⟨hg', ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩, rfl,
    Or.inr ⟨hc, .ok (), ?_, rfl, fun _ _ ↦ trivial⟩⟩
  show (Except.ok (), { chanOf env r with zeros := (chanOf env r).zeros.push a' }) = _
  have hv' : valE env r' = valE env r := funext hval
  unfold chanOf
  rw [hv', show valueAt env r' = valueAt env r from by
    funext i; unfold valueAt; rw [vals_of_nodes (env := env) (r := r) (r' := r') rfl rfl]]
  simp only [r', Array.map_push, ha2]

theorem sim_reject {α β : Type} [Rel α β] (e : Error) :
    SimAt env w (Channel.reject (S := Nat × E) (M := PM env) (α := α) e)
      (Channel.reject (S := E) (M := ChannelM Id) (α := β) e) := by
  intro r hg _ hc
  exact ⟨hg, Le.refl r, rfl, Or.inr ⟨hc, .error e, rfl, rfl, fun _ h ↦ by cases h⟩⟩

end Pi1.Graph

end
