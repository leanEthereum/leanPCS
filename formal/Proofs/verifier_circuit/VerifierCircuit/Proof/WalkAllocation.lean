module

public import VerifierCircuit.Proof.FinishGadgets
public import VerifierCircuit.Proof.Sponge

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

def ListBound (xs : List Val) (s : Builder) := ∀ v ∈ xs, ValBound v s

theorem ListBound.lift {xs : List Val} {s t : Builder} (h : ListBound xs s) (e : Extends s t) :
    ListBound xs t := fun x hx => (h x hx).lift e

/-- The entry of a bounded list at an index is bounded. -/
theorem ListBound.get {xs : List Val} {s : Builder} (h : ListBound xs s) (k : Nat) :
    ValBound xs[k]! s := by
  by_cases hk : k < xs.length
  · rw [getElem!_pos xs k hk]
    exact h _ (List.getElem_mem hk)
  · rw [getElem!_neg xs k hk]
    exact fun _ e => nomatch e

/-- The entry of a bounded list at an index, with a bounded default, is bounded. -/
theorem ListBound.getD {xs : List Val} {s : Builder} (h : ListBound xs s) (k : Nat) {d : Val} (hd : ValBound d s) :
    ValBound (xs.getD k d) s := by
  rw [List.getD_eq_getElem?_getD]
  cases e : xs[k]? with
  | none => exact hd
  | some v => exact h v (List.mem_of_getElem? e)

structure SpongeBound (p : Sponge) (s : Builder) : Prop where
  state : Bounded p.state s
  pending : ∀ q ∈ p.pending, ValBound q.1 s
  ground : ∀ x, p.ground = some x → ValBound x s

theorem SpongeBound.lift {p : Sponge} {s t : Builder} (h : SpongeBound p s) (e : Extends s t) : SpongeBound p t :=
  ⟨h.state.lift e,fun x hx => (h.pending x hx).lift e,fun x hx => (h.ground x hx).lift e⟩

private theorem get_bound {n : Nat} {x : Vector Word n} {s : Builder} (h : Bounded x s)
    (i : Nat) (hi : i < n) : x[i] < s.values.size := h _ (by simp)

private theorem lanes_agree {n : Nat} {x : Vector Word n} {s : Builder} (h : Bounded x s)
    {w : Word → UInt64} (hw : Agrees w s) : x.map w = x.map (hints s) := by
  ext i hi
  simp only [Vector.getElem_map]
  exact hw _ (get_bound h i hi)

theorem keccak_replay {s : Builder} (hs : Allocated s) (input : Lanes) (hi : Bounded input s) :
    Replay s (keccak_f input) (Named (keccakF1600 (input.map (hints s)))) := by
  let out := keccakF1600 (input.map (hints s))
  have unfoldRun : (keccak_f input).run s = (if input.toList.all (fun i => s.constants[s.values[i]!]? == some i) then
      (out.mapM Word.constant).run s else
      (do let ys ← out.mapM Word.free
          modify fun (t : Builder) => {t with circuit.permutations := t.circuit.permutations.push ⟨input,ys⟩}
          pure ys : Build _).run s) := by
    simp only [keccak_f,StateT.run_bind,StateT.run_get,pure_bind]
    split <;> rfl
  by_cases hc : input.toList.all (fun i => s.constants[s.values[i]!]? == some i) = true
  · obtain ⟨ys,t,run,ht,st,hy⟩ := constants_replay out hs
    exact ⟨ys,t,by rw [unfoldRun,ite_eq_left hc]; exact run,ht,st,hy⟩
  · obtain ⟨ys,t,run,ht,st,hy⟩ := frees_replay out hs
    let u := {t with circuit.permutations := t.circuit.permutations.push ⟨input,ys⟩}
    have he : (keccak_f input).run s = some (ys,u) := by rw [unfoldRun,ite_eq_right hc]; simp [run,u]
    refine ⟨ys,u,he,{ht with},{st with raw := ?_},hy⟩
    intro w hw hr
    apply (keccak_f_emits input w he).mpr
    exact ⟨hr, (hy.2 w hw).trans (congrArg keccakF1600 (lanes_agree hi (st.agrees hw)).symm)⟩

private theorem seed_bound {s : Builder} (hs : Allocated s) {iv input : Digest} (hi : Bounded iv s)
    (hp : Bounded input s) : Bounded (Sponge.seedLanes 0 iv input) s := by
  intro x hx
  obtain ⟨i,hi',rfl⟩ := List.mem_iff_getElem.mp hx
  simp only [Vector.getElem_toList,Sponge.seedLanes,Vector.getElem_ofFn]
  have zero : (0 : Nat) < s.values.size := Nat.zero_lt_of_lt hs.base
  split <;> first | exact get_bound hi _ _ | split <;> first | exact get_bound hp _ _ | exact zero

theorem seed_replay {s : Builder} (hs : Allocated s) (iv : Digest256) (input : Digest) (hp : Bounded input s) :
    Replay s (Sponge.new iv input) (fun p t => SpongeBound p t ∧ p.ground = none) := by
  apply (constants_replay iv hs).bind
  intro vs t ht st hv
  apply (keccak_replay ht _ (seed_bound ht hv.1 (hp.lift st))).bind
  intro ys u hu _ hy
  exact Replay.pure hu ⟨⟨hy.1,by simp,by simp⟩,rfl⟩

private theorem group_replay {s : Builder} (hs : Allocated s) (v : Val) (k : UInt64) (hv : ValBound v s) :
    Replay s (do return (← v.limbs).toList ++ [← Word.constant k]) (fun ws t => ∀ i ∈ ws, i < t.values.size) := by
  apply (limbs_replay hs v hv).bind
  intro d t ht _ hd
  apply (constant_replay ht k).bind
  intro i u hu tu hi
  apply Replay.pure hu
  intro j hj
  rcases List.mem_append.mp hj with hj | hj
  · exact (hd.lift tu) j hj
  · simpa [List.mem_singleton.mp hj] using hi.1

private theorem groups_replay {s : Builder} (hs : Allocated s) (ps : List (Val × UInt64))
    (hp : ∀ p ∈ ps, ValBound p.1 s) : Replay s
    (ps.mapM (fun (v,k) => do return (← v.limbs).toList ++ [← Word.constant k]))
    (fun gs t => ∀ i ∈ gs.flatten, i < t.values.size) := by
  induction ps generalizing s with
  | nil => exact Replay.pure hs (by simp)
  | cons p ps ih =>
    rw [List.mapM_cons]
    apply (group_replay hs p.1 p.2 (hp p (by simp))).bind
    intro ws t ht st hw
    apply (ih ht (fun q h => (hp q (by simp [h])).lift st)).bind
    intro gs u hu tu hg
    apply Replay.pure hu
    simp only [List.flatten_cons,List.mem_append,or_imp,forall_and]
    exact ⟨fun i h => Nat.lt_of_lt_of_le (hw i h) tu.size,hg⟩

private theorem duplex_bound {s : Builder} (hs : Allocated s) {p : Lanes} {gs : List Word}
    (hp : Bounded p s) (hg : ∀ i ∈ gs, i < s.values.size) : Bounded (Sponge.duplexLanes 0 p gs) s := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  simp only [Vector.getElem_toList,Sponge.duplexLanes,Vector.getElem_ofFn]
  split
  · by_cases h : i < gs.length
    · simpa [List.getD,List.getElem?_eq_getElem h] using hg gs[i] (by simp)
    · simpa [List.getD, List.getElem?_eq_none (by omega : gs.length ≤ i)] using Nat.zero_lt_of_lt hs.base
  · exact get_bound hp _ _

theorem duplex_replay {s : Builder} (hs : Allocated s) {p : Sponge} (hp : SpongeBound p s) :
    Replay s p.duplex (fun q t => SpongeBound q t ∧ q.ground = p.ground) := by
  apply (groups_replay hs p.pending hp.pending).bind
  intro gs t ht st hg
  apply (keccak_replay ht _ (duplex_bound ht (hp.state.lift st) hg)).bind
  intro ys u hu tu hy
  exact Replay.pure hu ⟨⟨hy.1,by simp,fun x e => ((hp.ground x e).lift st).lift tu⟩,rfl⟩

theorem challenge_replay {s : Builder} (hs : Allocated s) {p : Sponge} (hp : SpongeBound p s) :
    Replay s p.challenge ValBound := by
  apply add_replay hs
  · rintro _ ⟨⟩; simp [Bounded]; exact ⟨get_bound hp.state 0 _,get_bound hp.state 1 _,get_bound hp.state 2 _⟩
  · rintro _ ⟨⟩; simp [Bounded]; exact ⟨get_bound hp.state 3 _,Nat.zero_lt_of_lt hs.base⟩

theorem absorb_replay {s : Builder} (hs : Allocated s) {p : Sponge} (hp : SpongeBound p s) {v : Val}
    (hv : ValBound v s) (k : UInt64) (hg : p.ground = none) :
    Replay s (p.absorb v k) (fun q t => SpongeBound q t ∧ q.ground = none) := by
  simp only [Sponge.absorb,hg,Option.isNone_none,guard_true,pure_bind]
  have step : Replay s (if p.pending.length = 4 then p.duplex else pure p)
      (fun q t => SpongeBound q t ∧ q.ground = none) := by
    split
    · exact (duplex_replay hs hp).imp fun q t _ _ h => ⟨h.1,h.2.trans hg⟩
    · exact Replay.pure hs ⟨hp,hg⟩
  have eq : (if p.pending.length = 4 then do let q ← p.duplex; pure {q with pending := q.pending ++ [(v,k)]}
      else pure {p with pending := p.pending ++ [(v,k)]} : Build _) =
      ((if p.pending.length = 4 then p.duplex else pure p) >>= fun q =>
          pure {q with pending := q.pending ++ [(v,k)]}) := by
    split <;> simp_all
  rw [show p.ground = none from hg] at eq
  rw [eq]
  apply step.bind
  intro q t ht st hq
  apply Replay.pure ht
  refine ⟨⟨hq.1.state,?_,hq.1.ground⟩,hq.2⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hq.1.pending a ha
  · obtain rfl := List.mem_singleton.mp ha
    exact hv.lift st

theorem squeeze_replay {s : Builder} (hs : Allocated s) {p : Sponge} (hp : SpongeBound p s) :
    Replay s p.sample (fun (a,q) t => ValBound a t ∧ SpongeBound q t ∧ q.ground = none) := by
  cases hg : p.ground with
  | some c => simp only [Sponge.sample,hg]; exact Replay.pure hs ⟨hp.ground c hg,⟨hp.state,hp.pending,by simp⟩,rfl⟩
  | none =>
    simp only [Sponge.sample,hg]
    apply (duplex_replay hs hp).bind
    intro d t ht _ hd
    apply (challenge_replay ht hd.1).bind
    intro v u hu tu hv
    exact Replay.pure hu ⟨hv,hd.1.lift tu,hd.2.trans hg⟩

theorem nonce_replay {s : Builder} (hs : Allocated s) {p : Sponge} (hp : SpongeBound p s)
    {v : Val} (hv : ValBound v s) (hg : p.ground = none) :
    Replay s (p.absorbNonce v) (fun (i,q) t => i < t.values.size ∧ SpongeBound q t) := by
  apply (absorb_replay hs hp hv 4 hg).bind
  intro a t ht _ ha
  apply (duplex_replay ht ha.1).bind
  intro d u hu _ hd
  apply (challenge_replay hu hd.1).bind
  intro c q hq uq hc
  refine Replay.pure hq ⟨get_bound (hd.1.state.lift uq) 3 _,
      ⟨hd.1.state.lift uq,fun _ h => (hd.1.pending _ h).lift uq,?_⟩⟩
  intro x e
  cases e
  exact hc

end VerifierCircuit.Proof
