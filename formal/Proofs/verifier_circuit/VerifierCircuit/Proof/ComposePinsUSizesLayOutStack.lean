module

public import VerifierCircuit.Proof.ComposePinsUSizesLayOutSpans
public import VerifierCircuit.Proof.ComposePinsUSizesLayOutRuns
public import VerifierCircuit.Proof.ComposePinsUSizesLayOutBound
public import VerifierCircuit.Proof.ComposePinsUSizesLayOutOrder
public import VerifierCircuit.Proof.ComposePinsUSizesStack
import Mathlib.Data.List.SplitBy
import Mathlib.Data.List.ReduceOption
import Batteries.Control.Lemmas

/-! # Fresh powers of the stacking from the facts of one layout call

`Stacking.new` lays out the stack, the push side and the count side with three calls of `layOut`, then derives the
sizes with steps that keep each alone word alone. The `logSize` guards bound the totals below the order of `x`, so the
facts of each call give the alone powers of the runs of one block and their apartness from the runs before them. The
count side has no run of one block, and a run of one block of the push side is new after the stack call.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem state_bind {σ α β : Type} {f : StateT σ Build α} {g : α → StateT σ Build β} {p : σ} {s t : Builder}
    {y : β × σ} (run : ((f >>= g).run p).run s = some (y,t)) :
    ∃ x q u, (f.run p).run s = some ((x,q),u) ∧ ((g x).run q).run u = some (y,t) := by
  rw [StateT.run_bind] at run
  obtain ⟨⟨x,q⟩,u,h1,h2⟩ := build_bind run
  exact ⟨x,q,u,h1,h2⟩

private theorem mapM_forall₂ {α β : Type} {f : α → Build β} {P : α → β → Prop}
    (h : ∀ x s y t, (f x).run s = some (y,t) → P x y) :
    ∀ {xs : List α} {s : Builder} {ys : List β} {t : Builder}, (xs.mapM f).run s = some (ys,t) → List.Forall₂ P xs ys
  | [], _, _, _, hrun => by cases hrun; exact .nil
  | x :: xs, s, ys, t, hrun => by
    rw [List.mapM_cons] at hrun
    obtain ⟨y,u,h1,hrun⟩ := build_bind hrun
    obtain ⟨ys',w,h2,ret⟩ := build_bind hrun
    cases ret
    exact .cons (h x s y u h1) (mapM_forall₂ h h2)

private theorem runs_pairwise {runs : List (List Block)}
    (h : (runs.map (·.map Block.power)).Pairwise fun P P' => P'.length = 1 → ∀ v ∈ P, ∀ v' ∈ P', Apart v v') :
    runs.Pairwise fun r r' => r'.length = 1 → ∀ b ∈ r, ∀ b' ∈ r', Apart b.power b'.power :=
  (List.pairwise_map.mp h).imp fun {r r'} hp len (b : Block) mb (b' : Block) mb' =>
    hp (by simpa using len) b.power (List.mem_map_of_mem mb) b'.power (List.mem_map_of_mem mb')

/-- The facts of one layout call give `StackingFresh`. -/
theorem stackingFresh_of_layOut (h : LayOutFacts) : StackingFresh := by
  refine ⟨@fun memory heights l s t st run ps hm hh stack => ?_⟩
  unfold Stacking.new at run
  dsimp only at run
  obtain ⟨_,u1,g1,run⟩ := build_bind run
  obtain ⟨hpp,e1⟩ := guard_run g1
  subst u1
  obtain ⟨order,u2,ho,run⟩ := build_bind run
  obtain ⟨r2,-,comp,kok⟩ := order_new_ok (old := []) (s₀ := s) _ hm hh _ _ ho (Reach.refl ps)
  have ok2 : OrderOk u2 order := ⟨kok,fun c v e => by rw [comp] at e; simp at e⟩
  obtain ⟨x,u3,hblock,run⟩ := build_bind run
  obtain ⟨c1,O1,t1,h1,hblock⟩ := state_bind hblock
  obtain ⟨rt1,-,q1,ok1,-,low1,len1,bd1,Ps1,e1,-,single1,pw1⟩ := h _ ok2
    (Nat.lt_of_le_of_lt (List.reduceOption_length_le _) (columnKappaSources_length _)) _ _ h1 r2
  obtain ⟨c2,O2,t2,h2,hblock⟩ := state_bind hblock
  obtain ⟨rt2,-,q2,ok2,-,low2,-,bd2,Ps2,e2,-,single2,pw2⟩ := h _ ok1
    (by have := blockKappaSources_length l.logBytecode; rw [List.splitAt_eq,List.length_take]; omega)
    _ _ h2 rt1
  obtain ⟨c3,O3,t3,h3,hblock⟩ := state_bind hblock
  obtain ⟨rt3,-,q3,-,-,-,-,-,Ps3,e3,runs3,-,-⟩ := h _ ok2
    (by
      have := blockKappaSources_length l.logBytecode
      simp only [List.splitAt_eq,List.length_drop]
      omega)
    _ _ h3 rt2
  cases hblock
  dsimp only at low1 low2 len1 bd1 bd2 e1 e2 e3 pw1 pw2 single1 single2
  dsimp only at run
  obtain ⟨_,u4,hl1,k4⟩ := build_bind run
  have v1 := logSize_value_le hl1 (by decide) stack
  have r4 := (logSize_steps (old := []) (s₀ := u3) _ _ _ _ hl1 (Reach.refl rt3.state)).1
  obtain ⟨_,u5,hla,k5⟩ := build_bind k4
  have r5 := (lanes_steps (old := []) (s₀ := u4) _ _ _ _ _ hla (Reach.refl r4.state)).1
  obtain ⟨_,u6,hl2,k6⟩ := build_bind k5
  have v2 := logSize_value_le hl2 (by decide) stack
  have r6 := (logSize_steps (old := []) (s₀ := u5) _ _ _ _ hl2 (Reach.refl r5.state)).1
  obtain ⟨byColumn,u7,hby,k7⟩ := build_bind k6
  obtain ⟨eby,e7⟩ := option_run hby
  obtain ⟨qkeccak,u8,hq,k8⟩ := build_bind k7
  obtain ⟨-,e8⟩ := option_run hq
  obtain ⟨height,u9,hh',k9⟩ := build_bind k8
  obtain ⟨-,e9⟩ := option_run hh'
  subst e7 e8 e9
  obtain ⟨columns,u10,hcols,k10⟩ := build_bind k9
  obtain ⟨est,e10⟩ := Prod.mk.inj (Option.some.inj k10)
  subst u10
  have q10 := Quietly.list _ (fun x => by
    repeat quiet_step
    cases LeanVM.Protocol.Verifier.keccakSlot x.snd
    · exact Quietly.pure _
    · simp only [Option.mapM_some]
      repeat quiet_step) hcols r6.state.size
  have cols := mapM_forall₂ (P := fun x c => c = x.1 ∨ (LeanVM.Protocol.Verifier.keccakSlot x.2).isSome)
      (fun x _ y _ hrun => by
    split at hrun
    · rename_i block e
      cases hrun; exact .inl e.symm
    · rename_i e
      cases hk : LeanVM.Protocol.Verifier.keccakSlot x.snd with
      | none => rw [hk] at hrun; cases hrun; exact .inl e.symm
      | some slot => exact .inr rfl) hcols
  have hcs : checkedStack st = c1.1 := checkedStack_eq_stacked (fun bs => by
      cases bs
      · simp [StateT.run_bind,StateT.run_get,StateT.run_failure]; rfl
      · rfl) len1 eby
    (by rw [← est]; exact cols)
  have mem {l : List Block} {r : List Block} {b : Block} (m : r ∈ l.splitBy fun a b => a.kappa == b.kappa)
      (hb : b ∈ r) : b ∈ l := by
    rw [← List.flatten_splitBy (fun a b => a.kappa == b.kappa) l]
    exact List.mem_flatten.mpr ⟨r,m,hb⟩
  have hruns : checkedRuns st = (c1.1.splitBy fun a b => a.kappa == b.kappa) ++
      ((c2.1.splitBy fun a b => a.kappa == b.kappa) ++ (c3.1.splitBy fun a b => a.kappa == b.kappa)) := by
    rw [checkedRuns,hcs,← est]; simp
  have count1 : ∀ r ∈ c3.1.splitBy (fun a b => a.kappa == b.kappa), r.length ≠ 1 := by
    intro r m one
    obtain ⟨run,mrun,hl⟩ := runs3 (r.map Block.power) (by rw [← e3]; exact List.mem_map_of_mem m)
    have := count_runs l.logBytecode l.push.length l.pull.length hpp run mrun
    simp only [List.length_map] at hl
    omega
  have keep (v : Val) (a : AloneVal u3 v) : AloneVal t v :=
    (AloneVal.reach (AloneVal.reach (AloneVal.reach a r4) r5) r6).quiet q10
  have single {l : List Block} {Ps : List (List Val)} {b : Block}
      (e : (l.splitBy fun a b => a.kappa == b.kappa).map (·.map Block.power) = Ps)
      (m : [b] ∈ l.splitBy fun a b => a.kappa == b.kappa) : [b.power] ∈ Ps := by
    rw [← e]; exact List.mem_map_of_mem (f := (·.map Block.power)) m
  refine ⟨fun b m => ?_,?_⟩
  · rw [hruns] at m
    rcases List.mem_append.mp m with m | m
    · exact (single1 _ (single e1 m)).imp_right fun ⟨a,_⟩ => keep _ ((a.quiet q2).quiet q3)
    rcases List.mem_append.mp m with m | m
    · exact (single2 _ (single e2 m)).imp_right fun ⟨a,_⟩ => keep _ (a.quiet q3)
    · exact absurd rfl (count1 _ m)
  rw [hruns]
  refine List.pairwise_append.mpr ⟨runs_pairwise (e1 ▸ pw1 (by omega)),
    List.pairwise_append.mpr ⟨runs_pairwise (e2 ▸ pw2 (by omega)),
      List.pairwise_of_forall_mem_list fun r m r' m' one => absurd one (count1 r' m'),
      fun r _ r' m' one => absurd one (count1 r' m')⟩,fun r m r' m' one b mb b' mb' => ?_⟩
  rcases List.mem_append.mp m' with m' | m'
  · obtain ⟨b'',rfl⟩ := List.length_eq_one_iff.mp one
    rw [List.mem_singleton] at mb'
    subst mb'
    rcases single2 _ (single e2 m') with n | ⟨_,nv⟩
    · intro x y _ hy; rw [n] at hy; cases hy
    · exact Apart.of_new (bd1 b (mem m mb)) nv
  · exact absurd one (count1 r' m')


end VerifierCircuit.Proof.Pins.Front
