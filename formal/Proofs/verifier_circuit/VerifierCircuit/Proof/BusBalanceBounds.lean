module

public import VerifierCircuit.Proof.BusBalance

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout)

theorem PartialReplay.listMap {α β : Type} (xs : List α) {f : α → Build β} {P : β → Builder → Prop}
    {s : Builder} (hs : Allocated s) (liftP : ∀ {x a b}, P x a → Extends a b → P x b)
    (step : ∀ x ∈ xs, ∀ a, Allocated a → s.values.size ≤ a.values.size → PartialReplay a (f x) P) :
    PartialReplay s (xs.mapM f) (fun ys b => ∀ y ∈ ys, P y b) := by
  induction xs generalizing s with
  | nil => exact (Replay.pure hs (by intro _ h; contradiction)).partial
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply (step x (.head _) s hs (by rfl)).bind
    intro y a ha sa hy
    apply (ih ha (fun z hz b hb ab => step z (.tail _ hz) b hb (sa.size.trans ab))).bind
    intro ys b hb ab hys
    exact (Replay.pure hb (fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ liftP hy ab) (hys z))).partial

structure BusBound (out : BusResult) (s : Builder) : Prop where
  claims : ∀ c ∈ out.claims, ListBound c.point s ∧ ValBound c.value s
  bytecodePoint : ListBound out.bytecodePoint s
  bytecodeValue : ValBound out.bytecodeValue s
  point : ListBound out.point s
  forms : GridBound out.forms s
  totals : ListBound out.totals s

theorem pad_partial {s : Builder} (hs : Allocated s) (pt bs : List Val)
    (hp : ListBound pt s) (hb : ListBound bs s) : PartialReplay s (paddingWeight pt bs) ValBound := by
  apply PartialReplay.guard
  intro len
  simpa only [paddingWeight,len,guard_true,pure_bind] using (paddingWeight_replay hs pt bs hp hb len).partial

theorem framework_bound {s : Builder} (m b mem : List Val) (mf bf : Val) (hm : ListBound m s)
    (hb : ListBound b s) (hmem : ListBound mem s) (hx : ValBound mf s) (hy : ValBound bf s) :
    ∀ c ∈ frameworkClaims m b mem mf bf, ListBound c.point s ∧ ValBound c.value s := by
  intro c hit
  simp only [frameworkClaims,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with ⟨⟨x,i⟩,hit,rfl⟩ | rfl | rfl
  · exact ⟨hm,hmem x (List.fst_mem_of_mem_zipIdx hit)⟩
  · exact ⟨hm,hx⟩
  · exact ⟨hb,hy⟩

end VerifierCircuit.Proof
