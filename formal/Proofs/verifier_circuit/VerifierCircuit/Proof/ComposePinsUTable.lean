module

public import VerifierCircuit.Proof.ComposePinsUBus
public import VerifierCircuit.Proof.ComposePinsUTableRound

/-! # Pins of the table sumcheck of a range

The table sumcheck reads the masks of the heights and runs the switched sumcheck, which performs no join. Its check of
the terminal has an alone side. With a round it is the claim of the last round, and with no round each cell is alone,
as in `table_steps`. The bus balance and the table sumcheck of the walk keep the reach and give a fenced bus point and
fenced rows.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

section
variable {s : Builder}

/-- The masked point has marked cells where the point and the mask have. -/
theorem Bus.masked_marked {ok : Builder → Prop} {G : Builder → Ext → Prop} (M : Mark ok G) {point mask : List Val}
    (hp : Marks G s point) (hm : Marks G s mask) :
    Ends ok s (Bus.masked point mask) fun t vs => Marks G t vs := by
  unfold Bus.masked
  exact Ends.list M (fun q h => h.quiet M q) (fun _ => Val.mul_quiet _ _) fun u ⟨p,m⟩ mem q =>
    Ends.mul M ((hp p (List.of_mem_zip mem).1).quiet M q) ((hm m (List.of_mem_zip mem).2).quiet M q)

end

/-- Fenced cells that are alone when `p` holds. -/
abbrev TableU (old : List Word) (n : Nat) (p : Prop) : Builder → Ext → Prop :=
  fun s x => Fenced old n s x ∧ (p → AloneCells s x)

/-- `TableU` is a mark. -/
theorem tableU_mark (old : List Word) (n : Nat) (p : Prop) :
    Mark (fun s => FencedOk old n s ∧ True) (TableU old n p) :=
  (fenced_mark old n).and (alone_mark.imp p)

section
variable {old : List Word} {n : Nat} {p : Prop} {s : Builder} {v : Val}

/-- Fenced cells are `TableU` cells where `p` fails. -/
theorem Marked.tableU (h : Marked (Fenced old n) s v) (np : ¬p) : Marked (TableU old n p) s v :=
  fun x hx => ⟨h x hx,fun hp => absurd hp np⟩

/-- `TableU` cells are fenced. -/
theorem Marked.ofTable (h : Marked (TableU old n p) s v) : Marked (Fenced old n) s v := fun x hx => (h x hx).1

end

section
variable {old : List Word} {s₀ s : Builder} {tr : Transcript}

set_option warningAsError false in
/-- The table sumcheck of a range keeps the reach from `s₀` and gives fenced rows. With a round, the last round is
not switched off, so the claim is alone and new. With no round, each cell of the terminal and the claim is alone.
There is at most one height for each table (`len`). Else a height past the tables can make the round count positive
while the selector of round 0 is the constant 0. The entries of each height after the first have cells, no two the
same (`hd`). Else an entry of a mask can be the constant 0, and so can the selector of round 0. In both cases the last
claim is not new. -/
theorem tableU_steps (tables : List LeanVM.Protocol.Verifier.Table) (counts : Counts) (busForms : Array (Array SymForm))
    {fp eqPoint : List Val} {target : Val} (len : counts.heights.length ≤ tables.length)
    (hh : ∀ h ∈ counts.heights, Marks (Fenced old s₀.parent.size) s h.entries)
    (hd : ∀ h ∈ counts.heights, OneHot.Distinct h) (hp : Marks (Fenced old s₀.parent.size) s eqPoint)
    (hfp : ∀ v ∈ fp, Scaler (TableU old s₀.parent.size ((counts.heights.map OneHot.high).foldl max 0 = 0)) s v)
    (ht : Marked (TableU old s₀.parent.size ((counts.heights.map OneHot.high).foldl max 0 = 0)) s target) :
    Steps old s₀ s tr (Universal.tableSumcheck tables counts busForms fp eqPoint target) fun t rows =>
      ∀ r ∈ rows, Marks (Fenced old s₀.parent.size) t r.1 ∧ Marks (Fenced old s₀.parent.size) t r.2 := by sorry  -- STUBBED_PROOF

set_option warningAsError false in
/-- The bus balance and the table sumcheck of the walk keep the reach from `s₀`. The steps after them see a fenced bus
point and fenced rows. The hypotheses `len` and `hd` are those of `tableU_steps`. -/
theorem busTablesU_steps (l : LeanVM.Protocol.Verifier.Layout) (counts : Counts) (placements : Placements)
    (rows : List (List Val)) (input : Digest) {β : Type} {k : BusResult → List TableEvaluations → Walk β} {R : Builder → β → Prop}
    (len : counts.heights.length ≤ LeanVM.Protocol.Verifier.tables.length)
    (hdepth : Marks (Fenced old s₀.parent.size) s counts.stacking.depth.entries)
    (hh : ∀ h ∈ counts.heights, Marks (Fenced old s₀.parent.size) s h.entries)
    (hd : ∀ h ∈ counts.heights, OneHot.Distinct h)
    (hk : ∀ u tr' bus ev, s.parent.size ≤ u.parent.size → Marks (Fenced old s₀.parent.size) u bus.point →
      (∀ r ∈ ev, Marks (Fenced old s₀.parent.size) u r.1 ∧ Marks (Fenced old s₀.parent.size) u r.2) →
      Steps old s₀ u tr' (k bus ev) R) :
    Steps old s₀ s tr (do
      let bus ← verifyBusBalance l counts placements rows input
      let fp ← powers (← Transcript.sample) LeanVM.Protocol.Verifier.nTrees
      let ev ← Universal.tableSumcheck LeanVM.Protocol.Verifier.tables counts bus.forms fp bus.point (← dot fp bus.totals)
      k bus ev) R := by sorry  -- STUBBED_PROOF

end

end VerifierCircuit.Proof.Pins.Front
