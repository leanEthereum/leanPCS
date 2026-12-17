-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-N).
import Zk5Reveal.Close

/-! # The axioms of `Zk5Reveal`: no `sorryAx`, no axiom of its own -/

/-- info: 'Zk5Reveal.recip_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zk5Reveal.recip_surjective

/-- info: 'Zk5Reveal.card_bad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zk5Reveal.card_bad_le

/-- info: 'Zk5Reveal.lin_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zk5Reveal.lin_surjective

/-- info: 'Zk5Reveal.revealedUniform5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zk5Reveal.revealedUniform5

/-- info: 'Zk5Reveal.lagrangeAt_lagrangeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zk5Reveal.lagrangeAt_lagrangeW

/-- info: 'Zk5Reveal.revealedUniform5_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zk5Reveal.revealedUniform5_table

/-- info: 'Zk5Reveal.revealedUniform5_lagrange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zk5Reveal.revealedUniform5_lagrange

/-- info: 'Zk5Reveal.revealed5_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zk5Reveal.revealed5_close
