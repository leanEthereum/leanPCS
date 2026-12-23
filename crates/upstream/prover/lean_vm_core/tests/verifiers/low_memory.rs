//! The low-memory mode (`BaseProver::set_low_memory`) changes no proof. [Added here: crates/upstream/README.md.]

use crate::fixture::chain;
use lean_vm_core::BaseProver;
use lean_vm_core::cpu::{prove, verify};

/// The program of the fixture at two lengths, proved with the mode off and on: the same bytes, which verify. The
/// mode is the process's, and no other test of this binary sets it.
#[test]
fn low_memory_proves_the_same() {
    for loop_steps in [16_384, 1 << 18] {
        let (program, public_input) = chain(loop_steps);
        let [off, on] = [false, true].map(|low| {
            BaseProver::set_low_memory(low);
            prove(&program, &[], public_input, 1)
                .expect("an honest execution proves")
                .0
        });
        BaseProver::set_low_memory(false);
        assert!(off == on, "{loop_steps} steps: the low-memory mode changed the proof");
        verify(&program, &public_input, &on).expect("the proof verifies");
    }
}
