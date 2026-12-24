//! The memory modes (`BaseProver::set_memory`, `set_low_memory`) change no proof. [Added here: crates/upstream/README.md.]

use crate::fixture::chain;
use lean_vm_core::cpu::{prove, verify};
use lean_vm_core::{BaseProver, Memory};

/// The program of the fixture at two lengths, proved in each memory mode: the same bytes, which verify. The mode is
/// the process's, and no other test of this binary sets it.
#[test]
fn low_memory_proves_the_same() {
    for loop_steps in [16_384, 1 << 18] {
        let (program, public_input) = chain(loop_steps);
        let [full, medium, low] = [Memory::Full, Memory::Medium, Memory::Low].map(|memory| {
            BaseProver::set_memory(memory);
            prove(&program, &[], public_input, 1)
                .expect("an honest execution proves")
                .0
        });
        BaseProver::set_low_memory(true);
        let low_again = prove(&program, &[], public_input, 1)
            .expect("an honest execution proves")
            .0;
        BaseProver::set_low_memory(false);
        assert!(
            full == medium,
            "{loop_steps} steps: the medium-memory mode changed the proof"
        );
        assert!(full == low, "{loop_steps} steps: the low-memory mode changed the proof");
        assert!(
            low == low_again,
            "{loop_steps} steps: set_low_memory is not the low mode"
        );
        verify(&program, &public_input, &low).expect("the proof verifies");
    }
}
