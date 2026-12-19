// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The setup commitment `F` (SPEC.md §3), computed from what it is fixed by: the program (leanVM's stacked bytecode)
//! and the shape (the memory's and the bytecode's sizes). Its commitment (root and out-of-domain answer) is what a
//! contract is generated with (SPEC.md §13, F2): [`shape_roots`].
//!
//! It is committed as every stack is (`opening::commit`: leanPCS, `crates/pcs_claim`'s `lean_pcs`).

use primitives::field::F64;
use quotient::ntt::Fill;

use super::columns::SetupPolys;
use super::opening;
use super::stack::Stack;
use crate::claims::Column;
use crate::stacks::StackLayout;
use crate::verifier::{Shape, setup_columns};

/// `F`'s stack: the 16 tuple slots interleaved (word `slot + 16 k`, `k` a basis-`B` coefficient), the addresses.
pub fn f_stack(shape: &Shape, setup: &SetupPolys) -> Stack {
    let n = 1usize << shape.log_bytecode;
    let tuple: Vec<F64> = parallel::map_collect(16 * n, |i| setup.slots[i % 16].b[i / 16]);
    Stack::filled(
        StackLayout::new(&setup_columns(shape)),
        &[
            (Column::BytecodeTuple, 0, Fill::Words(&tuple)),
            (Column::Address, 0, Fill::Words(&setup.address.b)),
        ],
    )
}

/// The roots a contract is built with (the contract's type: its IV binds them, SPEC.md §13, F2).
pub use crate::contract::SetupRoots;

/// The setup commitment of `shape`'s contract: `F`'s root and out-of-domain answer.
pub fn shape_roots(shape: &Shape, setup: &SetupPolys) -> SetupRoots {
    SetupCommitment::new(shape, setup).roots()
}

/// `F` committed once for every proof of its program and shape (a prover's per-circuit setup, as π2's is): its stack
/// and its commitment, the Merkle tree without the codeword (each opening encodes the rows its queries open again).
/// [`super::prove::prove_streaming_with`] then neither builds nor commits it again: the same proofs.
pub struct SetupCommitment {
    pub stack: Stack,
    pub committed: opening::Committed,
}

impl SetupCommitment {
    pub fn new(shape: &Shape, setup: &SetupPolys) -> Self {
        let stack = f_stack(shape, setup);
        let committed = opening::commit(&stack.words, stack.layout.vars);
        Self { stack, committed }
    }

    /// Its root and out-of-domain answer, as the contract has them.
    pub fn roots(&self) -> SetupRoots {
        SetupRoots {
            f: self.committed.root,
            f_ood: self.committed.ood.into(),
        }
    }
}

/// A root as hex digits.
pub fn hex(root: &[u8]) -> String {
    root.iter().map(|b| format!("{b:02x}")).collect()
}
