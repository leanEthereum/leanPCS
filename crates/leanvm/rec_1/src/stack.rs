// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Storage and openings of committed stacks.

use crate::layout::stack_vars;
use pcs_claim::lean_pcs::{self, Options, PcsClaim, Proof, Root};
use pcs_claim::{Committed, FreshWords, LANE_FOLD, Oracle, SharedWords, Words};
use primitives::field::F64;
use std::env::temp_dir;

/// What the prover keeps from the commitment to the opening, and where the stacks' words are. The proof is the same.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Memory {
    /// The codeword, which the opening reads its rows from.
    Fast,
    /// The opening encodes the requested rows again.
    Low,
    /// The low-memory schedule uses file mappings in the system's temporary directory for the stack words.
    Files,
}

/// The commitment retains its words on the heap or in a file mapping.
pub enum Stack {
    Heap(Committed),
    Lent(Oracle, Words),
}

impl Stack {
    /// The commitment to `words`, the leading lanes of `2^n`.
    pub fn commit(words: Words, n: usize, keep_codeword: bool) -> Self {
        match words {
            Words::Heap(words) => Self::Heap(lean_pcs::commit_leading(words, n, keep_codeword)),
            words => Self::Lent(
                lean_pcs::commit_leading_lent(&words, n, &Options::keeping(false)),
                words,
            ),
        }
    }

    pub fn words(&self) -> &[F64] {
        match self {
            Self::Heap(committed) => committed.words(),
            Self::Lent(_, words) => words,
        }
    }

    pub fn root(&self) -> Root {
        match self {
            Self::Heap(committed) => committed.root,
            Self::Lent(oracle, _) => oracle.root,
        }
    }

    /// The opening of `claim`, the stack kept for other openings.
    pub fn open(&self, claim: &PcsClaim) -> Proof {
        match self {
            Self::Heap(committed) => lean_pcs::open(committed, claim),
            Self::Lent(oracle, words) => oracle.open(words, claim),
        }
    }

    /// Opening the stack at `claim` consumes its retained words.
    pub fn open_once(self, claim: &PcsClaim) -> Proof {
        match self {
            Self::Heap(committed) => lean_pcs::open_owned(committed, claim),
            Self::Lent(oracle, words) => oracle.open(&words, claim),
        }
    }
}

/// A zero-filled stack rounds `end` up to whole PCS lanes and uses a file mapping in [`Memory::Files`].
pub fn stack_words(end: usize, memory: Memory) -> Words {
    let len = end.next_multiple_of(1 << (stack_vars(end) - LANE_FOLD));
    match memory {
        Memory::Files => Words::Shared(SharedWords::new(len, &temp_dir()).expect("a file in the temporary directory")),
        _ => Words::Heap(FreshWords::new(len).into_vec()),
    }
}

/// The words to write.
pub fn words_mut(words: &mut Words) -> &mut [F64] {
    match words {
        Words::Heap(words) => words,
        Words::Shared(words) => words,
        Words::File(_) => panic!("read-only words"),
    }
}
