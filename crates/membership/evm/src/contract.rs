// Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6,
// file crates/membership/evm/src/contract.rs: its `Recorder`; new here: the stream read as calldata bytes, a step on
// the bytes read since the last challenge, wide challenges. MIT OR Apache-2.0; see AGENTS.md.
//! The proof as the recorder reads it: every read and every challenge is a node of the graph the contract is
//! compiled from. The stream is the input's bytes from [`TRANSCRIPT`] on, read in order (a root's 40, a scalar's 24); a
//! step hashes the state and the bytes read since the step before.

use quotient::circuit::PUBLIC_WORDS;
use quotient::scalar::Channel;
use quotient::transcript::TranscriptError;

use crate::codegen::{ROOT_BYTES, SCALAR_BYTES, TRANSCRIPT};
use crate::record::{Node, Sym};

pub(crate) struct Recorder {
    state: Sym,
    /// Where the bytes read since the last challenge start, and where the next read starts: input offsets.
    from: usize,
    pub(crate) cursor: usize,
}

impl Recorder {
    pub(crate) fn new() -> Self {
        Self {
            state: Sym::new(Node::Seed),
            from: TRANSCRIPT,
            cursor: TRANSCRIPT,
        }
    }

    fn read(&mut self, len: usize) -> Sym {
        let node = Node::Calldata {
            offset: self.cursor as u16,
            len: len as u8,
        };
        self.cursor += len;
        Sym::new(node)
    }
}

impl Channel<Sym> for Recorder {
    fn statement(&mut self) -> [Sym; PUBLIC_WORDS] {
        std::array::from_fn(|k| Sym::new(Node::Statement(k as u8)))
    }

    fn next_root(&mut self) -> Result<[Sym; 2], TranscriptError> {
        Ok([self.read(ROOT_BYTES - SCALAR_BYTES), self.read(SCALAR_BYTES)])
    }

    fn next(&mut self) -> Result<Sym, TranscriptError> {
        Ok(self.read(SCALAR_BYTES))
    }

    fn sample(&mut self) -> Sym {
        self.sample_wide(1)[0]
    }

    fn sample_wide(&mut self, count: usize) -> Vec<Sym> {
        assert!((1..=quotient::transcript::WIDE_MAX).contains(&count), "one to five challenges a step");
        self.state = Sym::new(Node::Hash(self.state.0, self.from as u16, self.cursor as u16));
        self.from = self.cursor;
        let hash = self.state.0;
        (0..count)
            .map(|k| Sym::new(if k == 0 { Node::Low(hash) } else { Node::Wide(hash, k as u8) }))
            .collect()
    }

    fn finish(&mut self) -> Result<(), TranscriptError> {
        Ok(())
    }
}
