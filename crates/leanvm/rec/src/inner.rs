// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The recorded verifier and ordered opening claims that π2 compiles.

use evm_link::root_words;
use leanvm_middle::{setup::Layout, verifier};
use leanvm_statement::evm::codegen::{Claim, Word};
use leanvm_statement::evm::record::{Graph, Node, Recorder, Sym, record};
use leanvm_statement::field::E;
use leanvm_statement::transcript::{Iv, chain_seed, root_halves};

/// The recording fixes one setup and lists the claims on `C1`, `C2` and `F` in opening order. Root offsets index
/// M's stream.
pub struct Recording {
    pub graph: Graph,
    pub stream_len: usize,
    pub roots_at: Vec<usize>,
    pub claims: Vec<Claim>,
    pub name: &'static [u8],
    pub iv: Iv,
}

impl Recording {
    pub fn middle(layout: &Layout, iv: Iv) -> Self {
        let ((claims, stream_len, roots), graph) = record(|| {
            let mut recorder = Recorder::new();
            let claims = verifier::verify(layout, Recorder::statement(), &mut recorder).expect("symbolic verifier");
            (claims, recorder.cursor as usize, recorder.roots)
        });
        let roots_at: Vec<_> = roots.into_iter().map(|at| at as usize).collect();
        let fixed = (root_halves(&layout.fixed), root_words(&layout.fixed).map(Word::Const));
        let claims = claims
            .into_iter()
            .map(|claim| claim_words(&graph, &roots_at, fixed, claim))
            .collect();
        Self {
            graph,
            stream_len,
            roots_at,
            claims,
            name: verifier::NAME,
            iv,
        }
    }

    pub fn seed(&self, public: &[u8; 32]) -> Iv {
        chain_seed(&[self.name, &self.iv, public])
    }
}

/// The claim's fields as words. The stream carries a root in 16 and 24 bytes, its claim uses two of the stream's
/// words. The fixed root is two constant words.
fn claim_words(graph: &Graph, roots: &[usize], fixed: ([E; 2], [Word; 2]), claim: verifier::Claim<Sym>) -> Claim {
    let [head, tail] = claim.root.map(|s| graph.nodes[s.0 as usize]);
    let root = match head {
        Node::Input { offset, len: 16 } => {
            assert_eq!(
                tail,
                Node::Input {
                    offset: offset + 16,
                    len: 24
                }
            );
            let at = offset as usize;
            assert!(roots.contains(&at));
            [Word::Stream(at), Word::Stream(at + 32)]
        }
        _ => {
            assert_eq!(
                [head, tail],
                fixed.0.map(|x| Node::Const([x.c0, x.c1, x.c2])),
                "the fixed root"
            );
            fixed.1
        }
    };
    Claim {
        root,
        point: claim.point.into_iter().map(|s| Word::Node(s.0)).collect(),
        value: Word::Node(claim.value.0),
    }
}
