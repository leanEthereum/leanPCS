// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Hand-scheduled code for the ring switch's weight at a point ([`crate::ring_tower::weight_at`]), the one
//! computation of the univariate verifier the graph's generic compilation serves badly.
//!
//! The weight is `Σ_k d_k E_k`, `E_k = Π_n (a_n + p_n^(2^k))` over 64 twists and `n` coordinates, then the map's six
//! stages from the inside. Compiled from the graph, each factor costs about 47 gas: the chain value `p_n^(2^k)` has
//! two readers (the factor and the next squaring) far apart, so it goes to memory and back, and so does `a_n`. Here
//! the twists run in blocks of 13 whose products stay on the stack, the coordinates inner: a coordinate's chain value
//! and `a_n` stay on top for the block's 13 squarings and factors, and each factor multiplies its twist's product in
//! place (`DUP`, `FIELD_MUL`, `SWAP`, `POP`), about 40 gas a factor. The code also takes about half the bytes.
//!
//! **Interface.** The node's operands are `p_0 … p_(n-1)`, `a_0 … a_(n-1)`, `f_0 … f_5`, on the stack in that order;
//! the code leaves the weight. It uses the words `[0, words(n))` of memory as its own: the program's scratch is at
//! least that big ([`scratch_words`]), and the transcript's sponge state lies past it.

use evm_link::op::{ADD, DUP1, FIELD_MUL, GT, JUMPDEST, JUMPI, MLOAD, MSTORE, PC, POP, SWAP1, XOR, push_usize};

const TWISTS: usize = 64;
const STAGES: usize = 6;
/// Twists a block: their products, `a_n` and the chain value and a factor must be within `DUP16`.
const BLOCK: usize = 13;

fn dup(k: usize) -> u8 {
    assert!((1..=16).contains(&k));
    DUP1 + (k - 1) as u8
}

fn swap(k: usize) -> u8 {
    assert!((1..=16).contains(&k));
    SWAP1 + (k - 1) as u8
}

/// Memory words the kernel of `n` coordinates uses: the chain values, the `a_n`, the map, the 64 products.
pub fn scratch_words(n: usize) -> usize {
    2 * n + STAGES + TWISTS
}

struct Code(Vec<u8>);

impl Code {
    fn op(&mut self, op: u8) {
        self.0.push(op);
    }
    fn load(&mut self, word: usize) {
        self.0.extend(push_usize(32 * word));
        self.0.push(MLOAD);
    }
    fn store(&mut self, word: usize) {
        self.0.extend(push_usize(32 * word));
        self.0.push(MSTORE);
    }
}

/// The kernel's code for `n` coordinates.
pub fn ring_weight_code(n: usize) -> Vec<u8> {
    let (chain, a, map, products) = (0, n, 2 * n, 2 * n + STAGES);
    let mut code = Code(Vec::new());
    // The operands, top first: f_5 … f_0, then a, then p.
    for j in (0..STAGES).rev() {
        code.store(map + j);
    }
    for i in (0..n).rev() {
        code.store(a + i);
    }
    for i in (0..n).rev() {
        code.store(chain + i);
    }
    // The twisted products, a block of twists at a time. Stack (bottom first): E_k0 … E_(k0+size-1), a_n, P, f.
    let mut k0 = 0;
    while k0 < TWISTS {
        let size = BLOCK.min(TWISTS - k0);
        let last_block = k0 + size == TWISTS;
        for coordinate in 0..n {
            if coordinate == 0 {
                // Placeholders the first coordinate's factors replace.
                for _ in 0..size {
                    code.0.extend(push_usize(0));
                }
            }
            code.load(a + coordinate);
            code.load(chain + coordinate);
            for t in 0..size {
                if k0 + t > 0 {
                    // P <- P^2.
                    code.op(DUP1);
                    code.op(FIELD_MUL);
                }
                // f = a + P.
                code.op(DUP1);
                code.op(dup(3));
                code.op(XOR);
                // E_t at depth 4 + (size - 1 - t) below f.
                let depth = 4 + (size - 1 - t);
                if coordinate == 0 {
                    code.op(swap(depth - 1));
                    code.op(POP);
                } else {
                    code.op(dup(depth));
                    code.op(FIELD_MUL);
                    code.op(swap(depth - 1));
                    code.op(POP);
                }
            }
            if last_block {
                code.op(POP);
            } else {
                code.store(chain + coordinate);
            }
            code.op(POP);
        }
        for t in (0..size).rev() {
            code.store(products + k0 + t);
        }
        k0 += size;
    }
    stages(&mut code, map, products);
    code.load(products);
    code.0
}

/// The map's stages from the inside, on the 64 products at `products`: `G_k <- G_k + f_j^(2^k) G_(k + 2^j)`,
/// `k ≡ 0 mod 2^(j+1)`.
fn stages(code: &mut Code, map: usize, products: usize) {
    for j in 0..STAGES {
        let step = 1 << j;
        code.load(map + j);
        let mut k = 0;
        while k < TWISTS {
            if k > 0 {
                for _ in 0..2 * step {
                    code.op(DUP1);
                    code.op(FIELD_MUL);
                }
            }
            code.op(DUP1);
            code.load(products + k + step);
            code.op(FIELD_MUL);
            code.load(products + k);
            code.op(XOR);
            code.store(products + k);
            k += 2 * step;
        }
        code.op(POP);
    }
}

/// [`ring_weight_code`] for a contract built for its size (`codegen::Entry::compact`): the 64 twisted products in a
/// loop over the twists, its body unrolled over the coordinates (a coordinate's factor `a_n + P`, then `P` squared for
/// the next twist), about 50 gas a factor; the stages as there. The code is position-independent: the loop's head is
/// its `JUMPDEST`'s address, found by `PC` and kept on the stack. Same operands, memory and value.
pub fn ring_weight_code_looped(n: usize) -> Vec<u8> {
    let (chain, a, map, products) = (0, n, 2 * n, 2 * n + STAGES);
    let mut code = Code(Vec::new());
    for j in (0..STAGES).rev() {
        code.store(map + j);
    }
    for i in (0..n).rev() {
        code.store(a + i);
    }
    for i in (0..n).rev() {
        code.store(chain + i);
    }
    // Stack: the product's address `q`, the loop's head `L`.
    code.0.extend(push_usize(32 * products));
    // `PC`, `PUSH1 4`, `ADD`: the `JUMPDEST` after them is at the `PC`'s address plus 4.
    code.op(PC);
    code.0.extend(push_usize(4));
    code.op(ADD);
    code.op(JUMPDEST);
    code.0.extend(push_usize(1));
    for i in 0..n {
        // E <- E (a_i + P_i), P_i <- P_i^2.
        code.load(chain + i);
        code.op(DUP1);
        code.op(DUP1);
        code.op(FIELD_MUL);
        code.store(chain + i);
        code.load(a + i);
        code.op(XOR);
        code.op(FIELD_MUL);
    }
    // Stack q, L, E: E to q; q + 32; again while q < the products' end.
    code.op(dup(3));
    code.op(MSTORE);
    code.op(SWAP1);
    code.0.extend(push_usize(32));
    code.op(ADD);
    code.op(SWAP1);
    code.op(dup(2));
    code.0.extend(push_usize(32 * (products + TWISTS)));
    code.op(GT);
    code.op(dup(2));
    code.op(JUMPI);
    code.op(POP);
    code.op(POP);
    // The stages, each a loop over its `k`: stack `f_j^(2^k)`, the address of `G_k`, the loop's head.
    for j in 0..STAGES {
        let step = 1 << j;
        code.load(map + j);
        code.0.extend(push_usize(32 * products));
        code.op(PC);
        code.0.extend(push_usize(4));
        code.op(ADD);
        code.op(JUMPDEST);
        // G_k <- G_k + power G_(k + step).
        code.op(dup(3));
        code.op(dup(3));
        code.0.extend(push_usize(32 * step));
        code.op(ADD);
        code.op(MLOAD);
        code.op(FIELD_MUL);
        code.op(dup(3));
        code.op(MLOAD);
        code.op(XOR);
        code.op(dup(3));
        code.op(MSTORE);
        // power <- power^(2^(2 step)); the address by 2 step words; again while it is below the products' end.
        code.op(swap(2));
        for _ in 0..2 * step {
            code.op(DUP1);
            code.op(FIELD_MUL);
        }
        code.op(swap(2));
        code.op(SWAP1);
        code.0.extend(push_usize(64 * step));
        code.op(ADD);
        code.op(SWAP1);
        code.op(dup(2));
        code.0.extend(push_usize(32 * (products + TWISTS)));
        code.op(GT);
        code.op(dup(2));
        code.op(JUMPI);
        code.op(POP);
        code.op(POP);
        code.op(POP);
    }
    code.load(products);
    code.0
}

/// Review (pareto-p1): the looped kernel computes the straight-line kernel's value and `ring_tower::weight_at`'s, at
/// every coordinate count to 40, on random operands, memory filled with garbage first.
#[cfg(test)]
mod review_tests {
    use super::*;
    use crate::evm::machine::{call, element_word};
    use crate::field::E;
    use evm_link::op::{RETURN, push};

    #[test]
    fn looped_ring_weight_is_the_straight_lines() {
        let mut state = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for n in 1..=40usize {
            for _ in 0..3 {
                let mut element = || E::new(next(), next(), next());
                let p: Vec<E> = (0..n).map(|_| element()).collect();
                let a: Vec<E> = (0..n).map(|_| element()).collect();
                let map: Vec<E> = (0..STAGES).map(|_| element()).collect();
                let want = crate::ring_tower::weight_at(&p, &a, &map);
                let garbage: Vec<[u8; 32]> = (0..scratch_words(n) + 4)
                    .map(|_| {
                        let mut w = [0u8; 32];
                        for c in w.chunks_mut(8) {
                            c.copy_from_slice(&next().to_be_bytes());
                        }
                        w
                    })
                    .collect();
                let out_at = 32 * (scratch_words(n) + 4);
                let mut outs = Vec::new();
                for looped in [false, true] {
                    let mut code = Vec::new();
                    for (i, w) in garbage.iter().enumerate() {
                        code.extend(push(w));
                        code.extend(push_usize(32 * i));
                        code.push(MSTORE);
                    }
                    for x in p.iter().chain(&a).chain(&map) {
                        code.extend(push(&element_word(*x)));
                    }
                    code.extend(if looped {
                        ring_weight_code_looped(n)
                    } else {
                        ring_weight_code(n)
                    });
                    code.extend(push_usize(out_at));
                    code.push(MSTORE);
                    code.extend(push_usize(out_at + 32));
                    code.extend(push_usize(0));
                    code.push(RETURN);
                    let out = call(&code, &[], &[]).output.expect("the kernel runs");
                    assert_eq!(&out[out_at..], &element_word(want)[..], "n = {n}, looped {looped}");
                    outs.push(out);
                }
                // The same products after the stages (the chain's words differ: the loop squares past the last twist).
                let products = 32 * (2 * n + STAGES)..32 * (2 * n + STAGES + TWISTS);
                assert_eq!(outs[0][products.clone()], outs[1][products], "n = {n}: the same products");
            }
        }
    }
}
