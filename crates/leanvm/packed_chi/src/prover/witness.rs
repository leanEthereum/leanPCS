// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The columns of each table of `B` and the raw lanes occupy the first words of `C1`.

use crate::{LANES, PACK, PACK_ROWS, Packs, USED_ROWS, plane};
use leanvm_verifier::keccak::RMFE_EMBED;
use primitives::field::F64;
use primitives::hash::{PI, RC, RHO, keccak_f};
use std::array::from_fn;

/// Number of packs transposed per task.
const BLOCK: usize = 64;

/// For byte `m`, `RMFE[h][m]` embeds the bits from calls `8 h … 8 h + 7`.
const RMFE: [[u32; 256]; 2] = {
    let mut tables = [[0; 256]; 2];
    let mut h = 0;
    while h < 2 {
        let mut m = 1;
        while m < 256 {
            tables[h][m] = tables[h][m & (m - 1)] ^ RMFE_EMBED[8 * h + m.trailing_zeros() as usize];
            m += 1;
        }
        h += 1;
    }
    tables
};

/// Writes the columns of each table to `columns` and the raw lanes to `raw`, of `inputs` padded with zero states to
/// the calls of the tables. The raw rows past them are zero.
pub fn write(packs: Packs, inputs: &[[u64; LANES]], columns: &mut [F64], raw: &mut [F64]) {
    let calls = packs.table_calls();
    assert!(inputs.len() <= calls, "at most {calls} calls");
    assert_eq!(columns.len(), packs.b_words());
    let state = |c: usize| inputs.get(c).copied().unwrap_or([0; LANES]);
    let outputs: Vec<[u64; LANES]> = parallel::map_collect(calls, |c| {
        let mut state = state(c);
        keccak_f(&mut state);
        state
    });
    parallel::chunks_mut(&mut raw[..2 * LANES * packs.calls()], packs.calls(), |l, lane| {
        let word = |c: usize| if l < LANES { state(c)[l] } else { outputs[c][l - LANES] };
        lane[..calls]
            .iter_mut()
            .enumerate()
            .for_each(|(c, w)| *w = F64(word(c)));
        lane[calls..].fill(F64::ZERO);
    });
    for table in packs.tables() {
        let columns = &mut columns[table.column(0)..table.column(5)];
        let (page_packs, pages) = (1 << table.page_log, table.count() >> table.page_log);
        let block = BLOCK.min(page_packs);
        let mut scratch = vec![0u32; block * 5 * PACK_ROWS];
        for first in (0..table.count()).step_by(block) {
            parallel::chunks_mut(&mut scratch, 5 * PACK_ROWS, |p, words| {
                pack(from_fn(|i| state(PACK * (table.first + first + p) + i)), words);
            });
            // A chunk is one column's 64 rows of a plane, for every pack of a page. The planes past 120 stay zero.
            parallel::chunks_mut(columns, 64 << table.page_log, |chunk, rows| {
                let (column_page, plane) = (chunk / (PACK_ROWS / 64), chunk % (PACK_ROWS / 64));
                let (x, page) = (column_page / pages, column_page % pages);
                if plane >= USED_ROWS / 64 || page != first >> table.page_log {
                    return;
                }
                let at = x * PACK_ROWS + 64 * plane;
                for z in 0..64 {
                    let run = &mut rows[(z << table.page_log) + first % page_packs..][..block];
                    for (word, words) in run.iter_mut().zip(scratch.as_chunks::<{ 5 * PACK_ROWS }>().0) {
                        *word = F64(words[at + z] as u64);
                    }
                }
            });
        }
        let mut words = vec![0u32; 5 * PACK_ROWS];
        for e in 0..table.nested_packs() {
            pack(
                from_fn(|i| state(PACK * (table.nested.expect("nested packs") + e) + i)),
                &mut words,
            );
            for (x, q) in (0..5).flat_map(|x| (0..USED_ROWS).map(move |q| (x, q))) {
                columns[(x << table.row_vars()) + table.nested_word(e, q)] = F64(words[x * PACK_ROWS + q] as u64);
            }
        }
    }
}

/// The words of `B` of one pack, `words[x · 8192 + z + 64 plane(j, y)]` for the planes below 120, from its sixteen
/// input states.
fn pack(mut states: [[u64; LANES]; PACK], words: &mut [u32]) {
    for (j, &rc) in RC.iter().enumerate() {
        let mut b = [[0u64; LANES]; PACK];
        for (a, b) in states.iter().zip(&mut b) {
            let column: [u64; 5] = from_fn(|x| (0..5).fold(0, |c, y| c ^ a[x + 5 * y]));
            for l in 0..LANES {
                let theta = a[l] ^ column[(l + 4) % 5] ^ column[(l + 1) % 5].rotate_left(1);
                b[PI[l]] = theta.rotate_left(RHO[l]);
            }
        }
        for l in 0..LANES {
            let (x, y) = (l % 5, l / 5);
            let at = x * PACK_ROWS + 64 * plane(j, y);
            words[at..at + 64].copy_from_slice(&embed_lane(from_fn(|i| b[i][l])));
        }
        for (a, b) in states.iter_mut().zip(&b) {
            for l in 0..LANES {
                let row = l / 5 * 5;
                a[l] = b[l] ^ (!b[row + (l + 1) % 5] & b[row + (l + 2) % 5]);
            }
            a[0] ^= rc;
        }
    }
}

/// In one lane of a pack, word `z` embeds bit `z` of each call's lane.
fn embed_lane(lanes: [u64; PACK]) -> [u32; 64] {
    let mut words = [0u32; 64];
    for (half, table) in RMFE.iter().enumerate() {
        for byte in 0..8 {
            let rows = (0..8).fold(0u64, |rows, i| {
                rows | (lanes[8 * half + i] >> (8 * byte) & 0xff) << (8 * i)
            });
            for (z, bits) in transpose8(rows).to_le_bytes().into_iter().enumerate() {
                words[8 * byte + z] ^= table[bits as usize];
            }
        }
    }
    words
}

/// The transpose of an 8 × 8 bit matrix, row `i` the byte `i`, column `j` its bit `j`.
pub fn transpose8(mut x: u64) -> u64 {
    let mut t = (x ^ (x >> 7)) & 0x00AA_00AA_00AA_00AA;
    x ^= t ^ (t << 7);
    t = (x ^ (x >> 14)) & 0x0000_CCCC_0000_CCCC;
    x ^= t ^ (t << 14);
    t = (x ^ (x >> 28)) & 0x0000_0000_F0F0_F0F0;
    x ^ t ^ (t << 28)
}

#[cfg(test)]
mod tests {
    use crate::PACK;
    use crate::embed;
    use crate::prover::witness::embed_lane;
    use std::array::from_fn;

    #[test]
    fn embed_lane_embeds_each_bit() {
        let lanes: [u64; PACK] = from_fn(|i| 0x9E37_79B9_7F4A_7C15u64.wrapping_mul(i as u64 + 1));
        let words = embed_lane(lanes);
        for z in 0..64 {
            let bits = (0..PACK).fold(0u16, |bits, i| bits | ((lanes[i] >> z & 1) as u16) << i);
            assert_eq!(words[z] as u64, embed(bits));
        }
    }
}
