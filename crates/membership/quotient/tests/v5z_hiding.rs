// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The rank conditions of the revealed values' uniformity (`docs/membership/V5Z_HIDING.md`, in v5c's layout:
//! `docs/night/mgas.md`), checked exactly at a random `s`: the values v5c reveals, `X = ũ(s)`, `C = ṽ(s + 1)`,
//! `S = ũ(s + 1) + ṽ(s)` (`V + Y`), computed black-box from the cells (the two columns over `T'`, row `r`'s `X, Y, C,
//! V` at `ũ[2r], ṽ[2r], ṽ[2r + 1], ũ[2r + 1]`, their novel-basis coefficients by `ntt::coefficients`, evaluated at `s`
//! and `s + 1`), as functions of the padding rows' words. A padding row `r` (from `used_rows` on) holds `X = x_r`,
//! `C = c_r`, `Y = e_r` uniform in `K` and `V = Y + C + X C`; changing a word recomputes its `V`.
//!
//! Checked, on 16 padding rows (the first four, the last four, eight spread between), `a, b = L_{2r}(s),
//! L_{2r+1}(s)`, `L_j(s) = κ/(s + point(j))`, `κ = w_{m'}(s)`:
//!
//! 1. the closed forms: a `c`-word moves `(X, C, S)` by `((1 + x) b, a, (1 + x) a + b)`, an `e`-word by `(b, b, 0)`;
//! 2. with the `x`-words fixed, `(X, C, S)` over the `c`-words: **rank 9**, and the map is `K`-linear: `(X, C, S)` is
//!    uniform on `E^3` given the `x`- and `e`-words, whatever the witness;
//! 3. the `c`-map does not depend on the witness (another secret: the same columns).
//!
//! `cargo test --release -p quotient --test v5z_hiding` (a small circuit); the membership circuit at `2^22` rows:
//! `-- --ignored`.

use primitives::field::{F64, F192};
use quotient::circuit::{Builder, Circuit, Src, WORD_BITS};
use quotient::domain::{evaluate, point};
use quotient::half::{cell_at, padded_sigma};
use quotient::ntt;
use rand::{Rng as _, RngCore as _, SeedableRng as _, rngs::StdRng};

/// The rank over `K` of `columns`, each a vector of `K`-coordinates, by Gaussian elimination.
fn rank(mut columns: Vec<Vec<F64>>) -> usize {
    let rows = columns.first().map_or(0, Vec::len);
    let mut rank = 0;
    for row in 0..rows {
        let Some(pivot) = (rank..columns.len()).find(|&c| !columns[c][row].is_zero()) else {
            continue;
        };
        columns.swap(rank, pivot);
        let inverse = columns[rank][row].inv();
        let pivot_column = columns[rank].clone();
        for (c, column) in columns.iter_mut().enumerate() {
            if c != rank && !column[row].is_zero() {
                let factor = column[row] * inverse;
                for (x, &p) in column.iter_mut().zip(&pivot_column) {
                    *x += factor * p;
                }
            }
        }
        rank += 1;
    }
    rank
}

fn coordinates(xs: &[F192]) -> Vec<F64> {
    xs.iter().flat_map(|x| [F64(x.c0), F64(x.c1), F64(x.c2)]).collect()
}

fn random_e(rng: &mut StdRng) -> F192 {
    F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64())
}

/// `w_0(x) .. w_{count-1}(x)` over `E`: `w_0 = x`, `w_{k+1} = w_k^2 + w_k`.
fn chain_e(x: F192, count: usize) -> Vec<F192> {
    std::iter::successors(Some(x), |&w| Some(w * w + w))
        .take(count)
        .collect()
}

/// `(X, C, S) = (ũ(s), ṽ(s + 1), ũ(s + 1) + ṽ(s))` of the cells.
fn reveal(cells: &[F64], s: F192) -> [F192; 3] {
    let np = cells.len() / 2;
    let m = np.trailing_zeros() as usize;
    let mut u: Vec<F64> = parallel::map_collect(np, |j| cells[cell_at(j, 0)]);
    let mut v: Vec<F64> = parallel::map_collect(np, |j| cells[cell_at(j, 1)]);
    ntt::coefficients(&mut u, F64::ZERO);
    ntt::coefficients(&mut v, F64::ZERO);
    let (d0, d1) = (chain_e(s, m), chain_e(s + F192::ONE, m));
    [
        evaluate(&u, 0, 1, &d0),
        evaluate(&v, 0, 1, &d1),
        evaluate(&u, 0, 1, &d1) + evaluate(&v, 0, 1, &d0),
    ]
}

/// A padding row's word.
#[derive(Clone, Copy, Debug)]
enum Word {
    X(usize),
    C(usize),
    E(usize),
}

/// The cells with `word` moved by `k`, the row's `V` recomputed by the gate.
fn moved(cells: &[F64], word: Word, k: F64) -> Vec<F64> {
    let mut cells = cells.to_vec();
    let r = match word {
        Word::X(r) => {
            cells[4 * r] += k;
            r
        }
        Word::C(r) => {
            cells[4 * r + 2] += k;
            r
        }
        Word::E(r) => {
            cells[4 * r + 1] += k;
            r
        }
    };
    cells[4 * r + 3] = cells[4 * r + 1] + cells[4 * r + 2] + cells[4 * r] * cells[4 * r + 2];
    cells
}

/// The padding rows made random: `X, C, Y` uniform, `V = Y + C + X C`.
fn pad(cells: &mut [F64], used_rows: usize, rng: &mut StdRng) {
    for r in used_rows..cells.len() / 4 {
        let (x, c, e) = (F64(rng.next_u64()), F64(rng.next_u64()), F64(rng.next_u64()));
        cells[4 * r..4 * r + 4].copy_from_slice(&[x, e, c, e + c + x * c]);
    }
}

/// The change of the revealed values when `word` moves by `k`.
fn delta(cells: &[F64], before: &[F192; 3], s: F192, word: Word, k: F64) -> [F192; 3] {
    let after = reveal(&moved(cells, word, k), s);
    std::array::from_fn(|i| after[i] + before[i])
}

/// The checks of the module's documentation on `circuit` with the witnesses `cells_a`, `cells_b` (two secrets).
fn check(circuit: &Circuit, mut cells_a: Vec<F64>, mut cells_b: Vec<F64>, rng: &mut StdRng) {
    let rows = cells_a.len() / 4;
    let used = circuit.used_rows;
    let padding = rows - used;
    assert!(padding >= 16, "{padding} padding rows");
    // The padding rows are fixed points of v5z's wiring.
    let sigma = padded_sigma(circuit);
    assert!((4 * used..4 * rows).all(|c| sigma[c] as usize == c));
    pad(&mut cells_a, used, rng);
    // The second witness keeps the first's padding words, so the maps can be compared.
    cells_b[4 * used..].copy_from_slice(&cells_a[4 * used..]);
    let chosen: Vec<usize> = (0..4)
        .map(|i| used + i)
        .chain((1..=8).map(|i| used + i * padding / 9))
        .chain((0..4).map(|i| rows - 4 + i))
        .collect();
    let s = random_e(rng);
    let m = (2 * rows).trailing_zeros() as usize; // n' = 2^m
    let kappa = chain_e(s, m + 1)[m]; // w_m(s) = Z'(s) / Z'_x, and the derivative of w_m is 1
    let before = reveal(&cells_a, s);
    let d = |w: Word| delta(&cells_a, &before, s, w, F64::ONE);
    let (dx, dc, de): (Vec<_>, Vec<_>, Vec<_>) = (
        chosen.iter().map(|&r| d(Word::X(r))).collect(),
        chosen.iter().map(|&r| d(Word::C(r))).collect(),
        chosen.iter().map(|&r| d(Word::E(r))).collect(),
    );

    // 1. The closed forms.
    for (i, &r) in chosen.iter().enumerate() {
        let t = point(2 * r);
        let x = cells_a[4 * r];
        let (a, b) = (kappa * (s + F192::from(t)).inv(), kappa * (s + F192::from(t + F64::ONE)).inv());
        let g = x + F64::ONE;
        assert_eq!(dc[i], [b.mul_base(g), a, a.mul_base(g) + b], "c-word, row {r}");
        assert_eq!(de[i], [b, b, F192::ZERO], "e-word, row {r}");
        assert_eq!(dx[i][0], a + b.mul_base(cells_a[4 * r + 2]), "x-word on X, row {r}");
    }
    // 2. (X, C, S) over the c-words, the x-words fixed: rank 9, K-linear.
    let c_cols: Vec<Vec<F64>> = dc.iter().map(|v| coordinates(v)).collect();
    assert_eq!(rank(c_cols.clone()), 9, "(X, C, S) over the c-words");
    let (ra, rb) = (chosen[0], chosen[15]);
    let together = {
        let both = moved(&moved(&cells_a, Word::C(ra), F64::ONE), Word::C(rb), F64::ONE);
        let after = reveal(&both, s);
        coordinates(&std::array::from_fn::<_, 3, _>(|i| after[i] + before[i]))
    };
    let sum: Vec<F64> = c_cols[0].iter().zip(&c_cols[15]).map(|(&x, &y)| x + y).collect();
    assert_eq!(together, sum, "the c-map is additive");
    let k = F64(rng.next_u64());
    let scaled = coordinates(&delta(&cells_a, &before, s, Word::C(ra), k));
    assert_eq!(
        scaled,
        c_cols[0].iter().map(|&x| x * k).collect::<Vec<_>>(),
        "the c-map is K-linear"
    );
    // 3. Another witness, the same padding: the same c-map.
    let before_b = reveal(&cells_b, s);
    for (i, &r) in chosen.iter().enumerate() {
        assert_eq!(delta(&cells_b, &before_b, s, Word::C(r), F64::ONE), dc[i], "the c-map depends on the witness");
    }
    println!("{rows} rows ({padding} padding), at a random s: closed forms hold; (X, C, S) over the c-words rank 9");
}

/// A small circuit, as `half`'s tests: XORs, χ's and NOTs of a few inputs.
fn small() -> Circuit {
    let mut b = Builder::new();
    let mut wires: Vec<Src> = (0..24).map(|_| b.input()).collect();
    for i in 0..200 {
        let (x, y, z) = (wires[i], wires[i + 7], wires[i + 13]);
        let w = match i % 3 {
            0 => b.xor(x, y),
            1 => b.chi(x, y, z),
            _ => b.not(x),
        };
        wires.push(w);
    }
    let public = std::array::from_fn(|k| (0..WORD_BITS).map(|j| wires[200 - (k * 3 + j) % 150]).collect());
    b.finish(10, &public)
}

#[test]
fn revealed_values_are_uniform_small() {
    let mut rng = StdRng::seed_from_u64(0x5A1);
    let circuit = small();
    let mut inputs = || -> Vec<bool> { (0..circuit.inputs.len()).map(|_| rng.next_u64() & 1 == 1).collect() };
    let (a, b) = (circuit.cells(&inputs()), circuit.cells(&inputs()));
    assert_ne!(a, b);
    check(&circuit, a, b, &mut StdRng::seed_from_u64(0x5A2));
}

/// The membership circuit (`2^22` rows, 315,689 padding rows): about 100 evaluations of the two columns, 17 s on 32
/// threads of an EPYC 9575F.
#[test]
#[ignore]
fn revealed_values_are_uniform_on_membership() {
    use quotient::circuit::{membership, membership_inputs};
    use quotient::statement::{DEPTH, Secret};
    let mut rng = StdRng::seed_from_u64(0x5A3);
    let circuit = membership();
    assert_eq!((1usize << circuit.log_rows) - circuit.used_rows, 315_689);
    let mut secret = || Secret {
        x: std::array::from_fn(|_| rng.random::<u8>()),
        siblings: std::array::from_fn::<_, DEPTH, _>(|_| std::array::from_fn(|_| rng.random::<u8>())),
        directions: rng.next_u64() as u32,
    };
    let (a, b) = (secret(), secret());
    let cells = |s: &Secret| circuit.cells(&membership_inputs(s));
    check(&circuit, cells(&a), cells(&b), &mut StdRng::seed_from_u64(0x5A4));
}
