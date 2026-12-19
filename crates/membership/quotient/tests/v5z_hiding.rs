// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The rank conditions of `docs/membership/V5Z_HIDING.md`, checked exactly at a random `s`: the values v5z reveals,
//! `X, C, Y, V = ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1)`, computed black-box from the cells (the two columns over `T'`, their
//! novel-basis coefficients by `ntt::coefficients`, evaluated at `s` and `s + 1`), as functions of the padding rows'
//! words. A padding row `r` (from `used_rows` on) holds `X = x_r`, `C = c_r`, `Y = e_r` uniform in `K` and
//! `V = Y + C + X C`; changing a word recomputes its `V`.
//!
//! Checked, on 16 padding rows (the first four, the last four, eight spread between):
//!
//! 1. `(X, C)` over the rows' `x`- and `c`-words: rank 6 (`K`-linear, all of `E^2`);
//! 2. an `e`-word moves `Y` and `V` by the same amount and leaves `X`, `C` alone; over the `e`-words `Y` has rank 3;
//! 3. with the `x`-words fixed, `(X, C, Y + V)` over the `c`-words: rank 9, and the map is `K`-linear;
//! 4. with the `x`-words fixed, `(X, C, Y, V)` over the `c`- and `e`-words: **rank 12**, so `(X, C, Y, V)` is uniform
//!    on `E^4` given the `x`-words, whatever the witness;
//! 5. the closed forms of the note (§2): an `x`-word reaches `X` with `κ/(s + t)`, `κ = w_{m'}(s)`; a `c`-word reaches
//!    `(X, C, Y + V)` with `κ (1/(s + t + 1), 1/(s + t), (1 + x)/(σ + τ))`; an `e`-word reaches `Y` and `V` with
//!    `κ/(σ + τ)` (`σ = S(s)`, `τ = S(t)`, `t` the row's point);
//! 6. the maps do not depend on the witness (another secret: the same columns), and the `e`-map not on the `x`- and
//!    `c`-words (other padding: the same columns).
//!
//! `cargo test --release -p quotient --test v5z_hiding` (a small circuit); the membership circuit at `2^22` rows:
//! `-- --ignored`.

use primitives::field::{F64, F192};
use quotient::circuit::{Builder, Circuit, Src, WORD_BITS};
use quotient::domain::{evaluate, point};
use quotient::half::padded_sigma;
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

/// `(X, C, Y, V) = (ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1))` of the cells (cell `2j` is `ũ` at `point(j)`, cell `2j + 1`
/// is `ṽ` there).
fn reveal(cells: &[F64], s: F192) -> [F192; 4] {
    let np = cells.len() / 2;
    let m = np.trailing_zeros() as usize;
    let mut u: Vec<F64> = parallel::map_collect(np, |j| cells[2 * j]);
    let mut v: Vec<F64> = parallel::map_collect(np, |j| cells[2 * j + 1]);
    ntt::coefficients(&mut u, F64::ZERO);
    ntt::coefficients(&mut v, F64::ZERO);
    let (d0, d1) = (chain_e(s, m), chain_e(s + F192::ONE, m));
    [
        evaluate(&u, 0, 1, &d0),
        evaluate(&u, 0, 1, &d1),
        evaluate(&v, 0, 1, &d0),
        evaluate(&v, 0, 1, &d1),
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
fn delta(cells: &[F64], before: &[F192; 4], s: F192, word: Word, k: F64) -> [F192; 4] {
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
    let sigma_s = s * s + s;
    let before = reveal(&cells_a, s);
    let d = |w: Word| delta(&cells_a, &before, s, w, F64::ONE);
    let (dx, dc, de): (Vec<_>, Vec<_>, Vec<_>) = (
        chosen.iter().map(|&r| d(Word::X(r))).collect(),
        chosen.iter().map(|&r| d(Word::C(r))).collect(),
        chosen.iter().map(|&r| d(Word::E(r))).collect(),
    );
    let pick = |v: &[F192; 4], which: &[usize]| -> Vec<F192> { which.iter().map(|&i| v[i]).collect() };
    let y_plus_v = |v: &[F192; 4]| vec![v[0], v[1], v[2] + v[3]];

    // 5. The closed forms.
    for (i, &r) in chosen.iter().enumerate() {
        let t = point(2 * r);
        let tau = t * t + t;
        let (x, st, st1) = (cells_a[4 * r], s + F192::from(t), s + F192::from(t + F64::ONE));
        assert_eq!(dx[i][0], kappa * st.inv(), "x-word on X, row {r}");
        assert_eq!(dx[i][1], kappa * st1.inv(), "x-word on C, row {r}");
        let ze = kappa * (sigma_s + F192::from(tau)).inv();
        assert_eq!(
            y_plus_v(&dc[i]),
            vec![kappa * st1.inv(), kappa * st.inv(), ze.mul_base(x + F64::ONE)],
            "c-word, row {r}"
        );
        assert_eq!(de[i], [F192::ZERO, F192::ZERO, ze, ze], "e-word, row {r}");
    }

    // 1. (X, C) over the x- and c-words.
    let xc: Vec<Vec<F64>> = dx.iter().chain(&dc).map(|v| coordinates(&pick(v, &[0, 1]))).collect();
    assert_eq!(rank(xc.clone()), 6, "(X, C) over the x- and c-words");
    assert_eq!(
        rank(xc[..3].iter().chain(&xc[16..19]).cloned().collect()),
        6,
        "three rows suffice"
    );
    // 2. The e-words: Y = V moves, rank 3.
    assert_eq!(
        rank(de.iter().map(|v| coordinates(&[v[2]])).collect()),
        3,
        "Y over the e-words"
    );
    // 3. (X, C, Y + V) over the c-words, the x-words fixed.
    let c_cols: Vec<Vec<F64>> = dc.iter().map(|v| coordinates(&y_plus_v(v))).collect();
    assert_eq!(rank(c_cols.clone()), 9, "(X, C, Y + V) over the c-words");
    // 4. (X, C, Y, V) over the c- and e-words.
    let all: Vec<Vec<F64>> = dc.iter().chain(&de).map(|v| coordinates(v)).collect();
    assert_eq!(rank(all), 12, "(X, C, Y, V) over the c- and e-words");
    // K-linear in the c-words: two together, and one scaled.
    let (a, b) = (chosen[0], chosen[15]);
    let together = {
        let both = moved(&moved(&cells_a, Word::C(a), F64::ONE), Word::C(b), F64::ONE);
        let after = reveal(&both, s);
        coordinates(&y_plus_v(&std::array::from_fn(|i| after[i] + before[i])))
    };
    let sum: Vec<F64> = c_cols[0].iter().zip(&c_cols[15]).map(|(&x, &y)| x + y).collect();
    assert_eq!(together, sum, "the c-map is additive");
    let k = F64(rng.next_u64());
    let scaled = coordinates(&y_plus_v(&delta(&cells_a, &before, s, Word::C(a), k)));
    assert_eq!(
        scaled,
        c_cols[0].iter().map(|&x| x * k).collect::<Vec<_>>(),
        "the c-map is K-linear"
    );

    // 6. Another witness, the same padding: the same maps.
    let before_b = reveal(&cells_b, s);
    for (i, &r) in chosen.iter().enumerate() {
        for (w, col) in [(Word::C(r), &dc[i]), (Word::E(r), &de[i])] {
            assert_eq!(
                &delta(&cells_b, &before_b, s, w, F64::ONE),
                col,
                "{w:?} depends on the witness"
            );
        }
    }
    // Other padding words (the x- and c-words changed): the same e-map.
    let mut repadded = cells_a.clone();
    pad(&mut repadded, used, rng);
    let before_p = reveal(&repadded, s);
    for (i, &r) in chosen.iter().enumerate() {
        assert_eq!(
            delta(&repadded, &before_p, s, Word::E(r), F64::ONE),
            de[i],
            "the e-map depends on the padding"
        );
    }
    println!(
        "{} rows ({} padding), at a random s: (X, C) rank 6; Y = V over the e-words, rank 3; (X, C, Y + V) over the \
         c-words rank 9; (X, C, Y, V) over the c- and e-words rank 12; closed forms and independence hold",
        rows, padding
    );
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
