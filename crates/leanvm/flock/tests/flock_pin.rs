// New in this repository: pins of the Flock reduction's transcript (zerocheck with a skip, then lincheck) on Keccak-f
// witnesses with many copied blocks, taken at the commit before the zerocheck skipped copied blocks (`83bc9728`), for
// the review of that change (docs/night/pi1speed.md §1). It uses only what that commit has, so that it builds there.
// MIT OR Apache-2.0; see AGENTS.md.
//! `cargo test --release -p flock --test flock_pin -- --nocapture` (`FLOCK_PIN_PRINT=1` prints the digests instead of
//! checking them).

use flock::keccak::{KeccakSetup, LANES, generate_witness_with_ab_packed, generate_witness_z, lincheck_stripe};
use flock::transcript::Transcript;
use flock::zerocheck::skip::EqPoint;
use primitives::field::F192;

/// A transcript that records what is sent; its challenges depend on everything sent before.
struct Rec {
    s: [u64; 4],
    digest: u64,
    sent: usize,
}

impl Rec {
    fn new() -> Self {
        Self {
            s: [0x243F_6A88_85A3_08D3, 0x1319_8A2E_0370_7344, 0xA409_3822_299F_31D0, 0x082E_FA98_EC4E_6C89],
            digest: 0,
            sent: 0,
        }
    }

    /// xoshiro256**'s step.
    fn next(&mut self) -> u64 {
        let s = &mut self.s;
        let out = s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = s[3].rotate_left(45);
        out
    }
}

impl Transcript for Rec {
    fn add_scalar(&mut self, x: F192) {
        self.sent += 1;
        for (i, limb) in [x.c0, x.c1, x.c2].into_iter().enumerate() {
            self.digest = (self.digest ^ limb).wrapping_mul(0x0000_0100_0000_01B3).rotate_left(29);
            self.s[i] ^= limb.wrapping_mul(0x9E37_79B9_7F4A_7C15);
            self.s[3] = self.s[3].wrapping_add(limb.rotate_left(17) ^ 0xD1B5_4A32_D192_ED03);
            self.next();
        }
    }

    fn sample(&mut self) -> F192 {
        F192::new(self.next(), self.next(), self.next())
    }
}

fn input(seed: u64) -> [u64; LANES] {
    let mut s = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1234_5678;
    std::array::from_fn(|_| {
        s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        (s ^ s >> 29).wrapping_mul(0xBF58_476D_1CE4_E5B9) ^ s >> 32
    })
}

/// The witnesses: (name, inputs, `n_blocks_log`).
fn cases() -> Vec<(&'static str, Vec<[u64; LANES]>, usize)> {
    let zero = [0u64; LANES];
    let mut near = vec![zero; 64];
    for (i, lane, bit) in [(0usize, 0usize, 0u32), (31, 24, 63), (32, 12, 31), (63, 16, 7)] {
        near[i][lane] = 1 << bit;
    }
    // π1's shape in small: active rows, then padding rows of one input (not the generator's), some in between.
    let mut placed: Vec<[u64; LANES]> = (0..512).map(|i| if i % 3 == 0 && i < 300 { input(i as u64) } else { input(7777) }).collect();
    placed[511] = input(1);
    vec![
        ("18 of 64, 8 repeated", (0..8).chain(0..8).chain([8, 9]).map(input).collect(), 6),
        ("all padding", Vec::new(), 6),
        ("none equal", (0..64).map(input).collect(), 6),
        ("interleaved", (0..64).map(|i| if i % 2 == 0 { zero } else { input(i) }).collect(), 6),
        ("near-copies", near, 6),
        ("one block", vec![input(3)], 0),
        ("placed, 512", placed, 9),
    ]
}

/// The digests at `83bc9728` (the same on its AVX-512 and AVX2 + GFNI builds), in `cases` × skips × eq points order.
const PINS: &[u64] = &[
    0x0e13e94d68b21a1d, // 18 of 64, 8 repeated, skip 3, Sampled, 136 scalars
    0x4aa64a8b442147b6, // 18 of 64, 8 repeated, skip 3, Squares, 136 scalars
    0x82ad5cf662474f9b, // 18 of 64, 8 repeated, skip 4, Sampled, 142 scalars
    0x5751b89242e71e8e, // 18 of 64, 8 repeated, skip 4, Squares, 142 scalars
    0x2aedf4af640bf5fd, // 18 of 64, 8 repeated, skip 5, Sampled, 156 scalars
    0x0c88c43596cdda36, // 18 of 64, 8 repeated, skip 5, Squares, 156 scalars
    0x84f2dbf955b13571, // 18 of 64, 8 repeated, skip 6, Sampled, 186 scalars
    0x04b512499f553cea, // 18 of 64, 8 repeated, skip 6, Squares, 186 scalars
    0x5403fbbbf4562428, // all padding, skip 3, Sampled, 136 scalars
    0x7adb3f4e53537bd6, // all padding, skip 3, Squares, 136 scalars
    0x6438e670babea9a0, // all padding, skip 4, Sampled, 142 scalars
    0x55ae6ce88d1879e9, // all padding, skip 4, Squares, 142 scalars
    0x886840499d3ec6b9, // all padding, skip 5, Sampled, 156 scalars
    0x6718e6afd9aeeafd, // all padding, skip 5, Squares, 156 scalars
    0xe558c671e81d0aba, // all padding, skip 6, Sampled, 186 scalars
    0x75f8b7313a78498e, // all padding, skip 6, Squares, 186 scalars
    0x1cb6c615fbae58ca, // none equal, skip 3, Sampled, 136 scalars
    0x18a24bd1646cbfd9, // none equal, skip 3, Squares, 136 scalars
    0x852e5c2e0b12368a, // none equal, skip 4, Sampled, 142 scalars
    0xacf089e9d9f43770, // none equal, skip 4, Squares, 142 scalars
    0x0dc132b793088361, // none equal, skip 5, Sampled, 156 scalars
    0xa18299a0b22f68b1, // none equal, skip 5, Squares, 156 scalars
    0xca4590652151c84f, // none equal, skip 6, Sampled, 186 scalars
    0x9a7e596a3c2d4766, // none equal, skip 6, Squares, 186 scalars
    0xeef868db3c2c08c3, // interleaved, skip 3, Sampled, 136 scalars
    0xeb6bb7473c52330a, // interleaved, skip 3, Squares, 136 scalars
    0x6f2a2a04485b5766, // interleaved, skip 4, Sampled, 142 scalars
    0x3dd0839311a35a5d, // interleaved, skip 4, Squares, 142 scalars
    0xd57063609e9acce4, // interleaved, skip 5, Sampled, 156 scalars
    0xf49ed082317cbe39, // interleaved, skip 5, Squares, 156 scalars
    0x525955427efd7055, // interleaved, skip 6, Sampled, 186 scalars
    0x37179be1a23ec0db, // interleaved, skip 6, Squares, 186 scalars
    0x56943f6a03d2890f, // near-copies, skip 3, Sampled, 136 scalars
    0xb5e7adaba7506948, // near-copies, skip 3, Squares, 136 scalars
    0x5a949bda135a31f3, // near-copies, skip 4, Sampled, 142 scalars
    0xdb883fcd4ae304de, // near-copies, skip 4, Squares, 142 scalars
    0x17d48ca765828862, // near-copies, skip 5, Sampled, 156 scalars
    0x42791190007bf021, // near-copies, skip 5, Squares, 156 scalars
    0xddd22b467f22ea54, // near-copies, skip 6, Sampled, 186 scalars
    0x38baf1b451b47270, // near-copies, skip 6, Squares, 186 scalars
    0xb3b9dabfa4004e21, // one block, skip 3, Sampled, 124 scalars
    0x3c71cdaafe1c1ff7, // one block, skip 3, Squares, 124 scalars
    0xbaeaf96356196dd6, // one block, skip 4, Sampled, 130 scalars
    0x730c024c83ce49da, // one block, skip 4, Squares, 130 scalars
    0xd8556e384abfe23c, // one block, skip 5, Sampled, 144 scalars
    0xba6cf922f9869afc, // one block, skip 5, Squares, 144 scalars
    0x9a8e3a6e466b451e, // one block, skip 6, Sampled, 174 scalars
    0x834c67d38d452a43, // one block, skip 6, Squares, 174 scalars
    0x7a1c4d7b9412abbf, // placed, 512, skip 3, Sampled, 142 scalars
    0xb2bf97fe35657e9c, // placed, 512, skip 3, Squares, 142 scalars
];

#[test]
fn the_reduction_is_the_parent_commits() {
    let print = std::env::var_os("FLOCK_PIN_PRINT").is_some();
    let mut got = Vec::new();
    for (name, inputs, n_blocks_log) in cases() {
        let z = generate_witness_z(&inputs, n_blocks_log);
        let (z2, a, b) = generate_witness_with_ab_packed(&inputs, n_blocks_log);
        assert_eq!(z, z2);
        let stripe = lincheck_stripe(&z, n_blocks_log);
        let setup = KeccakSetup::new(1 << n_blocks_log);
        let skips: &[usize] = if n_blocks_log == 9 { &[3] } else { &[3, 4, 5, 6] };
        for &k in skips {
            for eq in [EqPoint::Sampled, EqPoint::Squares] {
                let mut derived = Rec::new();
                let claim = setup.prove_reduction_skip(k, eq, &z, &[], &[], &stripe, &mut derived);
                let mut stored = Rec::new();
                let claim2 = setup.prove_reduction_skip(k, eq, &z, &a, &b, &stripe, &mut stored);
                assert_eq!((claim.suffix_point, claim.s_hat_v), (claim2.suffix_point, claim2.s_hat_v));
                assert_eq!((derived.digest, derived.sent), (stored.digest, stored.sent), "{name}, skip {k}, {eq:?}");
                if print {
                    println!("PIN {:#018x}, // {name}, skip {k}, {eq:?}, {} scalars", derived.digest, derived.sent);
                }
                got.push(derived.digest);
            }
        }
    }
    if !print {
        assert_eq!(got, PINS, "the Flock reduction's transcripts are not the parent commit's");
    }
}
