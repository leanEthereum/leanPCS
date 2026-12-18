// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! v5z's wiring of the membership circuit as bytes, for the differential test against its Lean transcription
//! (`formal/Kc5Circuit`, `lake exe kc5-dump-circuit`, which writes the same format): `cargo run --release -p quotient
//! --example dump_v5z_circuit -- OUT`, then compare the two files' SHA-256.
//!
//! The format, little-endian `u32`s: the number of rows, the rows used, the number of cells; the padded wiring
//! (`half::padded_sigma`, every cell's successor); every cell's label index (`half::label_index`). It also prints the
//! peeling's count (`half::peel`, the evaluated (P5z)).

use quotient::circuit::membership;
use quotient::half::{label_index, peel};
use quotient::v5z::circuit::HalfCircuit;

fn main() {
    let path = std::env::args().nth(1).expect("usage: dump_v5z_circuit OUT");
    let circuit = HalfCircuit::of(&membership());
    let (rows, cells) = (1usize << circuit.log_rows, circuit.cells());
    println!("rows {rows} used {} cells {cells}", circuit.used_rows);
    let mut out: Vec<u8> = Vec::with_capacity(4 * (3 + 2 * cells));
    let mut push = |x: u32| out.extend_from_slice(&x.to_le_bytes());
    push(rows as u32);
    push(circuit.used_rows as u32);
    push(cells as u32);
    for &s in &circuit.sigma {
        push(s);
    }
    for c in 0..cells {
        push(label_index(c, cells) as u32);
    }
    std::fs::write(&path, &out).expect("write");
    let p = peel(&circuit.sigma);
    println!(
        "peel: {} terms, {} resolved, {} at double poles, complete {}",
        p.terms,
        p.resolved,
        p.at_double_poles,
        p.complete()
    );
}
