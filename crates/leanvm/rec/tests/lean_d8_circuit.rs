// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! D8t's Keccak-256 sponge (`circuit::keccak8`, rows of 8) as a vector of `formal/RecCircuit`'s differential runner
//! (`RecCircuitTest/D8Run.lean`, `dump`): the sponge of `n` message bits (every third a fresh constant, then a one and a
//! zero, as the runner builds them), `lanes` lanes read, finished, in the runner's circuit format. The Lean's transcription
//! of `D8::permute` and the sponge (`RecCircuit/D8Build.lean`) must print the same circuit, `σ`'s hash included.
//!
//! `LEAN_CIRCUIT_OUT=dir cargo test --release -p leanvm_rec --test lean_d8_circuit -- --ignored --nocapture`

use std::fmt::Write;

use leanvm_rec::circuit::keccak::{Bit, Sponge};
use leanvm_rec::circuit::layout::Builder;
use leanvm_rec::circuit::spec::{CallWord, Circuit, Formula, Source};
use leanvm_statement::field::K;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn word_hex(bytes: &[u8; 32]) -> String {
    let h = hex(bytes);
    let t = h.trim_start_matches('0');
    if t.is_empty() { "0".into() } else { t.into() }
}

fn formula_text(f: &Formula) -> String {
    match f {
        Formula::Forward => "F".into(),
        Formula::Expr(p) => {
            let mut s = format!("E {}", p.linear.len());
            for &(c, k) in &p.linear {
                write!(s, " {c}:{:x}", k.0).unwrap();
            }
            write!(s, " {}", p.quadratic.len()).unwrap();
            for &(a, b, k) in &p.quadratic {
                write!(s, " {a}:{b}:{:x}", k.0).unwrap();
            }
            if p.constant.0 != 0 {
                write!(s, " C{:x}", p.constant.0).unwrap();
            }
            s
        }
        Formula::Port(limbs) => {
            format!("P {}{}", limbs.len(), limbs.iter().map(|l| format!(" {l}")).collect::<String>())
        }
    }
}

fn source_text(s: Source) -> String {
    match s {
        Source::Statement => "S".into(),
        Source::Root(i) => format!("R {i}"),
        Source::Element(i) => format!("E {i}"),
        Source::Zero => "Z".into(),
        Source::Pad => "P".into(),
        Source::ClaimHash(i) => format!("H {i}"),
    }
}

/// The circuit's summary, as the Lean runner prints its own.
fn circuit_text(c: &Circuit) -> String {
    let mut out = String::new();
    let o = &mut out;
    writeln!(o, "circuit").unwrap();
    writeln!(o, "log_n {} log_width {}", c.log_n, c.log_width).unwrap();
    writeln!(o, "regions {}", c.regions.len()).unwrap();
    for r in &c.regions {
        writeln!(o, "region {}", r.name).unwrap();
        for f in &r.roles {
            writeln!(o, " {}", formula_text(f)).unwrap();
        }
    }
    writeln!(o, "blocks {}", c.blocks.len()).unwrap();
    for b in &c.blocks {
        writeln!(o, "block {} {} {}", b.row, b.log_rows, b.region).unwrap();
    }
    writeln!(o, "ports {}", c.ports.len()).unwrap();
    for p in &c.ports {
        writeln!(o, "port {} {}", p.position, source_text(p.source)).unwrap();
    }
    writeln!(o, "calls {}", c.calls.len()).unwrap();
    for call in &c.calls {
        let words: String = call
            .iter()
            .map(|w| match *w {
                CallWord::Const(bytes) => format!(" C{}", word_hex(&bytes)),
                CallWord::Root(i) => format!(" R{i}"),
                CallWord::RootTail(i) => format!(" T{i}"),
                CallWord::Element(i) => format!(" E{i}"),
                CallWord::Pair { element, coordinate } => format!(" Q{element}:{coordinate}"),
            })
            .collect();
        writeln!(o, "call {}{words}", call.len()).unwrap();
    }
    let list = |l: &[u32]| l.iter().map(|i| format!(" {i}")).collect::<String>();
    writeln!(o, "hashed {}{}", c.hashed.len(), list(&c.hashed)).unwrap();
    writeln!(o, "narrow {}{}", c.narrow.len(), list(&c.narrow)).unwrap();
    writeln!(o, "kappa {}", c.kappa.len()).unwrap();
    for &(i, k) in &c.kappa {
        writeln!(o, "k {i} {:x}", k.0).unwrap();
    }
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &s in &c.sigma {
        h = (h ^ s as u64).wrapping_mul(0x0000_0100_0000_01b3);
    }
    writeln!(o, "sigma {} {h:x}", c.sigma.len()).unwrap();
    writeln!(o, "end").unwrap();
    out
}


fn sponge_circuit(n: usize, lanes: usize) -> Circuit {
    let mut b = Builder::new(3);
    let mut sponge = Sponge::new(&mut b);
    let mut msg = Vec::new();
    for i in 0..n {
        msg.push(match i % 3 {
            0 => Bit::V(sponge.constants.fresh(&mut b, K(if i % 2 == 0 { 1 } else { 0 }))),
            1 => Bit::One,
            _ => Bit::Zero,
        });
    }
    let _ = sponge.keccak256_lanes(&mut b, &msg, lanes);
    sponge.close_fused(&mut b);
    b.finish().circuit
}

#[test]
#[ignore]
fn d8_sponge_circuits() {
    let dir = std::env::var("LEAN_CIRCUIT_OUT").ok();
    for &(n, lanes) in &[(256usize, 4usize), (1096, 4), (2304, 17)] {
        let text = circuit_text(&sponge_circuit(n, lanes));
        println!("sponge {n} bits, {lanes} lanes: {} bytes of circuit text", text.len());
        if let Some(dir) = &dir {
            std::fs::create_dir_all(dir).unwrap();
            std::fs::write(format!("{dir}/d8_sponge_{n}_{lanes}.circuit"), text).unwrap();
        }
    }
}
