// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! A prepared guest file contains the height class, compiled program, witness streams and public input. The
//! preparation writes it (`mobile/e2e/stock-guest`, which includes this file, or `examples/zkdsl_guest.rs` for a
//! zkDSL program), the pipeline reads it and proves U.
//!
//! The text is the instructions, one per line, then the hints and the streams as `isa::CompiledProgram::export_hints`
//! writes them. The debug prints, the function ranges and the source lines are left out.

use isa::{BitsDest, CompiledProgram, DerefMode, KeccakFlags, Op, Program, RHint};
use lean_vm_core::cpu::{execute, from_scalar};
use leanvm_verifier::{E, K};
use std::fmt::Write;

/// The witness streams by name, each entry its words.
pub type Witness = Vec<(String, Vec<Vec<E>>)>;

/// The stock prover's rate (its log inverse), then the memory log and the six table row counts from the stock executor.
pub type Class = (u64, u64, [u64; leanvm_verifier::layout::N_TABLES]);

/// The class of the execution of `program` on `witness` and `input` at the stock rate 2^-`log_inv_rate`.
pub fn class(log_inv_rate: u64, program: &Program, witness: &Witness, input: [E; 2]) -> Result<Class, String> {
    let streams: Vec<_> = witness
        .iter()
        .map(|(name, entries)| {
            let entries = entries
                .iter()
                .map(|entry| entry.iter().copied().map(from_scalar).collect())
                .collect();
            (name.clone(), entries)
        })
        .collect();
    let run = execute(program, &streams, input.map(from_scalar)).map_err(|e| format!("the execution: {e:?}"))?;
    if !run.unconstrained_reads.is_empty() {
        return Err("unconstrained reads in the guest".into());
    }
    Ok((log_inv_rate, run.mem.len().ilog2().into(), run.rows().map(|n| n as u64)))
}

pub fn write(program: &CompiledProgram, witness: &Witness, input: [E; 2], class: Class) -> String {
    let (log_inv_rate, memory, rows) = class;
    let mut out = format!("leanvm-guest 1\nclass {log_inv_rate} {memory}");
    for n in rows {
        write!(out, " {n}").unwrap();
    }
    out.push_str("\ninput");
    for word in input {
        write!(out, " {:x} {:x} {:x}", word.c0, word.c1, word.c2).unwrap();
    }
    writeln!(out, "\nops {}", program.prog.len()).unwrap();
    for op in &program.prog {
        let line = match *op {
            Op::Xor { a, b, c } => format!("x {a} {b} {c}"),
            Op::Mul { a, b, c } => format!("m {a} {b} {c}"),
            Op::Set { o, k } => format!("s {o} {:x} {:x} {:x}", k.c0, k.c1, k.c2),
            Op::Deref { o1, o2, o3, mode } => {
                let mode = match mode {
                    DerefMode::Cell => "c",
                    DerefMode::Pc => "p",
                    DerefMode::Fp => "f",
                };
                format!("d {o1} {o2} {o3} {mode}")
            }
            Op::Jump { oc, od, of } => format!("j {oc} {od} {of}"),
            Op::Keccak {
                m: [m0, m1, m2, m3],
                tail,
                b8,
                cap,
                out,
                x: [x0, x1],
                flags,
            } => {
                let KeccakFlags {
                    in_odd,
                    out_odd,
                    val,
                    state,
                    two,
                    place,
                } = flags;
                let bits = [in_odd, out_odd, val, state, two]
                    .map(|bit| u8::from(bit).to_string())
                    .join(" ");
                let place = place.map_or("-".to_string(), |o| o.to_string());
                format!("k {m0} {m1} {m2} {m3} {tail} {b8} {cap} {out} {x0} {x1} {bits} {place}")
            }
        };
        writeln!(out, "{line}").unwrap();
    }
    out + &program.export_hints(witness)
}

/// The program, the witness, the public input and the class of a text that [`write`] wrote, or why another text is
/// not one.
pub fn read(text: &str) -> Result<(CompiledProgram, Witness, [E; 2], Class), String> {
    let mut t = Tokens(text.split_ascii_whitespace());
    t.expect("leanvm-guest")?;
    if t.next()? != "1" {
        return Err("a guest file of another version: run the guest preparer to update it".into());
    }
    t.expect("class")?;
    let (log_inv_rate, memory) = (t.int()?.into(), t.int()?.into());
    let mut rows = [0; leanvm_verifier::layout::N_TABLES];
    for row in &mut rows {
        *row = t.int()?.into();
    }
    let class = (log_inv_rate, memory, rows);
    t.expect("input")?;
    let input = [t.word()?, t.word()?];
    t.expect("ops")?;
    let prog = (0..t.int()?).map(|_| t.op()).collect::<Result<_, _>>()?;
    t.expect("leanvm-advice")?;
    t.expect("1")?;
    t.expect("main_frame")?;
    let main_frame = t.int()?;
    t.expect("hints")?;
    let hints = (0..t.int()?)
        .map(|_| {
            let pc = t.int()?;
            Ok((pc, (0..t.int()?).map(|_| t.hint()).collect::<Result<_, _>>()?))
        })
        .collect::<Result<_, String>>()?;
    t.expect("streams")?;
    let witness = (0..t.int()?)
        .map(|_| {
            let name = t.next()?.to_string();
            let entries = (0..t.int()?)
                .map(|_| (0..t.int()?).map(|_| t.word()).collect())
                .collect::<Result<_, String>>()?;
            Ok((name, entries))
        })
        .collect::<Result<_, String>>()?;
    if t.0.next().is_some() {
        return Err("the guest's text goes on past its streams".into());
    }
    let program = CompiledProgram {
        prog,
        hints,
        main_frame,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
    };
    Ok((program, witness, input, class))
}

struct Tokens<'a>(std::str::SplitAsciiWhitespace<'a>);

impl<'a> Tokens<'a> {
    fn next(&mut self) -> Result<&'a str, String> {
        self.0.next().ok_or_else(|| "the guest's text ends early".into())
    }

    fn expect(&mut self, token: &str) -> Result<(), String> {
        match self.next()? {
            next if next == token => Ok(()),
            other => Err(format!("{token} in the guest's text, not {other}")),
        }
    }

    fn int(&mut self) -> Result<u32, String> {
        let token = self.next()?;
        token.parse().map_err(|_| format!("a number, not {token}"))
    }

    fn hex(&mut self) -> Result<u64, String> {
        let token = self.next()?;
        u64::from_str_radix(token, 16).map_err(|_| format!("a hex number, not {token}"))
    }

    fn word(&mut self) -> Result<E, String> {
        Ok(E::new(self.hex()?, self.hex()?, self.hex()?))
    }

    fn dest(&mut self) -> Result<BitsDest, String> {
        Ok(match self.next()? {
            "s" => BitsDest::Stack(self.int()?),
            "h" => BitsDest::Heap(self.int()?),
            other => return Err(format!("a destination, not {other}")),
        })
    }

    fn op(&mut self) -> Result<Op, String> {
        Ok(match self.next()? {
            "x" => Op::Xor {
                a: self.int()?,
                b: self.int()?,
                c: self.int()?,
            },
            "m" => Op::Mul {
                a: self.int()?,
                b: self.int()?,
                c: self.int()?,
            },
            "s" => Op::Set {
                o: self.int()?,
                k: self.word()?,
            },
            "d" => Op::Deref {
                o1: self.int()?,
                o2: self.int()?,
                o3: self.int()?,
                mode: match self.next()? {
                    "c" => DerefMode::Cell,
                    "p" => DerefMode::Pc,
                    "f" => DerefMode::Fp,
                    other => return Err(format!("a mode, not {other}")),
                },
            },
            "j" => Op::Jump {
                oc: self.int()?,
                od: self.int()?,
                of: self.int()?,
            },
            "k" => Op::Keccak {
                m: [self.int()?, self.int()?, self.int()?, self.int()?],
                tail: self.int()?,
                b8: self.int()?,
                cap: self.int()?,
                out: self.int()?,
                x: [self.int()?, self.int()?],
                flags: KeccakFlags {
                    in_odd: self.int()? == 1,
                    out_odd: self.int()? == 1,
                    val: self.int()? == 1,
                    state: self.int()? == 1,
                    two: self.int()? == 1,
                    place: match self.next()? {
                        "-" => None,
                        o => Some(o.parse().map_err(|_| format!("a place, not {o}"))?),
                    },
                },
            },
            other => return Err(format!("an instruction, not {other}")),
        })
    }

    fn hint(&mut self) -> Result<RHint, String> {
        Ok(match self.next()? {
            "fa" => RHint::FrameAddress { offset: self.int()? },
            "af" => RHint::AllocFrames {
                ptr: self.int()?,
                size: self.int()?,
                end: self.int()?,
                start_inverse: K(self.hex()?),
                tail: self.int()?,
            },
            "al" => RHint::Alloc {
                ptr: self.int()?,
                size: self.int()?,
            },
            "ad" => RHint::AllocDyn {
                ptr: self.int()?,
                size: self.int()?,
            },
            "aa" => RHint::AllocArm {
                ptr: self.int()?,
                sel: self.int()?,
                sizes: (0..self.int()?).map(|_| self.int()).collect::<Result<_, _>>()?,
            },
            "ca" => RHint::CellAddress {
                ptr: self.int()?,
                cell: self.int()?,
            },
            "ws" => RHint::WitnessStack {
                name: self.next()?.to_string(),
                base: self.int()?,
                len: self.int()?,
            },
            "wh" => RHint::WitnessHeap {
                name: self.next()?.to_string(),
                ptr: self.int()?,
                lo: self.int()?,
                len: self.int()?,
            },
            "lc" => RHint::Log2Ceil {
                bits: self.dest()?,
                dst: self.int()?,
                nbits: self.int()?,
                floor: self.int()?,
            },
            "bd" => RHint::BitDecompose {
                value: self.int()?,
                bits: self.dest()?,
                nbits: self.int()?,
            },
            "be" => RHint::BitDecomposeExp {
                value: self.int()?,
                bits: self.dest()?,
                nbits: self.int()?,
            },
            "dd" => RHint::DigitDecomposeExp {
                value: self.int()?,
                dst: self.dest()?,
                nbits: self.int()?,
                ndigits: self.int()?,
                digit_bits: self.int()?,
                start: self.int()?,
                start_cell: match self.next()? {
                    "-" => None,
                    c => Some(c.parse().map_err(|_| format!("a cell, not {c}"))?),
                },
            },
            "we" => RHint::WindowsExp {
                value: self.int()?,
                dest: self.dest()?,
                at: self.int()?,
                start: self.int()?,
                width: self.int()?,
                count: self.int()?,
            },
            "fl" => RHint::FieldLimbs {
                value: self.int()?,
                base: self.int()?,
                len: self.int()?,
            },
            "iv" => RHint::Inverse {
                value: self.int()?,
                dst: self.int()?,
            },
            other => return Err(format!("a hint, not {other}")),
        })
    }
}
