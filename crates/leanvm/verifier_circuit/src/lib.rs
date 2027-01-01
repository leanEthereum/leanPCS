// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The fixed circuit verifies a stock execution proof. [`build`] records arithmetic on [`builder::Val`], takes proof
//! words as free cells and represents verifier checks as constraints. The program and [`Range`] fix the circuit. Its
//! public ports carry the big-endian input words and the bytecode evaluation point and value. π1 checks
//! the evaluation against its fixed table.

#![forbid(unsafe_code)]

pub mod builder;
pub mod bus;
pub mod class;
pub mod keccak;
pub mod merkle;
pub mod multilinear;
pub mod ring_switch;
pub mod transcript;
pub mod whir;
use crate::builder::{Val, Word, bits, booleans, pack, record, record_cells, replay};
use crate::bus::{ColumnClaim, table_sumcheck, verify_bus_balance};
use crate::class::{Counts, OneHot, assert_eq_if};
use crate::keccak::verify_keccak;
use crate::multilinear::{Placements, dot, eq_eval, powers};
use crate::ring_switch::ring_switch;
use crate::transcript::{Digest, Transcript};
use crate::whir::Ladder;
use leanvm_rec_1::circuit::{Cell, Circuit, StockSource};
use leanvm_verifier::keccak::{INPUT_WORDS, OUTPUT_WORDS};
use leanvm_verifier::layout::{
    GLOBAL_COLUMN_BASES, KECCAK_INW, KECCAK_OUT, Layout, MAX_TABLE_LOG, MIN_LOG_MEMORY, N_TABLES, OP_KECCAK, QKECCAK,
    TABLE_LOG_FLOORS, build_layout, table_log_heights,
};
use leanvm_verifier::{
    Bytecode, E, MAX_LOG_INV_RATE, MAX_LOG_MEMORY, MAX_STACKED_CLAIMS, MAX_STACKED_LOG, MIN_LOG_INV_RATE,
    MIN_STACKED_LOG, N_BUS_TREES, Summary, VerifierError, derive_config, require,
};
use std::array::from_fn;

/// The memory's log size, each table's log height and the inverse rate define a class. The circuit checks the
/// announced row counts against the class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shape {
    pub log_memory: u64,
    pub table_log_heights: Vec<usize>,
    pub log_inv_rate: u64,
}

impl Shape {
    pub fn of(summary: &Summary) -> Self {
        Self {
            log_memory: summary.log_memory as u64,
            table_log_heights: table_log_heights(&summary.table_rows),
            log_inv_rate: summary.log_inv_rate as u64,
        }
    }

    /// Encodes the memory log size, the table log heights and the log inverse rate in order as four-byte big-endian
    /// integers.
    pub fn bytes(&self) -> Vec<u8> {
        let heights = self.table_log_heights.iter().map(|&h| h as u64);
        [self.log_memory]
            .into_iter()
            .chain(heights)
            .chain([self.log_inv_rate])
            .flat_map(|x| (x as u32).to_be_bytes())
            .collect()
    }

    /// The layout of the class, with each check of the announced sizes that the verifier makes. Each row count of the
    /// class gives this layout, except the counts of its bus blocks, which the circuit does not read.
    pub fn layout<'a>(&self, bytecode: &'a Bytecode) -> Result<Layout<'a>, VerifierError> {
        require(
            (MIN_LOG_INV_RATE as u64..=MAX_LOG_INV_RATE as u64).contains(&self.log_inv_rate),
            VerifierError::PcsInverseRate,
        )?;
        let full: Vec<u64> = self.table_log_heights.iter().map(|&height| 1 << height).collect();
        let layout = build_layout(bytecode, self.log_memory, &full)?;
        require(
            layout.table_log_heights == self.table_log_heights,
            VerifierError::AnnouncedTableSizes,
        )?;
        require(
            (MIN_STACKED_LOG..=MAX_STACKED_LOG).contains(&layout.stack_log),
            VerifierError::CommittedSize,
        )?;
        derive_config(layout.stack_log, self.log_inv_rate as usize)?;
        Ok(layout)
    }
}

/// The classes between two bounds whose stack log is at most a capacity: the memory log, each table log height and the
/// inverse rate of a class lie between those of `low` and `high`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Range {
    pub low: Shape,
    pub high: Shape,
    pub capacity: usize,
}

impl Range {
    /// The classes that the stock verifier admits with a stack log at most `capacity`. Each size lies between its
    /// floor and the largest value whose stack, with the other sizes at their floors, fits the capacity, at each rate.
    pub fn capacity(bytecode: &Bytecode, capacity: usize) -> Result<Self, VerifierError> {
        require(
            (MIN_STACKED_LOG..=MAX_STACKED_LOG).contains(&capacity),
            VerifierError::CommittedSize,
        )?;
        let low = Shape {
            log_memory: MIN_LOG_MEMORY as u64,
            table_log_heights: TABLE_LOG_FLOORS.to_vec(),
            log_inv_rate: MIN_LOG_INV_RATE as u64,
        };
        let fits = |class: &Shape| class.layout(bytecode).is_ok_and(|layout| layout.stack_log <= capacity);
        let largest = |from: usize, to: usize, class: &dyn Fn(usize) -> Shape| {
            (from..=to).take_while(|&value| fits(&class(value))).last()
        };
        let log_memory = largest(MIN_LOG_MEMORY, MAX_LOG_MEMORY, &|log_memory| Shape {
            log_memory: log_memory as u64,
            ..low.clone()
        });
        let heights: Option<Vec<usize>> = (0..N_TABLES)
            .map(|table| {
                largest(TABLE_LOG_FLOORS[table], MAX_TABLE_LOG, &|height| {
                    let mut class = low.clone();
                    class.table_log_heights[table] = height;
                    class
                })
            })
            .collect();
        let (Some(log_memory), Some(table_log_heights)) = (log_memory, heights) else {
            return Err(VerifierError::CommittedSize);
        };
        let high = Shape {
            log_memory: log_memory as u64,
            table_log_heights,
            log_inv_rate: MAX_LOG_INV_RATE as u64,
        };
        Ok(Self { low, high, capacity })
    }

    /// The layout of `high`, the structure of the circuit, with the largest stack log of the range, when `low` is an
    /// admitted class below `high` within the capacity.
    pub fn layout<'a>(&self, bytecode: &'a Bytecode) -> Result<Layout<'a>, VerifierError> {
        require(self.has(&self.low), VerifierError::AnnouncedTableSizes)?;
        require(
            self.low.layout(bytecode)?.stack_log <= self.capacity && self.capacity <= MAX_STACKED_LOG,
            VerifierError::CommittedSize,
        )?;
        require(
            self.high.log_inv_rate <= MAX_LOG_INV_RATE as u64,
            VerifierError::PcsInverseRate,
        )?;
        let full: Vec<u64> = self.high.table_log_heights.iter().map(|&height| 1 << height).collect();
        let layout = build_layout(bytecode, self.high.log_memory, &full)?;
        Ok(Layout {
            stack_log: layout.stack_log.min(self.capacity),
            ..layout
        })
    }

    /// The bytes of `low`, then those of `high`, then the capacity as a four-byte big-endian integer.
    pub fn bytes(&self) -> Vec<u8> {
        [
            self.low.bytes(),
            self.high.bytes(),
            (self.capacity as u32).to_be_bytes().to_vec(),
        ]
        .concat()
    }

    /// Whether `class` lies between the bounds.
    pub fn has(&self, class: &Shape) -> bool {
        let between = |low: usize, value: usize, high: usize| (low..=high).contains(&value);
        between(
            self.low.log_inv_rate as usize,
            class.log_inv_rate as usize,
            self.high.log_inv_rate as usize,
        ) && between(
            self.low.log_memory as usize,
            class.log_memory as usize,
            self.high.log_memory as usize,
        ) && (self.low.table_log_heights.iter().zip(&class.table_log_heights))
            .zip(&self.high.table_log_heights)
            .all(|((&low, &height), &high)| between(low, height, high))
    }

    /// The class that the announced memory log, row counts and inverse rate give, if the stock verifier admits it and it
    /// lies in the range.
    fn find(&self, announced: &[Val], bytecode: &Bytecode) -> Option<Shape> {
        let words: Option<Vec<u64>> = (announced.iter().map(|value| value.value()))
            .map(|value| (value.c1 == 0 && value.c2 == 0).then_some(value.c0))
            .collect();
        let words = words?;
        let rows = &words[1..1 + N_TABLES];
        if !rows.iter().all(|&rows| rows <= 1 << MAX_TABLE_LOG) {
            return None;
        }
        let class = Shape {
            log_memory: words[0],
            table_log_heights: table_log_heights(rows),
            log_inv_rate: words[1 + N_TABLES],
        };
        let admitted = class
            .layout(bytecode)
            .is_ok_and(|layout| layout.stack_log <= self.capacity);
        (self.has(&class) && admitted).then_some(class)
    }
}

/// The walk supplies the root, the WHIR ladder of the class, the batched target and the weight function for the
/// stacked opening.
pub struct Opening {
    pub root: Digest,
    pub ladder: Ladder,
    pub target: Val,
    pub basis: Weight,
}

/// The circuit of `range`, and its witness from `proof` of an execution of `bytecode` on `public_input`. An error is a
/// range the verifier rejects, a proof of a class outside the range, or a proof of another length than the circuit
/// reads.
pub fn build(
    bytecode: &Bytecode,
    range: &Range,
    public_input: &[u8; 32],
    proof: &[u8],
) -> Result<(Circuit, Vec<u64>), VerifierError> {
    let layout = range.layout(bytecode)?;
    let (read, mut circuit, witness) = record(|| run(&layout, range, public_input, proof));
    circuit.source = Some(StockSource::new(bytecode, range.bytes()));
    read.map(|()| (circuit, witness))
}

/// The circuit of `range` alone, and the recorded cell of each witness word for [`witness`]. The recording takes the
/// hints of `low`.
pub fn circuit(bytecode: &Bytecode, range: &Range) -> Result<(Circuit, Vec<Cell>), VerifierError> {
    let layout = range.layout(bytecode)?;
    let (_, mut circuit, cells) = record_cells(|| run(&layout, range, &[0; 32], &[]));
    circuit.source = Some(StockSource::new(bytecode, range.bytes()));
    Ok((circuit, cells))
}

/// The witness of [`build`] from the `cells` of [`circuit`], with no circuit made.
pub fn witness(
    bytecode: &Bytecode,
    range: &Range,
    public_input: &[u8; 32],
    proof: &[u8],
    cells: &[Cell],
) -> Result<Vec<u64>, VerifierError> {
    let layout = range.layout(bytecode)?;
    let (read, witness) = replay(cells, || run(&layout, range, public_input, proof));
    read.map(|()| witness)
}

fn run(layout: &Layout, range: &Range, public_input: &[u8; 32], proof: &[u8]) -> Result<(), VerifierError> {
    let input = public_words(public_input);
    let mut transcript = Transcript::new(proof, layout.bytecode.fiat_shamir_iv(), input);
    let opening = walk(&mut transcript, layout, range, input);
    whir::verify_whir(&mut transcript, &opening);
    transcript.finish()
}

/// The public input's four little-endian words, which the transcript and the public memory read. The public values
/// are its four big-endian words `P_k`, and each little-endian word is the byte reversal of the 64 bits of `P_k`.
pub fn public_words(bytes: &[u8; 32]) -> Digest {
    let (chunks, _) = bytes.as_chunks::<8>();
    from_fn(|k| {
        let word = Word::free(u64::from_be_bytes(chunks[k]));
        word.public();
        let bits = bits(word, 0);
        let reversed: Vec<Val> = (0..64).map(|j| bits[8 * (7 - j / 8) + j % 8]).collect();
        pack(&reversed, 0).limbs()[0]
    })
}

/// Constrains the row count to have the height of the one-hot `height` and returns its bits up to the largest height
/// `h`, `h + 1` of them. The count is at most `2^height` and exceeds `2^(height - 1)` when the height exceeds the
/// floor.
pub fn row_count(count: Val, height: &OneHot, floor: usize) -> Vec<Val> {
    let top_height = height.high();
    let bits = booleans(
        &(0..=top_height)
            .map(|k| count.value().c0 >> k & 1 == 1)
            .collect::<Vec<_>>(),
    );
    // The bits above the height are zero.
    for (&bit, &below) in bits[1..].iter().zip(&height.mask()) {
        assert_eq_if(Val::ONE + below, bit, Val::ZERO);
    }
    let heights = height.low..=top_height;
    let each = |value: &dyn Fn(usize) -> Val| height.select(&heights.clone().map(value).collect::<Vec<_>>());
    let x = |power: usize| Val::from(E::new(1 << power, 0, 0));
    let at = |power: usize, condition: bool| if condition { x(power) } else { Val::ZERO };
    let top = each(&|h| bits[h]);
    let low = pack(&bits[..top_height], 0) + top * each(&|h| at(h, h < top_height));
    count.assert_eq(low + top * each(&x));
    (top * low).assert_eq(Val::ZERO);
    let above = each(&|h| Val::from(E::new(u64::from(h > floor), 0, 0)));
    if above != Val::ZERO {
        let next = each(&|h| if h > floor { bits[h - 1] } else { Val::ZERO });
        let below = pack(&bits[..top_height - 1], 0)
            + top * each(&|h| at(h, h > floor && h + 2 <= top_height))
            + next * each(&|h| at(h.saturating_sub(1), h > floor && h < top_height));
        assert_eq_if(above, top + next, Val::ONE);
        assert_eq_if(above, below * Val::free(below.value().inv()), next);
    }
    bits
}

/// A weight on the stack, a function of a point.
pub type Weight = Box<dyn Fn(&[Val]) -> Val>;

/// The weight a claim puts on the stack, and the value it claims for it.
pub type StackClaim = (Weight, Val);

/// The OOD sample after the root contains a point `z` and the committed multilinear's value there. The samples past
/// the stack log are switched off and zero.
fn read_ood(transcript: &mut Transcript, stack: &OneHot) -> StackClaim {
    let z: Vec<Val> = (stack.mask().into_iter())
        .map(|sel| transcript.switched(sel, Val::ZERO, |t| t.sample()))
        .collect();
    let value = transcript.next_scalar();
    (Box::new(move |x| eq_eval(&z, x)), value)
}

/// The powers of one challenge batch the output words, then the input words, separately.
fn keccak_claims(transcript: &mut Transcript, out: &[Val], input: &[Val]) -> [(Vec<Val>, Val); 2] {
    let weights = powers(transcript.sample(), OUTPUT_WORDS + INPUT_WORDS);
    let (w_out, w_in) = weights.split_at(OUTPUT_WORDS);
    [
        (keccak::output_weights(w_out), dot(w_out, out)),
        (w_in.to_vec(), dot(w_in, input)),
    ]
}

/// The announced sizes must give a class of the range that the stock verifier admits. Their one-hots and the row counts'
/// bits. Another class is rejected, and the hints are those of `low`.
fn read_announced(transcript: &mut Transcript, layout: &Layout, range: &Range) -> (Counts, Vec<Vec<Val>>) {
    let announced = transcript.next_scalars(2 + N_TABLES);
    let class = range.find(&announced, layout.bytecode).unwrap_or_else(|| {
        transcript.reject(VerifierError::AnnouncedTableSizes);
        range.low.clone()
    });
    let (low, high) = (&range.low, &range.high);
    // The memory log and the inverse rate are their one-hots' values.
    let size = |low: u64, high: u64, value: u64, announced: Val| {
        let one_hot = OneHot::new(low as usize, high as usize, value as usize);
        let words: Vec<Val> = (low..=high).map(|word| Val::from(E::new(word, 0, 0))).collect();
        announced.assert_eq(one_hot.select(&words));
        one_hot
    };
    let memory = size(low.log_memory, high.log_memory, class.log_memory, announced[0]);
    let rate = size(
        low.log_inv_rate,
        high.log_inv_rate,
        class.log_inv_rate,
        announced[1 + N_TABLES],
    );
    let heights: Vec<OneHot> = (0..N_TABLES)
        .map(|t| {
            OneHot::new(
                low.table_log_heights[t],
                high.table_log_heights[t],
                class.table_log_heights[t],
            )
        })
        .collect();
    let rows = (announced[1..1 + N_TABLES].iter())
        .zip(&heights)
        .zip(TABLE_LOG_FLOORS)
        .map(|((&count, height), floor)| row_count(count, height, floor))
        .collect();
    (Counts::new(memory, heights, rate, layout), rows)
}

/// Records the checks of `verify_execution` through the stacked claim for a class of `range`. `layout` is the layout
/// of its largest class. The point and value of the bytecode claim become public ports.
pub fn walk(transcript: &mut Transcript, layout: &Layout, range: &Range, public_input: Digest) -> Opening {
    let (counts, rows) = read_announced(transcript, layout, range);
    let placements = Placements::new(&counts, layout);

    let root = transcript.next_digest();
    let ood = read_ood(transcript, &counts.stacking.stack);

    let bus = verify_bus_balance(layout, &counts, &placements, &rows, public_input, transcript);

    // The table sumcheck starts at the bus point.
    let xi = transcript.sample();
    let form_powers = powers(xi, N_BUS_TREES);
    let target = dot(&form_powers, &bus.totals);
    let evaluations = table_sumcheck(
        &layout.tables,
        &counts,
        &bus.forms,
        &form_powers,
        &bus.point,
        target,
        transcript,
    );
    let mut claims = bus.claims;
    for (base, (point, values)) in GLOBAL_COLUMN_BASES.into_iter().zip(&evaluations) {
        claims.extend(values.iter().enumerate().map(|(local, &value)| ColumnClaim {
            column: base + local,
            point: point.clone(),
            value,
        }));
    }

    // The Keccak reduction checks the table's input and output words.
    let (point, values) = &evaluations[OP_KECCAK];
    let [output, inputs] = keccak_claims(
        transcript,
        &values[KECCAK_OUT..KECCAK_OUT + OUTPUT_WORDS],
        &values[KECCAK_INW..KECCAK_INW + INPUT_WORDS],
    );
    let (opening, slices) = verify_keccak(
        transcript,
        &counts.heights[OP_KECCAK],
        layout.keccak,
        point,
        (&output.0, output.1),
        (&inputs.0, inputs.1),
    );

    // Ring switching places the slice claim first in the batch, on the q_keccak region of the stack. The claims on
    // committed columns and the OOD claim follow.
    let (target, weight) = ring_switch(opening, &slices, transcript, &counts.heights[OP_KECCAK]);
    claims.retain(|claim| placements.commits(claim.column));
    let (ood, ood_value) = ood;
    let values: Vec<Val> = [target]
        .into_iter()
        .chain(claims.iter().map(|claim| claim.value))
        .chain([ood_value])
        .collect();

    // π1 reads the bytecode claim through public ports.
    for value in bus.bytecode_point.iter().chain([&bus.bytecode_value]) {
        value.limbs().iter().for_each(|word| word.public());
    }

    // Powers of one challenge batch the values and weights for the stacked opening.
    assert!(values.len() <= MAX_STACKED_CLAIMS);
    let scales = powers(transcript.sample(), values.len());
    let target = dot(&scales, &values);
    let basis = move |x: &[Val]| {
        let at = placements.at_stack(x);
        let first = placements.above(QKECCAK, &at) * weight(x);
        let weights = [vec![first], placements.on_stack(&claims, &at), vec![ood(x)]].concat();
        dot(&scales, &weights)
    };
    Opening {
        root,
        ladder: counts.ladder,
        target,
        basis: Box::new(basis),
    }
}

#[cfg(test)]
#[path = "../tests/support/program.rs"]
mod guest;

#[cfg(test)]
mod tests {
    use leanvm_verifier::layout::{MAX_TABLE_LOG, N_TABLES, OP_KECCAK, TABLE_LOG_FLOORS, table_log_heights};
    use leanvm_verifier::{E, MIN_STACKED_LOG, VerifierError};

    use crate::builder::{Val, Word, record};
    use crate::class::OneHot;
    use crate::transcript::Transcript;
    use crate::{Range, build, circuit, guest, read_announced, row_count, witness};

    /// The announced memory log, row counts and inverse rate as proof bytes.
    fn announcement(log_memory: u64, rows: impl IntoIterator<Item = u64>, log_inv_rate: u64) -> Vec<u8> {
        (([log_memory].into_iter()).chain(rows).chain([log_inv_rate]))
            .flat_map(|word| [word, 0, 0])
            .flat_map(u64::to_le_bytes)
            .collect()
    }

    /// The announced sizes of a class pass the front exactly when the stock verifier admits the class with a stack log
    /// within the capacity: at the floors (stack log 16), with one table at its largest height (the capacity), and with
    /// two tables at their largest heights (the capacity plus one).
    #[test]
    fn announced_sizes_fit_the_capacity() {
        let bytecode = guest::program().bytecode();
        let capacity = 18;
        let range = Range::capacity(bytecode, capacity).unwrap();
        let layout = range.layout(bytecode).unwrap();
        let mut one = range.low.clone();
        one.table_log_heights[0] = range.high.table_log_heights[0];
        let mut two = one.clone();
        two.table_log_heights[1] = range.high.table_log_heights[1];
        for (class, stack_log) in [
            (range.low.clone(), MIN_STACKED_LOG),
            (one, capacity),
            (two, capacity + 1),
        ] {
            assert!(range.has(&class));
            assert_eq!(class.layout(bytecode).unwrap().stack_log, stack_log);
            let rows = class.table_log_heights.iter().map(|&height| 1 << height);
            let bytes = announcement(class.log_memory, rows, class.log_inv_rate);
            let ((), circuit, witness) = record(|| {
                let mut transcript = Transcript::new(&bytes, [0; 32], [Word::constant(0); 4]);
                read_announced(&mut transcript, &layout, &range);
            });
            assert_eq!(circuit.check(&witness, &[]).is_ok(), stack_log <= capacity, "{class:?}");
        }
    }

    /// The largest row count of a range passes, and each count above it, up to `u64::MAX`, is an error of `build` and
    /// `witness`.
    #[test]
    fn row_counts_above_the_range_are_errors() {
        let bytecode = guest::program().bytecode();
        let range = Range::capacity(bytecode, 18).unwrap();
        let layout = range.layout(bytecode).unwrap();
        let (_, cells) = circuit(bytecode, &range).unwrap();
        let largest = 1 << range.high.table_log_heights[0];
        for count in [
            largest,
            largest + 1,
            (1 << MAX_TABLE_LOG) + 1,
            1 << 63,
            (1 << 63) + 1,
            u64::MAX,
        ] {
            let mut rows: Vec<u64> = range.low.table_log_heights.iter().map(|&height| 1 << height).collect();
            rows[0] = count;
            let bytes = announcement(range.low.log_memory, rows, range.low.log_inv_rate);
            let (read, recorded, values) = record(|| {
                let mut transcript = Transcript::new(&bytes, [0; 32], [Word::constant(0); 4]);
                read_announced(&mut transcript, &layout, &range);
                transcript.finish()
            });
            let passes = read.is_ok() && recorded.check(&values, &[]).is_ok();
            assert_eq!(passes, count == largest, "{count}");
            if count > largest {
                let error = Some(VerifierError::AnnouncedTableSizes);
                assert_eq!(build(bytecode, &range, &[0; 32], &bytes).err(), error, "{count}");
                assert_eq!(
                    witness(bytecode, &range, &[0; 32], &bytes, &cells).err(),
                    error,
                    "{count}"
                );
            }
        }
    }

    /// A count passes the check of a height of a range of heights exactly when upstream's `table_log_heights` gives
    /// that height and its high limbs are zero, at the floor of zero and at the KECCAK floor.
    #[test]
    fn row_counts_check_as_upstream() {
        for table in [0, OP_KECCAK] {
            let floor = TABLE_LOG_FLOORS[table];
            for (low, high) in [
                (floor, floor),
                (floor + 1, floor + 1),
                (floor + 2, floor + 2),
                (floor, floor + 2),
            ] {
                for height in low..=high {
                    for count in 0..=(2 << high) + 1 {
                        let mut rows = [1; N_TABLES];
                        rows[table] = count;
                        let admitted = table_log_heights(&rows)[table] == height;
                        for limb in [0, 1] {
                            let ((), circuit, witness) = record(|| {
                                let value = Val::free(E::new(count, 0, limb));
                                value.limbs().iter().for_each(|word| word.public());
                                row_count(value, &OneHot::new(low, high, height), floor);
                            });
                            let check = circuit.check(&witness, &[count, 0, limb]);
                            assert_eq!(check.is_ok(), admitted && limb == 0, "{count} at {height}: {check:?}");
                        }
                    }
                }
            }
        }
    }
}
