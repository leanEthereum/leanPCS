# fscan: the frame of PCS claims found by a scan (no index byte)

Calldata of the membership contract (v5c) and of π2v5 (and π1's main-line contract) no longer ends with the index of
the transaction's frame of PCS claims. The contract scans frames from 0 (`evm_link::frame_scan_code`): the first
dependency verification frame whose `data` starts with `PCS_SCHEME`; a transaction without one halts (`FRAMEPARAM` on a
missing frame). The index is kept in a memory word past the scratch; frame reads and claim checks load it.
Membership scans just before its claims (`front::Source::scan_late`: its other entry, `setIndexCommitment`, runs in a
transaction with no frame); π2 scans in its entry.

Sound with several frames of PCS claims: the block proves every such frame's claims; the contract checks its own
declared in the first one found. Frames of other kinds before it are skipped; another frame of PCS claims first is the
one read (rejected unless it declares the same claims).

| | before | after |
|---|---:|---:|
| membership calldata | 313 B | 312 B |
| membership gas (floor) | 35,776 | 35,712 (standard 31,142) |
| π2, 128 signatures | 593 B, 67,936 | 592 B, 67,872 (standard 60,170) |
| π2, 400 signatures | 68,481 | 68,358 (the standard rate binds) |

Pins re-taken: pi2_real (bytecode hash, gas), v5z bytecode hashes; proofs unchanged.
