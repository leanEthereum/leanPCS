# fscan: the frame of PCS claims found by a scan (no index byte)

**Superseded twice**: reverted the same night (last section), and the frame of PCS claims itself replaced by the
proof-frame model (`eipfaithful.md`, 2026-12-19): no contract reads a frame, carries an index byte or checks a frame's
length any more.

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

## Reverted (night `fixes2`), and why

The scan is removed (`evm_link::frame_scan_code`, `front::Source::frame_scan` / `scan_late`): both contracts again end
their calldata with the index of the frame of PCS claims, and each contract now checks that frame's **length**.

- **One proof a transaction (M2, a functional regression).** The scan reads the transaction's first frame of PCS
  claims, so a second proof in the same transaction (two membership proofs, or a membership proof and π2) can never be
  verified: its claims are in a second frame, which the scan does not reach, and they cannot follow the first proof's
  in one frame (payloads `0 ..` are the ones read). `SPEC-REC.md` (its rejected ideas, "The frame's index byte") had kept the index byte for this reason.
  The 64 gas it saves (one calldata byte at the floor) does not pay for it. With the index byte, each proof names its
  own frame (`v5z::tests::two_proofs_one_transaction`, `pi2_real`'s `frame_and_calldata_attacks`: two frames of PCS
  claims, in either order, the index choosing each).
- **The frame's length was never checked (M1, soundness of the declaration; open since before the scan).**
  `FRAMEDATALOAD` pads with zeros, so a frame cut inside its last `K320` payload was accepted when the payload's
  missing tail bytes were zero (`2^(8k)` tries of a proof for `k` bytes cut; the final review found a cut of 2 bytes
  in about `2^16` tries), and bytes after the payloads were accepted too. Such a frame is not
  `PCS_SCHEME || payload_0 || … || payload_{k-1}`, so what the block proves for it need not be the contract's claims.
  Now `evm_link::pcs_frame_check` requires `FRAMEPARAM(frame, 0x04) == 1 + 40 · payloads` exactly (the EIP draft
  allows no trailing data; fail closed), `payloads` the contract's last payload's index plus one: 3 for membership,
  6 for π2 (π1's three read, π2's three checked). About 17 gas of execution
  (`PUSH1 DUP3 FRAMEPARAM PUSH2 XOR OR`); the totals are floor-bound, so unchanged by it. Tests:
  `v5z::tests::frame_length_is_exact`, `adversarial::only_a_frame_of_pcs_claims_passes` (a fourth claim now rejected),
  `pi2_real`'s raw-frame cuts, zeroed tails and appended bytes.
