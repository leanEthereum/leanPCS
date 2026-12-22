<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# prover_alloc

The provers' global allocator: leanVM's jemalloc, and on Linux and Android one first-fit arena for the big buffers (at
least `DEFAULT_ARENA_MIB` = 2 MiB, `set_arena` to change it, `0` for none), so that a proof reuses the pages of the last
one instead of faulting fresh ones; `release` returns the free pages to the system. Used by the recursion's pipeline and
the membership bench. On iOS the system allocator, each buffer of 8 MiB or more a mapping of its own
(`mobile/ios`); `footprint` reads the physical footprint on Apple targets. Design:
[`docs/night/mmem2.md`](../../docs/night/mmem2.md).

```sh
cargo test --release -p prover_alloc
```
