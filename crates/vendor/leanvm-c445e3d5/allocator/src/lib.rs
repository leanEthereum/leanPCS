// Vendored from leanVM (https://github.com/leanEthereum/leanVM), commit c445e3d51a5a85031df47240595698f3b24897bf, file crates/bench/src/allocator.rs.
// Changed here: jemalloc also backs its extents with transparent huge pages (`thp:always`). A crate of its own
// (package `allocator`, as leanVM `acec1409`'s), the rest of the vendored `bench` replaced by that commit's
// `bench_harness`: `acec1409`'s `allocator` also puts jemalloc's metadata on huge pages (`metadata_thp:auto`), which
// raised the pipeline's peak memory by about 0.02 GB (15.79 GB against 15.77, 2026-12-18), so this one is kept.
// MIT OR Apache-2.0 (see LICENSE-MIT, LICENSE-APACHE and AGENTS.md at the repository root).
//! The global allocator of the CLI and the proving benchmarks.
//!
//! A proof allocates gigabytes of short-lived buffers and frees them before it returns.
//!
//! An allocator that returns freed pages to the kernel makes the next proof fault each page in again.
//!
//! With dirty pages that never decay, jemalloc keeps them instead:
//!
//! ```text
//!     proof 1: pages faulted in, then freed  ->  kept mapped in jemalloc's cache
//!     proof 2: pages served from the cache   ->  no fault
//! ```
//!
//! The cost is resident memory: the process holds its peak until it exits.
//!
//! The first proof still faults its pages in: with `thp:always` jemalloc asks for transparent huge pages
//! (`MADV_HUGEPAGE`, which hosts with THP in `madvise` mode need), so a fault maps 2 MiB instead of 4 KiB. On a 64-thread
//! host the first π2 proof faulted 3.05M pages (contending on the page-table locks) and took 0.95 s; with huge
//! pages, 72K faults and 0.45 s.

pub use tikv_jemallocator::Jemalloc;

/// jemalloc's configuration, which it reads before its first allocation.
///
/// - Dirty pages never decay, so freed memory never returns to the kernel.
/// - jemalloc reads a C string pointer here.
/// - A reference to a byte array is that pointer, with no length beside it.
#[unsafe(export_name = "_rjem_malloc_conf")]
static MALLOC_CONF: &[u8; 29] = b"dirty_decay_ms:-1,thp:always\0";
