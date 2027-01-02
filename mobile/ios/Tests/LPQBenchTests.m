// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
// The membership prover's benchmark (crates/membership/ios_bench, quotient's v5z_bench), the recursion's pipeline
// (its `recursion`, on the prepared guest bundled as `xmss8.guest`, if any; π2 in S32's rows of 32 or D8t's of 8) and the
// aggregation of the benchmarks' openings (mobile/aggregate, on the statement files bundled as `pcs`, if any) on the
// device: every line they report is logged with NSLog and printed behind the marker `LPQ-RESULT:`.
#import <XCTest/XCTest.h>
#include <stdint.h>
#include <stdio.h>

extern char *lpq_membership_bench(uint32_t repeat, void (*log)(const char *line));
extern char *lpq_recursion_bench(const char *guest, uint32_t rows, uint32_t repeat, void (*log)(const char *line));
extern char *lpq_aggregate_bench(const char *dir, uint32_t repeat, void (*log)(const char *line));
extern void lpq_free_string(char *s);

static void lpq_log(const char *line) {
    NSLog(@"LPQ-RESULT: %s", line);
    printf("LPQ-RESULT: %s\n", line);
    fflush(stdout);
}

@interface LPQBenchTests : XCTestCase
@end

@implementation LPQBenchTests

static void lpq_start(NSString *name) {
    NSProcessInfo *info = [NSProcessInfo processInfo];
    NSString *start = [NSString stringWithFormat:@"start %@: iOS %@, %lu cores (%lu active), %.2f GiB RAM, thermal %ld",
                                                 name, info.operatingSystemVersionString,
                                                 (unsigned long)info.processorCount,
                                                 (unsigned long)info.activeProcessorCount,
                                                 info.physicalMemory / (double)(1ull << 30), (long)info.thermalState];
    lpq_log(start.UTF8String);
}

static NSString *lpq_done(char *summary) {
    NSString *result = [NSString stringWithUTF8String:summary];
    lpq_free_string(summary);
    lpq_log([[NSString stringWithFormat:@"done: %@", result] UTF8String]);
    return result;
}

// First in the run (XCTest's order is by name), so that its peak footprint is its own.
- (void)testAggregation {
    NSString *dir = [[NSBundle bundleForClass:[self class]] pathForResource:@"pcs" ofType:nil];
    if (dir == nil) {
        XCTSkip(@"no statement files bundled (pcs)");
        return;
    }
    lpq_start(@"aggregation, low memory");
    NSString *result = lpq_done(lpq_aggregate_bench(dir.fileSystemRepresentation, 1, lpq_log));
    XCTAssertFalse([result hasPrefix:@"panic"], @"%@", result);
}

- (void)testMembershipProver {
    lpq_start(@"membership");
    NSString *result = lpq_done(lpq_membership_bench(3, lpq_log));
    XCTAssertFalse([result hasPrefix:@"panic"], @"%@", result);
}

- (void)recursionWithRows:(uint32_t)rows {
    NSString *guest = [[NSBundle bundleForClass:[self class]] pathForResource:@"xmss8" ofType:@"guest"];
    if (guest == nil) {
        XCTSkip(@"no guest bundled (guests/xmss8.guest)");
        return;
    }
    lpq_start([NSString stringWithFormat:@"recursion, rows of %u", rows]);
    NSString *result = lpq_done(lpq_recursion_bench(guest.fileSystemRepresentation, rows, 3, lpq_log));
    XCTAssertFalse([result hasPrefix:@"panic"], @"%@", result);
}

// S32's rows of 32; D8t's of 8 (π2 at twice the positions: its big tables in files, `docs/prover.md`).
- (void)testRecursionS32 {
    [self recursionWithRows:32];
}

- (void)testRecursionD8t {
    [self recursionWithRows:8];
}

@end
