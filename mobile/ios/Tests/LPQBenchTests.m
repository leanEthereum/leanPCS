// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
// The membership prover's benchmark (crates/membership/ios_bench, quotient's v5z_bench), the recursion's pipeline
// (its `recursion`, on the trace bundled as `xmss8`, if any; π2 in S32's rows of 32 or D8t's of 8; end to end with
// the aggregation, S32's two folds) and the
// aggregation of the benchmarks' openings (mobile/aggregate, on the statement files bundled as `pcs`, if any) on the
// device: every line they report is logged with NSLog and printed behind the marker `LPQ-RESULT:`.
#import <XCTest/XCTest.h>
#include <stdint.h>
#include <stdio.h>

extern char *lpq_membership_bench(uint32_t repeat, void (*log)(const char *line));
extern char *lpq_recursion_bench(const char *trace, uint32_t rows, uint32_t repeat, void (*log)(const char *line));
extern char *lpq_recursion_fold_bench(const char *trace, uint32_t rows, uint32_t sumcheck, uint32_t repeat,
                                      void (*log)(const char *line));
extern char *lpq_aggregate_bench(const char *dir, uint32_t repeat, void (*log)(const char *line));
extern char *lpq_aggregate_file_bench(const char *file, uint32_t repeat, void (*log)(const char *line));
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
    NSString *trace = [[NSBundle bundleForClass:[self class]] pathForResource:@"xmss8" ofType:nil];
    if (trace == nil) {
        XCTSkip(@"no trace bundled (traces/xmss8)");
        return;
    }
    lpq_start([NSString stringWithFormat:@"recursion, rows of %u", rows]);
    NSString *result = lpq_done(lpq_recursion_bench(trace.fileSystemRepresentation, rows, 3, lpq_log));
    XCTAssertFalse([result hasPrefix:@"panic"], @"%@", result);
}

// S32's rows of 32; D8t's of 8 (π2 at twice the positions: its big tables in files, `docs/night/mem2a.md`).
- (void)testRecursionS32 {
    [self recursionWithRows:32];
}

- (void)testRecursionD8t {
    [self recursionWithRows:8];
}

// End to end, S32 (2.b) and S32 with the sumcheck fold (docs/night/s32diet.md) alternated: each round, for each, the
// recursion's pipeline (one cold proof, one warm) then the aggregation of its openings (`pcs/b.pcs`, `pcs/sc.pcs`,
// low memory, one cold proof, one warm), then a 30 s rest.
- (void)testEndToEnd {
    NSBundle *bundle = [NSBundle bundleForClass:[self class]];
    NSString *trace = [bundle pathForResource:@"xmss8" ofType:nil];
    NSString *pcs = [bundle pathForResource:@"pcs" ofType:nil];
    if (trace == nil || pcs == nil) {
        XCTSkip(@"no trace (traces/xmss8) or statement files (pcs) bundled");
        return;
    }
    for (int round = 1; round <= 3; round++) {
        for (uint32_t sumcheck = 0; sumcheck <= 1; sumcheck++) {
            NSString *file = [pcs stringByAppendingPathComponent:sumcheck ? @"sc.pcs" : @"b.pcs"];
            if (![[NSFileManager defaultManager] fileExistsAtPath:file]) {
                continue;
            }
            lpq_start([NSString stringWithFormat:@"end to end, round %d, %@", round,
                                                 sumcheck ? @"S32 with the sumcheck fold" : @"S32"]);
            NSString *result = lpq_done(lpq_recursion_fold_bench(trace.fileSystemRepresentation, 32, sumcheck, 1, lpq_log));
            XCTAssertFalse([result hasPrefix:@"panic"], @"%@", result);
            result = lpq_done(lpq_aggregate_file_bench(file.fileSystemRepresentation, 1, lpq_log));
            XCTAssertFalse([result hasPrefix:@"panic"], @"%@", result);
            [NSThread sleepForTimeInterval:30];
        }
    }
}

@end
