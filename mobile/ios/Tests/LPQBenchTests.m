// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
// The membership prover's benchmark (crates/membership/ios_bench, quotient's v5z_bench) and the recursion's pipeline
// (its `recursion`, on the trace bundled as `xmss8`, if any) on the device: every line they report is logged with NSLog
// and printed behind the marker `LPQ-RESULT:`.
#import <XCTest/XCTest.h>
#include <stdint.h>
#include <stdio.h>

extern char *lpq_membership_bench(uint32_t repeat, void (*log)(const char *line));
extern char *lpq_recursion_bench(const char *trace, uint32_t repeat, void (*log)(const char *line));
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

- (void)testMembershipProver {
    lpq_start(@"membership");
    NSString *result = lpq_done(lpq_membership_bench(3, lpq_log));
    XCTAssertFalse([result hasPrefix:@"panic"], @"%@", result);
}

- (void)testRecursionProver {
    NSString *trace = [[NSBundle bundleForClass:[self class]] pathForResource:@"xmss8" ofType:nil];
    if (trace == nil) {
        XCTSkip(@"no trace bundled (traces/xmss8)");
        return;
    }
    lpq_start(@"recursion");
    NSString *result = lpq_done(lpq_recursion_bench(trace.fileSystemRepresentation, 3, lpq_log));
    XCTAssertFalse([result hasPrefix:@"panic"], @"%@", result);
}

@end
