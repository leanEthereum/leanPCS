// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
// The membership prover's benchmark (crates/membership/ios_bench, quotient's v5z_bench) on the device: every line it
// reports is logged with NSLog and printed behind the marker `LPQ-RESULT:`.
#import <XCTest/XCTest.h>
#include <stdint.h>
#include <stdio.h>

extern char *lpq_membership_bench(uint32_t repeat, void (*log)(const char *line));
extern void lpq_free_string(char *s);

static void lpq_log(const char *line) {
    NSLog(@"LPQ-RESULT: %s", line);
    printf("LPQ-RESULT: %s\n", line);
    fflush(stdout);
}

@interface LPQBenchTests : XCTestCase
@end

@implementation LPQBenchTests

- (void)testMembershipProver {
    NSProcessInfo *info = [NSProcessInfo processInfo];
    NSString *start = [NSString stringWithFormat:@"start: %@, iOS %@, %lu cores (%lu active), %.2f GiB RAM, thermal %ld",
                                                 info.hostName, info.operatingSystemVersionString,
                                                 (unsigned long)info.processorCount,
                                                 (unsigned long)info.activeProcessorCount,
                                                 info.physicalMemory / (double)(1ull << 30), (long)info.thermalState];
    lpq_log(start.UTF8String);
    char *summary = lpq_membership_bench(3, lpq_log);
    NSString *result = [NSString stringWithUTF8String:summary];
    lpq_free_string(summary);
    lpq_log([[NSString stringWithFormat:@"done: %@", result] UTF8String]);
    XCTAssertFalse([result hasPrefix:@"panic"], @"%@", result);
}

@end
