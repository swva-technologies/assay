/*
 * Assay - machine-checked cryptographic reference specifications
 * Copyright (C) 2026  Adam Hall
 *
 * A line driver for the harness self-test (scripts/KatSelfTest.lean): for i < COUNT, the line
 * "i x y" with x = draw(SEED, 7, i) mod 1000003 and y = x * x mod 1000003, or "i -" when x is
 * even (a rejected input). Built with -DEXAMPLE_FAULT=1 it prints a wrong y on line 3; with
 * -DEXAMPLE_FAULT=2 it reads past an array after its lines, which AddressSanitizer reports.
 *
 * Usage: lines_example COUNT SEED
 */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#include "stream.h"

#ifndef EXAMPLE_FAULT
#define EXAMPLE_FAULT 0
#endif

int main(int argc, char** argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: lines_example COUNT SEED\n");
        return 2;
    }
    const uint64_t count = strtoull(argv[1], NULL, 10);
    const uint64_t seed = strtoull(argv[2], NULL, 10);
    const uint64_t p = 1000003;
    for (uint64_t i = 0; i < count; ++i) {
        const uint64_t x = assay_draw(seed, 7, i) % p;
        uint64_t y = x * x % p;
        if (EXAMPLE_FAULT == 1 && i == 3)
            y = (y + 1) % p;
        if (x % 2 == 0)
            printf("%" PRIu64 " -\n", i);
        else
            printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n", i, x, y);
    }
    fflush(stdout);
    if (EXAMPLE_FAULT == 2) {
        volatile uint64_t* a = malloc(4 * sizeof(uint64_t));
        a[0] = count;
        printf("%" PRIu64 "\n", a[4]);
        free((void*)a);
    }
    return 0;
}
