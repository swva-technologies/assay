/*
 * Assay - machine-checked cryptographic reference specifications
 * Copyright (C) 2026  Adam Hall
 *
 * The counter stream of Assay's line-by-line differential tests (Assay/Kat/Lines.lean), for C
 * and C++ drivers: word idx of stream tag under seed is splitmix64's finalizer of
 * seed * 0x9e3779b97f4a7c15 + tag * 0xd1b54a32d192ed03 + idx (arithmetic modulo 2^64), equal to
 * Assay.Kat.Lines.draw. A driver draws its inputs from it, runs the reference's operations and
 * prints one line per output; the model draws the same inputs and renders the lines it expects.
 * The harness self-test checks a driver built on this header against the Lean stream.
 */
#ifndef ASSAY_DIFFERENTIAL_STREAM_H
#define ASSAY_DIFFERENTIAL_STREAM_H

#include <stdint.h>

/* splitmix64's finalizer */
static inline uint64_t assay_mix(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

/* word idx of stream tag under seed */
static inline uint64_t assay_draw(uint64_t seed, uint64_t tag, uint64_t idx) {
    return assay_mix(seed * 0x9e3779b97f4a7c15ULL + tag * 0xd1b54a32d192ed03ULL + idx);
}

#endif
