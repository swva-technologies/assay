/*
 * Assay - machine-checked cryptographic reference specifications
 * Copyright (C) 2026  Adam Hall
 * This program comes with ABSOLUTELY NO WARRANTY.
 * This is free software, and you are welcome to redistribute it
 * under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
 *
 * A driver that serves a reference implementation's NIST signature API
 * (`crypto_sign_keypair`, `crypto_sign`, `crypto_sign_open` from its `api.h`)
 * to `Assay.Kat.Differential`, one request per line on standard input and one
 * answer per line on standard output, bytes in upper-case hexadecimal and the
 * empty string as `-`:
 *
 *   S <seed> <msg>  seed randombytes with <seed>, then crypto_sign_keypair and
 *                   crypto_sign on <msg>, as PQCgenKAT_sign does;
 *                   answers `OK <pk> <sk> <sm>`, or `FAIL keypair` / `FAIL sign`
 *   V <pk> <sm>     crypto_sign_open; answers `ACCEPT <m>` or `REJECT`
 *   Q               exit
 *
 * A malformed request ends the driver with status 2. Compile it with the
 * reference's sources and the include path of its `api.h`. The reference's
 * randombytes is seeded with `randombytes_init(seed, NULL, 256)`, the NIST
 * generator's; a reference with another generator defines
 * ASSAY_SEED_RANDOMBYTES(seed), and ASSAY_RNG_HEADER for its declaration, e.g.
 *
 *   -DASSAY_RNG_HEADER='"rng.h"' -D'ASSAY_SEED_RANDOMBYTES(s)=init_randombytes(s, 48)'
 */

#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "api.h"

#ifdef ASSAY_RNG_HEADER
#include ASSAY_RNG_HEADER
#endif

#ifndef ASSAY_SEED_RANDOMBYTES
void randombytes_init(unsigned char *entropy_input, unsigned char *personalization_string,
                      int security_strength);
#define ASSAY_SEED_RANDOMBYTES(seed) randombytes_init((seed), NULL, 256)
#endif

static void die(const char *what) {
  fprintf(stderr, "nist_sign_driver: %s\n", what);
  exit(2);
}

static int nibble(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

/* A zeroed buffer of exactly `len` bytes, so that AddressSanitizer reports an access one
   byte past it; `malloc(0)` for the empty one, whose every access is reported. */
static unsigned char *exact(size_t len) {
  unsigned char *out = len == 0 ? malloc(0) : calloc(len, 1);
  if (out == NULL && len != 0) die("out of memory");
  return out;
}

/* Decode the hexadecimal token `tok` into a fresh buffer of exactly `*len` bytes. */
static unsigned char *decode(const char *tok, size_t *len) {
  if (tok == NULL) die("missing field");
  if (strcmp(tok, "-") == 0) {
    *len = 0;
  } else {
    size_t n = strlen(tok);
    if (n % 2 != 0) die("odd-length hexadecimal");
    *len = n / 2;
  }
  unsigned char *out = exact(*len);
  for (size_t i = 0; i < *len; i++) {
    int hi = nibble(tok[2 * i]), lo = nibble(tok[2 * i + 1]);
    if (hi < 0 || lo < 0) die("not hexadecimal");
    out[i] = (unsigned char)(hi << 4 | lo);
  }
  return out;
}

static void emit(const unsigned char *b, size_t len) {
  putchar(' ');
  if (len == 0) putchar('-');
  for (size_t i = 0; i < len; i++) printf("%02X", b[i]);
}

static void sign_request(char *rest) {
  char *save = NULL;
  size_t seedlen, mlen;
  unsigned char *seed = decode(strtok_r(rest, " ", &save), &seedlen);
  unsigned char *m = decode(strtok_r(NULL, " ", &save), &mlen);
  if (seedlen != 48) die("the seed must be 48 bytes");
  unsigned char *pk = exact(CRYPTO_PUBLICKEYBYTES);
  unsigned char *sk = exact(CRYPTO_SECRETKEYBYTES);
  unsigned char *sm = exact(mlen + CRYPTO_BYTES);
  unsigned long long smlen = 0;
  ASSAY_SEED_RANDOMBYTES(seed);
  if (crypto_sign_keypair(pk, sk) != 0) {
    printf("FAIL keypair");
  } else if (crypto_sign(sm, &smlen, m, mlen, sk) != 0) {
    printf("FAIL sign");
  } else {
    printf("OK");
    emit(pk, CRYPTO_PUBLICKEYBYTES);
    emit(sk, CRYPTO_SECRETKEYBYTES);
    emit(sm, (size_t)smlen);
  }
  free(seed); free(m); free(pk); free(sk); free(sm);
}

static void open_request(char *rest) {
  char *save = NULL;
  size_t pklen, smlen;
  unsigned char *pk = decode(strtok_r(rest, " ", &save), &pklen);
  unsigned char *sm = decode(strtok_r(NULL, " ", &save), &smlen);
  /* The public key buffer has the declared size, whatever was sent. */
  if (pklen != CRYPTO_PUBLICKEYBYTES) die("the public key has the wrong size");
  /* crypto_sign_open writes at most smlen bytes of message. */
  unsigned char *m = exact(smlen);
  unsigned long long mlen = 0;
  if (crypto_sign_open(m, &mlen, sm, smlen, pk) == 0) {
    if (mlen > smlen) die("crypto_sign_open accepted with a message longer than its input");
    printf("ACCEPT");
    emit(m, (size_t)mlen);
  } else {
    printf("REJECT");
  }
  free(pk); free(sm); free(m);
}

int main(void) {
  char *line = NULL;
  size_t cap = 0;
  ssize_t n;
  while ((n = getline(&line, &cap, stdin)) > 0) {
    if (line[n - 1] == '\n') line[--n] = '\0';
    if (strcmp(line, "Q") == 0) break;
    if (n >= 2 && line[0] == 'S' && line[1] == ' ') sign_request(line + 2);
    else if (n >= 2 && line[0] == 'V' && line[1] == ' ') open_request(line + 2);
    else die("unknown request");
    putchar('\n');
    fflush(stdout);
  }
  free(line);
  return 0;
}
