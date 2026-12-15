/*
 * Assay - machine-checked cryptographic reference specifications
 * Copyright (C) 2026  Adam Hall
 * This program comes with ABSOLUTELY NO WARRANTY.
 * This is free software, and you are welcome to redistribute it
 * under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
 *
 * The self-test's toy scheme in C, the reference that `KatSelfTest` checks its Lean
 * model against through the driver: an 8-byte secret key drawn from randombytes, its
 * byte reversal as public key, and as signature an 8-byte nonce r drawn after it followed
 * by r_j xor sk_j xor digest(m), where digest(m) is the byte sum of m plus its length,
 * modulo 256. Its randombytes hands out the 48-byte seed in order.
 *
 * For the self-test's faults: ASSAY_TOY_LEAK leaks a buffer in key generation, and
 * ASSAY_TOY_OVERREAD makes crypto_sign_open read one byte past the signed message.
 */

#include <stdlib.h>
#include <string.h>

#include "api.h"

static unsigned char stream[48];
static size_t used;

void randombytes_init(unsigned char *entropy_input, unsigned char *personalization_string,
                      int security_strength) {
  (void)personalization_string;
  (void)security_strength;
  memcpy(stream, entropy_input, 48);
  used = 0;
}

static void randombytes(unsigned char *x, size_t n) {
  for (size_t i = 0; i < n; i++) x[i] = used < 48 ? stream[used++] : 0;
}

static unsigned char digest(const unsigned char *m, unsigned long long mlen) {
  unsigned char d = (unsigned char)mlen;
  for (unsigned long long i = 0; i < mlen; i++) d = (unsigned char)(d + m[i]);
  return d;
}

#ifdef ASSAY_TOY_LEAK
static void *volatile leaked;
#endif

int crypto_sign_keypair(unsigned char *pk, unsigned char *sk) {
#ifdef ASSAY_TOY_LEAK
  leaked = malloc(64);
  leaked = NULL;
#endif
  randombytes(sk, 8);
  for (int j = 0; j < 8; j++) pk[j] = sk[7 - j];
  return 0;
}

int crypto_sign(unsigned char *sm, unsigned long long *smlen, const unsigned char *m,
                unsigned long long mlen, const unsigned char *sk) {
  memmove(sm, m, mlen);
  unsigned char *sig = sm + mlen;
  randombytes(sig, 8);
  unsigned char d = digest(m, mlen);
  for (int j = 0; j < 8; j++) sig[8 + j] = sig[j] ^ sk[j] ^ d;
  *smlen = mlen + 16;
  return 0;
}

int crypto_sign_open(unsigned char *m, unsigned long long *mlen, const unsigned char *sm,
                     unsigned long long smlen, const unsigned char *pk) {
  if (smlen < 16) return -1;
#ifdef ASSAY_TOY_OVERREAD
  if (sm[smlen] == 0xff) return -1;
#endif
  unsigned long long n = smlen - 16;
  const unsigned char *sig = sm + n;
  unsigned char d = digest(sm, n);
  for (int j = 0; j < 8; j++)
    if (sig[8 + j] != (sig[j] ^ pk[7 - j] ^ d)) return -1;
  memmove(m, sm, n);
  *mlen = n;
  return 0;
}
