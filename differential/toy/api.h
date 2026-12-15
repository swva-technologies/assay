/*
 * Assay - machine-checked cryptographic reference specifications
 * Copyright (C) 2026  Adam Hall
 * This program comes with ABSOLUTELY NO WARRANTY.
 * This is free software, and you are welcome to redistribute it
 * under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
 *
 * The NIST signature API of the self-test's toy scheme (scripts/KatSelfTest.lean),
 * insecure by design.
 */

#ifndef ASSAY_TOY_API_H
#define ASSAY_TOY_API_H

#define CRYPTO_PUBLICKEYBYTES 8
#define CRYPTO_SECRETKEYBYTES 8
#define CRYPTO_BYTES 16

int crypto_sign_keypair(unsigned char *pk, unsigned char *sk);
int crypto_sign(unsigned char *sm, unsigned long long *smlen, const unsigned char *m,
                unsigned long long mlen, const unsigned char *sk);
int crypto_sign_open(unsigned char *m, unsigned long long *mlen, const unsigned char *sm,
                     unsigned long long smlen, const unsigned char *pk);
void randombytes_init(unsigned char *entropy_input, unsigned char *personalization_string,
                      int security_strength);

#endif
