#pragma once

#include <stdint.h>

/* Proof targets for NoCompiler. Every function takes and returns 32-bit
 * integers or pointers, matching the ILP32 scope of the RV32 port. */

/* Sum of p[0..n-1], wrapping on overflow. Precondition: p is readable for n words. */
int32_t nc_sum(const int32_t *p, uint32_t n);

/* Q16.16 multiply: (a * b) >> 16 with an arithmetic shift, truncated to 32 bits. */
int32_t nc_qmul(int32_t a, int32_t b);

/* Row-major index into the 5x5 LED matrix, or -1 if x or y is outside 0..4.
 * Placed in IRAM, so it lives in .iram0.text while the others live in .flash.text. */
int nc_pixel_index(int x, int y);
